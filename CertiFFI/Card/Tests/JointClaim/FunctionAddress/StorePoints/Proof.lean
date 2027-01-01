/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.FunctionAddress.StorePoints.Code
import CertiFFI.Card.Tests.JointClaim.FunctionAddress.StorePoints.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
noncomputable section
namespace CertiFFI.Card.Tests.FunctionAddress.StorePoints
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.store

/-! ## The statement -/
/-- The field at offset zero is count. The field at offset eight is call. -/
abbrev row : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .update, false, false⟩
/-- The caller supplies the full address of store in x1. The instruction at
    entry overwrites x1. Under .anywhere, pointFree excludes a second
    declaration of the same register in inputs. -/
abbrev header : Header :=
  { code := code, blocks := [row], points := [(.reg 1, 0x5f0)],
    free18 := true, kept := 18, answer := .void }
def allowed (_ : header.Seen) (_ : header.Held) : Prop := True
def changed (x : Contents row.parts) (w : BitVec 64) : Contents row.parts := (x.1, #v[w], ())
def finishWith (m : header.Held) (w : BitVec 64) : End header :=
  .returns ⟨(), (), ⟨(changed m.blocks.1 w, ()), (), (), (), (), ()⟩, []⟩
/-- Keep count and store the address 48 bytes below the incoming x1. -/
def value (x : header.Seen) (m : header.Held) (e : End header) : Prop :=
  e = finishWith m (x.x 1 - 0x30)

theorem sound : header.sound 0 = true := by decide +kernel
#print axioms sound

theorem named : alignedBoth header.unalignedLoads header.unalignedStores header.coded header.arrays (code 0) [] = true := by decide +kernel
#print axioms named

/-! ## The proof -/
variable {base : BitVec 64} {s : State}
abbrev regs (base : BitVec 64) (s : State) := path0.after1 (image base) (initial s)
theorem other (j : Nat) (h : j < 31) (ne : j ≠ 1) :
    (regs base s).g[j] = s.regs.gpr[j] := by
  have e : ∃ a b, (regs base s).g = (s.regs.gpr.setIfInBounds 1 a).setIfInBounds 1 b := ⟨_, _, rfl⟩
  obtain ⟨a,b,e⟩ := e
  rw [e]
  simp [Ne.symm ne]
#print axioms other

theorem place0 : baseOf (regs base s).g (regs base s).sp 0 + BitVec.ofInt 64 8 = row.base s + BitVec.ofNat 64 8 := by
  change (regs base s).g[0] + _ = arg 64 s 0 + _
  rw [arg_64 s 0 (by decide), other 0 (by decide) (by decide)]
  rfl
#print axioms place0

theorem data64 (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) :
    Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 r (KitL1.onGpr g)) = g[r.toNat] := by
  rw [KitLoad.castWidth_same]
  simp only [IsaWitness.Forms.Impl.LdstKit.storeData, Nat.ne_of_lt h, ↓reduceIte, KitL1.onGpr, Vector.getElem?_eq_getElem h, Option.getD_some]
  first | exact extract_all _ | rfl
#print axioms data64

theorem word (page : base.toNat % 4096 = 0) :
    Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (KitL1.onGpr (regs base s).g)) =
      base + 0x5c0 := by
  rw [data64 _ _ (by decide)]
  have pc : site (image base) 0 = base + BitVec.ofNat 64 0x5f0 := by simp [site, image, Layout.pc, Steps.store.listing]
  unfold regs path0.after1 path0.after0
  rw [pc]
  refine (Vector.getElem_setIfInBounds_self (by decide)).trans ?_
  exact adrp_add_moved page _ _ 0x5f0 _ _ _ 1#5 1#5 _ (dist := 0x5c0) rfl (by decide) (by decide +kernel)
#print axioms word

/-- Relate the word produced by ADRP and ADD to the incoming argument. -/
theorem relative (x1 : arg 64 s 1 = base + 0x5f0) :
    base + 0x5c0 = arg 64 s 1 - 0x30 := by
  rw [x1, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl
#print axioms relative

theorem works : ∀ _ : Unit, Load.All .anywhere fun base => WorksJoint header () base allowed (fun _ _ => 0) none value := by
  intro _ base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  obtain ⟨_, _, _, ⟨_, points, _, _, _, blocks, _, _⟩, _, _, apart, _⟩ := prem
  have x1 : arg 64 s 1 = base + 0x5f0 := points _ (List.mem_cons_self ..)
  have given : BlockGiven row E s m.blocks.1 := blocks.1
  have inside : Inside row.size row.parts := by decide
  have small : ∀ a ∈ header.allAreas base s hid 0 m, a.size = 0 ∨ a.start.toNat + a.size ≤ 2^55 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact .inr given.low
  have now : Now s (header.allAreas base s hid 0 m) [stackObj s 0, blockObj s row inside m.blocks.1] (memory s) :=
    ⟨rfl, apart, small, by
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      · obtain rfl := List.mem_singleton.mp ho
        exact BlockHolds.start given (.inr rfl), fun _ _ => rfl⟩
  obtain ⟨span, write, after⟩ := now.storeField given rfl (i := 1) rfl (al := 8) (off := 8) (n := 8)
    (y' := changed m.blocks.1 (base + 0x5c0)) (place0 (base := base)) (word (s := s) page)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Updated.miss (by decide) (Updated.field trivial))
  have wide : ∀ {p : BitVec 64} {n a : Nat}, SpanAt (InAreas (header.allAreas base s hid 0 m)) p n a → SpanAt (InAreas (header.allAreas base s hid 0 m ++ header.errnoArea own)) p n a :=
    fun h => ⟨h.low, h.aligned, fun j hj => by obtain ⟨x, hx, b⟩ := h.covers j hj; exact ⟨x, List.mem_append_left _ hx, b⟩⟩
  have kept : ∀ j (hj : j < 31), 18 ≤ j → (path0.out (image base) (initial s)).g[j] = s.regs.gpr[j] := fun j h ge => other j h (by omega)
  obtain ⟨u, moved, cur, snap, log⟩ := path0.body l good det s _ (initial s) (wide span) write s start (startSnap s)
  refine ofRun l good det (i := 3) moved cur (by decide +kernel) snap log kept fun t snap => ?_
  refine ⟨nofun, _, congrArg (finishWith m) (relative x1), nofun, _, _, rfl, snap, fun j hj ge _ => kept j hj ge, by simp [AllPoint], trivial, nofun, trivial, trivial, ?_, ?_, trivial, trivial, trivial, trivial, trivial⟩
  · exact fun q far => after.rest q fun a ha w => far a (List.mem_append_left _ ha) w
  · have h : BlockHolds s row _ (changed m.blocks.1 (base + 0x5c0)) := after.holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨h.written (valid_free _ (by decide) _), trivial⟩
#print axioms works

end CertiFFI.Card.Tests.FunctionAddress.StorePoints
