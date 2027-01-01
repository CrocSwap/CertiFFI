/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.FunctionAddress.FromTable.Code
import CertiFFI.Card.Tests.JointClaim.FunctionAddress.FromTable.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
import CertiFFI.Card.Entry.CallSafety.FlagValue
import CertiFFI.Card.Entry.CallSafety.JointBranch
noncomputable section
namespace CertiFFI.Card.Tests.FunctionAddress.FromTable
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
open Steps.from_table

/-! ## The statement -/
abbrev header : Header :=
  { code := code, free18 := true, kept := 18, links := [(0x2fec8, 0x10000)], answer := .bits 0 0 64 }
def returnsWord (w : BitVec 64) : End header :=
  .returns ⟨w, (), ⟨(), (), (), (), (), ()⟩, []⟩
def allowed (_ : header.Seen) (_ : header.Held) : Prop := True
def value (_ : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  ∃ b : BitVec 64, b.toNat % 4096 = 0 ∧ b.toNat < 2^54 ∧ e = returnsWord (b + 0x10000)

def entry (b : BitVec 64) : Constant := ⟨0x2fec8, bytes8 (b + 0x10000)⟩

variable {base : BitVec 64} {s : State}
theorem address (page : base.toNat % 4096 = 0) :
    let a := path0.after0 (image base) (initial s)
    baseOf a.g a.sp 0 + BitVec.ofInt 64 3784 = (entry base).start base := by
  have pc : site (image base) 0 = base + BitVec.ofNat 64 0x10050 := by simp [site, image, Layout.pc, Steps.from_table.listing]
  change (path0.after0 (image base) (initial s)).g[0] + _ = _
  unfold path0.after0
  rw [pc]
  refine (congrArg (· + BitVec.ofInt 64 3784) (Vector.getElem_setIfInBounds_self (by decide))).trans ?_
  exact adrp_off_moved page _ ⟨3,7,0⟩ 0x10050 _ 3784 (dist := 0x2fec8) (by decide +kernel)
#print axioms address

theorem slot (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (file : FileData s base [entry base]) (T : List Area)
    (mem : (⟨false, (entry base).start base, 8⟩ : Area) ∈ T) :
    let a := path0.after0 (image base) (initial s)
    let p := baseOf a.g a.sp 0 + BitVec.ofInt 64 3784
    SpanAt (InAreas T) p 8 8 ∧ ReadOK s a.V p 8 (base + 0x10000) := by
  dsimp only
  rw [address page]
  have h := file.at_entry (c := entry base) (List.mem_singleton_self _) mem page low
    (by rfl) (k := 8) (n := 1) (i := 0) (by decide) (by decide +kernel : 0x2fec8 % 8 = 0) rfl (by decide) (V := memory s) (fun _ _ => rfl)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl, BitVec.add_zero,
    show (entry base).word (8 * 0) 8 = base + 0x10000 from bytes8_word _ _] at h
  exact h
#print axioms slot

theorem answer (d : BitVec 64) : (path0.out (image base) (initial s) d).g[0] = d := by
  unfold path0.out path0.after1
  exact (Vector.getElem_setIfInBounds_self (by decide)).trans (Transfer.loadX d)
#print axioms answer

theorem works : ∀ _ : Unit, Load.All .anywhere fun base => WorksJoint header () base allowed (fun _ _ => 0) none value := by
  intro _ base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  let all := header.allAreas base s hid 0 m ++ header.errnoArea own
  obtain ⟨span, read⟩ := slot page low54 (s := s) prem.2.2.2.1.1 all
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  let d := base + 0x10000
  have kept : ∀ j (hj : j < 31), 18 ≤ j → (path0.out (image base) (initial s) d).g[j] = s.regs.gpr[j] := by
    have e : ∃ a b, (path0.out (image base) (initial s) d).g =
        (s.regs.gpr.setIfInBounds 0 a).setIfInBounds 0 b := ⟨_, _, rfl⟩
    obtain ⟨a,b,e⟩ := e
    intro j hj ge
    rw [e]
    simp (disch := omega)
  obtain ⟨u, moved, cur, snap, log⟩ := path0.body l good det s (InAreas all) (initial s) d span read s start (startSnap s)
  refine ofRun l good det (i := 2) moved cur (by decide +kernel) snap log kept fun t snap => ?_
  exact ⟨nofun, _, ⟨base, page, low54, rfl⟩, nofun, _, _, rfl, snap, fun j hj ge _ => kept j hj ge, by simp [AllPoint], answer (base := base) (s := s) d, nofun, trivial, trivial, fun _ _ => rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
#print axioms works

end CertiFFI.Card.Tests.FunctionAddress.FromTable
