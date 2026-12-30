/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHanded
import CertiFFI.Card.Entry.CallSafety.JointHeapJump
import CertiFFI.Card.Entry.CallSafety.KnownCall
import CertiFFI.Card.Entry.CallSafety.MemorySignedAnywhere
import CertiFFI.Card.Tests.JointClaim.SetText.Code
import CertiFFI.Card.Tests.JointClaim.SetText.Paths
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.WorksWrite
/-! Assumed: alloc gives NULL or a new block of the requested size. It changes only
its own memory and leaves both pool pointers alone. Alloc and release belong together.
Nobody has compared these assumptions with their code. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Tests.SetText
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Way Home)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open Steps.set_text
set_option maxHeartbeats 1500000

def fields : List Memory.Part := [⟨0,8,1,[]⟩, ⟨8,8,1,[]⟩]
def holder : Memory.Block := ⟨.reg 0, 16, 8, fields, .update, false, false⟩
def pool : Memory.Block := ⟨.reg 1, 16, 8, fields, .read, false, false⟩
def alloc : Assumption :=
  { entry := .behind (.stored (.reg 1) 0), calls := [0x338], room := 64,
    outside := .system (.gives (.reg 1) (.every 1)),
    says := .library (.allocator (.gives (.reg 1) (.every 1)) false) }
def takesOne : Described := { library := true, inputs := [⟨1, 0, 64, []⟩], answer := .void, allowed := fun _ _ => True }
def release : Assumption :=
  { entry := .behind (.stored (.reg 1) 8), calls := [0x354], room := 64,
    outside := .system (.takes 1), says := .described takesOne }
abbrev header : Header :=
  { code, blocks := [holder, pool], inputs := [⟨2, 0, 64, []⟩], assumed := [alloc, release],
    listed := [0,1], free18 := true, kept := 18, answer := .bits 0 0 32 }
theorem sound : header.sound 112 = true := by decide +kernel
abbrev user : takesOne.Model := fun _ _ out => out.fresh = []
abbrev models : Models header.assumed := ((), user, ())
abbrev pairData (a b : BitVec 64) : Memory.Contents fields := (#v[a], #v[b], ())
abbrev one (w : Memory.Contents fields) : BitVec 64 := w.1[0]
abbrev two (w : Memory.Contents fields) : BitVec 64 := w.2.1[0]
def old (m : header.Held) := one m.blocks.1
def was (m : header.Held) := two m.blocks.1
def getPtr (m : header.Held) := one m.blocks.2.1
def putPtr (m : header.Held) := two m.blocks.2.1
abbrev handed := handedAt header [(.stored (.reg 0) 0, 0)]
abbrev block (m : header.Held) : List (BitVec 64 × Nat) := if old m = 0#64 then [] else [(old m, 0)]
def allowed (x : header.Seen) (m : header.Held) : Prop := x.x 2 ≠ 0#64 ∧ getPtr m ≠ 0#64 ∧ putPtr m ≠ 0#64
def left (p n : BitVec 64) : header.Left := ⟨(pairData p n, (), ()), (), (), (), (), ()⟩
def fresh (p n : BitVec 64) : Fresh := ⟨p, some 0 :: List.replicate (n.toNat - 1) none⟩
def gone (m : header.Held) := if old m = 0#64 then [] else [old m]
def failEnd (m : header.Held) : End header := .returns ⟨0#32, (), left (old m) (was m), []⟩
def okEnd (m : header.Held) (p n : BitVec 64) : End header := .returns ⟨1#32, (), left p n, [fresh p n]⟩ [] (gone m)
def askGet (p n : BitVec 64) : End header := .asks ⟨0, by decide⟩ [some p, some n]
def askPut (m : header.Held) : End header := .asks ⟨1, by decide⟩ ([(old m).toNat], (), ⟨(), (), (), (), (), (), ()⟩)
def value (x : header.Seen) (m : header.Held) : End header :=
  match x.replies with
  | [] => askGet (x.x 1) (x.x 2)
  | r :: rs => if r.x0 = 0 then failEnd m else
    match rs with
    | [] => askPut m
    | _ :: _ => okEnd m r.x0 (x.x 2)

variable {plan : AccessPlan} {E : Env} {s : State} {base : BitVec 64} {own : Own} {m : header.Held}
theorem word (g : Vector (BitVec 64) 31) (r : Nat) (h : r < 31) : ((Claim.reg 64 g r).extractLsb' 0 64) = g[r] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Claim.reg, h, hi]
theorem arg_of (v : State) (r : Nat) (h : r < 31) : arg 64 v r = v.regs.gpr[r] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [arg, Claim.reg, h, hi]

theorem handed_eq (x : header.Seen) (m : header.Held) : handed x m = block m := by
  show blockAt 0 (some ((old m).setWidth 64)) ++ [] = _
  rw [List.append_nil, BitVec.setWidth_eq]; rfl
theorem no_bytes (p q : BitVec 64) : ¬ bytes p 0 q := by unfold bytes; omega
theorem block_empty (m : header.Held) (q : BitVec 64) : ¬ InBlocks (block m) q := by
  rintro ⟨b, mem, inside⟩
  dsimp only [block] at mem; split at mem
  · cases mem
  · cases List.mem_singleton.mp mem; exact no_bytes _ _ inside
theorem handed_same : handed = fun _ m => block m := funext fun x => funext fun m => handed_eq x m

abbrev size (s : State) := arg 64 s 2
abbrev calls (base : BitVec 64) (s : State) (own : Own) :=
  [alloc.far base own s, release.far base own s]
abbrev regions (s : State) : List Memory.Area :=
  [⟨true, below s 112, 112⟩, ⟨true, holder.base s, 16⟩, ⟨false, pool.base s, 16⟩]
abbrev touch (s : State) (m : header.Held) := header.scope (regions s) (block m)
theorem region_eq (base : BitVec 64) (s : State) (m : header.Held) :
    header.allAreas base s () 112 m = regions s := rfl
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 48
abbrev Clear (own : Own) (s : State) := ∀ q, Library.Stack (48 + 64) s q → ¬ own.whole q
def OutsideFrame (own : Own) (s : State) (V : Bytes) : Prop :=
  ∀ q, Untagged q → (memory s q).isSome = true → ¬ own.whole q →
    ¬ Library.Stack (48 + 64) s q → V q = memory s q
structure Facts (E : Env) (s : State) (own : Own) (m : header.Held) : Prop where
  box : Memory.BlockGiven holder E s m.blocks.1
  ptr : Memory.BlockGiven pool E s m.blocks.2.1
  stack : StackGiven (48 + 64) E s
  starts : own.Starts (block m)
  heap : HeapGiven own E (block m)
  away : AwayFrom own (regions s)
  apart : ApartAll [] (regions s)
  nz : size s ≠ 0#64
  get : getPtr m ≠ 0#64
  put : putPtr m ≠ 0#64

theorem Facts.getEq (a : Facts E s own m) (base : BitVec 64) :
    alloc.entry.start base s = getPtr m := by
  change (if pool.base s = 0 then 0 else number (memory s) (pool.base s + BitVec.ofNat 64 0) 8) = _
  rw [ite_eq_right a.ptr.some]
  exact number_of_view ((a.ptr.holds (.inl rfl)).1 0 (by decide))
theorem Facts.putEq (a : Facts E s own m) (base : BitVec 64) :
    release.entry.start base s = putPtr m := by
  change (if pool.base s = 0 then 0 else number (memory s) (pool.base s + BitVec.ofNat 64 8) 8) = _
  rw [ite_eq_right a.ptr.some]
  exact number_of_view ((a.ptr.holds (.inl rfl)).2.1 0 (by decide))
theorem Facts.clear (a : Facts E s own m) : Clear own s := a.away _ List.mem_cons_self
theorem Facts.frame (a : Facts E s own m) : ByteBudget E s (frameBase s) 48 :=
  Library.StackGiven.frame a.stack (by decide) (by decide)
theorem Facts.ours (a : Facts E s own m) : old m = 0 ∨ own.Ours [] (old m) := by
  by_cases z : old m = 0#64
  · exact .inl z
  have mem : (old m, 0) ∈ block m := by rw [block, ite_eq_right z]; exact List.mem_singleton_self _
  obtain ⟨_, n, _, _, given⟩ := a.heap.given _ mem
  refine .inr ⟨n, given, ?_⟩
  have st := a.starts
  rw [block, ite_eq_right z] at st
  exact fun q inside => (st q).mpr (.inr ⟨_, List.mem_singleton_self _, n, given, inside⟩)

theorem at_get (base : BitVec 64) : site (SetText.image base) 10 = base + BitVec.ofNat 64 0x338 := by
  show Layout.pc (base + 0x310#64) _ 10 = _
  rw [SignedCall.pc_shift]; rfl
theorem at_put (base : BitVec 64) : site (SetText.image base) 17 = base + BitVec.ofNat 64 0x354 := by
  show Layout.pc (base + 0x310#64) _ 17 = _
  rw [SignedCall.pc_shift]; rfl
end CertiFFI.Card.Tests.SetText
end
