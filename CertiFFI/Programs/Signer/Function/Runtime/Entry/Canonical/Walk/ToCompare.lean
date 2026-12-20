/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BlockFacts

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

variable {k : LinuxK} {u : State} {xi : XI r e k s}

structure AtCompare (xi : XI r e k s) (d : SegB.Ent) (z : State) : Prop where
  cur : Cursor (caller xi).code z (r.base + ltbOff)
    (CertiFFI.Programs.Signer.Function.Card.LessThanBit.words 0)
  g : z.regs.gpr = (d.gAt 9).set 30 ((caller xi).pc 36)
  sp : z.regs.SP_EL0 = d.sp
  enc : z.regs.«__ThisInstrEnc» = .__A64
  view : View z (d.viewAt 9)

theorem toCompare (h : Allocated xi a u t) (w : Warm a r e s) :
    ∃ z, (caller xi).Run (reserve a e) 10 t z ∧
      Marked (caller xi) (Building (caller xi) (blockArgs r t)) 0 10 t z [0,6,8] ∧
      AtCompare xi (blockArgs r t) z := by
  have space := h.space w
  have sub : ∀ q, (blockArgs r t).foot q → reserve a e q := fun _ => blockHit h.block
  have safe := narrowText (safeCaller xi w) sub
  obtain ⟨_,p26,b1⟩ := store26 h.beginBlock safe space
  obtain ⟨_,p27,b2⟩ := page27 b1 xi.image.aligned rfl
  have r2 := (widen p26 sub).append (widenRead p27)
  obtain ⟨_,p28,b3⟩ := load28 b2 (afterPair b2 (space.keep r2.walk) (h.header w))
  have r3 := r2.append (widenRead p28)
  obtain ⟨_,p29,b4⟩ := load29 b3 (keptRead w ((h.run w).append r3)
    (b := Seal.addr r Facts.got.dataSlot) (by simp [IscRt.words]) xi.image.got)
  obtain ⟨_,p30,b5⟩ := one30 b4
  obtain ⟨_,p31,b6⟩ := save31 b5
  have r6 := r3.append (widenRead ((p29.append p30).append p31))
  obtain ⟨_,p32,b7⟩ := store32 b6 safe (space.keep r6.walk)
  have r7 := r6.append (widen p32 sub)
  obtain ⟨_,p33,b8⟩ := load33 b7 (keptRead w ((h.run w).append r7)
    (by simp [blockArgs,IscRt.words]) xi.image.slot)
  have r8 := r7.append (widenRead p33)
  obtain ⟨_,p34,b9⟩ := store34 b8 safe (space.keep r8.walk)
  have lo := offsetLow xi.image (off := ltbOff) (by decide)
  have site : (caller xi).code (r.base + ltbOff)
      (CertiFFI.Programs.Signer.Function.Card.LessThanBit.words 0) :=
    .inr (.inr (.inl ⟨rfl,rfl⟩))
  obtain ⟨z,p35,cur,g,sp,enc⟩ := compareCall.enter (C := caller xi) (b := r.base) b9.cur rfl
    (by omega) site
  exact ⟨z,(r8.append (widen p34 sub)).append (widenRead p35),
    Marked.one (stores := [0,6,8]) (I := Building (caller xi) (blockArgs r t)) (i := 0) p26 h.beginBlock
      (safe := safe.misses h.beginBlock.cur (by decide) static_26)
      |>.push p27 b1 |>.push p28 b2 |>.push p29 b3 |>.push p30 b4 |>.push p31 b5
      |>.push p32 b6 (safe := safe.misses b6.cur (by decide) static_32)
      |>.push p33 b7 |>.push p34 b8 (safe := safe.misses b8.cur (by decide) static_34) |>.push p35 b9,cur,
    by rw [g,b9.g],sp.trans b9.sp,enc,b9.view.read p35⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
