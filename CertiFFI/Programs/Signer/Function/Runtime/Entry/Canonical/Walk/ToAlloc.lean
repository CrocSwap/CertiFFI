/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Call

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

/-- The machine at the allocator's first instruction, including the
caller frame contents and the four packed words in saved registers. -/
structure AtAlloc (C : Context) (e : Main.Ent) (v : BitVec 32) (t : State) : Prop where
  cur : Cursor C.code t (e.b + allocOff) v
  g : t.regs.gpr = (e.gAt 23).set 30 (C.pc 26)
  sp : t.regs.SP_EL0 = e.sp - 64#64
  enc : t.regs.«__ThisInstrEnc» = .__A64
  mem : View t (e.viewAt 23)

variable {s t : State} {C : Context} {e : Ent} {v : BitVec 32}

theorem toAlloc (h : Front C e 0 s) (loads : Input e s) (view : View s e.V)
    (pass : passes e = true) (safe : SafeText C (toMain e).foot)
    (space : StackSpace (toMain e) s) (base : C.base = e.b + isCanonicalOff)
    (lo : (e.b + allocOff).toNat < 2^55) (site : C.code (e.b + allocOff) v) :
    ∃ t, C.Run (toMain e).foot 24 s t ∧
      (∃ u, Marked C (Front C e) 0 13 s u ∧ Marked C (Saving C (toMain e)) 13 24 u t [13,14,15,16]) ∧
      AtAlloc C (toMain e) v t := by
  obtain ⟨_,a,ma,h13⟩ := takeBranch h loads view pass
  obtain ⟨_,b,mb,h17⟩ := saveFrame h13 safe (space.keep a.walk)
  obtain ⟨_,c,mc,h23⟩ := packArgs h17
  obtain ⟨t,d,cur,g,sp,enc⟩ := allocCall.enter h23.cur base lo site
  have run := (((widenRead a).append b).append (widenRead c)).append (widenRead d)
  exact ⟨t,run,⟨_,ma,(mb.append mc).push d h23⟩,cur,by rw [g,h23.g],sp.trans h23.sp,enc,h23.view.read d⟩

theorem AtAlloc.live {a : Main.Ent} (h : AtAlloc C a v t) :
    t.regs.gpr[0] = 40#64 ∧ t.regs.gpr[30] = C.pc 26 ∧
    t.regs.gpr[20] = a.p0 ∧ t.regs.gpr[21] = a.p1 ∧ t.regs.gpr[22] = a.p2 ∧
    t.regs.gpr[23] = a.p3 ∧ t.regs.gpr[29] = a.sp - 64#64 := by
  simp [h.g,a.g23_0,a.g23_20,a.g23_21,a.g23_22,a.g23_23,a.g23_29]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
