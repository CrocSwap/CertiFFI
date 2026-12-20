/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.SaveMore
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Early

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

open KitMem
variable {C : Context} {s t : State} {n : Nat} {W : VA → Prop}

theorem widenRead (run : C.Read n s t) : C.Run W n s t := by
  obtain ⟨xs,p⟩ := run.steps
  exact ⟨⟨xs,p.widen (fun _ _ _ _ _ h => h.elim)⟩,run.walk,run.agree,run.extra,run.vec,
    fun q lo _ => run.frame q lo (fun ⟨_,bad,_⟩ => bad)⟩

theorem View.read {V : VA → Option (BitVec 8)} (v : View s V)
    (run : C.Read n s t) : View t V := by
  intro q hq
  rw [el0ReadByte_seeReset,run.frame q (lowBit hq) (fun ⟨_,bad,_⟩ => bad),
    ← el0ReadByte_seeReset s]
  exact v q hq

def toMain (e : Ent) : Main.Ent :=
  ⟨e.g0,e.sp,e.l0,e.l1,e.l2,e.l3,e.l4,e.l5,e.l6,e.l7,e.V,e.b⟩

theorem takeBranch {e : Ent} (h : Front C e 0 s) (v : Input e s)
    (view : View s e.V) (pass : passes e = true) :
    ∃ t, C.Read 13 s t ∧ Marked C (Front C e) 0 13 s t ∧ Saving C (toMain e) 13 t := by
  obtain ⟨t,run,m,g,sp,cur⟩ := throughBranch h v
  rw [pass] at cur
  exact ⟨t,run,m,cur,g,sp,view.read run⟩

structure StackSpace (e : Main.Ent) (s : State) : Prop where
  align : e.sp.toNat % 16 = 0
  first : Writable s (e.sp - 64#64) 16
  second : Writable s (e.sp - 48#64) 8
  third : Writable s (e.sp - 32#64) 16
  last : Writable s (e.sp - 16#64) 16

variable {e : Main.Ent}

theorem StackSpace.keep (h : StackSpace e s) (walk : KeepsWalk s t) : StackSpace e t :=
  ⟨h.align,h.first.keep walk,h.second.keep walk,h.third.keep walk,h.last.keep walk⟩

theorem SafeText.misses {i : Nat} (safe : SafeText C W) (cur : C.At i s)
    (hi : i < 57) (hw : LineCert.WordStatic (word i)) : MissesPC W s := by
  unfold MissesPC
  rw [cur.ready.atPC]
  exact safe _ _ (C.sites i hi hw)

theorem saveFrame (h : Saving C e 13 s) (safe : SafeText C e.foot)
    (space : StackSpace e s) :
    ∃ t, C.Run e.foot 4 s t ∧ Marked C (Saving C e) 13 17 s t [13,14,15,16] ∧ Saving C e 17 t := by
  have al : (e.sp - 64#64).toNat % 16 = 0 := by
    have := space.align
    rw [BitVec.toNat_sub, show (64#64).toNat = 64 by rfl]
    omega
  obtain ⟨_,a,h14⟩ := save15 h safe space.align space.first
  obtain ⟨_,b,h15⟩ := save16 h14 safe al (space.second.keep a.walk)
  have ab := a.append b
  obtain ⟨_,c,h16⟩ := save17 h15 safe al (space.third.keep ab.walk)
  have abc := ab.append c
  obtain ⟨_,d,h17⟩ := save18 h16 safe al (space.last.keep abc.walk)
  exact ⟨_,abc.append d,Marked.one (stores := [13,14,15,16]) (I := Saving C e) (i := 13) a h
    (safe := safe.misses h.cur (by decide) static_15)
    |>.push b h14 (safe := safe.misses h14.cur (by decide) static_16)
    |>.push c h15 (safe := safe.misses h15.cur (by decide) static_17)
    |>.push d h16 (safe := safe.misses h16.cur (by decide) static_18),h17⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
