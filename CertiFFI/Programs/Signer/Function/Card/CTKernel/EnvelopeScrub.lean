/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeRows
public import CertiFFI.Card.Entry.RecordedLoop
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeContract
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeRecord1
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeRecord2

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeRows
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.CTKernel
open Gen.CtEcdsaSignEnvelope Gen.CtEcdsaSignEnvelopeBlocks Gen.CtEcdsaSignEnvelopeRecords
open ECDSA ECDSA.Envelope
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std hiding SysOp
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {r : LaunchRecord} {k : LinuxK} {entry s₀ s : State} {base : VA} {c : Envelope.Call}
  {plan : AccessPlan} {al : Nat → Nat}

/-- No placement obligation for system words. The call uses its relocated
immediate and RET has a separate placement at the end of the image. -/
structure Placement (plan : AccessPlan) (base : VA) (al : Nat → Nat) : Prop where
  put : ∀ j ∈ nonSysIndices, plan (pcAt base j) = some (operands j,al j)
  positive : ∀ j < Gen.CtEcdsaSignEnvelope.count, 0 < al j
  stack : ∀ j ∈ [0,3,11,33,34,39], al j ∣ 8
  ret : plan (pcAt base 40) = some (operands 40,al 40)

theorem span {p : VA} {size n off d : Nat}
    (b : ByteBudget (imageEnv L a img) s₀ p size) (fit : off + n ≤ size)
    (aligned : 8 ∣ off) (div : d ∣ 8) :
    SpanAt (ctFullScope L a) (p + BitVec.ofNat 64 off) n d := by
  have lo := b.low
  refine ⟨?_,?_,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · have eq := b.alignBot
    unfold Mem.Store.isAligned at eq
    have h := beq_iff_eq.mp eq
    apply Nat.mod_eq_zero_of_dvd
    apply Nat.dvd_trans div
    apply Nat.dvd_of_mod_eq_zero
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    have := Nat.mod_eq_zero_of_dvd aligned
    omega
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    obtain ⟨q,h,tag⟩ := b.inW _ ⟨off+j,by omega,rfl⟩
    exact ⟨q,.inr (h.elim (fun st => .inr (.inl st)) (fun out => .inr (.inr (.inr out)))),tag⟩

/-- Three setup cycles, then one store, decrement and branch per iteration.
The invariant and conditional flags come directly from Envelope.step. -/
theorem scrubRows {t : StateSnap} (im : Envelope.Image (imageEnv L a img) base)
    (place : Placement plan base al)
    (budget : ByteBudget (imageEnv L a img) s₀ (bot t) 4096)
    (start : At (imageEnv L a img) (pcAt base 8) s) (init : atSnap s₀ t s) :
    ∃ u, Run (imageEnv L a img) (3 + 256*3) s u ∧
      At (imageEnv L a img) (pcAt base 14) u ∧ holds s₀ (Loop t 256) u ∧
      Recorded plan (imageEnv L a img) (ctFullScope L a) (3 + 256*3) s u := by
  let E := imageEnv L a img
  obtain ⟨x,setup,head,snap,log⟩ := seg1 E im.good im.det s base t.g t.sp t.fl t.V
    im.code ⟨trivial⟩ start (s₀ := s₀) init plan al place.put place.positive (ctFullScope L a)
  let index := fun i : Nat => if i < 256 then 11 else 14
  let inv := fun i u => At E (pcAt base (index i)) u ∧ holds s₀ (Loop t i) u
  have firstRow : inv 0 x := ⟨head,_,Envelope.first base t,snap⟩
  have dest : Table.destination (pcAt base 13) 524286#19 = pcAt base 11 := by
    exact bcond_taken_eq base Gen.CtEcdsaSignEnvelope.entry 13 11 _ (by decide +kernel)
  have low : (Table.destination (pcAt base 13) 524286#19).toNat < 2^55 := by
    rw [dest]; exact im.low 11 (by decide)
  have iteration : ∀ i < 256, ∀ u, inv i u →
      ∃ v, Run E 3 u v ∧ Recorded plan E (ctFullScope L a) 3 u v ∧ inv (i+1) v := by
    rintro i hi u ⟨pc,z,h,sn⟩
    rw [show index i = 11 from ite_eq_left hi] at pc
    obtain ⟨ok,next,flag⟩ := Envelope.step base h hi budget
    have area := span (off := 16 * i) (n := 16) budget (by omega)
      (by omega) (place.stack 11 (by decide))
    obtain ⟨y,body,atTest,ready,rows⟩ := seg2 E im.good im.det u base z.g z.sp z.fl z.V
      im.code ok pc sn plan al place.put place.positive (ctFullScope L a)
      (by simp (disch := decide) [baseOf,WordResult.read64,h.ptr]; exact area)
    have target : (if condHolds 1#4 (b2_fl_13 base z.g z.sp z.fl z.V) then
        Table.destination (pcAt base 13) 524286#19 else pcAt base 13 + 4#64) =
        pcAt base (index (i+1)) := by
      rw [flag,dest]
      by_cases lt : i+1 < 256
      · rw [ite_eq_left (by simp; omega),show index (i+1) = 11 from ite_eq_left lt]
      · rw [ite_eq_right (by simp; omega),show index (i+1) = 14 from ite_eq_right lt]
        unfold pcAt; bv_omega
    obtain ⟨_,back⟩ := im.code.2 (index (i+1)) (by unfold index; split <;> decide)
    have mem := im.code.1 13 (by decide)
    obtain ⟨v,_,test,exit,post⟩ := stepBcondTimed (s₀ := s₀)
      (g := b2_g_13 base z.g z.sp z.fl z.V) (sp := z.sp)
      (fl := b2_fl_13 base z.g z.sp z.fl z.V) (V := b2_V_12 base z.g z.sp z.fl z.V)
      im.good im.det ⟨524286,1⟩ mem back (continues_of_ok (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) low target y atTest ready
    exact ⟨v,body.append test,rows.append (Recorded.noData (op := operands 13)
      test im.det atTest mem (place.put 13 (by decide)) (by decide) (by decide +kernel) rfl),
      exit,_,next,post⟩
  obtain ⟨u,loopRun,loopLog,exit,out⟩ := Recorded.loop firstRow iteration
  exact ⟨u,setup.append loopRun,exit,out,log.append loopLog⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeRows
end
