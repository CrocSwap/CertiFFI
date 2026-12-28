/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedViews

/-! Instantiate each entry obligation at a selected key. The linked layout and
the two buffer overlays determine all addresses and bytes used below. -/
open IsaWitness.Release.Export.Bridge.Cycle (FetchBackedScope)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Interrupt.Entry
open ArmFull ArmFull.Functions
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Deploy.MemLink
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Standard.SealHardware
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Bridge.Cycle
open IsaWitness.Release.Export.Assumptions
open CertiFFI.Card.OS.Standard
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
variable (i : Fin 2)

theorem reset : seeReset (state i) = state i := by
  have h : (state i).regs.bank_Int .SEE = -1 := rfl
  have e : Register.SEE.set (-1) (state i).regs = (state i).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem core : OnCore (state i) := witnessFacts.2.1
theorem acc : EntryY.AccessOK (ctFullScope layout args) k (state i) := accessOK i

open Runtime.Seal.Evidence in
private theorem rseqRead (off n : Nat)
    (h : ∀ j : Fin n, let v := ProcessChecks.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val
                      mapped v ∧ virtualByte v = 0 ∧ ¬ descriptor.key.contains (pa v) ∧
                      ¬ msgBuffer.contains (pa v)) :
    ∀ j < n, userMem (state i) (ProcessChecks.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = some 0 := by
  intro j hj
  obtain ⟨hm,hb,hk,hd⟩ := h ⟨j,hj⟩
  rw [readOutside i hm hk hd, (readbackOf (bt := .ctKernel) _ hm).1]
  exact congrArg some hb

theorem flags : readLE (userMem (state i)) (r.rseqArea + 16) 4 = some 0 :=
  Runtime.Seal.Evidence.ProcessChecks.zeroRead _ _ _ (rseqRead i 16 4 (by unfold mapped Card.Entry.Buffer.contains; decide +kernel))

theorem quiet : LinuxQuiet (r.tidOf r.main) (ctFullScope layout args) k (userSide (state i)) := by
  have z := quietAt (s := state i) (rseqRead i 8 8 (by unfold mapped Card.Entry.Buffer.contains; decide +kernel))
  have q := witnessFacts.1.env.quiet
  exact ⟨q.handled,q.single,fun a ha => ⟨(z.rseq a ha).1,(q.rseq a ha).2⟩,q.low,q.lazy⟩

theorem env : Environment r (ctFullScope layout args) k (state i) := by
  have e := witnessFacts.1.env
  exact ⟨e.level,e.pending,e.threads,e.signals,e.filter,e.mode,quiet i,
    e.isolated,e.registered,flags i,e.tagged⟩

private theorem fromBytes (f : Nat → BitVec 8) (j : Fin 32) :
    BitVec.ofNat 8 ((mkBytes32 f).val.get! j.val).toNat = f j.val := by
  have h : ((mkBytes32 f).val.get! j.val) = UInt8.ofNat (f j.val).toNat := by
    simp [mkBytes32, ByteArray.get!, j.isLt]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem inputPA (b : VA) (low : b.toNat + 32 < 2^64) (j : Fin 32) :
    pa (b + BitVec.ofNat 64 j.val) = pa b + j.val := by
  unfold pa
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem keyByte (j : Fin 32) :
    el0ReadByte? (state i) (args.sk + BitVec.ofNat 64 j.val) =
      some (BitVec.ofNat 8 ((key i).val.get! j.val).toNat) := by
  have hm := witness_in_mapped (Or.inl ⟨j.val,j.isLt,rfl⟩)
  unfold key
  rw [fromBytes]
  exact (readMapped i hm).trans (by rw [inputPA args.sk (by decide +kernel) j]; exact keyRead i j)

theorem messageByte (j : Fin 32) :
    el0ReadByte? (state i) (args.msg + BitVec.ofNat 64 j.val) =
      some (BitVec.ofNat 8 (msg.val.get! j.val).toNat) := by
  have hm := witness_in_mapped (Or.inr (Or.inl ⟨j.val,j.isLt,rfl⟩))
  unfold msg
  rw [fromBytes]
  exact (readMapped i hm).trans (by rw [inputPA args.msg (by decide +kernel) j]; exact msgRead i j)

private theorem imageRead {v : VA} (hm : mapped v)
    (low : v.toNat < args.sk.toNat) :
    el0ReadByte? (state i) v = some (virtualByte v) := by
  have hs : args.sk.toNat < args.msg.toNat := by decide +kernel
  have hk : ¬ descriptor.key.contains (pa v) := fun h =>
    (Nat.not_le.mpr low) (Nat.le_of_add_le_add_left h.1)
  have hd : ¬ msgBuffer.contains (pa v) := fun h =>
    (Nat.not_le.mpr (Nat.lt_trans low hs)) (Nat.le_of_add_le_add_left h.1)
  exact (readOutside i hm hk hd).trans (readbackOf (bt := .ctKernel) v hm).1

private theorem imageLow {b : VA} {n j : Nat}
    (hb : b.toNat + n ≤ args.sk.toNat) (hj : j < n) :
    (b + BitVec.ofNat 64 j).toNat < args.sk.toNat := by
  have := args.sk.isLt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem user : CtSignEntryU layout args image (key i) msg none (state i) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,witnessFacts.1.user.x4,rfl,rfl,rfl,rfl,by decide,
    keyByte i,messageByte i,(fun _ h => by cases h),?_,?_⟩
  · intro j hj
    have hm := mapped_of_page (witness_code_mapped ⟨j,hj,rfl⟩)
    exact imageRead i hm (imageLow (b := layout.textBase) (by decide +kernel) hj)
  intro j hj
  have hm := witness_data_mapped (Or.inl ⟨j,hj,rfl⟩)
  exact imageRead i hm (imageLow (b := layout.rodataBase) (by decide +kernel) hj)

private theorem present {v : VA} (hm : mapped v) :
    ((state i).mem.get? (pa v)).isSome := by
  by_cases h : (state i).mem.get? (pa v) = cs.mem.get? (pa v)
  · obtain ⟨_,m,_,p,_,_,_,rd,_⟩ := readbackOf (bt := .ctKernel) v hm
    change m.pa = pa v at p
    rw [h,← p,rd]
    rfl
  exact ((edit i).changed _ h).1

theorem resident : CtSignResident layout args (state i) := by
  constructor
  · intro v h
    have hm : mapped v := h.elim (fun hc => mapped_of_page (witness_code_mapped hc))
      witness_data_mapped
    change (userMem (state i) v).isSome = true
    rw [readMapped i hm]
    exact present i hm
  · intro v h
    have p := witness_code_mapped h
    obtain ⟨_,_,_,_,_,_,_,_,f⟩ := readbackOf (bt := .ctKernel) v (mapped_of_page p)
    rw [fetchPA, f (by rw [ex,p]; rfl)]
    rfl
  intro v h
  rw [writePA i h]
  rfl

open CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

theorem walks : FetchBackedScope (ctCodeScope layout) (seeReset (state i)) := by
  rw [reset]
  intro v _ c hc a ha j hj
  rw [cfg i] at hc
  rw [translation i hc] at ha
  have hb := fetchBacked (bt := .ctKernel)
  rw [resetState] at hb
  rw [(edit i).descriptor ram hc ha hj]
  exact hb v c hc a ha j hj

private theorem baseReset : seeReset witnessState = witnessState := by
  have h : witnessState.regs.bank_Int .SEE = -1 := rfl
  have e : Register.SEE.set (-1) witnessState.regs = witnessState.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

private theorem baseFacts : Facts witnessState := by
  have h := witnessFacts.1.system
  rw [← baseReset]
  exact ⟨h.host,h.chip,h.os,h.run,h.cfgScope,h.emu,h.user,h.cfg0⟩

private theorem rebaseEdit {s t u : State} (h : HeapEdit s u)
    (m : t.mem = s.mem) (tags : t.tags = s.tags) (mm : memOf t = memOf s)
    (eq : ∀ v, cfgAt t v = cfgAt s v) : HeapEdit t u := by
  refine ⟨h.tags.trans tags.symm, fun p diff => ?_⟩
  rw [m] at diff
  obtain ⟨kept,x,c,a,z,n,w,rest⟩ := h.changed p diff
  refine ⟨kept,x,c,a,(eq x).trans z,n,w,?_⟩
  rw [mm]
  exact rest

private theorem patched (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    {u : State} (e : HeapEdit s u)
    (same : ∀ v, cfgAt (patchGprSp s sp g) v = cfgAt s v) :
    HeapEdit (patchGprSp s sp g) u :=
  rebaseEdit (t := patchGprSp s sp g) e rfl rfl rfl same

theorem platform : Facts (seeReset (state i)) := by
  have ag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs witnessState.regs (state i).regs := by
    have h := descriptor.agree (s := witnessState) (seed := witnessState) (keyBytes i) rfl
    rw [descriptor.regs] at h
    unfold state
    rw [descriptor.regs]
    exact h
  have same (v : VA) : cfgAt witnessState v = cfgAt cs v :=
    (IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree ag v).symm.trans (cfg i v)
  have ed : HeapEdit witnessState (state i) :=
    patched cs witnessArgs.sp0 (Vector.ofFn witnessX) (edit i) same
  have back : IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset (state i)) descriptor.pc :=
    walks i _ ⟨layout.envOff,by have := layout.env_in; omega,rfl⟩
  rw [reset] at back ⊢
  exact baseFacts.transferInit (pc := descriptor.pc) (g := witnessState.regs.gpr)
    (dit := 1#1) rfl ag (ed.taken baseFacts.os.dataBacked)
    (congrArg (fun x : BitVec 64 => x.getLsbD 55) witnessFacts.1.user.pc.symm) back

theorem system : CtSignEntryMemOS layout args F (state i) := by
  have h := witnessFacts.1.system
  have p := platform i
  refine ⟨h.disjoint, ?_, walks i, ?_, p.os,p.host,p.chip,
    ⟨IsaWitness.Release.Export.OS.Standard.Soft.ofMaintained p.os.software,h.controls.id⟩,p.run,p.cfgScope,p.emu,p.user,p.cfg0,
    h.hostVhe,h.e0eZero,?_,rfl,h.btypeNext,h.feat,h.featOff,h.tlb,h.a64⟩
  · rw [reset]; exact rdd i
  · rw [reset]
    intro v hv _
    have hnm := normalMapped (bt := .ctKernel) (witness_data_mapped hv)
    rw [resetState] at hnm
    exact (walk i).normal hnm
  · rw [reset,cfg i]; exact total _

/-- Both key choices satisfy all four entry obligations at the pinned layout. -/
theorem x : CtSignX layout args image F (key i) msg none r k (state i) :=
  ⟨env i, user i, system i, resident i⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
