/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelClaim

/-! The first system instruction of the signer, `mrs x16, DIT`: its fetch has no open choice. -/
open IsaWitness.Release.Export.Walk.OpStep (feat_of_rebuildAgree)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.SystemFetch
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel
open Gen.CtEcdsaSignEnvelope Gen.CtEcdsaSignEnvelopeBlocks Gen.CtEcdsaSignEnvelopeRecords
open ECDSA ECDSA.Envelope
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std hiding SysOp
open IsaWitness.Forms.Impl.Forms
open OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open IsaWitness.Release.Export.TwoRunSeeReset
set_option autoImplicit false

theorem atFetch {code : Text} {s : State} {w : BitVec 32} (cur : Cursor code s s.regs._PC w) :
    NoResidual.AtFetch s := by
  obtain ⟨c,acc,_,start⟩ := cur.ready.start
  refine ⟨c,acc,?_,(ifetchAcc_seeReset s).symm.trans start.H.hacc,start.H.noResidual⟩
  apply (cfgAt_seeReset s s.regs._PC).symm.trans
  cases start.H.tr with
  | mapped h _ _ => exact h.cfg
  | fault _ _ h _ _ => exact h.cfg

/-- Names the operands of the signer's instructions by address. -/
def plan (base : VA) : AccessPlan := fun v => some (operands ((v - (base + entry)).toNat / 4), 1)

theorem put (base : VA) : ∀ j ∈ nonSysIndices, plan base (pcAt base j) = some (operands j, 1) := by
  intro j hj
  have small : ∀ j ∈ nonSysIndices, j < 64 := by decide +kernel
  have lt := small j hj
  have e : (pcAt base j - (base + entry)).toNat / 4 = j := by
    unfold pcAt
    rw [show base + entry + BitVec.ofNat 64 (4*j) - (base + entry) = BitVec.ofNat 64 (4*j) by bv_omega,
      BitVec.toNat_ofNat]
    omega
  unfold plan
  rw [e]

/-- Any specification will do: the first two instructions do not depend on it. -/
def anySpec : EcdsaSpec := ⟨fun _ => true, fun _ _ _ _ _ => True, fun _ _ _ => true, fun _ _ _ => True,
  fun _ _ _ _ => trivial⟩

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {s : State}

theorem code (image : EnvelopePlacement L img) :
    CodeAt (imageEnv L a img) (envBase L) := by
  have all : ∀ i < Gen.CtEcdsaSignEnvelope.count,
      (imageEnv L a img).code (pcAt (envBase L) i) (words i) := image.symbol.code (envPlace L)
  have fit : ∀ i ∈ blockIndices, i < Gen.CtEcdsaSignEnvelope.count := by decide +kernel
  refine ⟨fun i hi => all i (fit i hi), fun i hi => ⟨_,all i ?_⟩⟩
  revert i; decide +kernel

theorem word : (words 2 : BitVec 32) = (SysOp.readDit 16).word := by decide +kernel

theorem second (image : EnvelopePlacement L img) :
    (imageEnv L a img).code (pcAt (envBase L) 2) (SysOp.readDit 16).word := by
  have z := image.symbol.code (a := a) (envPlace L) 2 (by decide)
  rw [word] at z
  exact z

private theorem carry {E : Env} {n : Nat} {s₀ t : State} {v : SysSnap}
    {g' : Vector (BitVec 64) 31} {sp' : BitVec 64} {fl' : Option (BitVec 4)} {V' : CertiFFI.Card.Walk.Bytes}
    (pre : atSysSnap s₀ v s) (run : Run E n s t) (post : atState s₀ g' sp' fl' V' t) :
    atSysSnap s₀ ⟨g',sp',fl',v.dit,v.ssbs,V'⟩ t :=
  ⟨post,run.extra.2.1.trans pre.2.1,run.extra.2.2.1.trans pre.2.2.1,
    (feat_of_rebuildAgree run.agree).trans pre.2.2.2⟩

/-- The first two instructions. -/
theorem reach {E : Env} {base : VA} {c : Envelope.Call} (good : E.Safe) (det : CodeDet E.code)
    (code : CodeAt E base) (h : Envelope.Start E c)
    (span : SpanAt (fun _ => True) c.sp 16 1)
    (start : At E (pcAt base 0) s) (init : atSysSnap c.s₀ c.init s) :
    ∃ u, Run E 2 s u ∧ At E (pcAt base 2) u ∧ ∃ v, atSysSnap c.s₀ v u := by
  have ok := frontAccess base h.stack h.features
  have b := upper h.stack
  have off : LoadStore.StpPre.offset ⟨1,124,30,31,29⟩ = -32#64 := by decide +kernel
  have addr : c.init.sp + -32#64 = c.sp := by rw [Envelope.Call.sp,BitVec.sub_eq_add_neg]
  obtain ⟨u,ru,au,hu,_⟩ := seg0At0 E good det s base c.init.g c.init.sp
    c.init.fl c.init.dit c.init.ssbs c.init.V code ok start init.1 (plan base) (fun _ => 1)
    (put _) (fun _ _ => by decide) (fun _ => True)
    (by rw [off,addr]; exact span)
    (by rw [off,addr]; simpa using b.write 0 16 (by decide))
  exact ⟨u,ru,au,_,carry init ru hu⟩

/-- From every state that satisfies the signer's entry conditions, two instructions lead to
`mrs x16, DIT`. The fetch of that instruction has no open choice, and the instruction completes. -/
theorem system (image : EnvelopePlacement L img)
    (x : CtSignX L a img F sk msg nd r k s) (facts : CoreFacts s.regs)
    (acc : EntryY.AccessOK (ctFullScope L a) k s) :
    ∃ u v, Run (imageEnv L a img) 2 s u ∧ u.regs._PC = pcAt (envBase L) 2 ∧
      Cursor (imageEnv L a img).code u u.regs._PC (SysOp.readDit 16).word ∧
      NoResidual.AtFetch u ∧ SysRun (imageEnv L a img) 1 u v ∧ v.regs._PC = pcAt (envBase L) (2+1) := by
  have pc : L.textBase + BitVec.ofNat 64 L.envOff = pcAt (envBase L) 0 := by
    simp [pcAt,envPlace]
  have start := x.atEntry facts (image.text (a := a)) x.system.btype x.system.os.dataBacked
  rw [pc] at start
  have h : Envelope.Start (imageEnv L a img) (entryCall s anySpec Shared.ctx sk msg nd) :=
    x.start facts acc rfl
  have good := imageEnv_safe (img := img) x.system.disjoint
  have det := imageEnv_det (img := img) x.system.disjoint
  have lo := (upper h.stack).low
  obtain ⟨u,ru,au,w,snap⟩ := reach good det (code image) h
    ⟨by omega,Nat.mod_one _,fun _ _ => trivial⟩ start (entrySnap_at s)
  obtain ⟨v,rv,av,_,_⟩ := EnvelopeRows.systemStep (r := r) (k := k) (entry := s) (L := L) (a := a)
    (i := 2) good det (code image) (by decide) (.readDit 16) rfl trivial au snap
  obtain ⟨eq,w,mem,cur⟩ := au
  obtain rfl : w = (SysOp.readDit 16).word := det _ _ _ mem (second image)
  rw [← eq] at cur
  exact ⟨u,v,ru,eq,cur,atFetch cur,rv,av.1⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.SystemFetch
end
