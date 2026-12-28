/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacementWitness
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedE1

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.CTKernel
open ECDSA Gen.CtEcdsaSignEnvelopeBlocks
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl.Forms
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem enterInner {E : Env} {s₀ : State} {t : StateSnap}
    {pc entry : BitVec 64} {imm : BitVec 26} {w : BitVec 32}
    (good : E.Safe) (det : CodeDet E.code) (site : Link E pc entry imm)
    (target : E.code entry w) (low : entry.toNat < 2 ^ 55)
    {u : State} (atPC : At E pc u) (h : atSnap s₀ t u) :
    ∃ v, Run E 1 u v ∧ At E entry v ∧ atSnap s₀ (linked pc t) v := by
  have bl : CalleeFrame.BlSite E pc entry (Branch.BL.encode imm) imm :=
    ⟨site.code,⟨w,target⟩,site.continues,site.form,rfl,site.safe,low,site.dest⟩
  obtain ⟨v,run,av,bp,walk⟩ := CalleeFrame.step_bl_at good det bl atPC
  refine ⟨v,run,av,h.1.trans walk,?_,?_,trivial,?_⟩
  · rw [bp.gpr,h.2.1,atPC.1]
    apply Vector.ext
    intro i hi
    simp [linked,Vector.setIfInBounds,Array.setIfInBounds] <;> rfl
  · exact bp.sp.trans h.2.2.1
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,bp.frame q]
    exact h.2.2.2.2 q hq

private theorem scalarPrefix {E : Env} {base ec scalar : BitVec 64} {tab : Inner.Table}
    {c : Envelope.Call} (pr : Envelope.Program E base ec scalar tab c)
    (a : Envelope.Start E c) (valid : Inner.Key.Valid (c.inner base))
    (s : State) (atPC : At E (pcAt base 0) s) (init : atSysSnap c.s₀ c.init s) :
    ∃ n t, 0 < n ∧ SysRun E n s t ∧ t.regs.PSTATE.DIT = 1#1 ∧ t.regs.PSTATE.SSBS = 0#1 ∧
      At E (Gen.CtEcdsaSignInnerBlocks.pcAt ec 18) t ∧
      holds c.s₀ (Inner.Key.Tested (c.inner base)) t := by
  obtain ⟨n,x,rx,ax,hx⟩ := block0 E pr.image.good pr.image.det c.s₀ base c.init.g c.init.sp
    c.init.fl c.init.dit c.init.ssbs c.init.V pr.image.code (Envelope.frontAccess base a.stack a.features)
    s atPC init
  obtain ⟨imm,bl⟩ := pr.link
  obtain ⟨y,ry,ay,hy⟩ := enterInner (t := c.plain base) pr.image.good pr.image.det bl
    (pr.inner.image.code.1 0 (by decide +kernel)) (pr.inner.image.low 0 (by decide)) ax hx.1
  obtain ⟨m,t,rt,atT,ht⟩ := Inner.keyTest pr.inner (Envelope.innerStart base a)
    (Envelope.permissions base a) valid y ay hy
  have body := ry.append rt
  exact ⟨n + (1 + m),t,by omega,rx.append body.toSysRun,body.extra.2.1.trans hx.2.1,
    body.extra.2.2.1.trans hx.2.2.1,atT,ht⟩

/-- From the machine entry, execute both Scalar calls before the key-validity branch. -/
theorem scalarEntry {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool} {r : LaunchRecord} {k : LinuxK} {s : State}
    (ctx : Bytes 200) {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s) (core : OnCore s)
    (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s) :
    let E := imageEnv witnessLayout a witnessImage
    let c := entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd
    ∃ n t, 0 < n ∧ SysRun E n s t ∧ t.regs.PSTATE.DIT = 1#1 ∧ t.regs.PSTATE.SSBS = 0#1 ∧
      At E (Gen.CtEcdsaSignInnerBlocks.pcAt (innerBase witnessLayout) 18) t ∧
      holds s (Inner.Key.Tested (c.inner (envBase witnessLayout))) t := by
  intro E c
  obtain ⟨inner,valid⟩ := Linked.entryE1 hs ctx x core acc
  have pr := witnessPlacement.program (c := c) x.system.disjoint inner
  have atPC := x.atEntry core.facts (witnessPlacement.text (a := a)) x.system.btype x.system.os.dataBacked
  have pc : witnessLayout.textBase + BitVec.ofNat 64 witnessLayout.envOff =
      pcAt (envBase witnessLayout) 0 := by simp [pcAt,envPlace]
  rw [pc] at atPC
  exact scalarPrefix pr (x.start core.facts acc rfl) valid s atPC (entrySnap_at s)

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
