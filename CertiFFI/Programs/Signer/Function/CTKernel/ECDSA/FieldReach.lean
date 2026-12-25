/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedField
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryField
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptReach

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open Linked Gen.CtEcdsaAttemptBlocks EC.Secp256k1Table
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

open Walk.CalleeFrame
open IsaWitness.Std.UserView IsaWitness.Std.Translate

private structure BeforeBytes (s : State) (v t : StateSnap) : Prop where
  live : Live s v t
  dst : t.g[0] = t.sp + 0#64
  src : t.g[1] = t.sp + 32#64
  input : ∃ a, V.Reads s t.V (t.sp + 32#64) a

private theorem toSerialization {E : Env} {base sc b fe : BitVec 64} {α : Type} [FieldLaw Fp]
    {c : Call} {nonce : Bytes 32} {v : StateSnap}
    (mach : Machine E base sc b fe) (curve : V.Curve α)
    (access : AttemptAccess E c.s₀ v) (args : AttemptArgs c nonce v)
    (table : V.TableView c.s₀ v (tableAddress b)) :
    Contract E (pcAt base 0) (pcAt base 38) (atSnap c.s₀ v)
      (holds c.s₀ (BeforeBytes c.s₀ v)) := by
  obtain ⟨t,run,h⟩ := decode mach.code mach.imports access args
  refine Contract.seq (run.seq (checks mach.code mach.tests h)) (fromHolds ?_)
  intro u hu
  have startCtx : Context c.s₀ v (input c.a.sk) (input nonce) (input c.a.msg) u :=
    ⟨hu.frame,hu.valid,hu.key,hu.nonce,hu.msg⟩
  refine Contract.seq (genCall mach.code mach.points curve access hu.frame.toLive table hu.dst hu.src hu.nonce)
    (fromHolds ?_)
  intro w hw
  obtain ⟨j,jr,_,_⟩ := hw.point
  obtain ⟨x,r1,e1,sp1,v1,d1,p1⟩ := setup33 (s := c.s₀) mach.code w
  have cx := (startCtx.after hw.toEffect (by decide)).after e1 (by decide)
  have aff := affineCall mach.code mach.points access cx.frame.toLive d1 p1
    (j := j) (by rw [sp1,v1]; exact jr)
  refine Contract.seq (r1.seq aff) (fromHolds ?_)
  intro y hy
  obtain ⟨a,ar,_,_⟩ := hy.point
  obtain ⟨z,r2,e2,_,_,d2,p2⟩ := setup36 (s := c.s₀) mach.code y
  have cz := (cx.after hy.toEffect (by decide)).after e2 (by decide)
  have az := preservePoint e2 (by decide) ar
  exact establish (t := z) r2 ⟨cz.frame.toLive,d2,p2,a.x,az.x⟩

/-- Reach the actual field serialization BL in the first attempt. The prefix
ends at the field entry, and the second run returns to attempt word 39. -/
theorem entryFieldBytes {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}
    (ctx : Bytes 200) (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    (range : 0 < Drbg.decode sk ∧ Drbg.decode sk < Secp.n) :
    let E := imageEnv witnessLayout a witnessImage
    let base := innerBase witnessLayout
    let fe := witnessLayout.textBase + V.fieldUnit
    ∃ n b m z t u p a₀, SysRun E n s z ∧ At E (pcAt base 38) z ∧
      Run E b z t ∧ At E (Gen.CtFeToBytesWalk.pcAt fe 0) t ∧
      t.regs.gpr[30] = pcAt base 39 ∧
      t.regs.SP_EL0 = p ∧ p = a.sp0 - 816#64 ∧
      CallAccess E t p (p + 0#64) (p + 32#64) (p + 32#64) 64 ∧
      ToBytesState E (p + 0#64) (p + 32#64) (p - 64#64) a₀ t t 0 ∧
      Run E m t u ∧ At E (pcAt base 39) u ∧ Bytes32MemAt u (p + 0#64) (feToBytes a₀) := by
  intro E base fe
  letI := fpFieldLaw hp
  have pr := (entryE1 hs ctx x core acc).1
  have start : Envelope.Start E (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd) :=
    x.start core.facts acc rfl
  obtain ⟨_,_,z,_,v,run,az,hz,args,_⟩ := entryFirstAttempt hf hs ctx x core acc range
  let pc := Gen.CtEcdsaSignInnerBlocks.pcAt base 35
  have h := args.link pc
  have access := (Envelope.permissions (envBase witnessLayout) start).attempt h
  obtain ⟨imm,bl⟩ := pr.links.attempt
  have enter : Contract E pc (A.start base) (atSnap s v) (atSnap s (linked pc v)) :=
    stepBl pr.image.good pr.image.det imm bl.code pr.links.attemptEntry bl.continues bl.safe
      bl.form rfl (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg BitVec.toNat bl.dest)) pr.links.attemptLow) bl.dest
  have mach : Machine E base (witnessLayout.textBase + scalarUnit)
      (witnessLayout.textBase + V.pointUnit) (witnessLayout.textBase + V.fieldUnit) := by
    rw [show base = witnessLayout.textBase + innerUnit from innerLocation]
    exact machine (witnessCode x.system.disjoint) (witnessSymbols a) hp hf
  have body := toSerialization mach (V.secpCurve hp cl ha) access h
    (generatorView (V.generator (entryPoints (Secp.spec hp cl ha hs) ctx x)) h)
  obtain ⟨_,z₁,rt,at38,w,hw,snap⟩ := Contract.seq enter body z az hz
  obtain ⟨imm₁,site⟩ := mach.bytes.link
  have code := mach.bytes.code 0 (by decide) (by decide)
  have call : Contract E (pcAt base 38) (Gen.CtFeToBytesWalk.pcAt fe 0)
      (atSnap s w) (atSnap s (linked (pcAt base 38) w)) :=
    stepBl mach.code.good mach.code.det imm₁ site.code code site.continues site.safe
      site.form rfl (by rw [site.dest]; have := mach.code.good.low _ _ code; omega) site.dest
  obtain ⟨_,t,blrun,atT,st⟩ := call z₁ at38 snap
  have path := (run.append rt.toSysRun).append blrun.toSysRun
  obtain ⟨h0,h1,_,lr,sp⟩ := linkRegs st
  rw [gprAt_eq_getElem (by decide)] at h0 h1 lr
  have pos : w.sp = a.sp0 - 816#64 := by
    rw [hw.live.sp,h.sp,Call.sp,Envelope.innerSp]
    change s.regs.SP_EL0 - 32#64 - 288#64 - 496#64 = _
    rw [x.user.sp]
    bv_omega
  -- The 4128-byte allocation leaves 3312 bytes below SP at this call.
  -- The output is at SP and the single input at SP + 32 occupies both source slots.
  have workspace := (x.fieldWorkspace (E := E) acc rfl).2 path 207 64 414 418 418 (by rw [sp,pos]; bv_omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [sp,show a.sp0 - 4128#64 + BitVec.ofNat 64 (8*414) = w.sp + 0#64 by rw [pos]; bv_omega,
    show a.sp0 - 4128#64 + BitVec.ofNat 64 (8*418) = w.sp + 32#64 by rw [pos]; bv_omega] at workspace
  obtain ⟨a₀,rd⟩ := hw.input
  have pre := workspace.toWorkspace.toBytes sp (h0.trans hw.dst) (h1.trans hw.src)
    (rd.actual (t := linked (pcAt base 38) w) st)
  obtain ⟨word,imm₂,norm⟩ := mach.bytes.norm
  have low := mach.code.good.low _ _ (mach.bytes.code 11 (by decide) (by decide))
  have contract := ct_fe_to_bytes_linked E mach.code.good mach.code.det fe fe (pcAt base 39)
    (w.sp + 0#64) (w.sp + 32#64) (w.sp - 64#64) a₀ word imm₂ t lr mach.bytes.code
    mach.points.image.fe.norm norm (by unfold fe; omega) (mach.code.code.2 39 (by decide))
    (mach.code.low 39 (by decide)) workspace.inputX workspace.output
  obtain ⟨_,u,ru,atU,post⟩ := contract t atT pre
  exact ⟨_,_,_,z₁,t,u,w.sp,a₀,run.append rt.toSysRun,at38,blrun,atT,lr,sp,pos,
    workspace,pre,ru,atU,post.2.2.1⟩

/-- Exercise serialization and its actual return on both indexed signer states. -/
theorem sharedFieldBytes {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (i : Fin 2) :
    let s := Shared.state i
    let E := imageEnv witnessLayout Shared.args witnessImage
    let base := innerBase witnessLayout
    let fe := witnessLayout.textBase + V.fieldUnit
    ∃ n b m z t u p a₀, SysRun E n s z ∧ At E (pcAt base 38) z ∧
      Run E b z t ∧ At E (Gen.CtFeToBytesWalk.pcAt fe 0) t ∧
      t.regs.gpr[30] = pcAt base 39 ∧
      t.regs.SP_EL0 = p ∧ p = Shared.args.sp0 - 816#64 ∧
      CallAccess E t p (p + 0#64) (p + 32#64) (p + 32#64) 64 ∧
      ToBytesState E (p + 0#64) (p + 32#64) (p - 64#64) a₀ t t 0 ∧
      Run E m t u ∧ At E (pcAt base 39) u ∧ Bytes32MemAt u (p + 0#64) (feToBytes a₀) :=
  entryFieldBytes hf hs Shared.ctx (Shared.x i) (Shared.core i) (Shared.acc i) (Shared.range i)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
