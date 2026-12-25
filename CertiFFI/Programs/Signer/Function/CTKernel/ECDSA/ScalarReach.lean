/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem toInverse {E : Env} {base sc b fe : BitVec 64} {α : Type} [FieldLaw Fp]
    {c : Call} {nonce : Bytes 32} {v : StateSnap}
    (mach : Machine E base sc b fe) (curve : V.Curve α)
    (access : AttemptAccess E c.s₀ v) (args : AttemptArgs c nonce v)
    (table : V.TableView c.s₀ v (tableAddress b)) :
    Contract E (pcAt base 0) (pcAt base 58) (atSnap c.s₀ v)
      (holds c.s₀ (fun t => ∃ a, At58 c.s₀ v (input c.a.sk) (input nonce) (input c.a.msg) a t)) := by
  refine Contract.seq (throughPoint mach curve access args table) (fromHolds ?_)
  intro t h
  obtain ⟨a,ha⟩ := h.point
  refine Contract.seq (checkR mach.code mach.tests access h.toContext ha.1 ha.2.2.2.1 ha.2.2.2.2)
    (fromHolds ?_)
  intro u hu
  obtain ⟨z,run,hz⟩ := sumStage mach.code mach.arith mach.add access hu
  exact establish (t := z) run ⟨a,hz⟩

/-- Reach the first in-place nonce inversion from the signer entry. The prefix includes
the product and sum. The second run covers the BL, inverse and return to word 59. -/
theorem entryInverse {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}
    (ctx : Bytes 200) (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    (range : 0 < Drbg.decode sk ∧ Drbg.decode sk < Secp.n) :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout)
    let nonce := (scFromBytes (input (c.a.nonce 0))).1
    let E := imageEnv witnessLayout a witnessImage
    let base := innerBase witnessLayout
    ∃ n m t u w, SysRun E n s t ∧ At E (pcAt base 58) t ∧ atSnap s w t ∧
      w.g[0] = w.sp + 296#64 ∧ w.g[1] = w.sp + 296#64 ∧
      V.Reads s w.V (w.sp + 296#64) nonce ∧
      Run E m t u ∧ At E (pcAt base 59) u ∧
      holds s (V.Written s w 296 (Scalar.CtScInv.inverse nonce)) u := by
  intro c nonce E base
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
  have body := toInverse mach (V.secpCurve hp cl ha) access h
    (generatorView (V.generator (entryPoints (Secp.spec hp cl ha hs) ctx x)) h)
  obtain ⟨_,t,rt,atT,w,⟨_,hw⟩,snap⟩ := Contract.seq enter body z az hz
  obtain ⟨_,u,ru,atU,post⟩ := invert mach.code mach.arith access hw.frame.toLive
    hw.dst hw.src hw.nonce t atT snap
  exact ⟨_,_,t,u,w,run.append rt.toSysRun,atT,snap,hw.dst,hw.src,hw.nonce,ru,atU,post⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
