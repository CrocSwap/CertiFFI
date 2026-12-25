/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptAccepted
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open Linked Gen.CtEcdsaSignInnerBlocks

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}

open Walk.CalleeFrame EC.Secp256k1Table
include hf in
theorem entryVerifySetup (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    (range : 0 < Drbg.decode sk ∧ Drbg.decode sk < Secp.n) :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout)
    let E := imageEnv witnessLayout a witnessImage
    GoodNonce hp cl ha sk (c.a.nonce 0) msg →
    ∃ n u t, ∃ b : Bytes 65, SysRun E n s u ∧ At E (pcAt (innerBase witnessLayout) 108) u ∧
      atSnap s t u ∧ Stable c t ∧ SHA.Buffer t.V (c.sp + 5#64) b := by
  intro c E ok
  let env := entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd
  let base := innerBase witnessLayout
  have start : Envelope.Start E env := x.start core.facts acc rfl
  have pr := (entryE1 hs ctx x core acc).1
  have init := Envelope.innerStart (envBase witnessLayout) start
  have perm := Envelope.permissions (envBase witnessLayout) start
  obtain ⟨n,z,run31,at31,w,gen,snap⟩ := entryCandidate hs ctx x core acc range
  have args := attemptPre base init gen
  obtain ⟨j,t,run35,at35,ht⟩ := block6 E pr.image.good pr.image.det s base w.g w.sp w.fl w.V
    pr.image.code ⟨trivial⟩ z at31 snap
  have arg := args.link (pcAt base 35)
  have mach := machine (witnessCode x.system.disjoint) (witnessSymbols a) hp hf
  have tab := V.generator (entryPoints (Secp.spec hp cl ha hs) ctx x)
  have body := tagged (c := c) (hs := hs) mach tab rfl arg (perm.attempt arg) ok
  rw [← innerLocation] at body
  obtain ⟨m,u,run36,at36,y,⟨post,res,buf,tag⟩,hy⟩ :=
    taggedCall pr.image pr.links body t at35 ht
  have tried := attemptPost base init gen post
  rw [args.dst] at buf
  obtain ⟨o,q,run108,at108,v,⟨stable,data⟩,hv⟩ :=
    toSetup pr.image init tried.toStable buf tag u at36 hy
  exact ⟨_,q,v,_,((run31.append run35.toSysRun).append run36.toSysRun).append run108.toSysRun,
    at108,hv,stable,data⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
