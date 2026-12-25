/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptEntry
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedCandidate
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

/-- Permissions at the two EC calls, relative to the post-prologue stack pointer. -/
structure PointSlots (E : Env) (s : State) (p : BitVec 64) : Prop where
  genStack : ByteBudget E s (p - 1200#64) 1200
  affineStack : ByteBudget E s (p - 496#64) 496
  scalar : FeReadAccess s (p + 296#64)
  jacobian : PointRead s (p + 104#64) 96 ∧ PointWrite E s (p + 104#64) 96
  affine : AffineOutput E s (p + 32#64)

theorem pointSlots {E : Env} {v : StateSnap} (a : AttemptAccess E s v) :
    PointSlots E s (v.sp - 496#64) := by
  have h : Live s v {v with sp := v.sp - 496#64} := ⟨rfl,fun _ _ => rfl⟩
  have b := h.stack a
  exact ⟨h.nested a 1200 132 (by decide), h.nested a 496 176 (by decide),
    (fieldSlot b 37 (by decide)).1, pointSlot (k := 13) (m := 96) b (by decide), affineOutput b⟩

include hf in
theorem entryFirstAttempt (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    (range : 0 < Drbg.decode sk ∧ Drbg.decode sk < Secp.n) :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout)
    let E := imageEnv witnessLayout a witnessImage
    let base := innerBase witnessLayout
    ∃ n m t u v, SysRun E n s t ∧ At E (pcAt base 35) t ∧ atSnap s v t ∧
      AttemptArgs c (c.a.nonce 0) v ∧ AttemptAccess E s v ∧
      V.TableView s v (tableAddress pointBase) ∧ PointSlots E s (v.sp - 496#64) ∧
      Run E m t u ∧ At E (pcAt base 36) u ∧ holds s (Tried c 0) u := by
  let c := entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd
  let base := innerBase witnessLayout
  have start : Envelope.Start (imageEnv witnessLayout a witnessImage) c := x.start core.facts acc rfl
  have pr := (entryE1 hs ctx x core acc).1
  have im := pr.image
  have perm := Envelope.permissions (envBase witnessLayout) start
  have init := Envelope.innerStart (envBase witnessLayout) start
  obtain ⟨n,z,run31,at31,w,gen,snap⟩ := entryCandidate hs ctx x core acc range
  have args := attemptPre base init gen
  have access := perm.attempt args
  have view := generatorView (V.generator (entryPoints (Secp.spec hp cl ha hs) ctx x)) args
  obtain ⟨j,t,setup,at35,ht⟩ := block6 _ im.good im.det s base w.g w.sp w.fl w.V im.code
    ⟨trivial⟩ z at31 snap
  have site := (composed im perm pr.links (entryBodies hf hs ctx x)).attempt _ _ args
  unfold AttemptCall at site
  rw [show pcAt (innerBase Load.layout) 35 + 4#64 = pcAt (innerBase Load.layout) 36 by
    unfold pcAt; bv_omega] at site
  obtain ⟨m,u,run,at36,y,post,hy⟩ := site t at35 ht
  exact ⟨_,m,t,u,setupAttempt base w,run31.append setup.toSysRun,at35,ht,args,access,
    view,pointSlots access,run,at36,y,attemptPost base init gen post,hy⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
