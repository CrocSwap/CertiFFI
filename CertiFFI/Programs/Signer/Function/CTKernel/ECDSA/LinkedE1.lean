/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedCard

/-! Instantiate the E1 key test and program together for the entry card. -/
@[expose] public noncomputable section
variable [CertiFFI.Programs.Signer.Function.Card.CTKernel.Load]
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card Walk.OpStep Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
  (hs : Secp.VerifyKeySound hp cl ha)

theorem valid (c : Inner.Call) (spec : c.es = Secp.spec hp cl ha hs) : Inner.Key.Valid c := by
  intro lo hi
  rw [spec]
  exact Secp.keyValid c.a.sk lo hi

theorem entryE1 {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}
    (ctx : Bytes 200) (x : CtSignX Load.layout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope Load.layout a) k s) :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase Load.layout)
    Inner.Program (imageEnv Load.layout a witnessImage) (innerBase Load.layout)
      scalarBase c (table shaBase) ∧ Inner.Key.Valid c :=
  ⟨entryProgram (Secp.spec hp cl ha hs) ctx x core acc,valid hs _ rfl⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
