/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformFetch
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpointExample

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
set_option autoImplicit false

/-- The same Linux environment step supplies both the register and fetch inputs. -/
theorem fetchExample (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (tid : Nat) (path : List UInt8) (fp : State → List Buffer)
    (features : ArmFull.Feature → Bool) (runs : RealRun → Prop) :
    ∃ D : DeploymentConstraints (linuxOS vvar vdso fa),
      CardEntryS 0x80#64 0#64 0#64 stS ∧
      EnvChain (linuxOS vvar vdso fa) D tid (kW tid) stS (kW tid) stS ∧
      ChipConfAt stS ∧ HostCfg (seeReset stS) ∧
      ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset stS) = some acc ∧
        Translate.InScope (seeReset stS) (seeReset stS).regs._PC acc c ∧ c.oaBits < 56 := by
  obtain ⟨D, prior, chain, chip, host, -⟩ :=
    endpointExample vvar vdso fa tid path fp features runs
  exact ⟨D, prior, chain, chip, host, fetchAtPre prior chain (fun _ _ _ _ _ _ => rfl)⟩

/-- Even the terminal SameRM link permits a different occurrence counter
at the fetch draw site. This changes the index, without claiming that the
draw value itself must differ or that hardware took such a step. -/
theorem changedOccurrence {O : OSContract} (D : DeploymentConstraints O)
    (tid : O.Tid) (k : O.K) {a : State} {base pa pb : BitVec 64}
    (prior : CardEntryS base pa pb a) :
    ∃ b : State, EnvChain O D tid k a k b ∧
      b.choiceOcc.getD 769 0 ≠ a.choiceOcc.getD 769 0 ∧
      ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset b) = some acc ∧
        Translate.InScope (seeReset b) (seeReset b).regs._PC acc c ∧ c.oaBits < 56 := by
  let i := a.choiceOcc.getD 769 0
  let b := { a with choiceOcc := a.choiceOcc.insert 769 (i + 1) }
  have chain : EnvChain O D tid k a k b := .done ⟨rfl, rfl⟩
  refine ⟨b, chain, ?_, fetchAtPre prior chain (fun _ _ _ _ _ _ => rfl)⟩
  change (a.choiceOcc.insert 769 (i + 1)).getD 769 0 ≠ i
  rw [Std.ExtHashMap.getD_insert]
  exact Nat.succ_ne_self i

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
