/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardClosedDefs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryEnv

public section
namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract OSWitness.Standard OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The signer footprint excludes every alias of a registered kernel
field and of the current vvar bytes when their positions match the
record. Only these two parts of LaunchMatches are needed here. -/
theorem signer_segment_view {r : LaunchRecord} {D : DeploymentConstraints r.os}
    {real : Type} [Sail.SailReal real] {s0 s p : State} {kS k kp : LinuxK}
    {seq : List RunStep} {ks : List LinuxK} {i : Nat} {F : VA → Prop}
    {cyc : List RunStep → Nat → RunStep → Prop}
    (run : SeqRunKFromWith r.os real D r.tidOf cyc r.main s0 kS seq ks)
    (ends : SegEnds r.main s0 seq ks i k s kp p)
    (sub : ∀ va, F va → SignerFootprint r va)
    (lazy : ∀ va, F va → ¬ k.lazyFree va)
    (area : linuxRseqOf k (r.tidOf r.main) = some (linuxRseq r.rseqArea))
    (mapped : ∀ w, VvarByte k w → InRange r.vvar vvarLen w) :
    ViewKept r.os F k (userSide s) kp (userSide p) := by
  refine History.segEnds_viewKept run ends lazy ?_ ?_
  · intro a ha va hf
    simp only [linuxRseqOf, ha, Option.map_some, Option.some.injEq] at area
    rw [area]
    rintro ⟨w, hw, alias⟩
    exact (sub va hf).2.2 ⟨w, alias, hw⟩
  · intro va hf w hw alias
    exact (sub va hf).2.1 ⟨w, alias, mapped w hw⟩

end CertiFFI.Programs.Signer.Runtime
end
