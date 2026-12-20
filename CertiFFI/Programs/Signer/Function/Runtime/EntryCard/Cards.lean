/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.TraceBinding

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Card.Interrupt IsaWitness.Chip IsaWitness.Std
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000

variable {r : LaunchRecord} {k : LinuxK} {s : State} {M : RealSys} {D : DeploymentConstraints r.os}
  {C : IsaWitness.Std.MemModel.ChipMemConfig}

open OSWitness.Standard
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)

/-- The 35-step bound is for the uninterrupted execution. Every real
first return also preserves the result and frame, with no own byte changes. -/
theorem comparatorCard {e : LArgs} (entry : XL r e k s ∧ OnCore s)
    (access : InitialAccess r k s) (system : Physical r D M C s)
    (originTop : Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit)) :
    Returns r M k s 35 e.ret (fun _ _ => False)
      (resultFrame r k s (SignerFootprint r) 0 (fun v => v = (e.a.lessThanBit e.b).toBitVec)) ∧
    ∀ xs ks ls l t, RealPath M k s xs ks ls l t → Fetches xs ls →
      CardReturned e.ret t → (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) →
      ∀ (i : Nat) st o, xs[i]? = some st → (ls.map Prod.snd)[i]? = some o →
        ∀ v, ¬ delta st o v := by
  have live := system.bind entry.2 originTop
  obtain ⟨x,_,chip⟩ := entry
  obtain ⟨cfg,cover⟩ := x.initial chip access
  refine ⟨x.returns live cfg cover,?_⟩
  intro xs ks ls l t path fetch done first
  exact (x.actual live cfg cover path fetch done first).2.2

/-- One warm description gives the bounded run. Every description of
the same state bounds writes in each real first return, using the actual prefix. -/
theorem canonicalCard {e : IscE Scalar} (entry : XI r e k s ∧ OnCore s)
    (access : InitialAccess r k s) (system : Physical r D M C s)
    (originTop : Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit)) :
    (∃ a, Warm a r e s ∧ Returns r M k s 140 e.ret (iscWrites r e a)
      (resultFrame r k s (iscFv r e.pa e.sp0) iscDepth (fun v => v.setWidth 8 = iscRes e.a))) ∧
    ∀ xs ks ls l t, RealPath M k s xs ks ls l t → Fetches xs ls →
      CardReturned e.ret t → (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) →
      ∀ a, Warm a r e s → attempts (iscWrites r e a) xs (ls.map Prod.snd) := by
  have live := system.bind entry.2 originTop
  obtain ⟨x,_,chip⟩ := entry
  obtain ⟨cfg,cover⟩ := x.initial chip access
  obtain ⟨a,warm⟩ := x.runtime
  refine ⟨⟨a,warm,x.returns live cfg cover a warm⟩,?_⟩
  intro xs ks ls l t path fetch done first
  exact (x.actual live cfg cover path fetch done first).2.2

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
