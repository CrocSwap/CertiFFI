/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryStoreless

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Card.Interrupt IsaWitness.Chip IsaWitness.Std
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000

open OSWitness.Standard
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)

/-! D2775 option A. Claim review separately exercises the nested guards on the model run. Only the entry is exercised by the stock
generator. The uninterrupted result follows directly from X. Within each
signed environment, Returns keeps the same reference across actual paths.
The unconditional progress proof adds no uniformity across environments. -/

structure ComparatorResult (r : LaunchRecord) (k : LinuxK) (s : State) (e : LArgs) : Prop where
  uninterrupted : StorelessProgress r.main 35 e.ret
    (resultFrame r k s (SignerFootprint r) 0 (fun v => v = (e.a.lessThanBit e.b).toBitVec) k) k s
  actual : ∀ (M : RealSys) (D : DeploymentConstraints r.os)
      (C : IsaWitness.Std.MemModel.ChipMemConfig),
    Physical r D M C s →
    Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit) →
    StorelessReturns r M k s 35 e.ret
      (resultFrame r k s (SignerFootprint r) 0 (fun v => v = (e.a.lessThanBit e.b).toBitVec)) ∧
    ∀ xs ks ls l t, RealPath M k s xs ks ls l t → Fetches xs ls →
      CardReturned e.ret t → (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) →
      ∀ (i : Nat) st o, xs[i]? = some st → (ls.map Prod.snd)[i]? = some o →
        ∀ v, ¬ delta st o v

def ComparatorContract (r : LaunchRecord) (k : LinuxK) (s : State) (e : LArgs) : Prop :=
  (XL r e k s ∧ OnCore s) → InitialAccess r k s → ComparatorResult r k s e

theorem comparatorContract_iff :
    (type_of% @comparatorCard) ↔ ∀ (r : LaunchRecord) (k : LinuxK) (s : State) (e : LArgs), ComparatorContract r k s e := by
  constructor
  · intro old r k s e entry access
    constructor
    · rw [storelessProgress_iff]
      exact lessThanBit r e k s entry.1
    · intro M D C
      simp only [storelessReturns_iff]
      exact @old r k s M D C e entry access
  · intro new r k s M D C e entry access
    simpa only [storelessReturns_iff] using (new r k s e entry access).actual M D C

theorem comparatorResult (r : LaunchRecord) (k : LinuxK) (s : State) (e : LArgs) : ComparatorContract r k s e :=
  comparatorContract_iff.mp (@comparatorCard) r k s e

structure CanonicalResult (r : LaunchRecord) (k : LinuxK) (s : State) (e : IscE Scalar) : Prop where
  uninterrupted : ∃ a, Warm a r e s ∧ progress r.main 140 e.ret (iscWrites r e a)
    (resultFrame r k s (iscFv r e.pa e.sp0) iscDepth (fun v => v.setWidth 8 = iscRes e.a) k) k s
  actual : ∀ (M : RealSys) (D : DeploymentConstraints r.os)
      (C : IsaWitness.Std.MemModel.ChipMemConfig),
    Physical r D M C s →
    Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit) →
    (∃ a, Warm a r e s ∧ Returns r M k s 140 e.ret (iscWrites r e a)
      (resultFrame r k s (iscFv r e.pa e.sp0) iscDepth (fun v => v.setWidth 8 = iscRes e.a))) ∧
    ∀ xs ks ls l t, RealPath M k s xs ks ls l t → Fetches xs ls →
      CardReturned e.ret t → (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) →
      ∀ a, Warm a r e s → attempts (iscWrites r e a) xs (ls.map Prod.snd)

def CanonicalContract (r : LaunchRecord) (k : LinuxK) (s : State) (e : IscE Scalar) : Prop :=
  (XI r e k s ∧ OnCore s) → InitialAccess r k s → CanonicalResult r k s e

theorem canonicalContract_iff :
    (type_of% @canonicalCard) ↔ ∀ (r : LaunchRecord) (k : LinuxK) (s : State) (e : IscE Scalar), CanonicalContract r k s e := by
  constructor
  · intro old r k s e entry access
    constructor
    · obtain ⟨a, warm⟩ := entry.1.runtime
      exact ⟨a, warm, iscProgress r e k s entry.1 a warm⟩
    · intro M D C
      exact @old r k s M D C e entry access
  · intro new r k s M D C e entry access
    exact (new r k s e entry access).actual M D C

theorem canonicalResult (r : LaunchRecord) (k : LinuxK) (s : State) (e : IscE Scalar) : CanonicalContract r k s e :=
  canonicalContract_iff.mp (@canonicalCard) r k s e

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
