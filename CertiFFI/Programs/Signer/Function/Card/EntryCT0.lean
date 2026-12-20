/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryResult
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CardDefs

/-! D2780/D2781/D2782. CT0 for `Words_lessThanBit` as an entry card (D2707 X at entry,
signed-v3 Y per step through `Physical.y`, D2775 named-structure result).

X is relational: two entries, each meeting the comparator entry contract `XL`, low-equal
with exactly the limb bytes secret (`limbSec`). Code and translation-table bytes are
public (`Policy`, formerly D-CT0LAYOUT). The two kernels may differ; the launch record is
shared.

(a) Uninterrupted model runs (user edges only): same cycle count to first return, same
erased event trace (`SameObs eraseValue`), low-equal results.
(b) Actual runs under one signed environment, with any interrupts, exceptions, faults,
retries and kernel activity: the program observations (`progObs`: one entry per
instruction retirement, either a user cycle or an exception step that retires the
instruction before handoff, with its PC and VA-level data accesses) are equal.
Faulting attempts that do not retire are not observed; their accesses appear in the
eventual retry. Interrupt and fault timing, and physical addresses in actual runs (the
kernel may remap) are out of scope. (b) is universal over first-return paths, like the
D2775 comparator; RealFirst is exercised at claim review. CT-T and CT-P stay root-only
(D2373). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Leak
open OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false

/-! ## Program observations -/

/-- A program-visible data access: direction, virtual address, size. `va` is the observer's
optional VA; the card's result (b) states it is `some` for every access. -/
structure ProgItem where
  write : Bool
  va : Option Nat
  size : Nat
deriving DecidableEq

/-- Keep explicit data accesses at VA level. Fetches, walks, flag updates and architectural
accesses are physical-level events and are dropped. -/
def progItem : ObsItem → Option ProgItem
  | .dataRead va _ n => some ⟨false, va, n⟩
  | .dataWrite va _ n => some ⟨true, va, n⟩
  | _ => none

/-- One retirement as the program sees it: the PC and the data accesses from `s` to `t`. -/
def retireObs (s t : State) : BitVec 64 × List ProgItem :=
  (s.regs._PC, (eventDelta s t).filterMap (fun e => progItem (ObsItem.ofEvent e)))

/-- The end of the retirement made by a step, if any. A user cycle always retires. An
exception step retires the instruction before handoff exactly when the preferred return
address (the user-view PC of the boundary state) differs from the step's PC. No instruction
of this card branches to itself. Other steps (wake, repark, environment) retire nothing. -/
def retiredAt (st : RunStep) : V1ProcessFrame.Source → Option State
  | .user => some st.post
  | .entry t => if (userRegs t).pc ≠ st.pre.regs._PC then some t else none
  | _ => none

/-- Program observations of an actual path: one entry per retirement, in order. -/
def progObs (xs : List RunStep) (ls : List (Option CycleObs × V1ProcessFrame.Source)) :
    List (BitVec 64 × List ProgItem) :=
  (xs.zip ls).filterMap fun p => (retiredAt p.1 p.2.2).map (retireObs p.1.pre)

/-- An actual first-return path of the main thread. -/
def RealFirst (M : RealSys) (k : LinuxK) (s : State) (ret : VA)
    (xs : List RunStep) (ls : List (Option CycleObs × V1ProcessFrame.Source)) : Prop :=
  ∃ ks l t, RealPath M k s xs ks ls l t ∧ Fetches xs ls ∧
    CardReturned ret t ∧ ∀ st ∈ xs, ¬ CardReturned ret st.pre

/-- An uninterrupted first-return path on user edges. -/
def UserFirst (main : Nat) (k : LinuxK) (s : State) (ret : VA) (xs : List RunStep)
    (t : State) : Prop :=
  ∃ ks os, PathOf (user main) k s xs ks os k t ∧
    CardReturned ret t ∧ ∀ st ∈ xs, ¬ CardReturned ret st.pre

/-! ## Secret set and labels -/

/-- Exactly the limb bytes: the physical bytes that the 64 limb VAs (`pa + 8 + i`,
`pb + 8 + i`, `i < 32`) read-translate to in `s`. -/
def limbSec (pa pb : BitVec 64) (s : State) (p : Nat) : Prop :=
  ∃ v, (v = pa ∨ v = pb) ∧ ∃ i, i < 32 ∧ ∃ c, Translate.cfgAt s (v + 8 + BitVec.ofNat 64 i) = some c ∧
    ∃ q u, Translate.okResult (Translate.translate c (Translate.memOf s)
      { fetch := false, read := true, write := false, aligned := true }
      (v + 8 + BitVec.ofNat 64 i)) = some (q, u) ∧ q.toNat = p

/-- The CT0 labelling before word `k`: public registers `ltbPub k`, public memory outside
`sec`. Equal by definition to `(ltbLab base pa pb sec r0 k).lab` for every `base pa pb r0`. -/
def ct0Lab (sec : Nat → Prop) (k : Nat) : Lab := { pub := ltbPub k, pubMem := fun p => ¬ sec p }

theorem ct0Lab_eq (sec : Nat → Prop) (base pa pb : BitVec 64) (r0 : ArmFull.Regs) (k : Nat) :
    ct0Lab sec k = (ltbLab base pa pb sec r0 k).lab := rfl

/-- Layout policy for the secret set: no code byte and no translation-table byte is secret
(formerly the premise D-CT0LAYOUT). -/
structure Policy (sec : Nat → Prop) (base : BitVec 64) (s : State) : Prop where
  code : CodePAs base sec s
  tables : IsaWitness.Release.TwoRun.TablesPublic (fun p => ¬ sec p)
    { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none }

/-! ## The card -/

/-- Relational entry contract: both entries meet the comparator entry contract `XL`, both
keep code and tables public, and they are low-equal with exactly the first entry's limb
bytes secret. -/
structure CT0X (r : LaunchRecord) (k₁ k₂ : LinuxK) (s₁ s₂ : State) (e₁ e₂ : LArgs) : Prop where
  left : XL r e₁ k₁ s₁ ∧ OnCore s₁
  right : XL r e₂ k₂ s₂ ∧ OnCore s₂
  access : InitialAccess r k₁ s₁ ∧ InitialAccess r k₂ s₂
  pa : e₁.pa = e₂.pa
  pb : e₁.pb = e₂.pb
  ret : e₁.ret = e₂.ret
  policy : Policy (limbSec e₁.pa e₁.pb s₁) (r.base + ltbOff) s₁ ∧
    Policy (limbSec e₁.pa e₁.pb s₁) (r.base + ltbOff) s₂
  low : Low (ct0Lab (limbSec e₁.pa e₁.pb s₁) 0) s₁ s₂
  content : UserContentRegsEq s₁.regs s₂.regs
  /-- The three user-content `PSTATE` bits that the walk baseline pins are equal (D2789). -/
  pstate : s₁.regs.PSTATE.DIT = s₂.regs.PSTATE.DIT ∧ s₁.regs.PSTATE.TCO = s₂.regs.PSTATE.TCO ∧
    s₁.regs.PSTATE.SSBS = s₂.regs.PSTATE.SSBS

/-- Named result (D2775 option A). -/
structure CT0Result (r : LaunchRecord) (k₁ k₂ : LinuxK) (s₁ s₂ : State) (e₁ e₂ : LArgs) :
    Prop where
  /-- (a) Uninterrupted: progress, and every first-return user run of the first entry has a
  partner of the same length from the second, with the same erased events and low-equal
  results. -/
  uninterrupted : (∃ xs t, UserFirst r.main k₁ s₁ e₁.ret xs t ∧ xs.length ≤ 35) ∧
    ∀ xs₁ t₁, UserFirst r.main k₁ s₁ e₁.ret xs₁ t₁ →
      ∃ xs₂ t₂, UserFirst r.main k₂ s₂ e₂.ret xs₂ t₂ ∧ xs₂.length = xs₁.length ∧
        SameObs eraseValue s₁ t₁ s₂ t₂ ∧ Low (ct0Lab (limbSec e₁.pa e₁.pb s₁) 35) t₁ t₂
  /-- (b) Actual runs under one signed environment: equal program observations. -/
  actual : ∀ (M : RealSys) (D : DeploymentConstraints r.os)
      (C : IsaWitness.Std.MemModel.ChipMemConfig),
    Physical r D M C s₁ → Physical r D M C s₂ →
    Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit) →
    ∀ xs₁ ls₁ xs₂ ls₂, RealFirst M k₁ s₁ e₁.ret xs₁ ls₁ → RealFirst M k₂ s₂ e₂.ret xs₂ ls₂ →
      progObs xs₁ ls₁ = progObs xs₂ ls₂ ∧ ∀ o ∈ progObs xs₁ ls₁, ∀ it ∈ o.2, it.va.isSome

def CT0Contract (r : LaunchRecord) (k₁ k₂ : LinuxK) (s₁ s₂ : State) (e₁ e₂ : LArgs) : Prop :=
  CT0X r k₁ k₂ s₁ s₂ e₁ e₂ → CT0Result r k₁ k₂ s₁ s₂ e₁ e₂

/-- Non-vacuity target (D2464 ladder): an X pair whose secrets differ. -/
def CT0Witness : Prop :=
  ∃ r k₁ k₂ s₁ s₂ e₁ e₂, CT0X r k₁ k₂ s₁ s₂ e₁ e₂ ∧ e₁.a ≠ e₂.a

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
