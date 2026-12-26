/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryResult
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CardDefs
public import CertiFFI.Card.Entry.CallSafety.StepLimit

/-! D2780/D2781/D2782. CT0 for `Words_lessThanBit` as an entry card (D2707 X at entry,
signed-v3 Y per step through `Physical.y`, D2775 named-structure result).

X is relational: two entries, each meeting the comparator entry contract `XL`, low-equal
with exactly the limb bytes secret (`limbSec`). Code and translation-table bytes are
public (`Policy`, formerly D-CT0LAYOUT). The two kernels may differ; the launch record is
shared.

(a) Uninterrupted model runs (user edges only): same cycle count to first return, same
erased event trace (`SameObs eraseValue`), low-equal results.
(b) Actual runs under one signed environment, with any interrupts, exceptions, faults,
retries and kernel activity: the retired-instruction PC sequences (`progPCs`: one PC per
instruction retirement, either a user cycle or an exception step that retires the
instruction before handoff) are equal (D2795, option ii). Faulting attempts that do not
retire are not observed. Data accesses in actual runs are NOT stated in (b): data addresses
are covered by (a) for uninterrupted runs only; the per-retirement access lists are a
separately priced follow-up (the `__TopLevel` EL0 cycle split and per-instruction access
traces). Interrupt and fault timing, and physical addresses in actual runs (the kernel may
remap) are out of scope. (b) is universal over first-return paths, like the
D2775 comparator. `Physical` and `RealFirst` are physical-only guards: they cannot be
built on the model, so claim review exercises the model run (a) only, which is the same guard
split as the D2775 reg101 exercise.
(c) Runs without interruption in which others write to memory (D4232): any two of them have the same erased events, if
nobody else changes a byte that the function uses. The starts are as in `CT0X`, except for memory that it does not
use. CT-T and CT-P stay root-only (D2373). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Leak
open OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Entry.CallSafety.Claim (UsedBy Shared Agrees own)
set_option autoImplicit false

/-! ## Program observations -/

/-- The end of the retirement made by a step, if any. A user cycle always retires. An
exception step retires the instruction before handoff exactly when the preferred return
address (the user-view PC of the boundary state) differs from the step's PC. No instruction
of this card branches to itself. Other steps (wake, repark, environment) retire nothing. -/
def retiredAt (st : RunStep) : V1ProcessFrame.Source → Option State
  | .user => some st.post
  | .entry t => if (userRegs t).pc ≠ st.pre.regs._PC then some t else none
  | _ => none

/-- Retired-instruction PCs of an actual path: one per retirement, in order (D2795). -/
def progPCs (xs : List RunStep) (ls : List (Option CycleObs × V1ProcessFrame.Source)) :
    List (BitVec 64) :=
  (xs.zip ls).filterMap fun p => (retiredAt p.1 p.2.2).map fun _ => p.1.pre.regs._PC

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

/-- A first-return path without interruption, in which others may write to memory between two instructions: another core,
another program or a device. They change no byte in `used`. -/
def SharedFirst (used : Nat → Prop) (main : Nat) (k : LinuxK) (s : State) (ret : VA) (xs : List RunStep)
    (t : State) : Prop :=
  ∃ ks os l, PathOf (Shared used main) k s xs ks os l t ∧
    CardReturned ret t ∧ ∀ st ∈ xs, ¬ CardReturned ret st.pre

/-- Take any run from `s` in which others may write as in `SharedFirst` and that has not left the return address again.
It has at most `n` instructions of the function and can go on to a first return, with `n` of them in all. -/
def Finishes (used : Nat → Prop) (main : Nat) (k : LinuxK) (s : State) (ret : VA) (n : Nat) : Prop :=
  ∀ xs ks os l v, PathOf (Shared used main) k s xs ks os l v → (∀ st ∈ xs, ¬ CardReturned ret st.pre) →
    ∃ ys t, UserFirst main l v ret ys t ∧ own xs + ys.length = n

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
  /-- (b) Actual runs under one signed environment: equal retired-instruction PC sequences.
  No data-access claim for actual runs (D2795). -/
  actual : ∀ (M : RealSys) (D : DeploymentConstraints r.os)
      (C : IsaWitness.Std.MemModel.ChipMemConfig),
    Physical r D M C s₁ → Physical r D M C s₂ →
    ∀ xs₁ ls₁ xs₂ ls₂, RealFirst M k₁ s₁ e₁.ret xs₁ ls₁ → RealFirst M k₂ s₂ e₂.ret xs₂ ls₂ →
      progPCs xs₁ ls₁ = progPCs xs₂ ls₂
  /-- (c) Others write to memory at the same time, in each run something else, but change no byte that the function uses.
  Both entries use the same bytes: the code, the entries of the page tables that it needs, and its data. The runs may
  start from `q₁` and `q₂`, which differ from `s₁` and `s₂` in memory that the function does not use. Every such run
  can go on to its return, after 35 instructions of the function. Any two that have returned have the same erased
  events. At the end the public registers are equal, and so are the bytes that the function uses, except the secret
  ones. -/
  shared : (∀ a, UsedBy 35 s₂ a ↔ UsedBy 35 s₁ a) ∧
    ∀ q₁ q₂, Agrees (UsedBy 35 s₁) s₁ q₁ → Agrees (UsedBy 35 s₁) s₂ q₂ →
      Finishes (UsedBy 35 s₁) r.main k₁ q₁ e₁.ret 35 ∧ Finishes (UsedBy 35 s₁) r.main k₂ q₂ e₂.ret 35 ∧
      ∀ xs₁ t₁ xs₂ t₂, SharedFirst (UsedBy 35 s₁) r.main k₁ q₁ e₁.ret xs₁ t₁ →
        SharedFirst (UsedBy 35 s₁) r.main k₂ q₂ e₂.ret xs₂ t₂ →
        own xs₁ = 35 ∧ own xs₂ = 35 ∧ SameObs eraseValue q₁ t₁ q₂ t₂ ∧
          Low { pub := ltbPub 35, pubMem := fun p => UsedBy 35 s₁ p ∧ ¬ limbSec e₁.pa e₁.pb s₁ p } t₁ t₂

def CT0Contract (r : LaunchRecord) (k₁ k₂ : LinuxK) (s₁ s₂ : State) (e₁ e₂ : LArgs) : Prop :=
  CT0X r k₁ k₂ s₁ s₂ e₁ e₂ → CT0Result r k₁ k₂ s₁ s₂ e₁ e₂

/-- Non-vacuity target (D2464 ladder): an X pair whose secrets differ. -/
def CT0Witness : Prop :=
  ∃ r k₁ k₂ s₁ s₂ e₁ e₂, CT0X r k₁ k₂ s₁ s₂ e₁ e₂ ∧ e₁.a ≠ e₂.a

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
