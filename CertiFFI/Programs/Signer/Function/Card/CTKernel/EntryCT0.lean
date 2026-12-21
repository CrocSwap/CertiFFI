/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Classes
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Obs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Physical

/-!
# `CTKernel.EntryCT0`: kernel CT0 entry card at `ct_ecdsa_sign_envelope` (D2983)

Relational constant-time entry card for the 40-function CT signing kernel rooted at
`ct_ecdsa_sign_envelope(sig65, sk, msg, ndata, has_ndata)`, mirroring
`CertiFFI.Programs.Signer.Runtime.EntryCard.CT0` over `CTKernel.EntryCard`'s `CtSignX`,
`CtSignEntryMemOS`, and `ctFullScope`:

- **Entry secret set (`ctSignSec`)**: physical bytes translating from the secret-key buffer
  `[a.sk, a.sk + 32)`, optional auxiliary randomness `[a.ndata, a.ndata + 32)` when
  `a.hasNdata ≠ 0`, and the inner 4096 B stack scratch window `[a.sp0 - 4128, a.sp0 - 32)`.
  Code bytes, `.rodata` (`secp256k1` precomputed table), translation tables, `msg`, and
  stack-spill control slots are public.
- **Part (a) (`ctSign_ct0_userFirst`)**: uninterrupted model runs (`RunG (UserCycle Rat fullInventory) N`):
  two `CtSignCT0X` entries execute the exact same cycle count `N`, emit the exact same
  value-erased event trace (`SameObs eraseValue`), satisfy full 40-function CT1
  (`AllCT1.all_ct1_cert`: no SVE/SME/FP/SIMD/DIV, DIT-safe), and end low-equal (`SLow S_exit`).
- **Part (b) (`ctSign_ct0_realFirst_progPCs`)**: actual runs under a signed deployment
  (`RealFirst M k s a.ret xs ls` with any interrupts, exceptions, faults, retries, and kernel
  activity): both entries retire the exact same instruction-PC sequence (`progPCs xs₁ ls₁ = progPCs xs₂ ls₂`),
  transferred via `EntryCT0Obs.simulateC` and `progPCs_of_cmatch`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT0
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Standard.SealHardware
open OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Card.Rules.Release.TwoRun (CT0ClaimV)
open CertiFFI.Card.Walk.CT1Lift (CT1KernelCert)
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.CT0 (retiredAt progPCs RealFirst UserFirst CommitAt CMatch progPCs_of_cmatch simulateC)
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Classes
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
set_option autoImplicit false

/-! ## 1. Secret physical-byte set and relational entry contract `CtSignCT0X` -/

/-- Virtual addresses holding secret inputs or secret stack intermediates inside
`ct_ecdsa_sign_envelope`: `sk[0..32)`, optional `ndata[0..32)` (when `hasNdata ≠ 0`),
and the inner 4096 B stack scratch window `[sp0 - 4128, sp0 - 32)`. -/
def ctSignSecretVA (a : CtSignArgs) (va : BitVec 64) : Prop :=
  (∃ i < 32, va = a.sk + BitVec.ofNat 64 i) ∨
  (a.hasNdata ≠ 0#32 ∧ ∃ i < 32, va = a.ndata + BitVec.ofNat 64 i) ∨
  (∃ i < 4096, va = (a.sp0 - 4128#64) + BitVec.ofNat 64 i)

/-- Virtual addresses holding secret or key-dependent bytes at exit of `ct_ecdsa_sign_envelope`:
all entry secret VAs plus the 65-byte output signature buffer `[a.sig65, a.sig65 + 65)` (since
distinct secret keys `sk₁ ≠ sk₂` produce distinct signatures; R1/R2 LOW-1, D2991). -/
def ctSignExitSecretVA (a : CtSignArgs) (va : BitVec 64) : Prop :=
  ctSignSecretVA a va ∨ (∃ i < 65, va = a.sig65 + BitVec.ofNat 64 i)

/-- Entry secret physical bytes at state `s`: every physical byte that an entry secret VA
read-translates to in `s`. -/
def ctSignSec (a : CtSignArgs) (s : State) (p : Nat) : Prop :=
  ∃ va, ctSignSecretVA a va ∧ ∃ c, Translate.cfgAt s va = some c ∧
    ∃ q u, Translate.okResult (Translate.translate c (Translate.memOf s)
      { fetch := false, read := true, write := false, aligned := true } va) = some (q, u) ∧
      q.toNat = p

/-- Exit secret physical bytes at state `s`: every physical byte that an exit secret VA
(entry secrets plus `a.sig65[0..65)`) read-translates to in `s`. -/
def ctSignExitSec (a : CtSignArgs) (s : State) (p : Nat) : Prop :=
  ∃ va, ctSignExitSecretVA a va ∧ ∃ c, Translate.cfgAt s va = some c ∧
    ∃ q u, Translate.okResult (Translate.translate c (Translate.memOf s)
      { fetch := false, read := true, write := false, aligned := true } va) = some (q, u) ∧
      q.toNat = p

theorem ctSignSec_sub_exitSec (a : CtSignArgs) (s : State) (p : Nat) :
    ctSignSec a s p → ctSignExitSec a s p := by
  rintro ⟨va, hva, rest⟩
  exact ⟨va, Or.inl hva, rest⟩

/-- Named OPEN obligation (D2991): inhabit a concrete `CT0FnCert AllCT1.allListings S_entry S_exit`
at the real 40 kernel listings with `S_exit.lab.pubMem` excluding `ctSignExitSec` (including
`a.sig65[0..65)`). Status: CT0 entry frame on main, cert open (inhabited per class in follow-on
D2991 steps). -/
def OpenKernelCT0Cert (S_entry S_exit : SLab) : Prop :=
  Nonempty (CT0FnCert AllCT1.allListings S_entry S_exit)

/-- Relational entry contract `CtSignCT0X` for two `ct_ecdsa_sign_envelope` runs sharing the
same deployment (`r`, `L`, `a`, `img`, `F₀`, public `msg`), possibly differing in secret key
`sk₁`/`sk₂` and optional auxiliary randomness `nd₁`/`nd₂`, and related by `SLow S_entry`. -/
structure CtSignCT0X (L : CtKernelLayout) (a : CtSignArgs) (img : CtKernelImage)
    (F₀ : ArmFull.Feature → Bool) (msg : Bytes 32)
    (sk₁ sk₂ : Bytes 32) (nd₁ nd₂ : Option (Bytes 32))
    (r : LaunchRecord) (S_entry : SLab)
    (k₁ k₂ : LinuxK) (s₁ s₂ : State) : Prop where
  entry₁ : CtSignX L a img F₀ sk₁ msg nd₁ r k₁ s₁
  entry₂ : CtSignX L a img F₀ sk₂ msg nd₂ r k₂ s₂
  low    : SLow S_entry s₁ s₂

/-! ## 2. Part (a): Uninterrupted model runs (cycle count, `SameObs eraseValue`, CT1, low-equal exit) -/

/-- **Kernel EntryCT0 Part (a)**: given a `CT0FnCert AllCT1.allListings S_entry S_exit` for
`ct_ecdsa_sign_envelope`, any two `CtSignCT0X`-related entries execute in the exact same cycle
count `N = c.lock.steps`, emit the exact same value-erased event trace (`SameObs eraseValue`),
satisfy full 40-function CT1 (`AllCT1.all_ct1_cert`), and end `SLow S_exit`. -/
theorem ctSign_ct0_userFirst
    {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
    {F₀ : ArmFull.Feature → Bool} {msg sk₁ sk₂ : Bytes 32} {nd₁ nd₂ : Option (Bytes 32)}
    {r : LaunchRecord} {S_entry S_exit : SLab}
    {k₁ k₂ : LinuxK} {s₁ s₂ t₁ : State}
    (x : CtSignCT0X L a img F₀ msg sk₁ sk₂ nd₁ nd₂ r S_entry k₁ k₂ s₁ s₂)
    (cert : CT0FnCert AllCT1.allListings S_entry S_exit)
    (hrun₁ : RunG (UserCycle Rat fullInventory) cert.lock.steps s₁ t₁) :
    CT1KernelCert AllCT1.allListings ∧
    ∃ t₂, RunG (UserCycle Rat fullInventory) cert.lock.steps s₂ t₂ ∧
      SameObs eraseValue s₁ t₁ s₂ t₂ ∧ SLow S_exit t₁ t₂ := by
  have ⟨hct1, hct0⟩ := cert.toCT1AndCT0ClaimV
  have hs0 : SLow (cert.lock.sched 0) s₁ s₂ := by rw [cert.lock.headEq]; exact x.low
  obtain ⟨t₂, hrun₂, hobs, hlow⟩ := hct0 s₁ s₂ t₁ hs0 hrun₁
  exact ⟨hct1, t₂, hrun₂, hobs, by rw [← cert.lock.tailEq]; exact hlow⟩

/-! ## 3. Part (b): Actual runs under signed deployment (equal `progPCs`) -/

private theorem pcOfEL {s : State} (el : s.regs.PSTATE.EL = 0#2) :
    (OSWitness.Machine.userRegs s).pc = s.regs._PC := by
  simp only [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, el, beq_self_eq_true, ite_true]

/-- Single-side actual-run projection: any actual first-return path of `ct_ecdsa_sign_envelope`
retires the exact PC sequence of its uninterrupted reference path `ps`. -/
theorem ctSign_side_progPCs
    {r : LaunchRecord} {D : DeploymentConstraints r.os} {P : VA → Prop}
    {Config : LinuxK → State → Prop}
    {a : CtSignArgs} {k l m : LinuxK} {s t u z : State}
    {ps xs : List RunStep} {refK ks : List LinuxK}
    {refO : List OSWitness.Standard.V1ProcessFrame.Source}
    {ls : List (Option CycleObs × OSWitness.Standard.V1ProcessFrame.Source)}
    (actual : PathOf (atConfig r D P Config) l t xs ks (ls.map Prod.snd) m u)
    (finish : CardReturned a.ret u)
    (before : ∀ st ∈ xs, ¬ CardReturned a.ret st.pre)
    (ref : PathOf (user r.main) k s ps refK refO k z)
    (last : CardReturned a.ret z)
    (early : ∀ p ∈ ps, ¬ CardReturned a.ret p.pre)
    (moves : ∀ p ∈ ps, p.post.regs._PC ≠ p.pre.regs._PC)
    (supply : Supported P Config k ps)
    (base : Config k s) (cfg : Config l t)
    (sync : Near P k s ps l t)
    (refEL : ∀ p ∈ ps, p.pre.regs.PSTATE.EL = 0#2) :
    progPCs xs ls = ps.map (fun p => p.pre.regs._PC) := by
  obtain ⟨cm, -, -⟩ := simulateC actual finish before ref last early moves supply base cfg sync
  refine progPCs_of_cmatch cm ?_
  intro p l' st o q e hp hc
  obtain ⟨-, -, -, el, near, -⟩ := hc
  have hpc := congrArg (fun u => u.pc) near.regs
  rw [pcOfEL (refEL p hp), pcOfEL el] at hpc
  exact hpc.symm

/-- **Kernel EntryCT0 Part (b)**: if two `ct_ecdsa_sign_envelope` entries have uninterrupted
reference runs sharing the same PC sequence (`ps₁.map (·.pre.regs._PC) = ps₂.map (·.pre.regs._PC)`),
then every actual first-return path of both entries (under any interrupts, exceptions, faults,
retries, and kernel activity) retires the exact same instruction-PC sequence. -/
theorem ctSign_ct0_realFirst_progPCs
    {r : LaunchRecord} {D : DeploymentConstraints r.os} {P : VA → Prop}
    {Config : LinuxK → State → Prop}
    {a : CtSignArgs}
    {k₁ k₂ l₁ l₂ m₁ m₂ : LinuxK} {s₁ s₂ t₁ t₂ u₁ u₂ z₁ z₂ : State}
    {ps₁ ps₂ xs₁ xs₂ : List RunStep} {refK₁ refK₂ ks₁ ks₂ : List LinuxK}
    {refO₁ refO₂ : List OSWitness.Standard.V1ProcessFrame.Source}
    {ls₁ ls₂ : List (Option CycleObs × OSWitness.Standard.V1ProcessFrame.Source)}
    (act₁ : PathOf (atConfig r D P Config) l₁ t₁ xs₁ ks₁ (ls₁.map Prod.snd) m₁ u₁)
    (fin₁ : CardReturned a.ret u₁) (bef₁ : ∀ st ∈ xs₁, ¬ CardReturned a.ret st.pre)
    (ref₁ : PathOf (user r.main) k₁ s₁ ps₁ refK₁ refO₁ k₁ z₁)
    (last₁ : CardReturned a.ret z₁) (early₁ : ∀ p ∈ ps₁, ¬ CardReturned a.ret p.pre)
    (moves₁ : ∀ p ∈ ps₁, p.post.regs._PC ≠ p.pre.regs._PC)
    (sup₁ : Supported P Config k₁ ps₁) (base₁ : Config k₁ s₁) (cfg₁ : Config l₁ t₁)
    (sync₁ : Near P k₁ s₁ ps₁ l₁ t₁) (refEL₁ : ∀ p ∈ ps₁, p.pre.regs.PSTATE.EL = 0#2)
    (act₂ : PathOf (atConfig r D P Config) l₂ t₂ xs₂ ks₂ (ls₂.map Prod.snd) m₂ u₂)
    (fin₂ : CardReturned a.ret u₂) (bef₂ : ∀ st ∈ xs₂, ¬ CardReturned a.ret st.pre)
    (ref₂ : PathOf (user r.main) k₂ s₂ ps₂ refK₂ refO₂ k₂ z₂)
    (last₂ : CardReturned a.ret z₂) (early₂ : ∀ p ∈ ps₂, ¬ CardReturned a.ret p.pre)
    (moves₂ : ∀ p ∈ ps₂, p.post.regs._PC ≠ p.pre.regs._PC)
    (sup₂ : Supported P Config k₂ ps₂) (base₂ : Config k₂ s₂) (cfg₂ : Config l₂ t₂)
    (sync₂ : Near P k₂ s₂ ps₂ l₂ t₂) (refEL₂ : ∀ p ∈ ps₂, p.pre.regs.PSTATE.EL = 0#2)
    (hSamePCs : ps₁.map (fun p => p.pre.regs._PC) = ps₂.map (fun p => p.pre.regs._PC)) :
    progPCs xs₁ ls₁ = progPCs xs₂ ls₂ := by
  rw [ctSign_side_progPCs act₁ fin₁ bef₁ ref₁ last₁ early₁ moves₁ sup₁ base₁ cfg₁ sync₁ refEL₁,
    ctSign_side_progPCs act₂ fin₂ bef₂ ref₂ last₂ early₂ moves₂ sup₂ base₂ cfg₂ sync₂ refEL₂,
    hSamePCs]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT0
end
