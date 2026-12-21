/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryMemOS
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.E1Statements
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Rfc6979Statements
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Physical
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Returns

/-! D2934: Kernel signing card statement for `ct_ecdsa_sign_envelope` (D2707 `X` at entry,
`Y` during the call, D2775 named-structure result, D2930 scoped memory backing via
`CtSignEntryMemOS`, compiled against `E1Statements.EcdsaSignContract`).

Statement + E1 bridge + `realTransfer` lifting lemma (claim card first; proofs attach in Phase 2e). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open ArmFull ArmFull.Functions
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Standard.SealHardware
open OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.MemModel
open CertiFFI.Card.Contract
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false

/-- Static `.text` and `.rodata` byte image of the linked CT signing kernel. -/
structure CtKernelImage where
  codeByte   : Nat → BitVec 8
  rodataByte : Nat → BitVec 8

/-- User-side entry state at `ct_ecdsa_sign_envelope(sig65, sk, msg, ndata, has_ndata)`.
Requires `PSTATE.SSBS = 1#1` at entry so `ct_envelope.S`'s unconditional `msr SSBS, #1`
restores `SSBS` consistently with `CardFrame.PreservedV1`. -/
structure CtSignEntryU (L : CtKernelLayout) (a : CtSignArgs) (img : CtKernelImage)
    (sk msg : Bytes 32) (nd : Option (Bytes 32)) (s : State) : Prop where
  pc : s.regs._PC = L.textBase + BitVec.ofNat 64 L.envOff
  x0 : s.regs.gpr[0] = a.sig65
  x1 : s.regs.gpr[1] = a.sk
  x2 : s.regs.gpr[2] = a.msg
  x3 : s.regs.gpr[3] = a.ndata
  x4 : s.regs.gpr[4].truncate 32 = a.hasNdata
  sp : s.regs.SP_EL0 = a.sp0
  link : s.regs.gpr[30] = a.ret
  el : s.regs.PSTATE.EL = 0#2
  ssbs : s.regs.PSTATE.SSBS = 1#1
  hasNdata_iff : a.hasNdata ≠ 0#32 ↔ nd.isSome
  skBytes : ∀ i : Fin 32,
    Translate.el0ReadByte? s (a.sk + BitVec.ofNat 64 i.val) =
      some (BitVec.ofNat 8 (sk.val.get! i.val).toNat)
  msgBytes : ∀ i : Fin 32,
    Translate.el0ReadByte? s (a.msg + BitVec.ofNat 64 i.val) =
      some (BitVec.ofNat 8 (msg.val.get! i.val).toNat)
  ndBytes : ∀ n, nd = some n → ∀ i : Fin 32,
    Translate.el0ReadByte? s (a.ndata + BitVec.ofNat 64 i.val) =
      some (BitVec.ofNat 8 (n.val.get! i.val).toNat)
  codeBytes : ∀ i < L.textLen,
    Translate.el0ReadByte? s (L.textBase + BitVec.ofNat 64 i) = some (img.codeByte i)
  rodataBytes : ∀ i < L.rodataLen,
    Translate.el0ReadByte? s (L.rodataBase + BitVec.ofNat 64 i) = some (img.rodataByte i)

/-- Byte-level EL0 residency and access permissions over `ctCodeScope` / `ctDataScope`. -/
structure CtSignResident (L : CtKernelLayout) (a : CtSignArgs) (s : State) : Prop where
  read  : ∀ va, (ctCodeScope L va ∨ ctDataScope L a va) → (Translate.el0ReadByte? s va).isSome
  fetch : ∀ va, ctCodeScope L va → (Translate.el0FetchPA? s va).isSome
  write : ∀ va, ctWriteScope a va → (IsaWitness.Std.Leak.el0WritePA? s va).isSome

/-- Full entry predicate `X` at `ct_ecdsa_sign_envelope` entry (D2707/D2775 style + D2930
scoped memory backing). -/
structure CtSignX (L : CtKernelLayout) (a : CtSignArgs) (img : CtKernelImage)
    (F₀ : ArmFull.Feature → Bool) (sk msg : Bytes 32) (nd : Option (Bytes 32))
    (r : LaunchRecord) (k : LinuxK) (s : State) : Prop where
  env      : Environment r (ctFullScope L a) k s
  user     : CtSignEntryU L a img sk msg nd s
  system   : CtSignEntryMemOS L a F₀ s
  resident : CtSignResident L a s

/-- Post-call R0/R1/R2 scrub established by `ct_envelope.S` upon return, expressed over
logical address-space content (`r.os.space.content`) so it transfers across page-eviction
interrupts (`Same (ctFullScope L a)`):
- R2: inner 4096 B stack window `[sp0 - 4128, sp0 - 32)` and saved DIT slot `[sp0 - 16, sp0 - 8)`
  are zeroed;
- R0: caller-saved registers `x1..x15, x17, x18` and `x16` are zeroed;
- R1: `NZCV` is set to constant `0110`;
- `DIT` is restored to its entry value and `SSBS` is restored to `1`.
Instantiates `E1Statements.ClearCalleeContract`'s state-level `cleared` predicate over
`σ := LinuxK × State`. -/
structure CtSignScrubbed (r : LaunchRecord) (a : CtSignArgs) (s : State)
    (p : LinuxK × State) : Prop where
  stackScrub : ∀ i < 4096,
    r.os.space.content p.1 (userSide p.2) ((a.sp0 - 4128#64) + BitVec.ofNat 64 i) = some 0#8
  ditSlotScrub : ∀ i < 8,
    r.os.space.content p.1 (userSide p.2) ((a.sp0 - 16#64) + BitVec.ofNat 64 i) = some 0#8
  regsScrub : ∀ i : Fin 31, (1 ≤ i.val ∧ i.val ≤ 18) → p.2.regs.gpr[i] = 0#64
  nzcvScrub : p.2.regs.PSTATE.N = 0#1 ∧ p.2.regs.PSTATE.Z = 1#1 ∧
    p.2.regs.PSTATE.C = 1#1 ∧ p.2.regs.PSTATE.V = 0#1
  ditRestored : p.2.regs.PSTATE.DIT = s.regs.PSTATE.DIT
  ssbsRestored : p.2.regs.PSTATE.SSBS = 1#1

/-- 65-byte output buffer `[a.sig65, a.sig65 + 65)` in logical address-space content matches
`out65` (transfer-safe across page-eviction interrupts under `Same (ctFullScope L a)`). -/
def readSig65 (r : LaunchRecord) (a : CtSignArgs) (p : LinuxK × State)
    (out65 : Bytes 65) : Prop :=
  ∀ i : Fin 65,
    r.os.space.content p.1 (userSide p.2) (a.sig65 + BitVec.ofNat 64 i.val) =
      some (BitVec.ofNat 8 (out65.val.get! i.val).toNat)

/-- `FrameRel (LinuxK × State)` for `ct_ecdsa_sign_envelope`: preserves logical content of
every byte in `ctFullScope L a` outside `TagClosed (ctWriteScope a)`. Scoped to `ctFullScope`
so kernel updates to `[vvar]`/`rseq` during preemption never break the frame, and expressed
via `r.os.space.content` so paging interrupts preserve it. -/
def ctSignFrame (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs) :
    FrameRel (LinuxK × State) where
  rel p q := ∀ v : VA, ctFullScope L a v → ¬ TagClosed (ctWriteScope a) v →
    r.os.space.content p.1 (userSide p.2) v = r.os.space.content q.1 (userSide q.2) v
  refl _ _ _ _ := rfl
  trans h1 h2 v hv hnot := (h1 v hv hnot).trans (h2 v hv hnot)

/-- Physical observations and OS restoration `Y` during `ct_ecdsa_sign_envelope`
(D2707/D2775 `Physical` style, scoped to `ctFullScope L a`). -/
structure CtSignPhysical (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs)
    (D : DeploymentConstraints r.os) (M : RealSys) (C : ChipMemConfig) (s : State) : Prop where
  shape  : AdequateShape r.main M
  isa    : AdequateIsa Rat M
  labels : ∀ k st c src l, M.step k st (some c, src) l → src = .user
  c2     : RealC2 M C
  single : ∀ k st c src l, M.step k st (some c, src) l → c.trace.singleThreaded
  y      : ∀ k st src l, M.step k st (none, src) l →
    EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main
      (ctFullScope L a) (entryControls (MachineProfile s)) k st src l

/-- Scope-parameterized real-execution return relation matching `Actual.realTransfer` at an
arbitrary scope `P` (here `P := ctFullScope L a`), rather than hardcoding `SignerFootprint r`. -/
def CtSignReturns (r : LaunchRecord) (M : RealSys) (P : VA → Prop) (k : LinuxK) (s : State)
    (N : Nat) (ret : VA) (W : List RunStep → VA → Prop)
    (post : LinuxK → State → Prop) : Prop :=
  ∃ ps refK refO z, PathOf (user r.main) k s ps refK refO k z ∧
    ps.length ≤ N ∧ CardReturned ret z ∧ (∀ p ∈ ps, ¬ CardReturned ret p.pre) ∧
    post k z ∧ boundedWrites W ps ∧
    ∀ xs ks ls l t, RealPath M k s xs ks ls l t → Fetches xs ls →
      CardReturned ret t → (∀ st ∈ xs, ¬ CardReturned ret st.pre) →
      Observed xs ls ∧ Matches P k ps xs ks (ls.map Prod.snd) ∧
        Same P k z l t ∧ post l t ∧ attempts W xs (ls.map Prod.snd)

/-- Functional + FR0 + zero-on-failure + R0/R1/R2 scrub + ABI/memory frame postcondition
at return from `ct_ecdsa_sign_envelope`, compiled directly against
`E1Statements.EcdsaSignContract`.

Note on byte 64 (`recid`): on success (`gpr[0] = 1`), `EcdsaSignContract` constrains the
64-byte `(r || s)` signature `sig64Of65 out65` per the standard `secp256k1_ecdsa_sign` E1
contract (byte 64 is the internal recovery-id byte emitted by `ct_ecdsa_sign_inner`, zeroed
on failure via `out65 = zeroBytes 65`, and intentionally left unconstrained on success by
this non-recoverable signing card). -/
def CtSignPost (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs) (es : EcdsaSpec)
    (nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a))
    (ctx : Bytes 200) (sk msg : Bytes 32) (nd : Option (Bytes 32))
    (k : LinuxK) (s : State) (l : LinuxK) (t : State) : Prop :=
  ∃ (attempt : Nat) (out65 : Bytes 65),
    attempt < 256 ∧
    readSig65 r a (l, t) out65 ∧
    (t.regs.gpr[0] = 0#64 ∨ t.regs.gpr[0] = 1#64) ∧
    EcdsaSignContract es nc (CtSignScrubbed r a s) ctx msg sk nd attempt (k, s) (l, t)
      ⟨t.regs.gpr[0] == 1#64, sig64Of65 out65⟩ ∧
    (t.regs.gpr[0] = 0#64 → out65 = zeroBytes 65) ∧
    CertiFFI.Card.CardFrame r.os.space (ctFullScope L a) (TagClosed (ctWriteScope a)) 4128
      k (userSide s) l (userSide t)

/-- D2775 named-structure result for `ct_ecdsa_sign_envelope`:
(1) `uninterrupted`: bounded uninterrupted model execution to first return at `a.ret`
    satisfying `CtSignPost` and writing only within `ctWriteScope a`;
(2) `actual`: universal over physical environments satisfying `CtSignPhysical` (`Y`),
    yielding `CtSignReturns` scoped to `ctFullScope L a` with `CtSignPost` and
    `attempts (fun _ => ctWriteScope a)` on every real first-return path. -/
structure CtSignResult (N : Nat) (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs)
    (es : EcdsaSpec) (nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a))
    (ctx : Bytes 200) (sk msg : Bytes 32) (nd : Option (Bytes 32))
    (k : LinuxK) (s : State) : Prop where
  uninterrupted : progress r.main N a.ret (fun _ => ctWriteScope a)
    (CtSignPost r L a es nc ctx sk msg nd k s k) k s
  actual : ∀ (M : RealSys) (D : DeploymentConstraints r.os) (C : ChipMemConfig),
    CtSignPhysical r L a D M C s →
    CtSignReturns r M (ctFullScope L a) k s N a.ret (fun _ => ctWriteScope a)
      (CtSignPost r L a es nc ctx sk msg nd k s)

/-- Top-level D2934 kernel signing card statement (`X ∧ OnCore → AccessOK → Result`). -/
def CtSignContract (N : Nat) (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs)
    (img : CtKernelImage) (F₀ : ArmFull.Feature → Bool) (es : EcdsaSpec)
    (nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a))
    (ctx : Bytes 200) (sk msg : Bytes 32) (nd : Option (Bytes 32))
    (k : LinuxK) (s : State) : Prop :=
  (CtSignX L a img F₀ sk msg nd r k s ∧ OnCore s) →
    EntryY.AccessOK (ctFullScope L a) k s →
    CtSignResult N r L a es nc ctx sk msg nd k s

/-- E1 bridge lemma: any `EcdsaSignContract` proof produced by `E1Statements.ecdsa_sign_of_callees`
(or `Rfc6979Statements.ecdsa_sign_optionB_of_callees`) directly discharges `CtSignPost` once
paired with logical output-buffer serialization, return-bit encoding, zero-on-failure on `out65`,
and `CardFrame` with `TagClosed (ctWriteScope a)`. -/
theorem ctSignPost_of_e1 {r : LaunchRecord} {L : CtKernelLayout} {a : CtSignArgs}
    {es : EcdsaSpec} {nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a)}
    {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    {k l : LinuxK} {s t : State} {attempt : Nat} {out65 : Bytes 65}
    (hatt : attempt < 256)
    (hout : readSig65 r a (l, t) out65)
    (hret : t.regs.gpr[0] = 0#64 ∨ t.regs.gpr[0] = 1#64)
    (he1 : EcdsaSignContract es nc (CtSignScrubbed r a s) ctx msg sk nd attempt (k, s) (l, t)
      ⟨t.regs.gpr[0] == 1#64, sig64Of65 out65⟩)
    (hzero : t.regs.gpr[0] = 0#64 → out65 = zeroBytes 65)
    (hframe : CertiFFI.Card.CardFrame r.os.space (ctFullScope L a) (TagClosed (ctWriteScope a)) 4128
      k (userSide s) l (userSide t)) :
    CtSignPost r L a es nc ctx sk msg nd k s l t :=
  ⟨attempt, out65, hatt, hout, hret, he1, hzero, hframe⟩

/-- Transfer invariance of `CtSignPost` across `Same (ctFullScope L a)` between EL0 return
states: directly discharges the `observe` obligation of `Actual.realTransfer`. -/
theorem ctSignPost_of_same {r : LaunchRecord} {L : CtKernelLayout} {a : CtSignArgs}
    {es : EcdsaSpec} {nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a)}
    {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    {k l : LinuxK} {s z t : State}
    (hz : CardReturned a.ret z) (ht : CardReturned a.ret t)
    (hsame : Same (ctFullScope L a) k z l t)
    (hpost : CtSignPost r L a es nc ctx sk msg nd k s k z) :
    CtSignPost r L a es nc ctx sk msg nd k s l t := by
  obtain ⟨attempt, out65, hatt, hout, hret, he1, hzero, hframe⟩ := hpost
  have hgpr : ∀ i : Fin 31, z.regs.gpr[i] = t.regs.gpr[i] :=
    fun i => congrArg (fun u => u.gpr i) hsame.regs
  have hgpr0 : t.regs.gpr[0] = z.regs.gpr[0] := (hgpr 0).symm
  have helz : (z.regs.PSTATE.EL == 0#2) = true := by simp [hz.1]
  have helt : (t.regs.PSTATE.EL == 0#2) = true := by simp [ht.1]
  have hN : z.regs.PSTATE.N = t.regs.PSTATE.N := by
    have h := congrArg (fun u => u.n) hsame.regs
    simpa [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, helz, helt] using h
  have hZ : z.regs.PSTATE.Z = t.regs.PSTATE.Z := by
    have h := congrArg (fun u => u.z) hsame.regs
    simpa [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, helz, helt] using h
  have hC : z.regs.PSTATE.C = t.regs.PSTATE.C := by
    have h := congrArg (fun u => u.c) hsame.regs
    simpa [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, helz, helt] using h
  have hV : z.regs.PSTATE.V = t.regs.PSTATE.V := by
    have h := congrArg (fun u => u.v) hsame.regs
    simpa [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, helz, helt] using h
  have hDIT : z.regs.PSTATE.DIT = t.regs.PSTATE.DIT := by
    have h := congrArg (fun u => u.dit) hsame.regs
    simpa [OSWitness.Machine.userRegs, helz, helt] using h
  have hSSBS : z.regs.PSTATE.SSBS = t.regs.PSTATE.SSBS := by
    have h := congrArg (fun u => u.ssbs) hsame.regs
    simpa [OSWitness.Machine.userRegs, helz, helt] using h
  have hbytes : ∀ v, ctFullScope L a v →
      r.os.space.content k (userSide z) v = r.os.space.content l (userSide t) v :=
    fun v hv => hsame.bytes v ⟨v, hv, rfl⟩
  have hout' : readSig65 r a (l, t) out65 := by
    intro i
    have hv : ctFullScope L a (a.sig65 + BitVec.ofNat 64 i.val) :=
      ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨i.val, i.isLt, rfl⟩))), rfl⟩
    exact (hbytes _ hv).symm.trans (hout i)
  have ⟨he1_frame, he1_scrub, he1_ok, he1_fail⟩ := he1
  have hframe' : (ctSignFrame r L a).rel (k, s) (l, t) :=
    fun v hv hnot => (he1_frame v hv hnot).trans (hbytes v hv)
  have hscrub' : CtSignScrubbed r a s (l, t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hv : ctFullScope L a ((a.sp0 - 4128#64) + BitVec.ofNat 64 i) :=
        ⟨_, Or.inr (Or.inr (Or.inl ⟨i, by omega, rfl⟩)), rfl⟩
      exact (hbytes _ hv).symm.trans (he1_scrub.stackScrub i hi)
    · intro i hi
      have haddr : (a.sp0 - 16#64) + BitVec.ofNat 64 i =
          (a.sp0 - 4128#64) + BitVec.ofNat 64 (4112 + i) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hv : ctFullScope L a ((a.sp0 - 16#64) + BitVec.ofNat 64 i) :=
        ⟨_, Or.inr (Or.inr (Or.inl ⟨4112 + i, by omega, haddr⟩)), rfl⟩
      exact (hbytes _ hv).symm.trans (he1_scrub.ditSlotScrub i hi)
    · intro i hi
      exact (hgpr i).symm.trans (he1_scrub.regsScrub i hi)
    · exact ⟨hN.symm.trans he1_scrub.nzcvScrub.1, hZ.symm.trans he1_scrub.nzcvScrub.2.1,
        hC.symm.trans he1_scrub.nzcvScrub.2.2.1, hV.symm.trans he1_scrub.nzcvScrub.2.2.2⟩
    · exact hDIT.symm.trans he1_scrub.ditRestored
    · exact hSSBS.symm.trans he1_scrub.ssbsRestored
  refine ⟨attempt, out65, hatt, hout', ?_, ?_, ?_, hsame.frame (r := r) (fun _ hv => hv) hframe⟩
  · rw [hgpr0]; exact hret
  · refine ⟨hframe', hscrub', ?_, ?_⟩
    · intro hok; rw [hgpr0] at hok; exact he1_ok hok
    · intro hfail; rw [hgpr0] at hfail; exact he1_fail hfail
  · intro hz0; rw [hgpr0] at hz0; exact hzero hz0

/-- Direct transfer bridge: any uninterrupted `progress` witness plus `Inputs` and `Coverage`
at `P := ctFullScope L a` yields `CtSignReturns` via `Actual.realTransfer`. -/
theorem ctSignReturns_of_realTransfer
    {r : LaunchRecord} {D : DeploymentConstraints r.os} {M : RealSys}
    {C : ChipMemConfig} {Config : LinuxK → State → Prop}
    {N : Nat} {L : CtKernelLayout} {a : CtSignArgs} {es : EcdsaSpec}
    {nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a)}
    {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    {k : LinuxK} {s : State}
    (h : Inputs r D M C (ctFullScope L a) Config)
    (pureRun : progress r.main N a.ret (fun _ => ctWriteScope a)
      (CtSignPost r L a es nc ctx sk msg nd k s k) k s)
    (valid : Config k s)
    (cover : Coverage r.main (ctFullScope L a) Config k s a.ret) :
    CtSignReturns r M (ctFullScope L a) k s N a.ret (fun _ => ctWriteScope a)
      (CtSignPost r L a es nc ctx sk msg nd k s) :=
  realTransfer (P := ctFullScope L a)
    (post := CtSignPost r L a es nc ctx sk msg nd k s)
    h pureRun valid cover (stable_constant _)
    (fun _ _ _ hz ht hsame hpost => ctSignPost_of_same hz ht hsame hpost)

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
