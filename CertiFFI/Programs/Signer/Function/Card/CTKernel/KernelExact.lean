/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelPageAddress

/-! The exact outcome of `ct_ecdsa_sign_envelope`. Today's claim says: x0 = 1 with a valid signature, or x0 = 0 with
65 zero bytes. This statement adds: x0 = 1 exactly when the key is valid and the first acceptable RFC 6979 attempt
passes the self-check, and then the 65 bytes are that attempt's signature. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
set_option autoImplicit false

/-- Attempt `i` gives a usable signature, whatever the self-check says. For `Secp.spec` (`Secp.attemptValid`) these are
four conditions and a valid key: 0 < sk < n, 0 < k < n, k·G is not the point at infinity, r ≠ 0, s ≠ 0. -/
def Inputs.Acceptable (a : Inputs) (es : EcdsaSpec) (i : Nat) : Prop :=
  ∃ b : Bytes 65, es.attemptValid a.ctx a.sk a.msg (a.nonce i) b

/-- Attempt `j` is the first acceptable one, `b` is its payload, and the self-check accepts it. -/
def Inputs.Wins (a : Inputs) (es : EcdsaSpec) (j : Nat) (b : Bytes 65) : Prop :=
  es.secretValid a.sk = true ∧ j < 256 ∧ (∀ m < j, ¬ a.Acceptable es m) ∧
    es.attemptValid a.ctx a.sk a.msg (a.nonce j) b ∧ es.verifyKeyOk a.sk a.msg (sig64Of65 b) = true

/-- One attempt has at most one payload. True for `Secp.spec`; a general `EcdsaSpec` need not have it. -/
def PayloadUnique (es : EcdsaSpec) : Prop := ∀ ctx sk msg nonce (b b' : Bytes 65),
  es.attemptValid ctx sk msg nonce b → es.attemptValid ctx sk msg nonce b' → b = b'

/-- Check: the winning attempt and payload are unique (so "the signature" in the statement is well defined). -/
theorem Inputs.Wins.unique {es : EcdsaSpec} {a : Inputs} (u : PayloadUnique es) {j j' : Nat} {b b' : Bytes 65}
    (w : a.Wins es j b) (w' : a.Wins es j' b') : j = j' ∧ b = b' := by
  obtain ⟨_, _, e, att, _⟩ := w
  obtain ⟨_, _, e', att', _⟩ := w'
  have hj : j = j' := by
    rcases Nat.lt_trichotomy j j' with h | h | h
    · exact absurd ⟨b, att⟩ (e' j h)
    · exact h
    · exact absurd ⟨b', att'⟩ (e j' h)
  subst hj
  exact ⟨rfl, u _ _ _ _ _ _ att att'⟩

/-- `PayloadUnique` holds for the real curve: one attempt fixes all 65 bytes (r, low s, recovery byte). The second half
of `CtSignExact` (the winner's bytes are in the buffer) needs it. -/
theorem Secp.payloadUnique (hp : Secp.CoprimeP) (cl : Secp.Closed hp) (ha : Secp.Assoc hp)
    (hs : Secp.VerifyKeySound hp cl ha) : PayloadUnique (Secp.spec hp cl ha hs) := by
  intro ctx sk msg nonce b b' h h'
  change Secp.attemptValid hp cl ha ctx sk msg nonce b at h
  change Secp.attemptValid hp cl ha ctx sk msg nonce b' at h'
  unfold Secp.attemptValid at h h'
  obtain ⟨_, _, _, _, x, y, e, _, _, hb⟩ := h
  obtain ⟨_, _, _, _, x', y', e', _, _, hb'⟩ := h'
  rw [e] at e'
  injection e' with hx hy
  subst hx; subst hy
  exact Subtype.ext (hb.trans hb'.symm)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA

namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.FirstReturn
open CertiFFI.Card.Interrupt.Entry
open ArmFull ArmFull.Functions
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Standard.SealHardware
open OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.MemModel
open CertiFFI.Card.Contract
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false

/-- What the exact claim adds on return. Today's claim lets the program use ANY usable one of the first 256
RFC 6979 candidates (`CtSignPost` has `∃ attempt < 256`), so a program that picks a different candidate would
still meet it. This adds both halves that close that gap (`Inputs.Wins`):
* every candidate before the one used was unusable (`∀ m < j, ¬ Acceptable m`), and
* the 65 bytes written are exactly that candidate's signature, r, s and the recovery byte (`readSig65 … b`).
And x0 = 1 exactly then. In the three other cases (invalid key; the first usable candidate fails the self-check;
none of the 256 is usable) this says only that x0 is not 1; that x0 = 0 with 65 zero bytes comes from `CtSignPost`
beside it in `CtSignExactResult`. -/
def CtSignExact (r : LaunchRecord) (a : CtSignArgs) (es : EcdsaSpec) (i : CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inputs)
    (l : LinuxK) (t : State) : Prop :=
  (t.regs.gpr[0] = 1#64 ↔ ∃ j b, i.Wins es j b) ∧ ∀ j b, i.Wins es j b → readSig65 r a (l, t) b

/-- `CtSignResult` with `CtSignPost ∧ CtSignExact` on return, on both kinds of run. -/
structure CtSignExactResult (N : Nat) (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs)
    (es : EcdsaSpec) (nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a))
    (ctx : Bytes 200) (sk msg : Bytes 32) (nd : Option (Bytes 32))
    (k : LinuxK) (s : State) : Prop where
  uninterrupted : progress r.main N a.ret (fun _ => ctWriteScope a)
    (fun t => CtSignPost r L a es nc ctx sk msg nd k s k t ∧ CtSignExact r a es ⟨ctx, sk, msg, nd⟩ k t) k s
  actual : ∀ (M : RealSys) (D : DeploymentConstraints r.os) (C : ChipMemConfig),
    CtSignPhysical r L a D M C s →
    CtSignReturns r M (ctFullScope L a) k s N a.ret (fun _ => ctWriteScope a)
      (fun l t => CtSignPost r L a es nc ctx sk msg nd k s l t ∧ CtSignExact r a es ⟨ctx, sk, msg, nd⟩ l t)

/-- `CtSignContract` with `CtSignExactResult`. -/
def CtSignExactContract (N : Nat) (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs)
    (img : CtKernelImage) (F₀ : ArmFull.Feature → Bool) (es : EcdsaSpec)
    (nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a))
    (ctx : Bytes 200) (sk msg : Bytes 32) (nd : Option (Bytes 32))
    (k : LinuxK) (s : State) : Prop :=
  (CtSignX L a img F₀ sk msg nd r k s ∧ OnCore s) →
    EntryY.AccessOK (ctFullScope L a) k s →
    CtSignExactResult N r L a es nc ctx sk msg nd k s

/-- The type of `ctSignPageAddressExact`, written as a `def` so that it is checked before the proof exists.
The premises are those of `ctSignPageAddress` (KernelPageAddress.lean) word for word: the load address is
4096 times the plain number `page` (`KernelImage.pageBase`), and `KernelImage.pageBase_every` says that no multiple
of 4096 is left out. -/
def CtSignPageAddressExactStatement : Prop :=
  ∀ (hp : Secp.CoprimeP) (_hf : Secp.FermatP) (cl : Secp.Closed hp)
    (ha : Secp.Assoc hp) (hs : Secp.VerifyKeySound hp cl ha)
    (page : Nat)
    (r : LaunchRecord) (regs : KernelInputs.Registers) (F : ArmFull.Feature → Bool)
    (ctx : Fin 200 → UInt8) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8))
    (k : LinuxK) (s : State),
    CtSignExactContract Replay.limit r
      (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
      (KernelInputs.args regs)
      KernelImage.image F (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee
        (Nonce.indexedAt (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
          (KernelInputs.args regs) KernelImage.image r))
      (Sha.buffer 200 ctx) (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) k s

/-- Check 1: the new claim is at least today's. Whoever proves the exact claim has proved today's claim. -/
theorem CtSignExactResult.toResult {N : Nat} {r : LaunchRecord} {L : CtKernelLayout} {a : CtSignArgs}
    {es : EcdsaSpec} {nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a)}
    {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)} {k : LinuxK} {s : State}
    (h : CtSignExactResult N r L a es nc ctx sk msg nd k s) : CtSignResult N r L a es nc ctx sk msg nd k s :=
  by
  refine ⟨?_, fun M D C ph => ?_⟩
  · obtain ⟨xs, ks, os, t, path, len, ret, before, post, writes⟩ := h.uninterrupted
    exact ⟨xs, ks, os, t, path, len, ret, before, post.1, writes⟩
  · obtain ⟨ps, refK, refO, z, path, len, ret, before, post, writes, real⟩ := h.actual M D C ph
    refine ⟨ps, refK, refO, z, path, len, ret, before, post.1, writes, ?_⟩
    intro xs ks ls l t rp f rt nb
    obtain ⟨o, m, same, p, tried⟩ := real xs ks ls l t rp f rt nb
    exact ⟨o, m, same, p.1, tried⟩

/-- Check 2 (joint witness, machine part): the machine premises hold together at a page-aligned address,
with the address in the form the claim takes (page 0xe19a13600, address 0xe19a13600000).
The five mathematical facts are taken as premises, as today. -/
theorem ctSignPageAddressExactPremises :
    ∃ (page : Nat) (r : LaunchRecord) (regs : KernelInputs.Registers)
      (F : ArmFull.Feature → Bool) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8)) (k : LinuxK)
      (s : State),
      (CtSignX (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
        (KernelInputs.args regs) KernelImage.image F
        (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) r k s ∧ OnCore s) ∧
      EntryY.AccessOK (ctFullScope (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
        (KernelInputs.args regs)) k s := by
  obtain ⟨r, regs, F, sk, msg, nd, k, s, enter, access⟩ := ctSignEveryAddressPremises
  exact ⟨0xe19a13600, r, regs, F, sk, msg, nd, k, s, enter, access⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
