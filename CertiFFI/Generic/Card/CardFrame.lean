/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Abi
public import OSWitness.Contract.SpaceDefs
/-!
# CertiFFI.Generic.Card.CardFrame

The card frame at return, one interface for every card (Doug 21:05Z, CardFrame rev 2; burn-3 and
reviewer-2 ACCEPT): `PreservedV1` (AAPCS64 callee-saved x19..x29, SP, FPCR, DIT, SSBS, plus the
thread pointers), `CardOwnWrites` (what one OWN card cycle may write: declared outputs `W` and the
card's stack scratch below the entry SP; low-half VAs, Doug 22:30Z) and `CardFrame` (return-only:
`PreservedV1` and the CONTENT of every byte of `F` outside `W` and the scratch unchanged; Doug
22:30Z option (A)). All over the run's user side (`abiView`, user registers) and the kernel's
address-space record, so they are facts about the run.
-/
@[expose] public section
open OSWitness.Contract OSWitness.Standard

namespace CertiFFI.Generic.Card
set_option autoImplicit false

/-- The callee-saved state the v1 claim covers: x19..x29, SP_EL0, FPCR, DIT, SSBS (AAPCS64,
`Abi.Preserved` without d8..d15) and TPIDR_EL0 / TPIDRRO_EL0 (the thread pointers; not AAPCS,
but every caller and D-LEANHEAP rely on them; burn-3 (1)).
NOT preserved (listed in the claim): x0..x18 (x18 is a temporary on Linux), x30 (LR), NZCV, FPSR
(cumulative flags), and d8..d15 across an interrupt/resume (Doug: OUT of v1; OPEN follow-up, an OSW
resume law "V registers restored", Linux fpsimd_restore_current_state). -/
def PreservedV1 (u u' : UserSide) : Prop :=
  (∀ i : Fin 31, 19 ≤ i.val → i.val ≤ 29 → (abiView u').gpr i = (abiView u).gpr i) ∧
  (abiView u').sp = (abiView u).sp ∧ (abiView u').fpcr = (abiView u).fpcr ∧
  (abiView u').dit = (abiView u).dit ∧ (abiView u').ssbs = (abiView u).ssbs ∧
  u'.regs.tlsRW = u.regs.tlsRW ∧ u'.regs.tlsRO = u.regs.tlsRO

/-- The card's own stack scratch: the `depth` bytes just below the entry SP. AArch64 Linux has no
red zone, so this is all a callee may use below `sp0`; stack-passed arguments ABOVE `sp0` that the
card writes must be declared in `W` (reviewer-2 L2). -/
def StackScratch (sp0 : OSWitness.Machine.VA) (depth : Nat) (va : OSWitness.Machine.VA) : Prop :=
  ∃ k, k < depth ∧ va = sp0 - BitVec.ofNat 64 (k + 1)

/-- **Low-half footprint** (boss 23:28Z): every byte of `F` is a user (TTBR0, bit 55 clear) VA.
A citation condition on the frame parameter `F` (like `LimbPAs`), not a premise: the cited frame
region is in the low half, where `CardOwnWrites` speaks (the high half is OPEN,
SVEB-HIGHHALF-FRAME). -/
def LowHalfFootprint (F : OSWitness.Machine.VA → Prop) : Prop :=
  ∀ va, F va → va.getLsbD 55 = false

/-- **The card's own writes** (burn-3 (2), reviewer-2 M1): one OWN card cycle from user side `u` to
`u'` changes the user-visible byte only at a declared output byte or the card's stack scratch
(entry SP `sp0`). Stated per own cycle in the window, so env/kernel writes (constrained only on
`F`, by `ViewKept`) are not attributed to the card. For lessThanBit (no store word): no byte.
Over the user (low-half, bit 55 clear) VAs only (Doug 22:30Z); the high half (TTBR1, EL0-faulting
under E0PD1) is OPEN kit backlog SVEB-HIGHHALF-FRAME. -/
def CardOwnWrites (W : OSWitness.Machine.VA → Prop) (sp0 : OSWitness.Machine.VA) (depth : Nat)
    (u u' : UserSide) : Prop :=
  ∀ va, va.getLsbD 55 = false → (abiView u').mem va ≠ (abiView u).mem va →
    W va ∨ StackScratch sp0 depth va

/-- **The card frame at return** (entry kernel record and user side `k, u`, return `k', u'`):
`PreservedV1`, and every byte of `F` (the caller-visible ranges) outside `W` and the stack scratch
has its CONTENT unchanged: `S.content` = the resident byte, else the kernel's stored copy, i.e. what
a later load reads (Doug 22:30Z option (A): a byte of `F` swapped out during an interrupt is a legal
run, so residency is not claimed). Env writes included: `F` is the caller-relevant footprint.
Return-only: inside the window a stack-frame card has SP moved. Per card, `W` and `depth` are
contract constants; lessThanBit: `W = ⊥`, `depth = 0`. -/
def CardFrame {K : Type} (S : AddrSpaceSpec K) (F W : OSWitness.Machine.VA → Prop) (depth : Nat)
    (k : K) (u : UserSide) (k' : K) (u' : UserSide) : Prop :=
  PreservedV1 u u' ∧
    ∀ va, F va → ¬ W va → ¬ StackScratch (abiView u).sp depth va →
      S.content k' u' va = S.content k u va

/-- A leaf card with no outputs and no frame: every `F` byte's content unchanged. -/
theorem cardFrame_leaf {K : Type} {S : AddrSpaceSpec K} {F : OSWitness.Machine.VA → Prop}
    {k k' : K} {u u' : UserSide} (hP : PreservedV1 u u')
    (hM : ∀ va, F va → S.content k' u' va = S.content k u va) :
    CardFrame S F (fun _ => False) 0 k u k' u' :=
  ⟨hP, fun va hF _ _ => hM va hF⟩

/-- A storeless cycle satisfies `CardOwnWrites` for any `W`, `depth`. -/
theorem cardOwnWrites_of_mem {W : OSWitness.Machine.VA → Prop} {sp0 : OSWitness.Machine.VA}
    {depth : Nat} {u u' : UserSide}
    (h : (abiView u').mem = (abiView u).mem) : CardOwnWrites W sp0 depth u u' :=
  fun va _ hne => absurd (congrFun h va) hne

end CertiFFI.Generic.Card
