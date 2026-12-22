/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Site
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0VerifyPayload

/-! Permissions at the two verifier calls that import the signature halves.
Each 16-byte input window starts five bytes past an eight-byte boundary.
Both output windows are aligned. Byte values and memory events are separate obligations. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CallSite
open CertiFFI.Card.Entry CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.OpStep
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open IsaWitness.Std CT0VerifyPayload Inner
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaVerifyKeyBlocks
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

variable (v : Site) {a : CtSignArgs}
    (b : ByteBudget v.env v.entry (a.sp0 - 4128#64) 4128)

include b in
theorem verifyWindow (half pair : Fin 2) :
    let p := source a half + BitVec.ofNat 64 (16 * pair.val)
    Holds v (.window p 16) ∧ ¬ Holds v (.aligned p 8) := by
  dsimp only
  constructor
  · have addr : source a half + BitVec.ofNat 64 (16 * pair.val) =
        a.sp0 - 4128#64 + BitVec.ofNat 64 (3813 + 32 * half.val + 16 * pair.val) := by
      simp only [source,BitVec.ofNat_add]
      bv_omega
    rw [addr]
    exact v.window b _ 16 (by omega)
  · intro h
    exact (by decide : (5 : Nat) ≠ 0) ((residue a half pair).symm.trans h.2)

/-- The aligned child rule is impossible even for its first input address.
This rejection needs no stack permission or assumption of a successful call. -/
theorem rejectAlignedImport (half : Fin 2) (src : v.current.regs.gpr[1] = source a half) :
    ¬ Holds v (.aligned v.current.regs.gpr[1] 8) := by
  rw [src]
  have h : (source a half).toNat % 8 = 5 := by simpa using residue a half 0
  exact fun ok => (by decide : (5 : Nat) ≠ 0) (h.symm.trans ok.2)

def ImportWindows (pc : BitVec 64) : Prop :=
  Holds v (.reached pc) ∧ ∀ pair : Fin 2,
    let off := BitVec.ofNat 64 (16 * pair.val)
    Holds v (.window (v.current.regs.gpr[1] + off) 16) ∧
    ¬ Holds v (.aligned (v.current.regs.gpr[1] + off) 8) ∧
    Holds v (.window (v.current.regs.gpr[0] + off) 16) ∧
    Holds v (.aligned (v.current.regs.gpr[0] + off) 8)

include b in
private theorem windows (half : Fin 2) (k : Nat) (fit : 8*k + 32 ≤ 4128)
    (src : v.current.regs.gpr[1] = source a half)
    (dst : v.current.regs.gpr[0] = a.sp0 - 4128#64 + BitVec.ofNat 64 (8*k)) :
    ImportWindows v v.pc := by
  refine ⟨v.reached,?_⟩
  intro pair
  dsimp only
  rw [src,dst]
  obtain ⟨win,bad⟩ := verifyWindow v b half pair
  refine ⟨win,bad,?_⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add,show 8*k+16*pair.val = 8*(k+2*pair.val) by omega]
  refine ⟨v.window b _ _ (by omega),by decide,?_⟩
  exact beq_iff_eq.mp (b.align8_at _)

variable {s : State} {es : EcdsaSpec} {ctx : Bytes 200}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {base addr : BitVec 64}
    {sig : Bytes 64} {u t : StateSnap} {d : V.Input}
    (sp : s.regs.SP_EL0 = a.sp0)
    (h : VerifyArgs ((entryCall s es ctx sk msg nd).inner base) sig u)
    (snap : atState s t.g t.sp t.fl t.V v.current)

include b sp h snap in
theorem verify19 (site : V.At19 s u d t) (pc : v.pc = pcAt addr 19) :
    ImportWindows v (pcAt addr 19) := by
  rw [← pc]
  refine windows v b 0 456 (by decide) ?_ ?_
  · rw [snap.2.1]
    exact first sp h site
  rw [snap.2.1,site.dst,site.live.sp,h.sp,Inner.Call.sp,Envelope.innerSp,Envelope.Call.sp]
  change s.regs.SP_EL0 - 32#64 - 288#64 - 496#64 + 336#64 = _
  rw [sp]
  bv_omega

include b sp h snap in
theorem verify28 (site : V.At28 s u d t) (pc : v.pc = pcAt addr 28) :
    ImportWindows v (pcAt addr 28) := by
  rw [← pc]
  refine windows v b 1 452 (by decide) ?_ ?_
  · rw [snap.2.1]
    exact second sp h site
  rw [snap.2.1,site.dst,site.live.sp,h.sp,Inner.Call.sp,Envelope.innerSp,Envelope.Call.sp]
  change s.regs.SP_EL0 - 32#64 - 288#64 - 496#64 + 304#64 = _
  rw [sp]
  bv_omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CallSite
end
