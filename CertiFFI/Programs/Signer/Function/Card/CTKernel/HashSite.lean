/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Site
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitFront
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextFront

/-! Stack and buffer permissions at SHA, HMAC and RFC6979 visits.
The 4096-byte budget starts below the inner signing frame. External inputs,
contents and control flow remain separate from these memory requirements. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.HashSite
open CertiFFI.Card.Entry CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Programs.Signer.Function.CTKernel
open ECDSA.Linked
open IsaWitness.Std
set_option autoImplicit false

variable (v : Site) {base : BitVec 64}

/-- The SHA workspace includes the schedule and all three saved pairs. -/
theorem compression (f : Holds v (.frame 304)) :
    let p := v.current.regs.SP_EL0 - 304#64
    SHA.Expansion.Slots v.env v.current p ∧ SHA.Frame.Slots v.env v.current p :=
  ⟨expansion f.2, saves f.2⟩

/-- The low half is reserved for the compression child. -/
theorem hmac (f : Holds v (.frame 608)) :
    let p := v.current.regs.SP_EL0 - 304#64
    ByteBudget v.env v.current (p - 304#64) 304 ∧
    SHA.Hmac.Front.Slots v.env v.current p ∧ SHA.Hmac.Serialize.Space v.env v.current p ∧
    SHA.Copy.Access v.env v.current (p + 40#64) (p + 136#64) 32 ∧
    Holds v (.window (p + 8#64) 32) ∧ Holds v (.window (p + 72#64) 64) ∧
    Holds v (.window (p + 136#64) 64) := by
  let s := v.current.regs.SP_EL0
  have b : ByteBudget v.env v.current (s - 608#64) 608 := f.2
  have h := b.slice 19 304 (by decide)
  have sub := b.slice 0 304 (by decide)
  rw [show s - 608#64 + BitVec.ofNat 64 (16*19) = s - 304#64 by bv_omega] at h
  rw [show s - 608#64 + BitVec.ofNat 64 (16*0) = s - 304#64 - 304#64 by bv_omega] at sub
  exact ⟨sub,macSaves h,digest h,copyAt h 40 136 32 (by decide) (by decide) (by decide),
    h.write 8 32 (by decide),h.write 72 64 (by decide),h.write 136 64 (by decide)⟩

theorem initSlotsAt (f : Holds v (.frame 848)) :
    let p := v.current.regs.SP_EL0 - 240#64
    SHA.Init.Front.Slots v.env v.current p ∧ Holds v (.window (p + 8#64) 32) ∧
    Holds v (.window (p + 47#64) 129) := by
  let s := v.current.regs.SP_EL0
  have b : ByteBudget v.env v.current (s - 848#64) 848 := f.2
  have h := b.slice 38 240 (by decide)
  rw [show s - 848#64 + BitVec.ofNat 64 (16*38) = s - 240#64 by bv_omega] at h
  refine ⟨⟨?_,?_,(h.write 192 8 (by decide)).1,aligned8 h 192 (by decide),h.normal,h.low⟩,
    h.write 8 32 (by decide),h.write 47 129 (by decide)⟩
  · intro _
    simpa using h.alignBits 0 (by decide)
  · intro j hj
    exact ⟨h.write j 16 (by omega),aligned8 h j (by omega)⟩

theorem nextSlotsAt (f : Holds v (.frame 704)) :
    let p := v.current.regs.SP_EL0 - 96#64
    SHA.Next.Slots v.env v.current p ∧ Holds v (.window (p + 15#64) 33) := by
  let s := v.current.regs.SP_EL0
  have b : ByteBudget v.env v.current (s - 704#64) 704 := f.2
  have h := b.slice 38 96 (by decide)
  rw [show s - 704#64 + BitVec.ofNat 64 (16*38) = s - 96#64 by bv_omega] at h
  refine ⟨⟨?_,?_,(h.write 64 8 (by decide)).1,aligned8 h 64 (by decide),h.normal,h.low⟩,
    h.write 15 33 (by decide)⟩
  · intro _
    simpa using h.alignBits 0 (by decide)
  · intro j hj
    exact ⟨h.write j 16 (by omega),aligned8 h j (by omega)⟩

variable (b : ByteBudget v.env v.entry base 4096)
include b

/-- The shared caller SP is 288 bytes below the top of the inner budget. -/
theorem drbg (sp : v.current.regs.SP_EL0 = base + 3808#64) :
    Holds v (.frame 848) ∧ Holds v (.frame 704) ∧
    Holds v (.window (base + 3948#64) 68) ∧
    Holds v (.window (base + 4012#64) 4) ∧ Holds v (.aligned (base + 4012#64) 4) := by
  refine ⟨v.frame b 185 848 sp (by decide),v.frame b 194 704 sp (by decide),
    v.window b 3948 68 (by decide),v.window b 4012 4 (by decide),by decide,?_⟩
  exact beq_iff_eq.mp (aligned4 b 4012 (by decide))

/-- The update message starts at Init SP+47 or Next SP+15. Each byte
is accessible but the first address fails a pair alignment requirement.
The output aliases the key on update and the message on generation. -/
theorem macChild (caller n : Nat)
    (shape : (caller = 240 ∧ (n = 97 ∨ n = 129)) ∨ (caller = 96 ∧ n = 33))
    (sp : v.current.regs.SP_EL0 = base + BitVec.ofNat 64 (3808 - caller)) :
    let msg := v.current.regs.SP_EL0 + BitVec.ofNat 64 (if caller = 240 then 47 else 15)
    Holds v (.frame 608) ∧ Holds v (.window msg n) ∧ ¬ Holds v (.aligned msg 8) ∧
    Holds v (.window (base + 3980#64) 32) ∧ Holds v (.window (base + 3948#64) 32) ∧
    (∀ (d i : Nat), (d = 3980 ∨ d = 3948) → i < 4 →
      let p := base + BitVec.ofNat 64 (d + 8 * i)
      Holds v (.window p 8) ∧ Holds v (.aligned p 4)) := by
  dsimp only
  refine ⟨?_,?_,?_,v.window b 3980 32 (by decide),v.window b 3948 32 (by decide),?_⟩
  · rcases shape with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact v.frame b 185 608 sp (by decide)
    · exact v.frame b 194 608 sp (by decide)
  · rw [sp,BitVec.add_assoc,← BitVec.ofNat_add]
    exact v.window b _ n (by split <;> omega)
  · intro wrong
    have a : base.toNat % 16 = 0 := beq_iff_eq.mp b.alignBot
    have bad := wrong.2
    rw [sp,BitVec.add_assoc,← BitVec.ofNat_add,BitVec.toNat_add,BitVec.toNat_ofNat] at bad
    split at bad <;> omega
  · intro d i hd hi
    exact ⟨v.window b _ 8 (by omega),by decide,
      beq_iff_eq.mp (aligned4 b (d+8 * i) (by omega))⟩

/-- HMAC passes a state at SP+8 and a block at SP+72, SP+136,
or within the Init message stream. The two stream blocks can begin
at odd addresses. The state stores require alignment to four bytes. -/
theorem shaChild (caller src : Nat) (sz : caller = 240 ∨ caller = 96)
    (sp : v.current.regs.SP_EL0 = base + BitVec.ofNat 64 (3504 - caller))
    (block : src = 3504 - caller + 72 ∨ src = 3504 - caller + 136 ∨
      (caller = 240 ∧ (src = 3615 ∨ src = 3679))) :
    Holds v (.frame 304) ∧ Holds v (.window (base + BitVec.ofNat 64 src) 64) ∧
    (∀ i : Nat, i < 4 →
      let p := v.current.regs.SP_EL0 + BitVec.ofNat 64 (8 + 8 * i)
      Holds v (.window p 8) ∧ Holds v (.aligned p 4)) := by
  refine ⟨?_,v.window b src 64 (by omega),?_⟩
  · rcases sz with rfl|rfl
    · exact v.frame b 185 304 sp (by decide)
    · exact v.frame b 194 304 sp (by decide)
  · intro i hi
    dsimp only
    rw [sp,BitVec.add_assoc,← BitVec.ofNat_add]
    exact ⟨v.window b _ 8 (by omega),by decide,
      beq_iff_eq.mp (aligned4 b (3504 - caller + (8 + 8 * i)) (by omega))⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.HashSite
end
