/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Abi.Defs.Abi
/-!
# ABI vocabulary: laws (PHASE-C-ARCH §4, lane 3)

* `Preserved` is an equivalence (`refl`, `symm`, `trans`): the card post composes across calls.
* Frame: the byte reads, `ObjAt`, `Readable`/`ReadableLeaf` and `CodeAt` depend only on the views
  over their own range (`*_congr`). So a step that keeps memory and mappings (the card post), or
  that keeps them on the object range (the Join's environment steps), keeps them.
* Return: a PC inside the text is not the return address (`ne_ret_of_inText`); the entry is in
  the text when the function is nonempty (`start_inText`).
-/
@[expose] public section
namespace CertiFFI.Generic.Abi
set_option autoImplicit false

/-! ## AAPCS64 -/

theorem Preserved.refl (v : View) : Preserved v v :=
  ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Preserved.symm {v v' : View} (h : Preserved v v') : Preserved v' v :=
  ⟨fun i hi => (h.1 i hi).symm, h.2.1.symm, fun i hi => (h.2.2.1 i hi).symm, h.2.2.2.1.symm,
    h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

theorem Preserved.trans {v₁ v₂ v₃ : View} (h₁ : Preserved v₁ v₂) (h₂ : Preserved v₂ v₃) :
    Preserved v₁ v₃ :=
  ⟨fun i hi => (h₂.1 i hi).trans (h₁.1 i hi), h₂.2.1.trans h₁.2.1,
    fun i hi => (h₂.2.2.1 i hi).trans (h₁.2.2.1 i hi), h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.trans h₁.2.2.2.2.2⟩

/-- Registers equal on the preserved set give `Preserved` (memory is not read). -/
theorem Preserved.of_regs {v v' : View} (hg : ∀ i : Fin 31, 19 ≤ i.val → v'.gpr i = v.gpr i)
    (hsp : v'.sp = v.sp) (hv : ∀ i : Fin 32, 8 ≤ i.val → i.val ≤ 15 → v'.vlow i = v.vlow i)
    (hf : v'.fpcr = v.fpcr) (hd : v'.dit = v.dit) (hs : v'.ssbs = v.ssbs) : Preserved v v' :=
  ⟨fun i hi => hg ⟨i, by omega⟩ hi.1, hsp,
    fun i hi => by simp only [View.d, hv ⟨i, by omega⟩ hi.1 hi.2], hf, hd, hs⟩

/-! ## Frame: reads depend only on their range -/

theorem addr_succ (p : VA) (k : Nat) : addr (addr p 1) k = addr p (k + 1) := by
  simp only [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

theorem readLE_congr {v v' : View} : ∀ (p : VA) (n : Nat), MemAgree v v' p n →
    readLE v' p n = readLE v p n
  | _, 0, _ => rfl
  | p, n + 1, h => by
    have h0 : v'.mem p = v.mem p := by simpa [addr] using h 0 (by omega)
    have hr : readLE v' (addr p 1) n = readLE v (addr p 1) n :=
      readLE_congr (addr p 1) n fun k hk => by
        rw [addr_succ]; exact h (k + 1) (by omega)
    simp only [readLE, h0, hr]

theorem MemAgree.mono {v v' : View} {p : VA} {n : Nat} (h : MemAgree v v' p n) (q : Nat) (m : Nat)
    (hqm : q + m ≤ n) : MemAgree v v' (addr p q) m := fun k hk => by
  have : addr (addr p q) k = addr p (q + k) := by
    simp only [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [this]; exact h (q + k) (by omega)

theorem read64_congr {v v' : View} {p : VA} (h : MemAgree v v' p 8) : read64 v' p = read64 v p := by
  simp only [read64, readLE_congr p 8 h]

/-- An object stays where it is when the bytes of its range are unchanged. -/
theorem ObjAt.congr {v v' : View} {p : VA} {hdr : BitVec 64} {fields : List UInt64}
    (h : MemAgree v v' p (8 + 8 * fields.length)) (ho : ObjAt v p hdr fields) :
    ObjAt v' p hdr fields := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [read64_congr (h.mono 0 8 (by omega) |> fun h' => by simpa [addr] using h')]
    exact ho.1
  · rw [read64_congr (h.mono (8 + 8 * i) 8 (by omega))]
    exact ho.2 i hi

/-- Field `i` of an object, read as the 64-bit word at `p + 8 + 8 i`. -/
theorem ObjAt.field {v : View} {p : VA} {hdr : BitVec 64} {fields : List UInt64}
    (ho : ObjAt v p hdr fields) (i : Nat) (hi : i < fields.length) :
    read64 v (addr p (8 + 8 * i)) = some fields[i].toBitVec :=
  ho.2 i hi

theorem Readable.congr {v v' : View} {p : VA} {n : Nat} (hm : MemAgree v v' p n)
    (hr : ∀ k, k < n → v'.readable (addr p k) = v.readable (addr p k)) (h : Readable v p n) :
    Readable v' p n := fun k hk => by
  rw [hr k hk, hm k hk]; exact h k hk

theorem ReadableLeaf.congr {v v' : View} {p : VA} {n : Nat} (hm : MemAgree v v' p (8 + 8 * n))
    (hr : ∀ k, k < 8 + 8 * n → v'.readable (addr p k) = v.readable (addr p k))
    (h : ReadableLeaf v p n) : ReadableLeaf v' p n :=
  Readable.congr hm hr h

/-- The code stays in place, executable, when the text's bytes and execute permission are
unchanged. -/
theorem CodeAt.congr {v v' : View} {base : VA} {img : Image}
    (hm : MemAgree v v' (img.start base) img.code.length)
    (hx : ∀ k, k < img.code.length → v'.exec (addr (img.start base) k) =
      v.exec (addr (img.start base) k))
    (h : CodeAt v base img) : CodeAt v' base img := ⟨h.1, fun k hk => by
  rw [hm k hk, hx k hk]; exact h.2 k hk⟩

/-- With unchanged memory, read permission and execute permission, every read-side fact is kept. -/
theorem MemAgree.of_eq {v v' : View} (h : v'.mem = v.mem) (p : VA) (n : Nat) : MemAgree v v' p n :=
  fun k _ => by rw [h]

/-! ## Return -/

theorem ne_ret_of_inText {base ret va : VA} {img : Image} (hin : img.InText base va)
    (hr : RetOutside base img ret) : va ≠ ret := by
  rintro rfl; exact hr hin

theorem start_inText (base : VA) (img : Image) (h : 0 < img.len) : img.InText base (img.start base) :=
  ⟨0, h, by simp [addr]⟩

/-- At entry to a nonempty function, PC is not the return address. -/
theorem AtEntry.pc_ne_ret {v : View} {base ret : VA} {img : Image} (h : AtEntry v base img ret)
    (hl : 0 < img.len) : v.pc ≠ ret := by
  rw [h.1]; exact ne_ret_of_inText (start_inText base img hl) h.2.2

end CertiFFI.Generic.Abi
end
