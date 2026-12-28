/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Anywhere
public import CertiFFI.Card.Entry.CallSafety.WorksWithRules
public import CertiFFI.Card.Entry.CallSafety.Constants
public import CertiFFI.Card.Entry.CallSafety.MemoryConstants
public import CertiFFI.Card.Entry.CallSafety.PlatformConstants
public import CertiFFI.Card.Entry.CallSafety.TransferOps

/-! Constants of the program file in a file that Linux loads at any address (ELF type DYN: shared library or PIE).
Provides `SmallWith` for the example call, `OutsideCode` from the file alone, `FileData` at entry and for a moved
example state, and step lemmas for `ADRP`, `ADRP + ADD`, `ADRP + offset`, and `ADR` when `base` is a page-aligned variable. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

namespace Claim.Memory

/-- What `check` puts in the place of `allowed` for `WorksWith` behind `Anywhere` when it asks for the example call.

The same call, moved, is an example for every load address at which neither the code nor a constant meets an area
of the caller, its stack or its return address. Each constant can meet each area, so the sizes count once per pair
(`k + 1`: `k` constants and the code; `m + 2`: `m` blocks and arrays, stack, return address). With `k ≤ 16`,
`m ≤ 64`, and the weighted sum at most `most = 2^23`, at most `2048 + 17 * 66 = 3,170` load addresses are ruled out;
Linux chooses from at least `2^18` with pages of 4,096 bytes. With pages of 65,536 bytes these are 1,250 of at least `2^14`.
This argument is not proved in Lean. -/
def SmallWith (data : List Constant) (f : Claim.Code) (blocks : List Block) (arrays : List ArrayArg)
    (allowed : State → Ins blocks → Rows arrays → Prop)
    (stack : State → Ins blocks → Rows arrays → Nat) : State → Ins blocks → Rows arrays → Prop :=
  fun s xs ys => allowed s xs ys ∧ data.length ≤ 16 ∧
    (data.length + 1) * (stack s xs ys + ((areas s blocks xs ++ arrayAreas s arrays ys).map (·.size)).sum) +
      (blocks.length + arrays.length + 2) * (4 * f.text.count + (data.map (·.bytes.length)).sum) ≤ most

/-- `OutsideCode` for a single moved function at distance `address`, proved from the file alone via `outside_moved`. -/
theorem outsideCode_moved {base : BitVec 64} {data : List Constant} {f : Claim.Code} {address : Nat}
    (sound : constantsSound data = true) (low : base.toNat < 2^54)
    (at_ : f.pc = base + BitVec.ofNat 64 address) (mov : Layout.movable address f.text = true)
    (ok : outsideInFile data [(address, f.text.count)] = true) :
    OutsideCode base data [f] := by
  refine outside_moved sound low ?_ ok
  intro g hg
  simp only [List.mem_singleton] at hg
  rw [hg]
  obtain ⟨_, entry, _, room⟩ := of_decide_eq_true mov
  refine ⟨(address, f.text.count), List.mem_singleton_self _, ?_, rfl⟩
  have z : f.text.entry.toNat = 0 := by rw [entry]; rfl
  simp only [Layout.pc, at_, BitVec.toNat_add, BitVec.toNat_ofNat, z]
  omega

theorem mem_constantAreas {base : BitVec 64} {data : List Constant} {c : Constant} (hc : c ∈ data) :
    (⟨false, c.start base, c.bytes.length⟩ : Area) ∈ constantAreas base data :=
  List.mem_map.mpr ⟨c, hc, rfl⟩

/-- Alignment of a constant's runtime address follows from its file alignment when `base` is page-aligned. -/
theorem Constant.start_mod {base : BitVec 64} {c : Constant} {k : Nat}
    (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) (fine : c.fine = true)
    (hdvd : k ∣ 4096) (hmod : c.at_ % k = 0) :
    (c.start base).toNat % k = 0 := by
  rw [Constant.start_toNat fine low]
  have hb : k ∣ base.toNat := Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero page)
  have hc : k ∣ c.at_ := Nat.dvd_of_mod_eq_zero hmod
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hb hc)

theorem Constant.start_add_toNat {base : BitVec 64} {c : Constant} {o k : Nat}
    (low : base.toNat < 2^54) (fine : c.fine = true) (fit : o + k ≤ c.bytes.length) :
    (c.start base + BitVec.ofNat 64 o).toNat = base.toNat + c.at_ + o := by
  have st := Constant.start_toNat fine low
  simp only [Constant.fine, Bool.and_eq_true, decide_eq_true_eq] at fine
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, st]
  omega

/-- `SpanAt` for a read of `k` bytes at offset `o` inside a constant of `FileData`. -/
theorem FileData.span {s : State} {base : BitVec 64} {data : List Constant} {T : List Area}
    (file : FileData s base data) {c : Constant} (hc : c ∈ data)
    (hmem : (⟨false, c.start base, c.bytes.length⟩ : Area) ∈ T) {o k : Nat}
    (fit : o + k ≤ c.bytes.length) (aligned : (c.start base + BitVec.ofNat 64 o).toNat % k = 0) :
    SpanAt (InAreas T) (c.start base + BitVec.ofNat 64 o) k k := by
  have low := (file c hc).2.1
  have st : (c.start base).toNat ≤ base.toNat + c.at_ := by
    rw [Constant.start, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := Nat.mod_le (base.toNat + c.at_ % 2^64) (2^64)
    have := Nat.mod_le c.at_ (2^64)
    omega
  have sum : (c.start base + BitVec.ofNat 64 o).toNat = (c.start base).toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨by rw [sum]; omega, aligned, fun j hj => ?_⟩
  refine ⟨⟨false, c.start base, c.bytes.length⟩, hmem, o + j, by dsimp only; omega, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Both `SpanAt` and `ReadOK` for entry `i` of a `k`-byte table in `FileData` at a page-aligned `base`. -/
theorem FileData.at_entry {s : State} {base : BitVec 64} {data : List Constant} {T : List Area} {V : Bytes}
    (file : FileData s base data) {c : Constant} (hc : c ∈ data)
    (hmem : (⟨false, c.start base, c.bytes.length⟩ : Area) ∈ T)
    (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) (fine : c.fine = true)
    {k n i : Nat} (hdvd : k ∣ 4096) (hmod : c.at_ % k = 0) (size : c.bytes.length = k * n) (hi : i < n)
    (same : ∀ q, bytes (c.start base) c.bytes.length q → V q = memory s q) :
    SpanAt (InAreas T) (c.start base + BitVec.ofNat 64 (k * i)) k k ∧
    ReadOK s V (c.start base + BitVec.ofNat 64 (k * i)) k (c.word (k * i) k) := by
  have fit : k * i + k ≤ c.bytes.length := by rw [size, ← Nat.mul_succ]; exact Nat.mul_le_mul_left k hi
  have aligned : (c.start base + BitVec.ofNat 64 (k * i)).toNat % k = 0 := by
    rw [Constant.start_add_toNat low fine fit]
    have hb : k ∣ base.toNat := Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero page)
    have hc' : k ∣ c.at_ := Nat.dvd_of_mod_eq_zero hmod
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_add hb hc') (Nat.dvd_mul_right k i))
  exact ⟨file.span hc hmem fit aligned, file.entry hc size hi same⟩

/-! ## PC-relative address steps with a variable page-aligned `base` -/

theorem pc_moved {base : BitVec 64} {addr i : Nat} {t : Listing.Text} (entry : t.entry = 0) :
    Layout.pc (base + BitVec.ofNat 64 addr) t i = base + BitVec.ofNat 64 (addr + 4 * i) := by
  rw [Layout.pc, entry, show (0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem mask_shift (y : BitVec 64) : (0xfffffffffffff000#64 &&& y) = (y >>> 12) <<< 12 := by
  have lo : ∀ k : Fin 64, k.val < 12 → (0xfffffffffffff000#64)[k.val] = false := by decide
  have hi : ∀ k : Fin 64, 12 ≤ k.val → (0xfffffffffffff000#64)[k.val] = true := by decide
  ext j hj
  rw [BitVec.getElem_and, BitVec.getElem_shiftLeft]
  by_cases h : j < 12
  · simp [h, lo ⟨j, hj⟩ h]
  · have hm := hi ⟨j, hj⟩ (by dsimp; omega)
    simp only [h, hm, Bool.true_and, Bool.not_false, decide_false, BitVec.getElem_ushiftRight]
    rw [show 12 + (j - 12) = j by omega, BitVec.getLsbD_eq_getElem hj]

private theorem mask_add {base x : BitVec 64} (page : base.toNat % 4096 = 0) :
    ((0xfffffffffffff000#64 &&& (base + x)) ||| 0#64) = base + ((0xfffffffffffff000#64 &&& x) ||| 0#64) := by
  have mask (y : BitVec 64) : (0xfffffffffffff000#64 &&& y).toNat = y.toNat / 4096 * 4096 := by
    rw [mask_shift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by have := y.isLt; omega)
  rw [BitVec.or_zero, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  rw [mask, BitVec.toNat_add, BitVec.toNat_add, mask]
  have := base.isLt
  have := x.isLt
  omega

/-- `ADRP` in code that was moved by a multiple of 4096: the result moves by the same `base`. The right side speaks of the program file only. -/
theorem adrp_base {base : BitVec 64} (page : base.toNat % 4096 = 0) (g : Vector (BitVec 64) 31) (F : AddressRelative.Adrp.Fields) (pc : Nat) (sp : BitVec 64) :
    IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs (base + BitVec.ofNat 64 pc) g sp 0#4) =
      base + IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs (BitVec.ofNat 64 pc) (Vector.replicate 31 0#64) 0#64 0#4) := by
  change ((0xfffffffffffff000#64 &&& (base + BitVec.ofNat 64 pc)) ||| 0#64) + AddressRelative.displacement true (AddressRelative.Adrp.operands F) = _
  rw [mask_add page, BitVec.add_assoc]
  rfl

/-- `ADRP`: the register holds the address of the page. `file` is a statement about numbers: `by decide +kernel`. -/
theorem adrp_moved {base : BitVec 64} (page : base.toNat % 4096 = 0)
    (g : Vector (BitVec 64) 31) (F : AddressRelative.Adrp.Fields) (pc : Nat) (sp : BitVec 64) {destPage : Nat}
    (file : IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs (BitVec.ofNat 64 pc) (Vector.replicate 31 0#64) 0#64 0#4) =
      BitVec.ofNat 64 destPage) :
    IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs (base + BitVec.ofNat 64 pc) g sp 0#4) =
      base + BitVec.ofNat 64 destPage := by
  rw [adrp_base page, file]

/-- `ADD xD, xN, #low` behind `ADRP` with a variable `base`. -/
theorem add_moved {base : BitVec 64} {g : Vector (BitVec 64) 31} (pc sp : BitVec 64)
    (rd rn : BitVec 5) (low : BitVec 12) {destPage dist : Nat} (hn : rn.toNat < 31)
    (there : g[rn.toNat] = base + BitVec.ofNat 64 destPage)
    (file : BitVec.ofNat 64 destPage + low.setWidth 64 = BitVec.ofNat 64 dist) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1, rd, rn, low, 0⟩ (snapRegs pc g sp 0#4)).1 = base + BitVec.ofNat 64 dist := by
  rw [Transfer.addImm _ _ _ _ _ _ hn, there, BitVec.add_assoc, file]

/-- `ADRP + ADD` together when `base` is a variable multiple of 4096: the register holds `base + BitVec.ofNat 64 dist`. -/
theorem adrp_add_moved {base : BitVec 64} (page : base.toNat % 4096 = 0)
    (g : Vector (BitVec 64) 31) (F : AddressRelative.Adrp.Fields) (pc : Nat) (sp pc' sp' : BitVec 64)
    (rd rn : BitVec 5) (low : BitVec 12) {dist : Nat}
    (hr : rn = (AddressRelative.Adrp.operands F).Rd) (hn : rn.toNat < 31)
    (file : IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs (BitVec.ofNat 64 pc) (Vector.replicate 31 0#64) 0#64 0#4) +
      low.setWidth 64 = BitVec.ofNat 64 dist) :
    let g1 := g.setIfInBounds (AddressRelative.Adrp.operands F).Rd.toNat
      (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs (base + BitVec.ofNat 64 pc) g sp 0#4))
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1, rd, rn, low, 0⟩ (snapRegs pc' g1 sp' 0#4)).1 = base + BitVec.ofNat 64 dist := by
  intro g1
  rw [Transfer.addImm _ _ _ _ _ _ hn]
  have there : g1[rn.toNat] = _ := (by simp only [g1, hr, Vector.getElem_setIfInBounds_self] :
    g1[rn.toNat] = IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs (base + BitVec.ofNat 64 pc) g sp 0#4))
  rw [there, adrp_base page, BitVec.add_assoc, file]

/-- `ADRP` followed directly by a load with immediate offset `off` (e.g. `LDR [xN, #:lo12:tab]`). -/
theorem adrp_off_moved {base : BitVec 64} (page : base.toNat % 4096 = 0)
    (g : Vector (BitVec 64) 31) (F : AddressRelative.Adrp.Fields) (pc : Nat) (sp : BitVec 64) (off : Int) {dist : Nat}
    (file : IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs (BitVec.ofNat 64 pc) (Vector.replicate 31 0#64) 0#64 0#4) +
      BitVec.ofInt 64 off = BitVec.ofNat 64 dist) :
    IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs (base + BitVec.ofNat 64 pc) g sp 0#4) + BitVec.ofInt 64 off =
      base + BitVec.ofNat 64 dist := by
  rw [adrp_base page, BitVec.add_assoc, file]

/-- `ADR` with a variable `base`: the register holds `base + BitVec.ofNat 64 dist`. -/
theorem adr_moved {base : BitVec 64}
    (g : Vector (BitVec 64) 31) (F : AddressRelative.Adr.Fields) (pc : Nat) (sp : BitVec 64) {dist : Nat}
    (file : BitVec.ofNat 64 pc + AddressRelative.displacement false (AddressRelative.Adr.operands F) = BitVec.ofNat 64 dist) :
    IsaWitness.Release.Export.KitL1.addrRelU false (AddressRelative.Adr.operands F) (snapRegs (base + BitVec.ofNat 64 pc) g sp 0#4) =
      base + BitVec.ofNat 64 dist := by
  change (base + BitVec.ofNat 64 pc) + AddressRelative.displacement false (AddressRelative.Adr.operands F) = _
  rw [BitVec.add_assoc, file]

end Claim.Memory

namespace Platform.Linked
open Claim.Memory

/-- `FileData` in the example state at any load address `base` (e.g. `0x10000000#64`), checking page translations once per page. -/
theorem fileDataPages_at [d : SynCore.Input] (m : Mapping) (entry base : BitVec 64) (data : List Constant)
    (ro : d.writable = false) (sound : constantsSound data = true) (low : base.toNat < 2^54)
    (ok : (data.all fun c => m.readPagesOK (base.toNat + c.at_) c.bytes.length) = true)
    (same : ∀ c ∈ data, ∀ (j : Nat) (hj : j < c.bytes.length), d.pageByte (base.toNat + c.at_ + j) = c.bytes[j]) :
    FileData (state m entry) base data := by
  refine fileData_moved sound low fun c hc => ?_
  have fine : c.fine = true := by
    simp only [constantsSound, Bool.and_eq_true, List.all_eq_true] at sound
    exact sound.1 c hc
  have pages := List.all_eq_true.mp ok c hc
  have range := Mapping.rangeOK_of_readPagesOK pages
  have fit : base.toNat + c.at_ + c.bytes.length ≤ 2^48 := by
    simp only [Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at range
    exact range.1.2
  have there := tableInputAt (d := d) m entry (base.toNat + c.at_) 1 c.bytes.length 1 ro (by rwa [Nat.one_mul]) (Nat.mod_one _)
  have eqBytes : tableValues d.pageByte (base.toNat + c.at_) 1 c.bytes.length = c.bytes := by
    unfold tableValues
    apply List.ext_getElem
    · simp
    intro i hi hi'
    rw [List.getElem_ofFn]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have one := Versions.pack_byte (fun j => d.pageByte (base.toNat + c.at_ + 1 * i + j)) (i := 0) (n := 1) (by decide)
    have h1 := congrArg (fun b => b.getLsbD k) (one.trans (by simpa only [Nat.one_mul, Nat.add_zero] using same c hc i hi'))
    simpa [BitVec.getLsbD_extractLsb', show k < 8 by omega] using h1
  rw [eqBytes] at there
  have place : c.start base = BitVec.ofNat 64 (base.toNat + c.at_) := by
    apply BitVec.eq_of_toNat_eq
    rw [Constant.start_toNat fine low, BitVec.toNat_ofNat]
    omega
  rw [place]
  have near (j : Nat) (hj : j < c.bytes.length) :
      ReadOK (state m entry) (Claim.memory (state m entry)) (BitVec.ofNat 64 (base.toNat + c.at_) + BitVec.ofNat 64 j) 1 c.bytes[j] := by
    have r := there.read j hj
    rwa [Table.addr, Nat.one_mul] at r
  refine ⟨⟨⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩, fun i hi => ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simpa using (near j hj).normal 0 (by decide)
  · have b := (near j hj).bytes 0 (by decide)
    rw [BitVec.add_zero] at b
    exact Option.isSome_iff_exists.mpr ⟨_, b⟩
  · rw [List.getElem?_eq_getElem hi]
    exact (there.read i hi).bytes

end Platform.Linked
end CertiFFI.Card.Entry.CallSafety
end
