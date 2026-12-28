/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SignedCall

/-! Several functions of one file that Linux may load at any address: all of them move by the same distance. So calls between
them stay calls (`callOK_shift`), a called function still comes back (`returnsToSigned_shift`), and the functions still don't
overlap (`allFit_moved`, `loaded_planOf_moved`). For one function see Anywhere.lean. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SignedCall
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem bv64_add_left_cancel {base x y : BitVec 64} (h : base + x = base + y) : x = y := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add] at h'
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have hb := base.isLt
  omega

theorem bv64_bne_shift (base x y : BitVec 64) : ((base + x) != (base + y)) = (x != y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq]
  exact ⟨fun h e => h (congrArg (base + ·) e), fun h e => h (bv64_add_left_cancel e)⟩

theorem pc_shift (base addr : BitVec 64) (t : Listing.Text) (i : Nat) :
    Layout.pc (base + addr) t i = base + Layout.pc addr t i := by
  simp only [Layout.pc, BitVec.add_assoc]

theorem destination_shift {n : Nat} (base pc : BitVec 64) (imm : BitVec n) :
    Table.destination (base + pc) imm = base + Table.destination pc imm := by
  simp only [Table.destination, BitVec.add_assoc]

/-- `Layout.callOK` is invariant under shifting both caller and callee by the same `base`. -/
theorem callOK_shift (base addr : BitVec 64) (t : Listing.Text) (i : Nat) (target : BitVec 64) :
    Layout.callOK (base + addr) t i (base + target) = Layout.callOK addr t i target := by
  unfold Layout.callOK
  congr 1
  cases t.op i <;> try rfl
  rename_i imm
  dsimp only
  rw [pc_shift, destination_shift]
  exact decide_eq_decide.mpr ⟨bv64_add_left_cancel, fun h => congrArg (base + ·) h⟩

/-- `returnsToSigned` is invariant under shifting both callee and return site by the same `base`. -/
theorem returnsToSigned_shift (base off : BitVec 64) (text : Listing.Text) (w : Nat → Nat)
    (next : BitVec 64) :
    returnsToSigned ⟨base + off, text, w⟩ (base + next) =
      returnsToSigned ⟨off, text, w⟩ next := by
  unfold returnsToSigned
  congr 1
  funext i
  dsimp only
  rw [pc_shift, bv64_bne_shift]
  congr 1
  split
  · rw [BitVec.add_assoc, bv64_bne_shift]
  · rfl

/-- Exact start VA of a movable function shifted by `base`. -/
theorem startVA_moved {base : BitVec 64} {address : Nat} {t : Listing.Text}
    (ok : Layout.movable address t = true) (low : base.toNat < 2^54) :
    ((base + BitVec.ofNat 64 address) + t.entry).toNat = base.toNat + address := by
  obtain ⟨_, entry, _, room⟩ := of_decide_eq_true ok
  have h0 : t.entry.toNat = 0 := by rw [entry]; rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h0]
  omega

/-- Two functions in the file do not overlap. -/
def separatedFile (offset : Listing.Text → Nat) (a b : Listing.Text) : Bool :=
  decide (offset a + 4 * a.count ≤ offset b ∨ offset b + 4 * b.count ≤ offset a)

/-- Every function in `ts` is movable in the file and pairwise disjoint. -/
def fitsFile (offset : Listing.Text → Nat) : List Listing.Text → Bool
  | [] => true
  | t :: ts => Layout.movable (offset t) t && ts.all (separatedFile offset t) && fitsFile offset ts

theorem fitsFile_movable {offset : Listing.Text → Nat} :
    ∀ {ts : List Listing.Text}, fitsFile offset ts = true → ∀ t ∈ ts, Layout.movable (offset t) t = true
  | [], _, _, h => nomatch h
  | u :: us, ok, t, mem => by
    simp only [fitsFile, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ok.1.1
    · exact fitsFile_movable ok.2 t rest

/-- `Layout.fits` for any list of functions moved together by `base`. -/
theorem fits_moved_list {base : BitVec 64} {offset : Listing.Text → Nat} :
    ∀ {ts : List Listing.Text}, fitsFile offset ts = true →
      base.toNat % 4096 = 0 → base.toNat < 2^54 →
      Layout.fits (fun t => base + BitVec.ofNat 64 (offset t)) ts = true
  | [], _, _, _ => rfl
  | t :: ts, ok, page, low => by
    simp only [fitsFile, Bool.and_eq_true] at ok
    simp only [Layout.fits, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, fits_moved_list ok.2 page low⟩
    · have hst := startVA_moved ok.1.1 low
      obtain ⟨some, _, whole, room⟩ := of_decide_eq_true ok.1.1
      simp only [Layout.live, Layout.startVA, hst, decide_eq_true_eq]
      omega
    · refine List.all_eq_true.mpr fun u hu => ?_
      have ht := startVA_moved ok.1.1 low
      have huMov := fitsFile_movable ok.2 u hu
      have huSt := startVA_moved huMov low
      have hsep := of_decide_eq_true (List.all_eq_true.mp ok.1.2 u hu)
      simp only [Layout.separated, Layout.startVA, ht, huSt, decide_eq_true_eq]
      omega

/-- Generalization of `Layout.placed_moved` to any list of functions moved by `base`. -/
theorem placed_moved_list {E : Env} {base : BitVec 64}
    {offset : Listing.Text → Nat} {width : Listing.Text → Nat → Nat}
    {ts : List Listing.Text} {t : Listing.Text}
    (ok : fitsFile offset ts = true) (mem : t ∈ ts)
    (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (code : ∀ i < t.count, E.code (Layout.pc (base + BitVec.ofNat 64 (offset t)) t i) (t.words i))
    (rows : Layout.rowsOK t (width t) = true) :
    Layout.Placed (Layout.plan (fun u => base + BitVec.ofNat 64 (offset u)) width ts) E
      (base + BitVec.ofNat 64 (offset t)) t (width t) :=
  Layout.placed (fits_moved_list ok page low) mem code rows

/-- Direct two-function counterpart to `Layout.placed_moved`: loads two moved functions
into a single `Layout.plan`. -/
theorem placed_moved2 {E : Env} {base : BitVec 64}
    {offset : Listing.Text → Nat} {width : Listing.Text → Nat → Nat}
    {t1 t2 : Listing.Text}
    (ok : fitsFile offset [t1, t2] = true)
    (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (code1 : ∀ i < t1.count, E.code (Layout.pc (base + BitVec.ofNat 64 (offset t1)) t1 i) (t1.words i))
    (code2 : ∀ i < t2.count, E.code (Layout.pc (base + BitVec.ofNat 64 (offset t2)) t2 i) (t2.words i))
    (rows1 : Layout.rowsOK t1 (width t1) = true)
    (rows2 : Layout.rowsOK t2 (width t2) = true) :
    Claim.Loaded (Layout.plan (fun u => base + BitVec.ofNat 64 (offset u)) width [t1, t2]) E
      [⟨base + BitVec.ofNat 64 (offset t1), t1, width t1⟩,
       ⟨base + BitVec.ofNat 64 (offset t2), t2, width t2⟩] :=
  ⟨placed_moved_list ok (List.Mem.head _) page low code1 rows1,
   placed_moved_list ok (List.Mem.tail _ (List.Mem.head _)) page low code2 rows2⟩

/-- A function described by its file offset, text, and access alignment. -/
structure FileCode where
  offset : Nat
  text : Listing.Text
  width : Nat → Nat

def FileCode.atBase (base : BitVec 64) (fc : FileCode) : Claim.Code :=
  ⟨base + BitVec.ofNat 64 fc.offset, fc.text, fc.width⟩

def FileCode.apart (a b : FileCode) : Bool :=
  decide (a.offset + 4 * a.text.count ≤ b.offset ∨ b.offset + 4 * b.text.count ≤ a.offset)

def FileCode.allMovable : List FileCode → Bool
  | [] => true
  | f :: fs => Layout.movable f.offset f.text && fs.all (FileCode.apart f) && allMovable fs

theorem FileCode.allMovable_mem :
    ∀ {fcs : List FileCode}, FileCode.allMovable fcs = true →
      ∀ fc ∈ fcs, Layout.movable fc.offset fc.text = true
  | [], _, _, h => nomatch h
  | f :: fs, ok, fc, mem => by
    simp only [FileCode.allMovable, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ok.1.1
    · exact FileCode.allMovable_mem ok.2 fc rest

/-- `Claim.Memory.allFit` for any list of file functions shifted by `base`. -/
theorem allFit_moved {base : BitVec 64} :
    ∀ {fcs : List FileCode}, FileCode.allMovable fcs = true →
      base.toNat % 4096 = 0 → base.toNat < 2^54 →
      allFit (fcs.map (FileCode.atBase base)) = true
  | [], _, _, _ => rfl
  | f :: fs, ok, page, low => by
    simp only [FileCode.allMovable, Bool.and_eq_true] at ok
    simp only [List.map_cons, allFit, Bool.and_eq_true]
    refine ⟨⟨Layout.fits_moved ok.1.1 page low, ?_⟩, allFit_moved ok.2 page low⟩
    refine List.all_eq_true.mpr fun g hg => ?_
    obtain ⟨fc, hfc, rfl⟩ := List.mem_map.mp hg
    have hfSt := startVA_moved ok.1.1 low
    have hfcMov := FileCode.allMovable_mem ok.2 fc hfc
    have hfcSt := startVA_moved hfcMov low
    have hsep := of_decide_eq_true (List.all_eq_true.mp ok.1.2 fc hfc)
    simp only [codeApart, FileCode.atBase, hfSt, hfcSt, decide_eq_true_eq]
    omega

/-- `Claim.Loaded` using `Claim.planOf` for any list of moved functions (works even when
two functions share identical `Listing.Text`). -/
theorem loaded_planOf_moved {E : Env} {base : BitVec 64} :
    ∀ {fcs : List FileCode}, FileCode.allMovable fcs = true →
      base.toNat % 4096 = 0 → base.toNat < 2^54 →
      (∀ fc ∈ fcs,
        (∀ i < fc.text.count, E.code (Layout.pc (fc.atBase base).pc fc.text i) (fc.text.words i)) ∧
        Layout.rowsOK fc.text fc.width = true) →
      Claim.Loaded (Claim.planOf (fcs.map (FileCode.atBase base))) E (fcs.map (FileCode.atBase base))
  | [], _, _, _, _ => trivial
  | [f], ok, page, low, h => by
    simp only [FileCode.allMovable, Bool.and_eq_true] at ok
    have hf := h f (List.Mem.head _)
    exact Layout.placed_moved ok.1.1 page low hf.1 hf.2
  | f :: f' :: fs, ok, page, low, h => by
    have hFitAll := allFit_moved ok page low
    rw [FileCode.allMovable] at ok
    simp only [Bool.and_eq_true] at ok
    have hf := h f (List.Mem.head _)
    have hHead : Layout.Placed (Layout.plan (fun _ => (f.atBase base).pc) (fun _ => f.width) [f.text])
        E (f.atBase base).pc f.text f.width :=
      Layout.placed_moved ok.1.1 page low hf.1 hf.2
    have hTail : Claim.Loaded (Claim.planOf ((f' :: fs).map (FileCode.atBase base))) E
        ((f' :: fs).map (FileCode.atBase base)) :=
      loaded_planOf_moved (fcs := f' :: fs) ok.2 page low (fun fc m => h fc (List.Mem.tail _ m))
    have hFirst : Layout.Placed (Claim.planOf ((f :: f' :: fs).map (FileCode.atBase base))) E
        (f.atBase base).pc f.text f.width :=
      KnownCall.first hHead
    have hTailAll := loaded_iff.mp hTail
    have hRest : ∀ g ∈ (f' :: fs).map (FileCode.atBase base),
        Layout.Placed (Claim.planOf ((f :: f' :: fs).map (FileCode.atBase base))) E g.pc g.text g.width := by
      intro g hg
      have hFitF : Layout.fits (fun _ => (f.atBase base).pc) [f.text] = true :=
        Layout.fits_moved ok.1.1 page low
      have hFitG : Layout.fits (fun _ => g.pc) [g.text] = true :=
        allFit_mem hFitAll g (List.Mem.tail _ hg)
      simp only [List.map_cons, allFit, Bool.and_eq_true] at hFitAll
      have hApart : codeApart (f.atBase base) g = true :=
        List.all_eq_true.mp hFitAll.1.2 g hg
      exact KnownCall.later (hTailAll g hg) (plan_free hFitF hFitG hApart)
    exact loaded_iff.mpr fun g hg => by
      rcases List.mem_cons.mp hg with rfl | rest
      · exact hFirst
      · exact hRest g rest

end CertiFFI.Card.Entry.CallSafety.SignedCall
end
