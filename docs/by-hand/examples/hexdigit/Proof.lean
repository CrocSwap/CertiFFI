module
public import OpenDoor.hexdigit
public import OpenDoor.hexdigit.Paths
public import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.MemoryValues

/-! `hexdigit` in a shared library loaded at any page-aligned address below 2^54.
Returns `hextab[x & 15]` from the 16-byte constant table `hextab` in the program file. -/
@[expose] public noncomputable section
namespace OpenDoor.hexdigit
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg arg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.hexdigit

/-! ## 1. The claim: constant table and model -/

/-- `hextab` in the program file: `"0123456789abcdef"` at distance 0x530. `check` compares these bytes with the file. -/
def hextab_ : Constant := ⟨0x530, [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]⟩
/-- Byte `i` of `hextab`. -/
def hextab (i : Nat) : BitVec 8 := hextab_.word i 1

/-- The model: `hextab[x & 15]` zero-extended to 32 bits. -/
def model (x : BitVec 32) : BitVec 32 := (hextab (x &&& 15#32).toNat).setWidth 32

def value : State → Ins [] → Rows [] → (.bits 0 0 32 : Answer).Value × Outs [] × Results [] :=
  fun s _ _ => (model (Claim.arg 32 s 0), (), ())

/-! ## 2. From instructions to registers -/

private theorem mask15 :
    ((LogicalImm.masks (⟨1, 1, 0, 3, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 = 15#64 := by
  apply BitVec.eq_of_toNat_eq; decide +kernel

private theorem and15_toNat (x : BitVec 32) : (x &&& 15#32).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (15#32).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem and15_eq (x : BitVec 64) :
    (x &&& 15#64) = BitVec.ofNat 64 ((x.setWidth 32 &&& 15#32).toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat, and15_toNat, BitVec.toNat_setWidth]
  omega

/-- File-offset arithmetic for `adrp x1; add x1, x1, #0x530` (independent of `base`). -/
private theorem adrp_hex_file :
    KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨0, 0, 1⟩) (snapRegs (BitVec.ofNat 64 (0x500 + 4 * 1)) (Vector.replicate 31 0#64) 0#64 0#4) +
      (1328#12).setWidth 64 = BitVec.ofNat 64 0x530 := by
  decide +kernel

/-- After instructions 1 and 2, `x1` holds `base + 0x530 = hextab_.start base`. -/
private theorem reg1_after2 {base : BitVec 64} (page : base.toNat % 4096 = 0) (t : StateSnap) :
    (path0.after2 (image base) t).g[1] = hextab_.start base := by
  simp only [path0.after2, Vector.getElem_setIfInBounds_self]
  have hpc : site (image base) 1 = base + BitVec.ofNat 64 (0x500 + 4 * 1) :=
    pc_moved (addr := 0x500) (i := 1) (t := Steps.hexdigit.listing) rfl
  simp only [path0.after1, hpc]
  exact adrp_add_moved page (path0.after0 (image base) t).g ⟨0, 0, 1⟩ (0x500 + 4 * 1)
    (path0.after0 (image base) t).sp (site (image base) 2) (path0.after0 (image base) t).sp
    1#5 1#5 1328#12 rfl (by decide) adrp_hex_file

/-- Instruction 0 masks `x0` with 15; instructions 1 and 2 leave `x0` alone. -/
private theorem reg0_after2 (img : Image) (t : StateSnap) :
    (path0.after2 img t).g[0] = BitVec.ofNat 64 ((t.g[0].setWidth 32 &&& 15#32).toNat) := by
  simp only [path0.after2, path0.after1, path0.after0, AddressRelative.Adrp.operands]
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  change (KitL1.logicalImmG .LogicalOp_AND 0#5
    ((LogicalImm.masks (⟨1, 1, 0, 3, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 t.g) = _
  rw [mask15]
  exact and15_eq t.g[0]

/-- Effective address of `ldrb w0, [x0, x1]`. -/
private theorem addr3 {base : BitVec 64} (page : base.toNat % 4096 = 0) (t : StateSnap) :
    baseOf (path0.after2 (image base) t).g (path0.after2 (image base) t).sp 0 +
      KitL1.rd64G 1 (path0.after2 (image base) t).g =
    hextab_.start base + BitVec.ofNat 64 (1 * (t.g[0].setWidth 32 &&& 15#32).toNat) := by
  change (path0.after2 (image base) t).g[0] + (path0.after2 (image base) t).g[1] = _
  rw [reg0_after2, reg1_after2 page, BitVec.add_comm, Nat.one_mul]

/-- Result in `w0` after `ldrb w0, [x0, x1]`. -/
private theorem answer (img : Image) (t : StateSnap) (d3 : BitVec 8) :
    Claim.reg 32 (path0.out img t d3).g 0 = d3.setWidth 32 := by
  have h0 : (path0.out img t d3).g[0] = d3.setWidth 64 := by
    simp only [path0.out, path0.after3, Vector.getElem_setIfInBounds_self]
    exact Transfer.loadW d3 (by decide)
  rw [reg_low _ 0 (by decide) (by decide), h0, low32]; bv_omega

/-- Only `x0` and `x1` are written; `x2` to `x30` stay as on entry. -/
private theorem others (img : Image) (t : StateSnap) (d3 : BitVec 8)
    (j : Nat) (hj : j < 31) (ge2 : 2 ≤ j) :
    (path0.out img t d3).g[j] = t.g[j] := by
  simp only [path0.out, path0.after3, path0.after2, path0.after1, path0.after0, AddressRelative.Adrp.operands,
    show BitVec.toNat (1 : BitVec 5) = 1 from rfl]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

/-! ## 3. The theorem for every load address -/

theorem result : Claim.Anywhere fun base =>
    Claim.Memory.WorksWith [] base [hextab_] (code base) [] [] [] [] [] false 2 (.bits 0 0 32) []
      (fun _ _ _ => True) (fun _ _ _ => 0) (some fun _ _ _ => 5) value := by
  intro base page small plan E s l good det start _ file _ _ _ _ _ _
  dsimp only
  intro _ _ low lr
  let all : List Area := ⟨true, below s 0, 0⟩ :: (areas s [] () ++ arrayAreas s [] () ++ constantAreas base [hextab_])
  let t := initial s
  have memTab : (⟨false, hextab_.start base, hextab_.bytes.length⟩ : Area) ∈ all :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (mem_constantAreas (List.mem_cons_self ..)))
  have harg0 : Claim.arg 32 s 0 = t.g[0].setWidth 32 := arg_low s 0 (by decide) (by decide)
  have hlt : (t.g[0].setWidth 32 &&& 15#32).toNat < 16 := by rw [and15_toNat]; omega
  -- `FileData.at_entry` gives both `SpanAt` and `ReadOK` at `hextab_.start base + idx`.
  have acc3 := file.at_entry (List.mem_cons_self ..) memTab page small (by decide +kernel)
    (k := 1) (n := 16) (i := (t.g[0].setWidth 32 &&& 15#32).toNat) (by decide) (by decide) rfl hlt (fun _ _ => rfl)
  have haddr3 := addr3 page t
  have span3 : SpanAt (InAreas all)
      (baseOf (path0.after2 (image base) t).g (path0.after2 (image base) t).sp 0 +
        KitL1.rd64G 1 (path0.after2 (image base) t).g) 1 1 := by
    rw [haddr3]; exact acc3.1
  have perm3 : ReadOK s (path0.after2 (image base) t).V
      (baseOf (path0.after2 (image base) t).g (path0.after2 (image base) t).sp 0 +
        KitL1.rd64G 1 (path0.after2 (image base) t).g) 1 (hextab (t.g[0].setWidth 32 &&& 15#32).toNat) := by
    change ReadOK s (memory s) _ 1 _
    rw [haddr3]
    simpa only [hextab, Nat.one_mul] using acc3.2
  obtain ⟨u, path, here, snap, log⟩ :=
    path0.body (img := image base) l good det s (InAreas all) t (hextab (t.g[0].setWidth 32 &&& 15#32).toNat)
      span3 perm3 s start (startSnap s)
  refine Finish.atRet l good det (show Layout.retOK Steps.hexdigit.listing 4 = true by decide +kernel)
    path here snap log low lr (others (image base) t _ 30 (by decide) (by decide)) ?_ rfl
  intro dst last
  refine ⟨(path0.out (image base) t (hextab (t.g[0].setWidth 32 &&& 15#32).toNat)).g, memory s, last, ?_, ?_, ?_, ?_, trivial, trivial⟩
  · intro r hr h2
    exact others (image base) t _ r hr h2
  · rw [Answer.Holds, slice_reg _ 0 32 (.inr (.inl rfl))]
    simpa only [value, model, harg0] using answer (image base) t (hextab (t.g[0].setWidth 32 &&& 15#32).toNat)
  · intro _ h; exact nomatch h
  · intro _ _; rfl

end OpenDoor.hexdigit
end
