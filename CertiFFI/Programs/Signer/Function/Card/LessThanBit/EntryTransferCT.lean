/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferTables
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferLayout
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope

open IsaWitness.Release.Export.SvebAbiView (abiView abiView_exec abiView_pc)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open OSWitness.Contract OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK secK regsK)
set_option autoImplicit false
set_option maxRecDepth 30000

/-- The two model starts used for CT0 have distinct object addresses. -/
theorem ct_system (k : Bool) : CardEntryS 0x80#64 0#64 0x40#64 (stK k) := by
  have reset := CT0WF.seeReset_stK k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reset]; exact CT0WF.readDescDisjoint_stK k
  · rw [reset]; exact fun i h _ => (CT0Entry.limbRead k 0 (.inl rfl) i h).2
  · rw [reset]; exact fun i h _ => (CT0Entry.limbRead k 0x40 (.inr rfl) i h).2
  · rw [reset]; exact CT0Entry.fetchBacked_stK k
  · rw [reset]
    exact ⟨(CT0Run.ldpEnv_stK k).1, by cases k <;> decide +kernel, by cases k <;> decide +kernel⟩
  · rw [reset]; exact CT0WF.chip k
  · rw [reset]; exact CT0WF.maintained k
  · rw [reset]; exact CT0WF.entryRun k
  · rw [reset]; exact CT0WF.cfgScope k
  · rw [reset]; exact CT0WF.emu k
  · rw [reset]; exact CT0WF.userP k
  · rw [reset]; exact CT0WF.cfg0_stK k
  · cases k <;> decide +kernel
  · cases k <;> decide +kernel
  · cases k <;> decide +kernel
  · cases k <;> decide +kernel
  · exact (CT0Run.ldpEnv_stK k).2.2

open IsaWitness.Std.UserView.Abi
open CertiFFI.Card.Rules.Release.Export.SvebAbiView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open LtbCt0Witness (secByte)
open CT0Entry (limbA limbB)
set_option maxHeartbeats 2000000

private theorem va (m i : Nat) :
    addr (BitVec.ofNat 64 m) i = BitVec.ofNat 64 (m + i) := by
  unfold addr
  apply BitVec.eq_of_toNat_eq
  simp [Nat.add_mod]

private def bytes (k : Bool) (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (secByte k m).toNat + 256 * bytes k (m + 1) n

private theorem read_bytes (k : Bool) : ∀ (n m : Nat), m + n ≤ 0x180 →
    readLE (abiView (stK k)) (BitVec.ofNat 64 m) n = some (bytes k m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := read_bytes k n (m + 1) (by omega)
    have byte : (abiView (stK k)).mem (BitVec.ofNat 64 m) = some (secByte k m) :=
      CT0WF.readByte_stK k m (by omega)
    simp [readLE, byte, va, ih, bytes]

private theorem objects (k : Bool) (m : Nat) (hm : m = 0 ∨ m = 0x40) (i : Nat) (hi : i < 4) :
    read64 (abiView (stK k)) (addr (BitVec.ofNat 64 m) (8 + 8 * i)) =
      some ([(if m = 0 then limbA k else limbB k), 0#64, 0#64, 0#64].getD i 0) := by
  unfold read64
  rw [va, read_bytes k 8 _ (by omega)]
  rcases hm with rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    cases k <;> decide +kernel

private theorem page :
    (List.range 140).all (fun i => LtbWitness.pageByte (0x80 + i) == codeBytes.getD i 0) = true :=
  by decide +kernel

/-- The entry clauses use the actual code and all four limbs of each object. -/
theorem ct_user (k : Bool) :
    CardEntryU (limbA k) 0 0 0 (limbB k) 0 0 0 0x80#64 0#64 0x40#64
      regsK.gpr[30] 0x80#64 imgW (userSide (stK k)) := by
  have el : (stK k).regs.PSTATE.EL = 0#2 := (CT0WF.entryRun k).el0
  have view := CertiFFI.Card.OS.Standard.abiView_userSide (stK k) el
  constructor
  · rw [view, abiView_pc _ el]; exact CT0WF.pc
  · rw [view]; exact CT0WF.x0
  · rw [view]; exact CT0WF.x1
  · rw [view]; rfl
  · decide +kernel
  · exact CT0Run.x30_out k
  · exact CT0Run.x30_low k
  · rw [view]
    refine ⟨rfl, fun i hi => ?_⟩
    have bound : i < 140 := hi
    have loc : addr (imgW.start 0x80#64) i = BitVec.ofNat 64 (0x80 + i) := by
      show addr (addr (BitVec.ofNat 64 0x80) 0) i = _
      rw [va, va]
    rw [loc]
    obtain ⟨r, f⟩ := CT0WF.codeByte_stK k (0x80 + i) (by omega) (by omega)
    refine ⟨?_, by rw [abiView_exec]; exact f⟩
    have eq := beq_iff_eq.mp (List.all_eq_true.mp page i (List.mem_range.mpr bound))
    rw [eq] at r
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < codeBytes.length from hi)] at r
    exact r
  · rfl
  · rfl
  · rw [view]; exact objects k 0 (.inl rfl)
  · rw [view]; exact objects k 0x40 (.inr rfl)
  · decide
  · decide
  · decide
  · decide
  · cases k <;> decide +kernel
  · cases k <;> decide +kernel

open IsaWitness.Std.Translate

/-- Every operand byte is actually read at a known physical address. In
particular removing a single one from the secret set invalidates LimbPAs. -/
theorem necessary_byte (k : Bool) (o : Nat) (ho : o = 0 ∨ o = 0x40)
    (i : Nat) (hi : i < 32) {sec : Nat → Prop}
    (limbs : LimbPAs (BitVec.ofNat 64 o) sec (stK k)) :
    sec (0x20000 + (o + 8 + i)) := by
  obtain ⟨ok, _, classified⟩ := limbs i hi
  rw [CT0Entry.va_eq] at ok classified
  unfold el0ReadByte? at ok
  cases hc : cfgAt (stK k) (BitVec.ofNat 64 (o + 8 + i)) with
  | none => simp [hc] at ok
  | some c =>
    cases hr : okResult (translate c (memOf (stK k)) ⟨false, true, false, true⟩
        (BitVec.ofNat 64 (o + 8 + i))) with
    | none => simp [hc, hr] at ok
    | some pair =>
      obtain ⟨pa, u⟩ := pair
      have eq := LtbCt0Witness.readPA_stK k _ (by omega) c hc pa u hr
      subst pa
      exact classified c hc _ u hr

theorem missing_byte (k : Bool) (o : Nat) (ho : o = 0 ∨ o = 0x40)
    (i : Nat) (hi : i < 32) :
    LimbPAs (BitVec.ofNat 64 o) secK (stK k) ∧
    ¬ LimbPAs (BitVec.ofNat 64 o) (fun p => secK p ∧ p ≠ 0x20000 + (o + 8 + i)) (stK k) :=
  ⟨CT0Entry.limbPAs_stK k o ho, fun h => (necessary_byte k o ho i hi h).2 rfl⟩

/-- The secret set is exactly the operand read PAs on both sides. -/
theorem exact_sec (k : Bool) : operandPAs (stK k) 0#64 0x40#64 = secK := by
  funext q
  apply propext
  have a := CT0Entry.limbPAs_stK k 0 (.inl rfl)
  have b := CT0Entry.limbPAs_stK k 0x40 (.inr rfl)
  refine ⟨operand_subset a b q, ?_⟩
  have covered (o : Nat) (ho : o = 0 ∨ o = 0x40) (i : Nat) (hi : i < 32) :
      operandPAs (stK k) 0#64 0x40#64 (0x20000 + (o + 8 + i)) := by
    apply necessary_byte k o ho i hi
    intro j hj
    obtain ⟨ok, leaf, _⟩ := CT0Entry.limbPAs_stK k o ho j hj
    exact ⟨ok, leaf, operand_read (by rcases ho with rfl | rfl <;> simp) j hj⟩
  intro h
  unfold secK at h
  rcases h with h | h
  · have p := covered 0 (.inl rfl) (q - 0x20008) (by omega)
    rwa [show 0x20000 + (0 + 8 + (q - 0x20008)) = q by omega] at p
  · have p := covered 0x40 (.inr rfl) (q - 0x20048) (by omega)
    rwa [show 0x20000 + (0x40 + 8 + (q - 0x20048)) = q by omega] at p

/-- Moving just the first operand base to 0x78 makes its first limb
overlap the first fetched word. This tests the PA predicate alone. -/
theorem code_collision (k : Bool) :
    CodePAs 0x80#64 (operandPAs (stK k) 0#64 0x40#64) (stK k) ∧
    ¬ CodePAs 0x80#64 (operandPAs (stK k) 0x78#64 0x40#64) (stK k) := by
  refine ⟨by rw [exact_sec]; exact CT0Run.codePAs_stK k, fun h => ?_⟩
  apply (CT0Run.codePAs_iff k _).mp h 0 (by decide)
  refine ⟨0x78#64, .inl rfl, 0, by decide, ?_⟩
  change el0ReadPA? (stK k) (BitVec.ofNat 64 0x80) = some (0x20000 + 0x80)
  have ok := (CT0WF.codeByte_stK k 0x80 (by decide) (by decide)).1
  cases hc : cfgAt (stK k) (BitVec.ofNat 64 0x80) with
  | none => simp [el0ReadByte?, hc] at ok
  | some c =>
    cases hr : okResult (translate c (memOf (stK k)) ⟨false, true, false, true⟩
        (BitVec.ofNat 64 0x80)) with
    | none => simp [el0ReadByte?, hc, hr] at ok
    | some pair =>
      obtain ⟨q, u⟩ := pair
      have eq := LtbCt0Witness.readPA_stK k 0x80 (by decide) c hc q u hr
      simp [el0ReadPA?, hc, hr, eq]

open IsaWitness.Release.TwoRun
open LtbCt0Witness (stF)
open LtbWitness (stC byteC)

private theorem table_read :
    (match cfgAt stC 0x80#64 with
      | none => false
      | some c => !(translate c byteC ⟨true, false, false, true⟩ 0x80#64).reads.isEmpty) =
    true := by decide +kernel

/-- The exact set works, but enlarging it by even the final byte of a
descriptor read during the first fetch breaks TablesPublic. -/
theorem table_collision (k : Bool) :
    TablesPublic (fun p => ¬ secK p) (stF k) ∧
    ∃ q, ¬ secK q ∧ ¬ TablesPublic (fun p => ¬ (secK p ∨ p = q)) (stF k) := by
  have ok : TablesPublic (fun p => ¬ secK p) (stF k) := by
    rw [← exact_sec k]
    exact operand_tables (ct_system k)
  refine ⟨ok, ?_⟩
  have first := table_read
  cases hc : cfgAt stC 0x80#64 with
  | none => simp [hc] at first
  | some c =>
    have cfg : cfgAt (stF k) 0x80#64 = some c := (LtbCt0Witness.cfgAt_fetch k _).trans hc
    cases hr : (translate c byteC ⟨true, false, false, true⟩ 0x80#64).reads with
    | nil => simp [hc, hr] at first
    | cons a rest =>
      have rd : a ∈ (translate c (memOf (stF k)) ⟨true, false, false, true⟩ 0x80#64).reads := by
        rw [LtbCt0Witness.translate_fetch k _ _ hc, CT0WF.ltbMem, hr]
        exact List.mem_cons_self
      exact ⟨a + 7, ok _ _ _ cfg a rd 7 (by decide),
        fun h => h _ _ _ cfg a rd 7 (by decide) (.inr rfl)⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
