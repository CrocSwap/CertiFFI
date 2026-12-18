module
public import TagDefs
public import QFrame
@[expose] public noncomputable section
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Standard
open CertiFFI.Programs.Signer.Runtime IsaWitness.Release.Export.LtbSealIrqWitness
namespace TagTest

theorem memFrame (x : VA) :
    u.mem x = if 352 ≤ x.toNat % 2^56 ∧ x.toNat % 2^56 < 356 then some 255#8
      else uNext.mem x := frame x

theorem rawZero : uNext.mem baseVA = some 0#8 := seqZero baseVA (by decide)
theorem aliasZero : uNext.mem aliasVA = some 0#8 := seqZero aliasVA (by decide)

theorem rawFull : u.mem baseVA = some 255#8 := by
  rw [memFrame, ite_eq_left (by decide)]

theorem aliasFull : u.mem aliasVA = some 255#8 := by
  rw [memFrame, ite_eq_left (by decide)]

theorem rawChanged : uNext.mem baseVA ≠ u.mem baseVA := by rw [rawZero, rawFull]; decide
theorem aliasChanged : uNext.mem aliasVA ≠ u.mem aliasVA := by rw [aliasZero, aliasFull]; decide

theorem confined (x : VA) (h : uNext.mem x ≠ u.mem x) :
    ∃ i : Nat, i < 4 ∧ (baseVA + BitVec.ofNat 64 i).toNat % 2^56 = x.toNat % 2^56 := by
  rw [memFrame] at h
  split at h
  · refine ⟨x.toNat % 2^56 - 352, by omega, ?_⟩
    unfold baseVA
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · exact False.elim (h rfl)

theorem same (x : VA) (hx : SignerFootprint recQ x) : uNext.mem x = u.mem x := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i, hi, hi'⟩ := confined x hn
  exact hx.2.1 ⟨_, hi', i, Nat.lt_trans hi (by decide), rfl⟩

private theorem onlyRegs (s : IsaWitness.Std.State) (m : Std.ExtHashMap Nat (BitVec 8)) :
    userRegs s = userRegs { s with mem := m } := rfl

theorem userRegsEq : uNext.regs = u.regs := onlyRegs stQ qPre.mem

theorem fixedKept (k : LinuxK) :
    ViewKept recQ.os (SignerFootprint recQ) k u k uNext := by
  refine ⟨userRegsEq, fun _ => rfl, fun x hx => ?_⟩
  unfold AddrSpaceSpec.content
  rw [same x hx]

private theorem below (a : VA) (i : Nat) (ha : a.toNat < 4096) (hi : i < 16384) :
    aliasVA ≠ a + BitVec.ofNat 64 i := by
  intro h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e
  change 0x0100000000000160 = _ at e
  omega

theorem aliasOld : OldFootprint recQ aliasVA := by
  refine ⟨by decide, fun ⟨i, hi, e⟩ => below recQ.vvar i (by decide) hi e, ?_⟩
  rintro ⟨b, hb, i, hi, e⟩
  have bound : b.base.toNat < 4096 ∧ b.len ≤ 16384 := by
    simp only [linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide
  exact below _ i bound.1 (Nat.lt_of_lt_of_le hi bound.2) e

theorem oldFails (k k' : LinuxK) :
    ¬ ViewKept recQ.os (OldFootprint recQ) k u k' uNext := by
  intro h
  have e := h.2.2 aliasVA aliasOld
  unfold AddrSpaceSpec.content at e
  rw [aliasZero, aliasFull] at e
  change some 0#8 = some 255#8 at e
  contradiction
private theorem wordAt (m : VA → Option (BitVec 8)) (x : VA) (b : BitVec 8)
    (h0 : m x = some b) (h1 : m (x + 1#64) = some b)
    (h2 : m (x + 1#64 + 1#64) = some b)
    (h3 : m (x + 1#64 + 1#64 + 1#64) = some b) :
    readLE m x 4 = some (b.toNat + 256 * (b.toNat + 256 * (b.toNat + 256 * b.toNat))) := by
  simp [readLE, h0, h1, h2, h3]

private theorem full (x : VA) (h : 352 ≤ x.toNat % 2^56 ∧ x.toNat % 2^56 < 356) :
    u.mem x = some 255#8 := by rw [memFrame, ite_eq_left h]

theorem before : readLE u.mem baseVA 4 = some 0xffffffff :=
  wordAt _ _ 255#8 rawFull (full _ (by decide)) (full _ (by decide)) (full _ (by decide))

theorem after : readLE uNext.mem baseVA 4 = some 0 :=
  wordAt _ _ 0#8 rawZero (seqZero _ (by decide)) (seqZero _ (by decide)) (seqZero _ (by decide))

theorem tailEq :
    readLE uNext.mem (baseVA + 4#64) 4 = readLE u.mem (baseVA + 4#64) 4 := by
  have tailByte (x : VA) (h : 356 ≤ x.toNat % 2^56) : u.mem x = uNext.mem x := by
    rw [memFrame, ite_eq_right (by omega)]
  simp only [readLE, tailByte (baseVA + 4#64) (by decide),
    tailByte (baseVA + 4#64 + 1#64) (by decide),
    tailByte (baseVA + 4#64 + 1#64 + 1#64) (by decide),
    tailByte (baseVA + 4#64 + 1#64 + 1#64 + 1#64) (by decide)]

theorem seqInc :
    readLE uNext.mem baseVA 4 = (readLE u.mem baseVA 4).map (fun s => (s+1) % 2^32) ∧
    readLE uNext.mem (baseVA + 4#64) 4 = readLE u.mem (baseVA + 4#64) 4 := by
  rw [before, after]
  exact ⟨by decide, tailEq⟩
