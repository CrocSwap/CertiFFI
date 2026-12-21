/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Sha

/-! D2907. Width-32 arithmetic for the SHA postconditions. The Boolean
identities and additions below are equalities on arbitrary inputs. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Sha
set_option autoImplicit false

theorem choose_bits (x y z : UInt32) :
    ((z.toBitVec &&& ~~~x.toBitVec) ||| (y.toBitVec &&& x.toBitVec)) =
      (choose x y z).toBitVec := by
  unfold choose
  ext i hi
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_xor]
  cases x.toBitVec[i] <;> simp

theorem majority_bits (x y z : UInt32) :
    ((x.toBitVec &&& (y.toBitVec ^^^ z.toBitVec)) ^^^ (y.toBitVec &&& z.toBitVec)) =
      (majority x y z).toBitVec := by
  unfold majority
  ext i hi
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getElem_and, BitVec.getElem_xor]
  cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> cases z.toBitVec[i] <;> rfl

def low0 (x : BitVec 32) := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
def low1 (x : BitVec 32) := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)
def high0 (x : BitVec 32) := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def high1 (x : BitVec 32) := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- The doubled word extraction in a 32-bit EXTR with identical sources. -/
theorem extract_rotate (x : BitVec 32) (n : Nat) (hn : n < 32) :
    (x ++ x).extractLsb' n 32 = x.rotateRight n := by
  ext i hi
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (by omega),
    BitVec.getElem_append, BitVec.getElem_rotateRight]
  have hm := Nat.mod_eq_of_lt hn
  split <;> split <;> first | rfl | omega | congr 1 <;> omega

theorem low0_bits (x : UInt32) : low0 x.toBitVec = (sigma0 x).toBitVec := by rfl
theorem low1_bits (x : UInt32) : low1 x.toBitVec = (sigma1 x).toBitVec := by rfl
theorem high0_bits (x : UInt32) : high0 x.toBitVec = (sum0 x).toBitVec := by rfl
theorem high1_bits (x : UInt32) : high1 x.toBitVec = (sum1 x).toBitVec := by rfl

def expandWord (a b c d : BitVec 32) :=
  low0 b + (a + c) + low1 d

theorem expand_bits (a b c d : UInt32) :
    expandWord a.toBitVec b.toBitVec c.toBitVec d.toBitVec = (extend a b c d).toBitVec := by
  rw [expandWord, low0_bits, low1_bits, ← extend_left]
  simp only [UInt32.toBitVec_add]
  rw [← BitVec.add_assoc, BitVec.add_comm (sigma0 b).toBitVec]

def mix1 (e f g h k w : BitVec 32) :=
  h + ((g &&& ~~~e) ||| (f &&& e)) + k + w + high1 e

def mix2 (a b c : BitVec 32) :=
  high0 a + ((a &&& (b ^^^ c)) ^^^ (b &&& c))

/-- Only the first and fifth words are newly computed. The six other
words are forwarded unchanged. -/
theorem round_bits (s : Sha256State) (k w : UInt32) :
    let t := mix1 s.h4.toBitVec s.h5.toBitVec s.h6.toBitVec s.h7.toBitVec k.toBitVec w.toBitVec
    let u := mix2 s.h0.toBitVec s.h1.toBitVec s.h2.toBitVec
    u + t = (round s k w).h0.toBitVec ∧ t + s.h3.toBitVec = (round s k w).h4.toBitVec := by
  simp only [mix1, mix2, choose_bits, majority_bits, high1_bits, high0_bits,
    round, UInt32.toBitVec_add]
  constructor <;> ac_rfl

theorem expand_schedule (b : Bytes 64) (n : Nat) (hn : n < 48) :
    let w := schedule b 48
    expandWord w[n].toBitVec w[n+1].toBitVec w[n+9].toBitVec w[n+14].toBitVec =
      w[n+16].toBitVec := by
  dsimp only
  have h := schedule_recurrence b n hn
  dsimp only at h
  rw [expand_bits, h, extend_left]

def fromBE (a b c d : BitVec 8) : BitVec 32 :=
  (a.zeroExtend 32 <<< 24) ||| (b.zeroExtend 32 <<< 16) ||| (c.zeroExtend 32 <<< 8) |||
    d.zeroExtend 32

theorem fromBE_append (a b c d : BitVec 8) :
    fromBE a b c d = ((a ++ b) ++ c) ++ d := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_append]
  simp only [fromBE, BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, Nat.sub_sub]
  by_cases h8 : i < 8
  · simp [h8, hi, show i < 16 by omega, show i < 24 by omega]
  by_cases h16 : i < 16
  · simp [h8, h16, hi, show i < 24 by omega, show i - 8 < 8 by omega,
      BitVec.getLsbD_of_ge d i (by omega)]
    omega
  by_cases h24 : i < 24
  · simp [h8, h16, h24, hi, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega,
      BitVec.getLsbD_of_ge d i (by omega), BitVec.getLsbD_of_ge c (i-8) (by omega)]
    omega
  · simp [h8, h16, h24, hi, show ¬ i - 16 < 8 by omega,
      BitVec.getLsbD_of_ge d i (by omega), BitVec.getLsbD_of_ge c (i-8) (by omega),
      BitVec.getLsbD_of_ge b (i-16) (by omega), show i - 24 < 32 by omega]
    intro _
    omega

theorem readBE_bits (b : Bytes 64) (i : Fin 16) :
    let j := 4 * i.val
    have _h := b.property
    fromBE (b.val[j]'(by omega)).toBitVec (b.val[j+1]'(by omega)).toBitVec
      (b.val[j+2]'(by omega)).toBitVec (b.val[j+3]'(by omega)).toBitVec =
    (schedule b 48)[i.val].toBitVec := by
  rw [schedule_first]
  rfl

theorem buffer_get {n : Nat} (f : Fin n → UInt8) (i : Fin n) :
    (buffer n f).val[i.val]'(by rw [(buffer n f).property]; exact i.isLt) = f i := by
  change (Array.ofFn f)[i.val]'(by simp) = _
  rw [Array.getElem_ofFn]

theorem toBytes_get (s : Sha256State) (i : Fin 32) :
    (toBytes s).val[i.val]'(by rw [(toBytes s).property]; exact i.isLt) =
      (stateWord s (i.val / 4) >>> (24 - 8 * (i.val % 4)).toUInt32).toUInt8 :=
  buffer_get _ i

end CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Sha
end
