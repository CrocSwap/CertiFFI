/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtSha256CompressBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Expansion
public import CertiFFI.Card.Walk.Counter
public import CertiFFI.Card.Walk.WordResult

/-! The 64 rounds in the generated compression block. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Rounds
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtSha256CompressBlocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (k w : BitVec 32)

attribute [local simp] block5_out
  b5_g_49 b5_g_50 b5_g_51 b5_g_52 b5_g_53 b5_g_54 b5_g_55 b5_g_56
  b5_g_57 b5_g_58 b5_g_59 b5_g_60 b5_g_61 b5_g_62 b5_g_63 b5_g_64
  b5_g_65 b5_g_66 b5_g_67 b5_g_68 b5_g_69 b5_g_70 b5_g_71 b5_g_72
  b5_g_73 b5_g_74 b5_g_75 b5_g_76 b5_g_77 b5_g_78 b5_g_79 b5_g_80
  b5_g_81
  LogicalShift.Orr.operands LogicalShift.Eor.operands Extract.Extr.operands
  LogicalShift.And.operands LogicalShift.Bic.operands
  LoadStore.LdrImmPost.dsz LoadStore.LdrImmPost.regsz

def active (r : Vector (BitVec 64) 31) : Lanes :=
  ⟨low r[20], low r[3], low r[6], low r[7], low r[21], low r[23], low r[22], low r[19]⟩

def saved (r : Vector (BitVec 64) 31) : Lanes :=
  ⟨low r[8], low r[9], low r[15], low r[14], low r[13], low r[11], low r[12], low r[10]⟩

private theorem zeroRead (r : Vector (BitVec 64) 31) :
    KitL1.rd32G 31#5 r = 0#32 := rfl

theorem step :
    active (block5_out base g sp fl V k w).g = update (active g) k w := by
  simp (disch := decide) [active, add32, eor_ror, extr, read, low_load,
    andWord, orWord, xorWord, andNot, zeroRead]
  simp only [Sha.extract_rotate _ 2 (by decide), Sha.extract_rotate _ 6 (by decide),
    update, Sha.mix1, Sha.mix2, Sha.high0, Sha.high1,
    show ∀ x : Word, ArmFull.Functions.ROR x 13 = x.rotateRight 13 from fun _ => rfl,
    show ∀ x : Word, ArmFull.Functions.ROR x 22 = x.rotateRight 22 from fun _ => rfl,
    show ∀ x : Word, ArmFull.Functions.ROR x 11 = x.rotateRight 11 from fun _ => rfl,
    show ∀ x : Word, ArmFull.Functions.ROR x 25 = x.rotateRight 25 from fun _ => rfl]
  <;> rfl

theorem preserved :
    saved (block5_out base g sp fl V k w).g = saved g := by
  simp [saved]

theorem untouched (i : Fin 31) (hi : i.val = 0 ∨ 24 ≤ i.val) :
    (block5_out base g sp fl V k w).g[i.val] = g[i.val] := by
  simp (disch := omega) [Vector.getElem_setIfInBounds_ne]

theorem cursors :
    (block5_out base g sp fl V k w).g[16] = g[16] + 4#64 ∧
    (block5_out base g sp fl V k w).g[17] = g[17] + 4#64 := by
  simp (disch := decide) [baseOf, read64]
  <;> exact ⟨rfl, rfl⟩

theorem counter (j : Nat) (count : (g[18].setWidth 32).toNat = j+1) :
    (block5_out base g sp fl V k w).g[18] = BitVec.ofNat 64 j ∧
    condHolds 1#4 (b5_fl_63 base g sp fl V k w) = (j != 0) := by
  let r := b5_g_62 base g sp fl V k w
  have hr : r[18] = g[18] := by simp [r]
  have ready (u : Vector (BitVec 64) 31) (hu : u[18] = g[18]) :
      (KitL1.op64U 18#5 (snapRegs (pcAt base 62) u sp 0#4) |>.setWidth 32).toNat = j+1 := by
    change (u[18].setWidth 32).toNat = _
    rw [hu, count]
  have h := Walk.Counter.countdown ⟨0,18,18,1,0⟩ (snapRegs (pcAt base 62) r sp 0#4) j
    (by decide) rfl (ready r hr)
  constructor
  · simpa [r] using h.1
  · unfold condHolds
    exact Walk.Counter.branch_ne _ j h.2

/-- The feed-forward additions read four temporaries left by the last round. -/
def finalWords (r : Vector (BitVec 64) 31) : Lanes :=
  ⟨low r[20], low r[3], low r[6], low r[5], low r[21], low r[4], low r[2], low r[1]⟩

theorem aliases :
    finalWords (block5_out base g sp fl V k w).g =
      active (block5_out base g sp fl V k w).g := by
  simp (disch := decide) [finalWords, active, mov, read]

structure Progress (s : Sha256State) (msg : Bytes 64) (ptr : BitVec 64)
    (n : Nat) (t : StateSnap) : Prop where
  state : Working s msg n (active t.g)
  initial : saved t.g = lanes s
  table : t.g[16] = ptr + BitVec.ofNat 64 (4*n)
  schedule : t.g[17] = t.sp + BitVec.ofNat 64 (4*n)
  remaining : t.g[18] = BitVec.ofNat 64 (64-n)
  words : Stack t.V t.sp msg 64

variable (s : Sha256State) (msg : Bytes 64) (ptr : BitVec 64) (n : Nat) (keys : View)

theorem advance (hn : n < 64) (hk : Table keys) (h : Progress s msg ptr n ⟨g,sp,fl,V⟩) :
    Progress s msg ptr (n+1) (block5_out base g sp fl V (keys n) (scheduleView msg n)) ∧
    condHolds 1#4 (b5_fl_63 base g sp fl V (keys n) (scheduleView msg n)) = (63-n != 0) := by
  obtain ⟨state,initial,table,schedule,remaining,words⟩ := h
  dsimp only at state initial table schedule remaining words
  obtain ⟨rem,flag⟩ := counter base g sp fl V (keys n) (scheduleView msg n) (63-n)
    (by rw [remaining, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, words⟩, flag⟩
  · rw [step]
    exact round_step hn state hk (prefix_schedule msg 64)
  · rw [preserved, initial]
  · rw [(cursors ..).1, table, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [(cursors ..).2, schedule, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    rfl
  · rw [rem, show 64-(n+1) = 63-n by omega]

theorem result (hk : Table keys) (h : Progress s msg ptr 63 ⟨g,sp,fl,V⟩) :
    let t := block5_out base g sp fl V (keys 63) (scheduleView msg 63)
    addInitial (finalWords t.g) (saved t.g) = lanes (Sha.compress s msg) := by
  have last := (advance base g sp fl V s msg ptr 63 keys (by decide) hk h).1
  dsimp only
  rw [aliases, last.initial]
  exact finish last.state

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

theorem access (E : Env) (s₀ : State) (slots : Expansion.Slots E s₀ sp)
    (hn : n < 64) (h : Progress s msg ptr n ⟨g,sp,fl,V⟩)
    (key : ReadOK s₀ V (ptr + BitVec.ofNat 64 (4*n)) 4 (keys n))
    (aligned : Mem.Store.isAligned (ptr + BitVec.ofNat 64 (4*n)) 4 = true) :
    Block5Ok E s₀ base g sp fl V (keys n) (scheduleView msg n) := by
  obtain ⟨_,_,table,schedule,_,words⟩ := h
  dsimp only at table schedule words
  constructor <;> simp (disch := decide) [baseOf, read64, table, schedule]
  · exact key
  · exact aligned
  · exact Expansion.readSlot sp V slots words (by decide) n hn
  · exact slots.aligned n hn

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Rounds
end
