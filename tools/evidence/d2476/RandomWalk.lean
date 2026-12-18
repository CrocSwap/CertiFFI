module
public import RandomControl
import IsaWitness.Release.Export.SveV1.Step
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Release.Export.IscVarW IsaWitness.Std.ArchFacts
open IsaWitness.Release.L6.L3A IsaWitness.ModelIface.Arch.L3A.Chain
open OSWitness.Machine
namespace RandomTest
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

theorem rawMem : before.mem = stS.mem := by simp only [before]

theorem memBefore : memOf before = memOf stS := by
  unfold memOf
  rw [rawMem]

theorem byteAfter (p : Nat) :
    after.mem.get? p = if 0x20160 = p then some 0xa5#8 else before.mem.get? p := by
  simp only [after, finish, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    beq_iff_eq]

theorem translateAfter (x : VA) (c : Cfg) (hc : cfgAt stS x = some c) (a : Access) :
    translate c (memOf after) a x = translate c (memOf stS) a x := by
  have ht : TableBytesAgree stS after x := by
    intro d ac hd p hp i hi
    obtain ⟨l, hl, _, bound, _⟩ := chain_reads (layout x d hd) _ _ p hp
    unfold W11.tbM at bound
    have hn : 0x20160 ≠ p + i := by omega
    unfold memOf
    simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      byteAfter, hn, ↓reduceIte]
    simp only [before]
  exact (IsaWitness.Export.C2.translationStable stS after x ctlAfter ht).2.1 c a hc

theorem mapEq : v.map = u.map := by
  change userMap after = userMap before
  funext x
  unfold userMap readTranslation fetchTranslation el0FetchPA? el0Write? el0ReadPA?
  rw [cfgAfter, cfgBefore, memBefore]
  cases hc : cfgAt stS x with
  | none => simp only [Option.map_none, Option.bind_eq_bind, Option.bind_none]
  | some c =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, translateAfter x c hc]

theorem paBefore (x : VA) : el0ReadPA? before x = el0ReadPA? stS x := by
  unfold el0ReadPA?
  rw [cfgBefore, memBefore]

theorem paAfter (x : VA) : el0ReadPA? after x = el0ReadPA? stS x := by
  unfold el0ReadPA?
  rw [cfgAfter]
  cases hc : cfgAt stS x with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, translateAfter x c hc]

theorem disAfter : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint after := by
  intro x y c pa hc hp p h
  rw [cfgAfter] at hc
  rw [paAfter] at hp
  rw [translateAfter y c hc] at h
  exact readDescDisjoint x y c pa hc hp p h

theorem tbiReg :
    ArmFull.Functions._get_TCR_EL2_Type_TBI0 (ArmFull.Register.TCR_EL2.get before.regs) =
      1#1 := by decide +kernel

theorem write : (el0Write? before buf).map Prod.fst = some 0x20160 := by
  unfold el0Write?
  rw [cfgBefore, memBefore, mem]
  decide +kernel

theorem atBuf : el0ReadPA? stS buf = some 0x20160 ∧
    el0ReadPA? stS twin = some 0x20160 ∧ (cfgAt stS buf).any (fun c => c.tbi) := by
  unfold el0ReadPA?
  rw [mem]
  decide +kernel
