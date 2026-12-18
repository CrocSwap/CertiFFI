module
public import QPre
public import IsaWitness.Release.Export.TwoRunRegAgree
import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.LtbSealWitnessSys
public import IsaWitness.Release.L6.L3A.W11.Slots
public import IsaWitness.Release.L6.L4B.ReadBytePA
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Release.Export.LtbSealIrqWitness IsaWitness.Release.Export
open IsaWitness.Release.L6.L3A IsaWitness.ModelIface.Arch.L3A.Chain
namespace TagTest
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

theorem regs : qPre.regs = stQ.regs := rfl

theorem phys (a : Nat) :
    qPre.mem.get? a = if 0x20160 ≤ a ∧ a < 0x20164 then some 255#8 else stQ.mem.get? a := by
  simp only [qPre, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  simp only [beq_iff_eq]
  repeat' first | rfl | omega | split

theorem cfg (x : BitVec 64) : cfgAt qPre x = cfgAt stQ x := by
  apply IsaWitness.Export.C2.cfgAtControlLocal
  rw [regs]
  exact TwoRunRegAgree.agree_refl _ _

theorem tr (x : BitVec 64) (c : Cfg) (hc : cfgAt stQ x = some c) (acc : Access) :
    translate c (memOf qPre) acc x = translate c (memOf stQ) acc x := by
  have ht : IsaWitness.Std.ArchFacts.TableBytesAgree stQ qPre x := by
    intro d ac hd a ha i hi
    rw [cfgAt_stQ] at hd
    rw [memOf_stQ] at ha
    obtain ⟨l, hl, _, bound, _⟩ := chain_reads (LtbSealWitness.layout x d hd) _ _ a ha
    unfold W11.tbM at bound
    have hn : ¬ (0x20160 ≤ a + i ∧ a + i < 0x20164) := by omega
    unfold memOf
    simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      phys, hn, ↓reduceIte]
  exact (IsaWitness.Export.C2.translationStable stQ qPre x
    (by rw [regs]; exact TwoRunRegAgree.agree_refl _ _) ht).2.1 c acc hc

theorem paEq (x : BitVec 64) : el0ReadPA? qPre x = el0ReadPA? stQ x := by
  unfold el0ReadPA?
  rw [cfg]
  cases hc : cfgAt stQ x with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some]; rw [tr x c hc]

theorem dis : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint qPre := by
  intro x y c pa hc hp a ha
  rw [cfg] at hc
  rw [paEq] at hp
  rw [tr y c hc] at ha
  exact readDescDisjoint x y c pa hc hp a ha
