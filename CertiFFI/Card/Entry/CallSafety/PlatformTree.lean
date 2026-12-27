/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformMap
import CertiFFI.Card.Rules.Release.Export.SveV1Closed
import IsaWitness.Release.Export.WalkCongr
import IsaWitness.Base.Tools.InputDecide

/-! Check the populated descriptor slots and prove all omitted slots invalid.
All table bytes are independent of the program and its arguments. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Mapping

variable (m : Mapping)

def slotOK (c : Cfg) (lvl a : Nat) : Bool :=
  let v := (readDesc m.tableByte c.ee a).toNat
  if v.testBit 0 then
    if lvl < 3 then v.testBit 1 && m.tabs.contains (lvl + 1, c.nextTable v)
    else m.leaves.contains (c.leafBase 3 v) && !v.testBit 52
  else true

def treeOK (c : Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 &&
    m.tabs.contains (0, c.tableBase0) &&
    m.tabs.all (fun p => m.keys.all (fun a =>
      !(decide (p.2 ≤ a ∧ a < p.2 + 4096)) || m.slotOK c p.1 a))

def checked : Bool :=
  m.tabs.all (fun p => decide (p.1 ≤ 3 ∧ p.2 % 4096 = 0 ∧ p.2 + 4096 ≤ m.cut ∧
    isMMIO p.2 = false)) &&
  m.leaves.all (fun q => decide (q % 4096 = 0 ∧ m.cut ≤ q ∧ q + 4096 ≤ m.stop ∧
    q + 4096 ≤ 2^56 ∧ isMMIO q = false)) &&
  (cfgAt SynCore.base 0#64).any m.treeOK &&
  (cfgAt SynCore.base 0xFFFF000000000000#64).any m.treeOK

variable {m : Mapping}

theorem tab (h : m.checked = true) (p : Nat × Nat) (hp : p ∈ m.tabs) :
    p.1 ≤ 3 ∧ p.2 % 4096 = 0 ∧ p.2 + 4096 ≤ m.cut ∧ isMMIO p.2 = false := by
  simp only [checked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1 p hp

theorem leaf (h : m.checked = true) (q : Nat) (hq : q ∈ m.leaves) :
    q % 4096 = 0 ∧ m.cut ≤ q ∧ q + 4096 ≤ m.stop ∧ q + 4096 ≤ 2^56 ∧ isMMIO q = false := by
  simp only [checked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2 q hq

theorem apart (h : m.checked = true) :
    ∀ p ∈ m.tabs, ∀ q ∈ m.leaves, p.2 ≠ q := by
  intro p hp q hq
  have := tab h p hp
  have := leaf h q hq
  omega

theorem emptyDesc {a : Nat} (al : a % 8 = 0) (absent : a ∉ m.keys) (ee : Bool) :
    readDesc m.tableByte ee a = 0#64 := by
  have z : ∀ i < 8, m.tableByte (a + i) = 0#8 := by
    intro i hi
    simp only [tableByte, show (a + i)/8*8 = a by omega, absent, ite_false]
    rfl
  have e : readDesc m.tableByte ee a = readDesc (fun _ => 0#8) ee a := by
    apply IsaWitness.Std.Translate.readDesc_congr
    exact z
  rw [e]
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  cases ee <;> rfl

theorem tableLayout (h : m.checked = true) {c : Cfg} (ok : m.treeOK c = true) :
    TreeLayoutData c m.tableByte m.tabs m.leaves := by
  simp only [treeOK, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨g4, ia⟩, root⟩, hall⟩ := ok
  have g : c.tgx = .TGx_4KB := by revert g4; cases c.tgx <;> simp
  have chk : ∀ p ∈ m.tabs, ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 →
      (readDesc m.tableByte c.ee a).toNat.testBit 0 = true → m.slotOK c p.1 a = true := by
    intro p hp a h1 h2 h8 hv
    by_cases ha : a ∈ m.keys
    · exact (hall p hp a ha).resolve_left (fun hn => hn ⟨h1,h2⟩)
    · rw [emptyDesc h8 ha] at hv; cases hv
  refine ⟨g, ia, root, fun p hp => ⟨(tab h p hp).1, (tab h p hp).2.1⟩, ?_, ?_,
    fun q hq => (leaf h q hq).1⟩
  · intro p hp hl a h1 h2 h8 hv
    have := chk p hp a h1 h2 h8 hv
    simp only [slotOK, hv, hl, ite_true, Bool.and_eq_true, List.contains_iff_mem] at this
    exact this
  · intro p hp hl a h1 h2 h8 hv
    have := chk p hp a h1 h2 h8 hv
    simpa only [slotOK, hv, hl, ite_true, show ¬ (3:Nat) < 3 by decide, ite_false,
      Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] using this

variable [d : SynCore.Input] (m : Mapping) (entry : BitVec 64)

theorem cfg (v : BitVec 64) :
    cfgAt (state m entry) v = cfgAt SynCore.base v := by
  rw [← SynCore.cfgBase (d := d)]
  exact IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
    (s1 := state m entry) (s2 := SynCore.stS)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ v

theorem total (v : BitVec 64) : (cfgAt (state m entry) v).isSome := by
  rw [cfg, ← SynCore.cfgBase (d := d)]
  exact SynCore.total v

variable {m entry}

private theorem tableDesc (h : m.checked = true) {p : Nat × Nat} (hp : p ∈ m.tabs)
    {a : Nat} (lo : p.2 ≤ a) (hi : a < p.2 + 4096) (al : a % 8 = 0) (ee : Bool) :
    readDesc (memOf (state m entry)) ee a = readDesc m.tableByte ee a := by
  have := tab h p hp
  apply IsaWitness.Std.Translate.readDesc_congr
  intro j hj
  exact m.tableMem entry (by omega)

theorem layout (h : m.checked = true) (v : BitVec 64) (c : Cfg)
    (hc : cfgAt (state m entry) v = some c) :
    TreeLayout c (memOf (state m entry)) m.tabs m.leaves := by
  have ok : (cfgAt (state m entry) v).any m.treeOK = true := by
    have hs := h
    simp only [checked, Bool.and_eq_true] at hs
    rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves
      (state m entry) v with e | e <;> rw [e, cfg]
    · exact hs.1.2
    · exact hs.2
  rw [hc] at ok
  have l := tableLayout (c := c) h ok
  refine ⟨l.g4,l.ia48,l.root,l.tabOk,?_,?_,l.leafAligned⟩
  · intro p hp hl a lo hi al
    rw [tableDesc h hp lo hi al]
    exact l.table p hp hl a lo hi al
  · intro p hp hl a lo hi al
    rw [tableDesc h hp lo hi al]
    exact l.leaf p hp hl a lo hi al

theorem walk (h : m.checked = true) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt (state m entry) v = some c) (acc : Translate.Access) :
    translate c (memOf (state m entry)) acc v = translate c m.tableByte acc v := by
  symm
  apply IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk.readSetLocal
  intro a ha j hj
  obtain ⟨p,hp,lo,hi,al⟩ := tree_reads (layout h v c hc) acc v a ha
  have := tab h p hp
  exact m.tableMem entry (by omega)

private theorem backed {base : Nat} (al : base % 4096 = 0)
    (inside : base + 4096 ≤ m.stop) (notIO : isMMIO base = false) (j : Nat) (hj : j < 4096) :
    BackedRam (state m entry) (base+j) := by
  refine ⟨?_, ?_⟩
  · rw [lookup m entry (by omega)]
    rfl
  · unfold isMMIO at notIO ⊢
    rw [show (base+j) >>> 16 = base >>> 16 by simp only [Nat.shiftRight_eq_div_pow]; omega]
    exact notIO

theorem tabBacked (h : m.checked = true) (p : Nat × Nat) (hp : p ∈ m.tabs)
    (j : Nat) (hj : j < 4096) : BackedRam (state m entry) (p.2+j) := by
  obtain ⟨_,al,inside,noIO⟩ := tab h p hp
  exact backed al (by unfold stop; omega) noIO j hj

theorem walkBacked (h : m.checked = true) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt (state m entry) v = some c) {acc : Translate.Access}
    {a : Nat} (ha : a ∈ (translate c (memOf (state m entry)) acc v).reads)
    (j : Nat) (hj : j < 8) : BackedRam (state m entry) (a+j) := by
  obtain ⟨p,hp,lo,hi,al⟩ := tree_reads (layout h v c hc) acc v a ha
  have := tab h p hp
  rw [show a+j = p.2 + (a+j-p.2) by omega]
  exact tabBacked h p hp _ (by omega)

theorem dataBacked (h : m.checked = true) (entry : BitVec 64) :
    DataMemoryBacked (state m entry) := by
  refine dataMemoryBacked_of_tree (state m entry) m.tabs m.leaves (m.total entry)
    (fun va c hc => .inr (layout h va c hc))
    (fun p hp => (tab h p hp).2.1) (fun q hq => (leaf h q hq).1)
    (tabBacked h) ?_ (fun q hq => (leaf h q hq).2.2.2.1) (apart h) ?_
  · intro q hq
    obtain ⟨al,_,inside,_,noIO⟩ := leaf h q hq
    exact backed al inside noIO
  · intro k; input_decide

theorem disjoint (h : m.checked = true) (entry : BitVec 64) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (state m entry) :=
  readDescDisjoint_of_tree (state m entry) m.tabs m.leaves (layout h)
    (fun p hp => (tab h p hp).2.1) (fun q hq => (leaf h q hq).1) (apart h)

end Mapping
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
