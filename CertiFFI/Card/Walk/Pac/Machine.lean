/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.Release.Instruction.Translation.TreeDisjoint
public import CertiFFI.Card.Entry.CallSafety.PlatformMap
public import CertiFFI.Card.Entry.CallSafety.PlatformPage
public import CertiFFI.Card.Entry.CallSafety.PlatformRange
public import CertiFFI.Card.Entry.CallSafety.PlatformStart
public import CertiFFI.Card.Entry.CallSafety.PlatformTree
public import CertiFFI.Card.Entry.CallSafety.Static
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import CertiFFI.Card.Tests.State.SynCore
public import CertiFFI.Card.Tests.State.SynCoreSysDefs
public import CertiFFI.Card.Tests.State.W11.Debug
public import IsaWitness.Base.Tools.InputDecide
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.WalkCongr
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TreeInverse
public import CertiFFI.Card.Walk.ByteBudget

/-! An example machine with signing switched on, for examples of proofs by hand. It is the library's example machine (PlatformMap to
PlatformStack) with one change, `turn`: key A in its registers and the kernel's switch for it on. -/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Pac.On
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Tests.State OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export (SynCore.Input)
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
open CertiFFI.Card.Rules.Release.Export Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
set_option autoImplicit false

structure Mapping where
  tabs : List (Nat × Nat)
  slots : List (Nat × BitVec 64)
  pages : List Nat
  prefixes : List Nat

/-- A node is a translation level and a virtual page prefix. Each prefix
gets one physical frame, including the root at address zero. -/
def mappingFor (sites : List Nat) (data : Nat) (writable : List Nat) : Mapping :=
  let pages := (((data :: sites).map (· / 4096)) ++ writable).eraseDups
  let layer := fun l : Nat =>
    (pages.map fun p => (l, p / 512^(4-l))).eraseDups
  let tables := [(0,0)] ++ layer 1 ++ layer 2 ++ layer 3
  let nodes := tables ++ layer 4
  let base := fun p => 4096 * nodes.idxOf p
  let desc := fun (p : Nat × Nat) =>
    (base (p.1-1, p.2/512) + (p.2%512)*8,
      BitVec.ofNat 64 (base p + if p.1 = 4 then (if p.2 ∈ writable then 0x743 else 0x7c3) else 3))
  ⟨tables.map (fun p => (p.1,base p)), nodes.tail.map desc, pages, nodes.map Prod.snd⟩

def mapping (sites : List Nat) (data : Nat) := mappingFor sites data []

namespace Mapping
variable (m : Mapping)

def cut : Nat := 4096 * m.tabs.length
def stop : Nat := m.cut + 4096 * m.pages.length
def leaves : List Nat := (List.range m.pages.length).map (fun j => m.cut + 4096*j)
def keys : List Nat := m.slots.map Prod.fst

def tableByte (x : Nat) : BitVec 8 :=
  let pos := x / 8 * 8
  if pos ∈ m.keys then
    let word := ((m.slots.lookup pos).getD 0)
    word.extractLsb' (8 * (x%8)) 8
  else 0

def source (x : Nat) : Nat :=
  (m.pages[(x-m.cut)/4096]?.getD 0) * 4096 + x%4096

def byte (page : Nat → BitVec 8) (x : Nat) : BitVec 8 :=
  if x < m.cut then m.tableByte x else page (m.source x)

end Mapping


/-- Key A, chosen for the example. -/
def keyHi : BitVec 64 := 0x84be85ce9804e94b#64
def keyLo : BitVec 64 := 0xec2802d4e0a488e9#64
/-- Signing with key A switched on (bit 31 of the kernel's control register), and the key in its registers. -/
def turn (r : Regs) : Regs :=
  Register.SCTLR_EL2.set (Register.SCTLR_EL2.get r ||| 0x80000000#64) (Register.APIAKeyHi_EL1.set keyHi (Register.APIAKeyLo_EL1.set keyLo r))
def onBase : State := { SynCore.base with regs := turn SynCore.base.regs }
variable [d : SynCore.Input]

/-- Keep the original chip, register initialization and entry PC. Only
RAM changes. Its size depends on the number of pages, not the highest VA. -/
def state (m : Mapping) (entry : BitVec 64) : State :=
  { SynCore.Placed.state entry with
    regs := turn (SynCore.Placed.state entry).regs
    mem := (List.range m.stop).foldl (fun a j => a.insert j (m.byte d.pageByte j)) ∅ }

namespace Mapping
variable (m : Mapping) (entry : BitVec 64)

private theorem lookupAux (x : Nat) (l : List Nat) (a : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun t j => t.insert j (m.byte d.pageByte j)) a).get? x =
      if x ∈ l then some (m.byte d.pageByte x) else a.get? x := by
  revert a
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : b = x
    · subst b; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup {x : Nat} (hx : x < m.stop) :
    (state m entry).mem.get? x = some (m.byte d.pageByte x) := by
  unfold state
  dsimp only
  rw [lookupAux, ite_eq_left (List.mem_range.mpr hx)]

theorem tableMem {x : Nat} (hx : x < m.cut) :
    memOf (state m entry) x = m.tableByte x := by
  change (state m entry).mem.getD x 0 = _
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
    lookup m entry (show x < m.stop by unfold stop; omega)]
  exact ite_eq_left hx

end Mapping
end
section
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
  (cfgAt onBase 0#64).any m.treeOK &&
  (cfgAt onBase 0xFFFF000000000000#64).any m.treeOK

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

theorem cfg (v : BitVec 64) : cfgAt (state m entry) v = cfgAt onBase v := by
  haveI := IsaWitness.Release.Export.SveV1Closed.step_StepFacts
  have b : ∀ (s : State) (b : BitVec 2), cfgAt { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with BTYPE := b } } } v = cfgAt s v := by
    intro s b
    refine CertiFFI.Card.Bridge.ModelIface.Step.Export.C2.cfgAtControlLocal s _ v fun l hl => ?_
    have free : (IsaWitness.Std.ArchFacts.translationControlLocs.all fun l => !(Loc.pstate .BTYPE).overlaps l) = true := by decide +kernel
    have apart : (Loc.pstate .BTYPE).overlaps l = false := by simpa using List.all_eq_true.1 free l hl
    exact IsaWitness.Std.Loc.copy_frame (.pstate .BTYPE) l apart
      { s.regs with PSTATE := { s.regs.PSTATE with BTYPE := b } } s.regs l (List.mem_singleton.2 rfl)
  rw [← b (state m entry) 0#2]
  exact IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
    (s1 := { (state m entry) with regs := { (state m entry).regs with PSTATE := { (state m entry).regs.PSTATE with BTYPE := 0#2 } } }) (s2 := onBase)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ v

variable {m} in
theorem total (h : m.checked = true) (v : BitVec 64) : (cfgAt (state m entry) v).isSome := by
  have ok : (cfgAt (state m entry) v).any m.treeOK = true := by
    have hs := h
    simp only [checked, Bool.and_eq_true] at hs
    rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves
      (state m entry) v with e | e <;> rw [e, cfg]
    · exact hs.1.2
    · exact hs.2
  cases e : cfgAt (state m entry) v <;> simp [e] at ok ⊢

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
  refine dataMemoryBacked_of_tree (state m entry) m.tabs m.leaves (total entry h)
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
end
section
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Mapping

def okByte (m : Mapping) (i : Nat) : Option Cfg → Bool
  | none => false
  | some c =>
    let q := BitVec.ofNat 64 i
    let rd := translate c m.tableByte ⟨false, true, false, true⟩ q
    let fe := translate c m.tableByte ⟨true, false, false, true⟩ q
    (match okResult rd with
      | some (pa, u) => decide (m.cut ≤ pa ∧ pa < m.stop ∧ isMMIO pa = false ∧
          m.source pa = i) && u.isNone
      | none => false) && (okResult fe).isSome &&
    (match rd.leaf with
      | some (_, _, desc, _) => !(c.attrs ⟨false, true, false, true⟩ desc.toNat).device
      | none => true) && okGuarded fe == some false

def rangeOK (m : Mapping) (base n : Nat) : Bool :=
  m.checked && decide (base + n ≤ 2^48) &&
    (List.range n).all fun j => m.okByte (base + j) (cfgAt onBase 0#64)

structure ByteOK (m : Mapping) (i : Nat) : Prop where
  valid : m.checked = true
  fit : i < 2^48
  walk : m.okByte i (cfgAt onBase 0#64) = true

variable {m : Mapping} {i : Nat}

theorem byteOfRange {base n : Nat} (h : m.rangeOK base n = true)
    (j : Nat) (hj : j < n) : ByteOK m (base + j) := by
  simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, by omega, h.2 j (List.mem_range.mpr hj)⟩

variable [d : SynCore.Input] {entry : BitVec 64}

private theorem checkAt (hi : ByteOK m i) {c : Cfg}
    (hc : cfgAt (state m entry) (BitVec.ofNat 64 i) = some c) : m.okByte i (some c) = true := by
  have fit := hi.fit
  have half : cfgAt (state m entry) (BitVec.ofNat 64 i) = cfgAt (state m entry) 0#64 :=
    SvebViewKeep.cfgAt_sameHalf (state m entry) _ _ (by
      simp only [BitVec.getLsbD_ofNat]
      simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])
  rw [half, cfg] at hc
  rw [← hc]
  exact hi.walk

theorem ByteOK.normal (hi : ByteOK m i) (entry : BitVec 64) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (state m entry) (BitVec.ofNat 64 i) := by
  intro c hc level a desc t hl
  have h := checkAt hi hc
  rw [Mapping.walk hi.valid hc] at hl
  simp only [okByte, Bool.and_eq_true] at h
  simpa only [hl, Bool.not_eq_true'] using h.1.2

theorem ByteOK.read (hi : ByteOK m i) (entry : BitVec 64) :
    el0ReadByte? (state m entry) (BitVec.ofNat 64 i) = some (d.pageByte i) ∧
    (el0FetchPA? (state m entry) (BitVec.ofNat 64 i)).isSome := by
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt (state m entry) (BitVec.ofNat 64 i) with _ | c
  · have someCfg := total entry hi.valid (BitVec.ofNat 64 i)
    rw [h] at someCfg
    cases someCfg
  have chk := checkAt hi h
  simp only [okByte, Bool.and_eq_true] at chk
  obtain ⟨⟨⟨hr,hf⟩,_⟩,_⟩ := chk
  simp only [Option.bind_eq_bind, Option.bind_some, Mapping.walk hi.valid h]
  rcases eq : okResult (translate c m.tableByte ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with _ | ⟨pa,u⟩
  · rw [eq] at hr; cases hr
  rw [eq] at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨⟨lo,upper,noIO,src⟩,rfl⟩ := hr
  refine ⟨?_, ?_⟩
  · simp only [Option.bind_some, need, applyUpdate, noIO, Bool.not_false, ite_true,
      m.lookup entry upper, byte, Nat.not_lt.mpr lo, ite_false, src]
  · rcases eqf : okResult (translate c m.tableByte ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))
        with _ | ⟨pf,uf⟩
    · rw [eqf] at hf; cases hf
    simp

/-- The page of a checked byte is not guarded, so any `BTYPE` may enter it. -/
theorem ByteOK.unguarded (hi : ByteOK m i) (entry : BitVec 64) :
    el0FetchGuarded? (state m entry) (BitVec.ofNat 64 i) = some false := by
  unfold el0FetchGuarded?
  rcases h : cfgAt (state m entry) (BitVec.ofNat 64 i) with _ | c
  · have someCfg := total entry hi.valid (BitVec.ofNat 64 i)
    rw [h] at someCfg
    cases someCfg
  have chk := checkAt hi h
  simp only [okByte, Bool.and_eq_true, beq_iff_eq] at chk
  simp only [Option.bind_eq_bind, Option.bind_some, Mapping.walk hi.valid h]
  exact chk.2

theorem fetchBacked (h : m.checked = true) (entry v : BitVec 64) :
    IsaWitness.Release.Export.CodeFetchView.FetchBacked (state m entry) v := by
  intro c hc a ha j hj
  obtain ⟨present, mmio⟩ := walkBacked h hc ha j hj
  simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

end Mapping
end
section
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.ChipPremises
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
namespace Mapping
variable [d : SynCore.Input] (m : Mapping) (entry : BitVec 64)

section
set_option maxHeartbeats 4000000
theorem mair : MairEncodingsWellFormed (state m entry).regs := by
  have h : ∀ i : Fin 8, MairByteOk (state m entry).regs
      (IsaWitness.Std.mairByte (if IsaWitness.Std.Leak.WalkRegime.host0R (state m entry).regs then
        Register.MAIR_EL2.get (state m entry).regs else Register.MAIR_EL1.get (state m entry).regs) i.val) := by
    unfold MairByteOk
    input_decide
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady (state m entry).regs := by
  have h : DebugResourcesWellFormed (state m entry).regs ∧ PmuCountersWellFormed (state m entry).regs ∧
      PAMaxWellFormed (state m entry).regs ∧ ZeroBlockWellFormed (state m entry).regs ∧ BrbeRecordsWellFormed (state m entry).regs ∧
      RmeDependencies (state m entry).regs ∧ Res0WalkWellFormed (state m entry).regs ∧ GptConfigWellFormed (state m entry).regs ∧
      RealmEL2 (state m entry).regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    input_decide
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,(mair m entry),i,j⟩

theorem chip : ChipPremises (state m entry) := by
  have h : ImplementationParametersWellFormed (state m entry).regs ∧ SecurityEncodingValid (state m entry).regs ∧
    CycleInterruptEntryConfig (state m entry).regs ∧ NonSecureCycle (state m entry).regs ∧
    ( featureAt (state m entry).regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get (state m entry).regs) = 0#1) ∧
    ( featureAt (state m entry).regs .FEAT_LS64_V = true ∨ featureAt (state m entry).regs .FEAT_LS64_ACCDATA = true →
    featureAt (state m entry).regs .FEAT_LS64 = true) ∧
    ( featureAt (state m entry).regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt (state m entry).regs .FEAT_MTE4 = true → featureAt (state m entry).regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt (state m entry).regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get (state m entry).regs) = 0#1) ∧
    (featureAt (state m entry).regs .FEAT_S1PIE = false → featureAt (state m entry).regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get (state m entry).regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig Regime.noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    input_decide
  obtain ⟨imp, sec, interrupt, ns, g, l, sto, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, (census m entry), interrupt, ns, g, l, sto, p, tr⟩

theorem software : KernelMaintainedCfg (state m entry).regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds (state m entry).regs = true := by input_decide
  refine ⟨atoms, .inr ?_, (mair m entry), ?_⟩
  · input_decide
  · unfold EL0E0pd1 EL0E0pd1Of; input_decide

end
theorem off : Debug.Off (state m entry) := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx (state m entry) :=
    ⟨rfl, rfl, (chip m entry).noAArch32Above, (chip m entry).securityEncoding, (chip m entry).aa64el0, (census m entry).pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user (chip m entry).nonSecure (software m entry), rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user (chip m entry).nonSecure (software m entry)⟩
  · input_decide
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1 <;> input_decide
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1 <;> input_decide
  · input_decide

theorem memOk : Mem.Store.MemPremises (state m entry) := ⟨rfl, rfl, by input_decide⟩

theorem cfgScope : CfgScope (state m entry) := by unfold CfgScope; input_decide

theorem maintained (hm : m.checked = true) : OsMaintainedPremises (state m entry) := by
  refine ⟨(software m entry), (off m entry), ?_, ⟨?_, ?_⟩, ⟨(chip m entry).intCfg.1, (chip m entry).intCfg.2.2.1, ?_⟩,
    (memOk m entry), ?_, rfl, (dataBacked hm entry)⟩
  all_goals first | rfl | input_decide | (unfold PerfUserAccessOff; input_decide)

theorem reset : seeReset (state m entry) = state m entry := by
  have h : (state m entry).regs.bank_Int .SEE = -1 := by input_decide
  have e : Register.SEE.set (-1) (state m entry).regs = (state m entry).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem entryRun : IsaWitness.Release.Export.S3RebuildStart.EntryRun (state m entry) :=
  ⟨SynCore.el, by input_decide, by input_decide, by input_decide, SynCore.bttNotReset, SynCore.il⟩

theorem userP : IsaWitness.Release.Export.CycleKeepsUserOk.userP (state m entry) := by
  unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP
  input_decide

theorem emu : ModelEmulatorOff (state m entry) := by unfold ModelEmulatorOff; input_decide

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false


omit d in
private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false



private abbrev Conj (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) (state m entry) = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) (state m entry) = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) (state m entry)) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) (state m entry) = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) (state m entry) = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) (state m entry) = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get (state m entry).regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get (state m entry).regs < 0 ∧ featureAt (state m entry).regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj m entry cc aa ∧ cc.oaBits < 56)
  | _, _ => false

private theorem checkOK : check m entry (cfgAt (state m entry) 0x48#64) (ifetchAcc (state m entry)) = true := by
  rw [cfg]
  input_decide

private theorem fetchScope (hm : m.checked = true) {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt (state m entry) entry = some c) (h : Conj m entry c acc) :
    InScope (state m entry) entry acc c := by
  obtain ⟨kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, (chip m entry).aa64el0,
    (chip m entry).noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    obtain ⟨present, mmio⟩ := walkBacked hm hc ha i hi
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

/-- The entry's fetch configuration: in scope at the PC, output size below 56 bits. -/
theorem cfg0 (hm : m.checked = true)
    (half : cfgAt (state m entry) entry = cfgAt (state m entry) 0x48#64) : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (state m entry) = some acc ∧
    Translate.InScope (state m entry) (state m entry).regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checkOK m entry
  cases hc : cfgAt (state m entry) 0x48#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc (state m entry) <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj m entry c acc ∧ c.oaBits < 56 := of_decide_eq_true h
  exact ⟨c, acc, rfl, fetchScope m entry hm (half.trans hc) facts.1, facts.2⟩

end Mapping
end
section
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SynCore
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev Page := Nat → BitVec 8

def wordAt (bytes : Page) (i : Nat) : BitVec 32 :=
  codeWord (bytes i) (bytes (i+1)) (bytes (i+2)) (bytes (i+3))

def imageEnv (bytes : Page) (sites : List Nat) (ret : BitVec 64) : Env where
  code p w := ∃ i ∈ sites, p = BitVec.ofNat 64 i ∧ w = wordAt bytes i
  region p := p.toNat ∈ sites
  writes _ := False
  ret := ret

def valid (m : Mapping) (bytes : Page) (sites : List Nat) (ret : BitVec 64) : Bool :=
  sites.all fun i => decide (i + 4 ≤ 2^48 ∧ (i + 4 ≤ ret.toNat ∨ ret.toNat < i) ∧ i % 4 = 0) &&
    m.rangeOK i 4 && Static.staticCheck (wordAt bytes i)

variable {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}

private theorem atSite (ok : valid m bytes sites ret = true) {i : Nat} (hi : i ∈ sites) :
    (i + 4 ≤ 2^48 ∧ (i + 4 ≤ ret.toNat ∨ ret.toNat < i) ∧ i % 4 = 0) ∧
    m.rangeOK i 4 = true ∧ LineCert.WordStatic (wordAt bytes i) := by
  unfold valid at ok
  have h := List.all_eq_true.mp ok i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,Static.static_of_check h.2⟩

theorem safe (ok : valid m bytes sites ret = true) : (imageEnv bytes sites ret).Safe := by
  constructor
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    have fit := (atSite ok hi).1.1
    change (BitVec.ofNat 64 i).toNat ∈ sites
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact hi
  · rintro _ _ ⟨i,hi,rfl,rfl⟩ he
    have stop := (atSite ok hi).1.2.1
    change BitVec.ofNat 64 i = ret at he
    have fit := (atSite ok hi).1.1
    rw [← he, BitVec.toNat_ofNat] at stop
    omega
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    have fit := (atSite ok hi).1.1
    rw [BitVec.toNat_ofNat]
    omega
  · rintro _ _ _ _ _ ⟨_,h,_⟩
    exact h

theorem det (ok : valid m bytes sites ret = true) : CodeDet (imageEnv bytes sites ret).code := by
  rintro _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,h,rfl⟩
  have fi := (atSite ok hi).1.1
  have fj := (atSite ok hj).1.1
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at e
  rw [show i = j by omega]

def linked (bytes : Page) (sites : List Nat) (pc : Nat → BitVec 64)
    (words : Nat → BitVec 32) (count : Nat) : Bool :=
  (List.range count).all fun i =>
    decide ((pc i).toNat ∈ sites) && words i == wordAt bytes (pc i).toNat

theorem links {pc : Nat → BitVec 64} {words : Nat → BitVec 32} {count : Nat}
    (ok : linked bytes sites pc words count = true) :
    ∀ i < count, (imageEnv bytes sites ret).code (pc i) (words i) := by
  intro i hi
  unfold linked at ok
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨(pc i).toNat,h.1,by simp,h.2⟩

variable [d : SynCore.Input] {entry : BitVec 64}

theorem fetch (_ro : d.writable = false) (ok : valid m d.pageByte sites ret = true)
    {p : BitVec 64} {w : BitVec 32} (site : (imageEnv d.pageByte sites ret).code p w) :
    FetchAt (state m entry) p w := by
  obtain ⟨i,hi,rfl,rfl⟩ := site
  obtain ⟨⟨fit,_,al⟩,checked,stat⟩ := atSite ok hi
  refine ⟨?_,stat,fun j => d.pageByte (i+j),?_,rfl⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact al
  · intro j hj
    rw [Mapping.reset, ← BitVec.ofNat_add]
    have h := (Mapping.byteOfRange checked j hj).read entry
    exact ⟨h.1,h.2,Mapping.fetchBacked (Mapping.byteOfRange checked j hj).valid entry _⟩

private theorem quiet (m : Mapping) (a : BitVec 64) : QuietPend (state m a).regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> input_decide

private theorem noLS (m : Mapping) (a : BitVec 64) :
    featureAt (seeReset (state m a)).regs .FEAT_LS64 = false := by
  rw [Mapping.reset]
  input_decide

private theorem scopeAt (low : entry.toNat < 2^55) :
    cfgAt (state m entry) entry = cfgAt (state m entry) 0x48#64 := by
  apply SvebViewKeep.cfgAt_sameHalf _ _ _
  have h : entry.getLsbD 55 = false := by
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow low
  exact h.trans (by decide)

omit d in
private theorem chipMem {s : State} (chip : IsaWitness.Release.Export.Assumptions.ChipPremises s)
    (mem : Std.ExtHashMap Nat (BitVec 8)) :
    IsaWitness.Release.Export.Assumptions.ChipPremises { s with mem := mem } :=
  ⟨chip.aa64el0, chip.noAArch32Above, chip.implementationParameters, chip.securityEncoding,
    chip.census, chip.intCfg, chip.nonSecure, chip.gcsEnRes0, chip.ls64Dep, chip.noMteStoreOnly,
    chip.mte4PAuth2, chip.el3SysTrapRes0⟩

private theorem ready (hm : m.checked = true) (low : entry.toNat < 2^55) {w : BitVec 32}
    (ft : FetchAt (state m entry) entry w) : Ready (state m entry) entry w := by
  obtain ⟨img,hi,eq⟩ := ft.image
  have atPC := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at atPC
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls,l,i,e,k,retry,_,_⟩ := st
  have p : (seeReset (state m entry)).regs._PC = entry := by rw [Mapping.reset] <;> rfl
  have N : NextWordFacts fullInventory (seeReset (state m entry)) (img 0) (img 1) (img 2) (img 3) :=
    ⟨by rw [Mapping.reset]; exact m.cfg0 entry hm (scopeAt (m := m) low), by rw [p]; exact ft.aligned,
      by rw [p]; exact atPC, cls,l,i,e,k,retry⟩
  refine ⟨rfl,el,quiet m entry,by rw [Mapping.reset]; exact btypeNext,ft.aligned,
    ⟨_,_,_,_,eq,atPC⟩,fun j hj => hi.backed hj,?_⟩
  rw [← eq]
  exact S3RebuildStart.start_of_entry (by rw [Mapping.reset]; exact chipMem (m.chip entry) (state m entry).mem)
    (by rw [Mapping.reset]; exact m.maintained entry hm)
    (by rw [Mapping.reset]; exact m.entryRun entry)
    (by rw [Mapping.reset]; exact m.cfgScope entry)
    (by rw [Mapping.reset]; exact m.emu entry)
    (by rw [Mapping.reset]; exact m.userP entry)
    N (by simp [noLS]) (fun _ _ hw => hw)

theorem initialAt (ro : d.writable = false) (ok : valid m d.pageByte sites ret = true)
    {i : Nat} (hi : i ∈ sites) :
    At (imageEnv d.pageByte sites ret) (BitVec.ofNat 64 i) (state m (BitVec.ofNat 64 i)) := by
  have low : (BitVec.ofNat 64 i).toNat < 2^55 := by
    have fit := (atSite ok hi).1.1
    rw [BitVec.toNat_ofNat]
    omega
  have hm := (Mapping.byteOfRange (atSite ok hi).2.1 0 (by decide)).valid
  have first : (imageEnv d.pageByte sites ret).code (BitVec.ofNat 64 i) (wordAt d.pageByte i) :=
    ⟨i,hi,rfl,rfl⟩
  refine ⟨rfl,_,first,ready hm low (fetch ro ok first),?_,?_,?_,fun _ _ site => fetch ro ok site⟩
  · intro c hc
    rw [Mapping.reset] at hc
    obtain ⟨_,_,_,scope,small⟩ := m.cfg0 _ hm (scopeAt (d := d) (m := m) low)
    rw [scope.cfg] at hc
    cases hc
    exact small
  · exact Or.inr ((Mapping.byteOfRange (atSite ok hi).2.1 0 (by decide)).unguarded _)
  · rw [Mapping.reset]
    exact Mapping.disjoint hm _

theorem readElement (m : Mapping) (entry : BitVec 64) (a n : Nat) (x : BitVec (n * 8))
    (_ro : d.writable = false) (ok : m.rangeOK a n = true)
    (eq : ∀ j : Fin n, d.pageByte (a+j.val) = x.extractLsb' (8*j.val) 8) :
    ReadOK (state m entry) (el0ReadByte? (seeReset (state m entry)))
      (BitVec.ofNat 64 a) n x := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [Mapping.reset, ← BitVec.ofNat_add, ((Mapping.byteOfRange ok j hj).read entry).1]
    exact congrArg some (eq ⟨j,hj⟩)
  · intro j hj
    rw [Mapping.reset, ← BitVec.ofNat_add]
    exact (Mapping.byteOfRange ok j hj).normal entry
  · simp only [Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [BitVec.toNat_ofNat]
    omega

theorem readWord (m : Mapping) (entry : BitVec 64) (a : Nat) (x : BitVec 64)
    (ro : d.writable = false) (ok : m.rangeOK a 8 = true)
    (eq : ∀ j : Fin 8, d.pageByte (a+j.val) = x.extractLsb' (8*j.val) 8) :
    ReadOK (state m entry) (el0ReadByte? (seeReset (state m entry)))
      (BitVec.ofNat 64 a) 8 x :=
  readElement m entry a 8 x ro ok eq

end
namespace Mapping
section
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Arch.L3A.Tree
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

def label (m : Mapping) (frame : Nat) := (m.prefixes[frame / 4096]?).getD 0

def edgeOK (m : Mapping) (c : Cfg) (p : Nat × Nat) (a : Nat) : Bool :=
  let desc := (readDesc m.tableByte c.ee a).toNat
  !(decide (p.2 ≤ a ∧ a < p.2 + 4096)) || !desc.testBit 0 ||
    decide (m.label (if p.1 < 3 then c.nextTable desc else c.leafBase 3 desc) =
      m.label p.2 * 512 + (a - p.2) / 8)

def inverseOK (m : Mapping) : Bool :=
  m.checked && (cfgAt onBase 0#64).any fun c =>
    decide (m.label c.tableBase0 = 0) && m.tabs.all fun p => m.keys.all (m.edgeOK c p)

variable {m : Mapping} [d : SynCore.Input]

theorem noAlias (h : m.inverseOK = true) (entry v : BitVec 64) (n : Nat)
    (low : v.toNat + n ≤ 2^55) : IsaWitness.Release.Export.KitMem.WriteNoAlias (state m entry) v n := by
  unfold inverseOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hm,inv⟩ := h
  have ok := hm
  simp only [checked, Bool.and_eq_true] at ok
  have tree := ok.1.2
  cases hc : cfgAt onBase 0#64 with
  | none => rw [hc] at tree; cases tree
  | some c =>
    rw [hc] at tree inv
    have L := tableLayout (c := c) hm tree
    change (decide (m.label c.tableBase0 = 0) &&
      m.tabs.all fun p => m.keys.all (m.edgeOK c p)) = true at inv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at inv
    have step : ∀ p ∈ m.tabs, ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 →
        (readDesc m.tableByte c.ee a).toNat.testBit 0 = true →
        m.label (if p.1 < 3 then c.nextTable (readDesc m.tableByte c.ee a).toNat else
          c.leafBase 3 (readDesc m.tableByte c.ee a).toNat) =
            m.label p.2 * 512 + (a - p.2) / 8 := by
      intro p hp a lo hi al hv
      by_cases ha : a ∈ m.keys
      · simpa only [edgeOK, hv, lo, hi, and_self, decide_true, Bool.not_true,
          Bool.false_or, decide_eq_true_eq] using inv.2 p hp a ha
      · rw [emptyDesc al ha] at hv; cases hv
    have lower : ∀ j < n, (v + BitVec.ofNat 64 j).getLsbD 55 = false := by
      intro j hj
      apply Nat.testBit_lt_two_pow
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have same : ∀ x : BitVec 64, x.getLsbD 55 = false → cfgAt (state m entry) x = some c := by
      intro x hx
      rw [SvebViewKeep.cfgAt_sameHalf (state m entry) x 0#64 hx, cfg, hc]
    cases tag : c.tbi with
    | false =>
      refine TreeInverse.noAlias m.label _ (layout hm) (apart hm) ?_ v n lower
      intro x pa c' alt attrs ng gp hx hx' ha good
      rw [same x hx] at hx'
      cases hx'
      rw [walk hm (same x hx)] at ha
      exact TreeInverse.decode L m.label step inv.1 tag hx ha good
    | true =>
      refine TreeInverse.noAliasTagged m.label _ (layout hm) (apart hm) ?_ v n lower
      intro x pa c' alt attrs ng gp hx hx' ha good
      rw [same x hx] at hx'
      cases hx'
      rw [walk hm (same x hx)] at ha
      exact TreeInverse.decodeTagged L m.label step inv.1 tag hx ha good

end
end Mapping
section
open CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

def outputEnv (bytes : Page) (sites : List Nat) (ret : BitVec 64) (base size : Nat) : Env :=
  { imageEnv bytes sites ret with writes := fun q => base ≤ q.toNat ∧ q.toNat < base + size }

variable {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}
variable {base size : Nat}

theorem outputSafe (ok : valid m bytes sites ret = true) (fit : base + size ≤ 2^48)
    (sep : ∀ i ∈ sites, i + 4 ≤ base ∨ base + size ≤ i) :
    (outputEnv bytes sites ret base size).Safe := by
  have h := safe ok
  refine ⟨h.region,h.miss,h.low,?_⟩
  rintro _ _ ⟨i,hi,rfl,rfl⟩ j hj ⟨y,⟨lo,up⟩,tag⟩
  change base ≤ y.toNat at lo
  change y.toNat < base + size at up
  have vi : i + 4 ≤ 2^48 := by
    have s := List.all_eq_true.mp ok i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at s
    exact s.1.1.1
  have eq : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat = i + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have same := (tagEq_iff_of_lt (by rw [eq]; omega) (by omega)).mp tag
  rw [same] at eq
  have := sep i hi
  omega

namespace Mapping

def canWrite (m : Mapping) (i : Nat) : Option Cfg → Bool
  | none => false
  | some c =>
    (okResult (translate c m.tableByte ⟨false,false,true,true⟩ (BitVec.ofNat 64 i))).isSome

def outputOK (m : Mapping) (base size : Nat) : Bool :=
  m.inverseOK && m.rangeOK base size &&
    (List.range size).all fun j => m.canWrite (base + j) (cfgAt onBase 0#64)

variable [d : SynCore.Input]

private theorem writable {i : Nat} (entry : BitVec 64) (hi : ByteOK m i)
    (hw : m.canWrite i (cfgAt onBase 0#64) = true) :
    (el0Write? (state m entry) (BitVec.ofNat 64 i)).isSome := by
  have fit := hi.fit
  have half : cfgAt (state m entry) (BitVec.ofNat 64 i) = cfgAt (state m entry) 0#64 :=
    SvebViewKeep.cfgAt_sameHalf (state m entry) _ _ (by
      simp only [BitVec.getLsbD_ofNat]
      simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])
  rw [← cfg (d := d) m entry, ← half] at hw
  unfold el0Write?
  rcases hc : cfgAt (state m entry) (BitVec.ofNat 64 i) with _ | c
  · rw [hc] at hw; cases hw
  rw [hc] at hw
  simp only [Option.bind_eq_bind, Option.bind_some, walk hi.valid hc]
  exact hw

theorem outputWindow (entry : BitVec 64) (ok : m.outputOK base size = true)
    (a n : Nat) (lo : base ≤ a) (hi : a + n ≤ base + size) :
    WriteNormalOK (outputEnv bytes sites ret base size) (state m entry) (BitVec.ofNat 64 a) n := by
  simp only [outputOK, Bool.and_eq_true, List.all_eq_true] at ok
  have fit := ok.1.2
  simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq] at fit
  have low : (BitVec.ofNat 64 a).toNat + n ≤ 2^55 := by rw [BitVec.toNat_ofNat]; omega
  have byte : ∀ j < n, ByteOK m (a + j) := by
    intro j hj
    have h := byteOfRange ok.1.2 (a + j - base) (by omega)
    rwa [Nat.add_sub_of_le (by omega : base ≤ a + j)] at h
  refine ⟨⟨⟨?_, ?_, low⟩, ?_⟩, ?_⟩
  · rw [reset]
    exact noAlias ok.1.1 entry _ _ low
  · intro j hj
    rw [reset, ← BitVec.ofNat_add]
    apply writable entry (byte j hj)
    have h := ok.2 (a + j - base) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le (by omega : base ≤ a + j)] at h
  · rintro q ⟨j,hj,tag⟩
    refine ⟨_,?_,tag⟩
    change base ≤ (BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat ∧
      (BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat < base + size
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [reset, ← BitVec.ofNat_add]
    exact (byte j hj).normal entry

end Mapping
end
section
open CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Check the model's SP alignment test at every possible live depth,
including the original SP at the top of the allocation. -/
def stackAligned (base depth : Nat) : Bool :=
  (List.range (depth / 16 + 1)).all fun k =>
    let p := BitVec.ofNat 64 base + BitVec.ofNat 64 (16 * k)
    p == ArmFull.Functions.Align_bits p 16

theorem stackBudget {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}
    [d : SynCore.Input] (entry : BitVec 64) {first capacity : Nat}
    (ok : m.outputOK first capacity = true) (base depth : Nat)
    (inside : first ≤ base ∧ base + depth ≤ first + capacity)
    (aligned : base % 16 = 0 ∧ depth % 16 = 0)
    (bits : stackAligned base depth = true)
    (sp : (state m entry).regs.SP_EL0 = BitVec.ofNat 64 (base + depth)) :
    StackBudget (outputEnv bytes sites ret base depth) (state m entry)
      ((state m entry).regs.SP_EL0 - BitVec.ofNat 64 depth) depth := by
  rw [sp, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have fit := ok
  simp only [Mapping.outputOK, Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at fit
  have span := Mapping.outputWindow (d := d) (bytes := bytes) (sites := sites) (ret := ret)
    entry ok base depth inside.1 inside.2
  refine ⟨?_, ?_, span.normal, ?_, span.access.low, ?_⟩
  · unfold Mem.Store.isAligned
    rw [beq_iff_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show base < 2^64 by omega)]
    exact aligned.1
  · intro k hk
    have h := List.all_eq_true.mp bits k (List.mem_range.mpr (by omega))
    simpa using h
  · intro k hk
    rw [← BitVec.ofNat_add]
    exact (Mapping.outputWindow (d := d) (bytes := bytes) (sites := sites) (ret := ret)
      entry ok (base + 16 * k) 16 (by omega) (by omega)).access
  · rintro q ⟨j,hj,tag⟩
    refine ⟨_,?_,tag⟩
    change base ≤ (BitVec.ofNat 64 base + BitVec.ofNat 64 j).toNat ∧
      (BitVec.ofNat 64 base + BitVec.ofNat 64 j).toNat < base + depth
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The same checked mapping grants every byte individually, so an indexed
word store can use a subrange of an aligned pair. -/
theorem byteBudget {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}
    [d : SynCore.Input] (entry : BitVec 64) {first capacity : Nat}
    (ok : m.outputOK first capacity = true) (base depth : Nat)
    (inside : first ≤ base ∧ base + depth ≤ first + capacity)
    (aligned : base % 16 = 0 ∧ depth % 16 = 0)
    (bits : stackAligned base depth = true)
    (sp : (state m entry).regs.SP_EL0 = BitVec.ofNat 64 (base + depth)) :
    ByteBudget (outputEnv bytes sites ret base depth) (state m entry)
      ((state m entry).regs.SP_EL0 - BitVec.ofNat 64 depth) depth := by
  refine ⟨stackBudget entry ok base depth inside aligned bits sp, ?_⟩
  intro j hj
  rw [sp, BitVec.ofNat_add, BitVec.add_sub_cancel, ← BitVec.ofNat_add]
  exact (Mapping.outputWindow (d := d) (bytes := bytes) (sites := sites) (ret := ret)
    entry ok (base + j) 1 (by omega) (by omega)).access

end
end CertiFFI.Card.Walk.Pac.On
end
