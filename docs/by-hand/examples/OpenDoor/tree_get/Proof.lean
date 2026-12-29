import OpenDoor.tree_get.Goal
import OpenDoor.tree_get.Paths
import CertiFFI.Card.Entry.CallSafety.ListMemory
noncomputable section
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
namespace OpenDoor.tree_get
open Steps.tree_get Linked
abbrev G := Vector (BitVec 64) 31

theorem cmp (g : G) :
    (AddSubShift.result true true ⟨1,0,1,0,4,31⟩ (KitL1.onGpr g)).2 =
      FlagValue.arithmetic true g[4] g[1] := by
  change FlagValue.arithmetic true (KitL1.rd64G 4 g) (KitL1.rd64G 1 g <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g 4 (by decide), WordResult.read64 g 1 (by decide)]
  rfl

theorem comparison (t : StateSnap) (k : Ptr) :
    (path2.after8 image t k).fl = some (FlagValue.arithmetic true k t.g[1]) := by
  dsimp only [path2.after8,path2.after7]
  rw [cmp,Transfer.loadX]
  simp

theorem afterCmp (t : StateSnap) (k : Ptr) :
    (path2.after9 image t k).g = t.g.setIfInBounds 4 k := by
  dsimp only [path2.after9,path2.after8,path2.after7]
  rw [Transfer.loadX]
  ext i hi
  rw [Vector.getElem_setIfInBounds_ne hi (by omega)]

theorem pick (g : G) (sp k x : Ptr) :
    KitL1.selectU false false (Conditional.Csel.operands ⟨1,4,9,3,3⟩)
      (snapRegs (site image 5) g sp (FlagValue.arithmetic true k x)) =
    if k ≤ x then g[3] else g[4] := by
  rw [FlagValue.select_eq]
  exact CompareValue.cselX (CompareValue.sub_ls (.inr rfl) k x) g[3] g[4]

theorem nextRegs (t : StateSnap) (k : Ptr) (l r : T) :
    (path2.after5 image t k l.root r.root).g =
    ((((t.g.setIfInBounds 4 k).setIfInBounds 4 l.root).setIfInBounds 3 r.root).setIfInBounds 3
      (child t.g[1] k l r).root) := by
  dsimp only [path2.after5,path2.after4]
  have fl : (path2.after9 image t k).fl = some (FlagValue.arithmetic true k t.g[1]) :=
    comparison t k
  simp only [fl,Option.getD_some,pick,afterCmp]
  apply congrArg (fun z => (((t.g.setIfInBounds 4 k).setIfInBounds 4 l.root).setIfInBounds 3 r.root).setIfInBounds 3 z)
  simp [child,apply_ite Tree.root]

theorem span {a : Ptr} {P : Ptr → Prop} (low : a.toNat+32 ≤ 2^55) (align : a.toNat % 8 = 0)
    (inc : ∀ b, Claim.bytes a 32 b → P b) (o w : Nat) (fit : o+w ≤ 32) (unit : o%8 = 0) :
    SpanAt P (a + BitVec.ofNat 64 o) w 8 := by
  refine ⟨?_,?_,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro j hj
    exact inc _ ⟨o+j,by omega,by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩

theorem loads {s : State} {V : Bytes} {a : Ptr} {x : Item} {l r : T}
    (c : Cell V fork.node a x) (el : fork.node.next V a = l.root)
    (er : fork.other.next V a = r.root) (g : Access.ReadGrant s a 32) :
    ReadOK s V (a + BitVec.ofNat 64 16) 8 (key x) ∧
    ReadOK s V (a + BitVec.ofNat 64 0) 16 (SvebM1b.pair16 l.root r.root) := by
  have base : fork.node.base a = a := BitVec.sub_zero a
  have fields := c.holds
  rw [base] at fields
  have left : Versions.wordView V (a + BitVec.ofNat 64 0) 8 x.1[0] := fields.1 0 (by decide)
  have right : Versions.wordView V (a + BitVec.ofNat 64 8) 8 x.2.1[0] := fields.2.1 0 (by decide)
  have le : l.root = x.1[0] := el.symm.trans (number_of_view left)
  have re : r.root = x.2.1[0] := er.symm.trans (number_of_view right)
  refine ⟨(g.sub 16 8 (by decide)).readOK (fields.2.2.1 0 (by decide)),?_⟩
  rw [le,re]
  apply (g.sub 0 16 (by decide)).readOK
  apply two_longs left
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  exact right

theorem result : Round := by
  intro plan E loaded safe det s P t a x l r h grant inc ne
  obtain ⟨cur,c,hl,hr⟩ := h.children
  have al := c.aligned
  rw [show fork.node.base a = a from BitVec.sub_zero a] at al
  have sk := span grant.low al inc 16 8 (by decide) (by decide)
  have sp := span grant.low al inc 0 16 (by decide) (by decide)
  obtain ⟨rk,rp⟩ := loads c hl.1 hr.1 grant
  let k := key x
  let next := child t.g[1] k l r
  have loc : (path2.after9 image t k).g[3] = a := by rw [afterCmp]; simp [cur]
  rw [← cur] at sk rk
  rw [← loc] at sp rp
  have guard9 : ∃ fl, (path2.after8 image t k).fl = some fl ∧ condHolds 1 fl = true :=
    ⟨_,comparison t k,(CompareValue.sub_ne (.inr rfl) k t.g[1]).trans (decide_eq_true ne)⟩
  have dest : (path2.after5 image t k l.root r.root).g[3] = next.root := by
    rw [nextRegs,Vector.getElem_setIfInBounds_self (by decide)]
  have test : cbzIsZero 1 3 (path2.after5 image t k l.root r.root).g = decide (next.root = 0) :=
    CompareValue.cbzX _ 3 (by decide) dest
  have body : RecordedContractN plan E P 6 (site image 7) (site image (if next.root = 0 then 11 else 7))
      (atSnap s t) (atSnap s (path2.out image t k l.root r.root)) := by
    split
    · rename_i z
      exact path2.body (img := image) loaded safe det s P t k l.root r.root
        sk rk guard9 sp rp (test.trans (decide_eq_true z))
    · rename_i nz
      exact path3.body (img := image) loaded safe det s P t k l.root r.root
        sk rk guard9 sp rp (test.trans (decide_eq_false nz))
  dsimp only
  intro u here snap
  obtain ⟨v,go,there,out,log⟩ := body u here snap
  refine ⟨v,go,there,⟨_,out,rfl,rfl,?_,dest,?_⟩,log⟩
  · intro j hj n3 n4
    dsimp only [path2.out,path2.after6]
    rw [nextRegs]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  · unfold child
    split
    · exact hr.2
    · exact hl.2
end OpenDoor.tree_get
end

