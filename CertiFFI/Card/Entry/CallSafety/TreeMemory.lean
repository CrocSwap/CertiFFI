/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ListMemory
@[expose] public noncomputable section
/-! Binary nodes with independently placed links.
Use `Context.focus` to descend, then `TreeAt.store` or a replacement lemma
to recover the entire tree. Only the store range must be disjoint from
the ancestors and the surviving subtrees. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked

/-- Both offsets count from the incoming pointer, just as in Chain. -/
structure Fork where
  node : Node
  right : Nat

abbrev Fork.Val (f : Fork) := f.node.Val
def Fork.other (f : Fork) : Node := { f.node with link := f.right }

inductive Tree (f : Fork) where
  | nil
  | branch (a : Ptr) (x : f.Val) (l r : Tree f)

variable {f : Fork}
def Tree.root : Tree f → Ptr
  | .nil => 0
  | .branch a _ _ _ => a

def Tree.addrs : Tree f → List Ptr
  | .nil => []
  | .branch a _ l r => a :: (l.addrs ++ r.addrs)

/-- Sharing is allowed for reads. Stores require separation from the rest. -/
def Resident (V : Bytes) : Tree f → Prop
  | .nil => True
  | .branch a x l r => Cell V f.node a x ∧ f.node.next V a = l.root ∧
      f.other.next V a = r.root ∧ Resident V l ∧ Resident V r

def TreeAt (V : Bytes) (f : Fork) (p : Ptr) (t : Tree f) := p = t.root ∧ Resident V t

structure Fork.Fits (f : Fork) : Prop where
  left : Linked.Fits f.node
  right : Linked.Fits f.other

variable {V U : Bytes} {p a dst : Ptr} {x y : f.Val} {l r t u : Tree f} {o w al : Nat}
  {d : BitVec (w*8)}

theorem TreeAt.zero (h : TreeAt V f p t) : p = 0 ↔ t = .nil := by
  cases t with
  | nil => exact iff_of_true h.1 rfl
  | branch a x l r =>
    have live := h.2.1.live
    exact ⟨fun e => absurd (h.1.symm.trans e) live, fun e => nomatch e⟩

theorem TreeAt.children (h : TreeAt V f p (.branch a x l r)) :
    p = a ∧ Cell V f.node a x ∧ TreeAt V f (f.node.next V a) l ∧
    TreeAt V f (f.other.next V a) r :=
  ⟨h.1,h.2.1,⟨h.2.2.1,h.2.2.2.2.1⟩,⟨h.2.2.2.1,h.2.2.2.2.2⟩⟩

theorem TreeAt.along (h : TreeAt V f p t) (Q : Ptr → Tree f → Prop)
    (empty : Q 0 .nil)
    (step : ∀ a x l r, Cell V f.node a x →
      TreeAt V f (f.node.next V a) l → TreeAt V f (f.other.next V a) r →
      Q (f.node.next V a) l → Q (f.other.next V a) r → Q a (.branch a x l r)) : Q p t := by
  induction t generalizing p with
  | nil => rw [h.1]; exact empty
  | branch a x l r il ir =>
    obtain ⟨e,c,hl,hr⟩ := h.children
    rw [e]
    exact step a x l r c hl hr (il hl) (ir hr)

theorem TreeAt.read {E : Env} {s : State} {b : Block} {z : Contents b.parts}
    (h : TreeAt V f p (.branch a x l r)) (field : Field f.node.b.parts x o w d)
    (given : BlockGiven b E s z) (rd : b.use = .read ∨ b.use = .update)
    (base : f.node.base a = b.base s)
    {all : List Area} {wr : Bool} (mem : (⟨wr,b.base s,b.size⟩ : Area) ∈ all)
    (fit : o+w ≤ b.size) (unit : b.align % al = 0) (lane : o % al = 0) :
    SpanAt (InAreas all) (b.base s + BitVec.ofNat 64 o) w al ∧
    ReadOK s V (b.base s + BitVec.ofNat 64 o) w d := by
  have v := field.view h.2.1.holds
  rw [base] at v
  exact ⟨given.span mem fit unit lane,given.loadNow rd fit v⟩

def Away (f : Fork) (dst : Ptr) (w : Nat) (ps : List Ptr) :=
  ∀ a ∈ ps, Apart dst w (f.node.base a) f.node.b.size

theorem carryFork (c : Cell V f.node a x) (ok : f.Fits) (same : SameOn V U (f.node.base a) f.node.b.size) :
    Cell U f.node a x ∧ f.node.next U a = f.node.next V a ∧ f.other.next U a = f.other.next V a := by
  obtain ⟨cell,e⟩ := c.carry ok.left same
  refine ⟨cell,e,?_⟩
  unfold Node.next
  rw [Node.slot_eq]
  exact number_same (same.slice _ _ ok.right.link)

theorem Resident.away (h : Resident V t) (ok : f.Fits) (eff : Effect V U dst w)
    (sep : Away f dst w t.addrs) : Resident U t := by
  induction t with
  | nil => trivial
  | branch a x l r il ir =>
    obtain ⟨c,e,g,hl,hr⟩ := h
    obtain ⟨cc,el,er⟩ := carryFork (f := f) c ok (eff.keep (sep a (.head _)))
    exact ⟨cc,el.trans e,er.trans g,
      il hl (fun b m => sep b (.tail _ (List.mem_append_left _ m))),
      ir hr (fun b m => sep b (.tail _ (List.mem_append_right _ m)))⟩

theorem TreeAt.away (h : TreeAt V f p t) (ok : f.Fits) (eff : Effect V U dst w)
    (sep : Away f dst w t.addrs) : TreeAt U f p t := ⟨h.1,h.2.away ok eff sep⟩

/-- The path from the root to a hole. Each step remembers the sibling. -/
inductive Context (f : Fork) where
  | hole
  | left (a : Ptr) (x : f.Val) (k : Context f) (r : Tree f)
  | right (a : Ptr) (x : f.Val) (l : Tree f) (k : Context f)

def Context.plug (t : Tree f) : Context f → Tree f
  | .hole => t
  | .left a x k r => .branch a x (k.plug t) r
  | .right a x l k => .branch a x l (k.plug t)

def Context.addrs : Context f → List Ptr
  | .hole => []
  | .left a _ k r => a :: (k.addrs ++ r.addrs)
  | .right a _ l k => a :: (l.addrs ++ k.addrs)

variable {k : Context f}

theorem Context.focus (h : TreeAt V f p (k.plug t)) : TreeAt V f t.root t := by
  induction k generalizing p with
  | hole => exact ⟨rfl,h.2⟩
  | left _ _ _ _ ih => exact ih h.children.2.2.1
  | right _ _ _ _ ih => exact ih h.children.2.2.2

theorem Context.liftStore (h : TreeAt V f p (k.plug t)) (ok : f.Fits)
    (eff : Effect V U dst w) (sep : Away f dst w k.addrs) (new : TreeAt U f t.root u) :
    TreeAt U f p (k.plug u) := by
  induction k generalizing p with
  | hole => exact ⟨h.1.trans new.1,new.2⟩
  | left a x k r ih =>
    obtain ⟨e,c,hl,hr⟩ := h.children
    obtain ⟨cc,el,er⟩ := carryFork (f := f) c ok (eff.keep (sep _ (.head _)))
    have l' := ih hl (fun b m => sep b (.tail _ (List.mem_append_left _ m)))
    have r' := hr.away ok eff (fun b m => sep b (.tail _ (List.mem_append_right _ m)))
    exact ⟨e,cc,el.trans l'.1,er.trans r'.1,l'.2,r'.2⟩
  | right a x l k ih =>
    obtain ⟨e,c,hl,hr⟩ := h.children
    obtain ⟨cc,el,er⟩ := carryFork (f := f) c ok (eff.keep (sep _ (.head _)))
    have l' := hl.away ok eff (fun b m => sep b (.tail _ (List.mem_append_left _ m)))
    have r' := ih hr (fun b m => sep b (.tail _ (List.mem_append_right _ m)))
    exact ⟨e,cc,el.trans l'.1,er.trans r'.1,l'.2,r'.2⟩

def Misses (n : Node) (o w : Nat) :=
  n.back+n.link+8 ≤ o ∨ o+w ≤ n.back+n.link

theorem keepLink {n : Node} (ok : Linked.Fits n) (low : (n.base a).toNat + n.b.size ≤ 2^55)
    (fit : o+w ≤ n.b.size) (miss : Misses n o w)
    (eff : Effect V U (n.base a + BitVec.ofNat 64 o) w) :
    n.next U a = n.next V a := by
  unfold Node.next
  rw [Node.slot_eq]
  exact number_same (eff.keep (apart_within _ fit ok.link (by omega) miss))

theorem TreeAt.store (h : TreeAt V f p (k.plug (.branch a x l r))) (ok : f.Fits)
    (fit : o+w ≤ f.node.b.size) (ml : Misses f.node o w) (mr : Misses f.other o w)
    (up : Updated o w d f.node.b.parts x y) (valid : Valid f.node.b.parts y)
    (eff : Effect V U (f.node.base a + BitVec.ofNat 64 o) w)
    (new : wordView U (f.node.base a + BitVec.ofNat 64 o) w d)
    (sep : Away f (f.node.base a + BitVec.ofNat 64 o) w (k.addrs ++ l.addrs ++ r.addrs)) :
    TreeAt U f p (k.plug (.branch a y l r)) := by
  obtain ⟨_,c,hl,hr⟩ := (Context.focus h).children
  apply Context.liftStore h ok eff (fun b m => sep b (by simp [m]))
  have l' := hl.away ok eff (fun b m => sep b (by simp [m]))
  have r' := hr.away ok eff (fun b m => sep b (by simp [m]))
  have el := keepLink ok.left c.low fit ml eff
  have er := keepLink (a := a) ok.right c.low fit mr eff
  exact ⟨rfl,c.store ok.left.inside fit up valid eff new,el.trans l'.1,er.trans r'.1,l'.2,r'.2⟩

/-- A field change with the concrete memory returned by a store path. -/
theorem TreeAt.patchField (h : TreeAt V f p (k.plug (.branch a x l r))) (ok : f.Fits)
    (fit : o+w ≤ f.node.b.size) (ml : Misses f.node o w) (mr : Misses f.other o w)
    (up : Updated o w d f.node.b.parts x y) (valid : Valid f.node.b.parts y)
    (sep : Away f (f.node.base a + BitVec.ofNat 64 o) w (k.addrs ++ l.addrs ++ r.addrs)) :
    let dst := f.node.base a + BitVec.ofNat 64 o
    let M := patch V dst w (fun j => d.extractLsb' (8*j) 8)
    TreeAt M f p (k.plug (.branch a y l r)) ∧ Effect V M dst w := by
  have low := (Context.focus h).children.2.1.low
  exact ⟨h.store ok fit ml mr up valid (Effect.ofWord _ _ _ d)
    (wordView.ofPatch _ _ _ d (by omega)) sep, Effect.ofWord _ _ _ d⟩

theorem setLink {n : Node} {v : Ptr} (new : wordView U
    (n.base a + BitVec.ofNat 64 (n.back+n.link)) 8 v) : n.next U a = v := by
  unfold Node.next
  rw [Node.slot_eq]
  exact number_of_view new

/-- Relink at any depth. The replacement and the sibling survive the store. -/
theorem TreeAt.replaceLeft (h : TreeAt V f p (k.plug (.branch a x l r))) (ok : f.Fits)
    (miss : Misses f.other (f.node.back+f.node.link) 8)
    (up : Updated (f.node.back+f.node.link) 8 u.root f.node.b.parts x y)
    (valid : Valid f.node.b.parts y) (fresh : Resident V u)
    (eff : Effect V U (f.node.base a + BitVec.ofNat 64 (f.node.back+f.node.link)) 8)
    (new : wordView U (f.node.base a + BitVec.ofNat 64 (f.node.back+f.node.link)) 8 u.root)
    (sep : Away f (f.node.base a + BitVec.ofNat 64 (f.node.back+f.node.link)) 8 (k.addrs ++ r.addrs ++ u.addrs)) :
    TreeAt U f p (k.plug (.branch a y u r)) := by
  obtain ⟨_,c,_,hr⟩ := (Context.focus h).children
  apply Context.liftStore h ok eff (fun b h => sep b (by simp [h]))
  have kept := hr.away ok eff (fun b h => sep b (by simp [h]))
  have fresh' := fresh.away ok eff (fun b h => sep b (by simp [h]))
  have e := setLink (n := f.node) (a := a) new
  have g := keepLink (a := a) ok.right c.low ok.left.link miss eff
  exact ⟨rfl,c.store ok.left.inside ok.left.link up valid eff new,e,g.trans kept.1,fresh',kept.2⟩

/-- Relink at any depth. The replacement and the sibling survive the store. -/
theorem TreeAt.replaceRight (h : TreeAt V f p (k.plug (.branch a x l r))) (ok : f.Fits)
    (miss : Misses f.node (f.other.back+f.other.link) 8)
    (up : Updated (f.other.back+f.other.link) 8 u.root f.node.b.parts x y)
    (valid : Valid f.node.b.parts y) (fresh : Resident V u)
    (eff : Effect V U (f.node.base a + BitVec.ofNat 64 (f.other.back+f.other.link)) 8)
    (new : wordView U (f.node.base a + BitVec.ofNat 64 (f.other.back+f.other.link)) 8 u.root)
    (sep : Away f (f.node.base a + BitVec.ofNat 64 (f.other.back+f.other.link)) 8 (k.addrs ++ l.addrs ++ u.addrs)) :
    TreeAt U f p (k.plug (.branch a y l u)) := by
  obtain ⟨_,c,hl,_⟩ := (Context.focus h).children
  apply Context.liftStore h ok eff (fun b h => sep b (by simp [h]))
  have kept := hl.away ok eff (fun b h => sep b (by simp [h]))
  have fresh' := fresh.away ok eff (fun b h => sep b (by simp [h]))
  have e := setLink (n := f.other) (a := a) new
  have g := keepLink (a := a) ok.left c.low ok.right.link miss eff
  exact ⟨rfl,c.store ok.left.inside ok.right.link up valid eff new,g.trans kept.1,e,kept.2,fresh'⟩

end CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked
end

