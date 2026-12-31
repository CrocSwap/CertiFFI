/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.ShapeWorks
import CertiFFI.Card.Entry.CallSafety.Finish
import CertiFFI.Card.Entry.CallSafety.WorksRules
noncomputable section
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false

/-! Lemmas for a proof about linked memory (`Shaped`): from the description of a node to the loads that the code does. Nothing here stands in a claim.
A node is a `Cell`; one with an array at its end is a `Here`. -/
namespace CertiFFI.Card.Entry.CallSafety.TailRead
abbrev W := BitVec 64

/-- Select corresponding node and address at position i in one kind. -/
inductive Pick (k : NodeKind) (i : Nat) (b : W) (x : NodeContent k) :
    (ks : List NodeKind) → AddrTable ks → KindNodes ks → Prop
  | here {ks : List NodeKind} {a : AddrTable (k::ks)} {n : KindNodes (k::ks)}
      (ha : i < a.1.length) (hn : i < n.1.length) (eb : a.1[i] = b) (ex : n.1[i] = x) :
      Pick k i b x (k::ks) a n
  | next {l : NodeKind} {ks : List NodeKind} {a : AddrTable (l::ks)} {n : KindNodes (l::ks)}
      (p : Pick k i b x ks a.2 n.2) : Pick k i b x (l::ks) a n

variable {k : NodeKind} {i : Nat} {b : W} {x : NodeContent k}
    {s : State} {D : ShapeDesc} {c : ShapeContents D} {ad : AddrTable D.kinds}

theorem member (bs : List W) (xs : List (NodeContent k)) (ha : i < bs.length)
    (hn : i < xs.length) : (⟨false,bs[i],k.nodeSize xs[i]⟩ : Area) ∈ nodeAreas k bs xs := by
  induction bs generalizing xs i with
  | nil => simp at ha
  | cons b bs ih =>
    cases xs with
    | nil => simp at hn
    | cons y ys =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ i => exact List.mem_cons_of_mem _ (ih ys (by simpa using ha) (by simpa using hn))

structure Cell (s : State) (D : ShapeDesc) (ad : AddrTable D.kinds) (P : W → Prop)
    (k : NodeKind) (b : W) (x : NodeContent k) : Prop where
  live : b ≠ 0
  aligned : b.toNat % k.align = 0
  holds : NodeHolds D.kinds (memory s) ad k b x
  grant : Access.ReadGrant s b (k.nodeSize x)
  inside : ∀ a, Claim.bytes b (k.nodeSize x) a → P a
  sound : nodeKindSound D.kinds k = true

theorem locate {ks : List NodeKind} {a : AddrTable ks} {n : KindNodes ks}
    (p : Pick k i b x ks a n)
    (h : KindNodesHold D.kinds (memory s) ad ks a n)
    (g : KindReadGrants s ks a n)
    (ok : ks.all (nodeKindSound D.kinds) = true)
    {P : W → Prop} (inc : ∀ r ∈ kindAreas ks a n, ∀ z, Claim.bytes r.start r.size z → P z) :
    Cell s D ad P k b x := by
  induction p with
  | @here ks a n ha hn eb ex =>
    subst b x
    obtain ⟨nz,_,al,hx⟩ := h.2.2.1 i ha hn
    exact ⟨nz,al,hx,g.1 i ha hn,inc _ (List.mem_append_left _ (member a.1 n.1 ha hn)),
      (Bool.and_eq_true_iff.mp ok).1⟩
  | next _ ih =>
    exact ih h.2.2.2 g.2 (Bool.and_eq_true_iff.mp ok).2
      (fun r m => inc r (List.mem_append_right _ m))

theorem cell {blocks : List Block} (h : ShapeGivenAt D s c ad) (ok : shapeSound blocks D = true)
    (p : Pick k i b x D.kinds ad c.nodes) :
    Cell s D ad (InAreas (shapeAreas D c ad)) k b x := by
  simp only [shapeSound,Bool.and_eq_true] at ok
  exact locate p h.nodes h.grants ok.1.1.1.2 (fun r m z hz => ⟨r,m,hz⟩)

variable {P : W → Prop}
def Load (s : State) (P : W → Prop) (a : W) (n : Nat) (v : BitVec (n*8)) :=
  SpanAt P a n n ∧ ReadOK s (memory s) a n v

theorem Cell.load (h : Cell s D ad P k b x) (o n : Nat) {v : BitVec (n*8)}
    (fit : o+n ≤ k.nodeSize x) (al : n ∣ k.align) (off : n ∣ o)
    (view : Versions.wordView (memory s) (b + BitVec.ofNat 64 o) n v) :
    Load s P (b + BitVec.ofNat 64 o) n v := by
  have g := h.grant.sub o n fit
  refine ⟨⟨g.low,?_,?_⟩,g.readOK view⟩
  · have := h.grant.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show o < 2^64 by omega),
      Nat.mod_eq_of_lt (show b.toNat + o < 2^64 by omega)]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans al (Nat.dvd_of_mod_eq_zero h.aligned)) off)
  · intro j hj
    exact h.inside _ ⟨o+j,by omega,by rw [BitVec.add_assoc,BitVec.ofNat_add]⟩

variable {sz al : Nat} {ps : List Part} {ls : List LinkSpec} {t : TailSpec}
    {parts : Contents ps} {links : LinkVals ls} {rs : List (RecordContent t)}
abbrev kind (sz al : Nat) (ps : List Part) (ls : List LinkSpec) (t : TailSpec) : NodeKind :=
  ⟨sz,al,ps,ls,some t⟩
abbrev Here (s : State) (D : ShapeDesc) (ad : AddrTable D.kinds) (P : W → Prop)
    (sz al : Nat) (ps : List Part) (ls : List LinkSpec) (t : TailSpec) (b : W)
    (parts : Contents ps) (links : LinkVals ls) (rs : List (RecordContent t)) :=
  Cell s D ad P (kind sz al ps ls t) b ⟨parts,links,rs⟩

variable (h : Here s D ad P sz al ps ls t b parts links rs)
include h
theorem sound : tailSound D.kinds (kind sz al ps ls t) t = true := by
  have a := h.sound
  simp only [nodeKindSound,Bool.and_eq_true] at a
  exact a.2

theorem count {o n : Nat} {r : Ranges} (e : t.len = .inField o n r) (align : al % n = 0) :
    rs.length < 2^(8*n) ∧ Load s P (b + BitVec.ofNat 64 o) n (BitVec.ofNat (n*8) rs.length) := by
  have a := sound h
  simp only [tailSound,Bool.and_eq_true] at a
  have z := a.1.1.1.2
  simp only [tailLenSound,e,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at z
  have v := h.holds.2.2
  change TailHolds _ _ _ _ (some t) rs at v
  rw [TailHolds] at v
  have w := v.1
  rw [e] at w
  refine ⟨w.1,h.load o n ?_ (Nat.dvd_of_mod_eq_zero align)
    (Nat.dvd_of_mod_eq_zero z.1.1.1.1.1.2) w.2⟩
  change o+n ≤ max sz (t.offset+t.elemSize*rs.length)
  have := z.1.1.1.1.2
  omega
omit h

inductive Field (p : Part) (v : Vector (BitVec (p.size * 8)) p.count) :
    (ps : List Part) → Contents ps → Prop
  | head {ps : List Part} {vs : Contents ps} : Field p v (p::ps) (v,vs)
  | skip {q : Part} {ps : List Part} {vs : Contents (q::ps)}
      (m : Field p v ps vs.2) : Field p v (q::ps) vs

inductive Edge (l : LinkSpec) (v : LinkVal l.tagBits) :
    (ls : List LinkSpec) → LinkVals ls → Prop
  | head {ls : List LinkSpec} {vs : LinkVals ls} : Edge l v (l::ls) (v,vs)
  | skip {q : LinkSpec} {ls : List LinkSpec} {vs : LinkVals (q::ls)}
      (m : Edge l v ls vs.2) : Edge l v (q::ls) vs

theorem fieldView {p : Part} {v : Vector (BitVec (p.size * 8)) p.count}
    (m : Field p v ps parts) {a : W} {V : Bytes} {size low : Nat}
    (ok : partsSound size low ps = true) (f : Claim.Memory.Holds V a ps parts) :
    p ∈ ps ∧ p.offset % p.size = 0 ∧ p.offset + p.size*p.count ≤ size ∧
    ∀ u (hu : u < p.count), Versions.wordView V
      (a + BitVec.ofNat 64 (p.offset+p.size*u)) p.size v[u] := by
  induction m generalizing low with
  | head =>
    simp only [partsSound,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    exact ⟨List.mem_cons_self,ok.1.1.1.1.2,ok.1.1.2,f.1⟩
  | skip _ ih =>
    rw [partsSound,Bool.and_eq_true] at ok
    obtain ⟨mem,rest⟩ := ih ok.2 f.2
    exact ⟨List.mem_cons_of_mem _ mem,rest⟩

theorem edgeView {l : LinkSpec} {v : LinkVal l.tagBits} (m : Edge l v ls links)
    {a : W} {V : Bytes} (f : LinksHold D.kinds V ad a ls links) :
    l ∈ ls ∧ ∃ w, v.encode? D.kinds ad l.target l.anchor l.tagBits = some w ∧
      Versions.wordView V (a + BitVec.ofNat 64 l.offset) 8 w := by
  induction m with
  | head => exact ⟨List.mem_cons_self,f.1⟩
  | skip _ ih =>
    obtain ⟨mem,rest⟩ := ih f.2
    exact ⟨List.mem_cons_of_mem _ mem,rest⟩

include h
theorem recordLoad (j : Nat) (hj : j < rs.length) (o n : Nat) {v : BitVec (n*8)}
    (fit : o+n ≤ t.elemSize) (aln : n ∣ al)
    (start : n ∣ t.offset) (stride : n ∣ t.elemSize) (off : n ∣ o)
    (view : Versions.wordView (memory s)
      (b + BitVec.ofNat 64 (t.offset+t.elemSize*j) + BitVec.ofNat 64 o) n v) :
    Load s P (b + BitVec.ofNat 64 (t.offset+t.elemSize*j+o)) n v := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at view
  refine h.load _ n ?_ aln (Nat.dvd_add (Nat.dvd_add start (Nat.dvd_mul_right_of_dvd stride _)) off) view
  change _ ≤ max sz (t.offset+t.elemSize*rs.length)
  have bound := Nat.mul_le_mul_left t.elemSize hj
  rw [Nat.mul_succ] at bound
  omega

theorem field (j : Nat) (hj : j < rs.length) {p : Part} {v : Vector (BitVec (p.size*8)) p.count}
    (m : Field p v t.parts rs[j].parts) (u : Nat) (hu : u < p.count) (aln : al % p.size = 0) :
    Load s P (b + BitVec.ofNat 64 (t.offset+t.elemSize*j+(p.offset+p.size*u))) p.size v[u] := by
  have a := sound h
  simp only [tailSound,Bool.and_eq_true] at a
  obtain ⟨mem,off,fit,view⟩ := fieldView m a.1.1.2 (h.holds.2.2.2 j hj).1
  have both := List.all_eq_true.mp a.1.2 p mem
  simp only [Bool.and_eq_true,beq_iff_eq] at both
  refine recordLoad h j hj _ p.size ?_ (Nat.dvd_of_mod_eq_zero aln)
    (Nat.dvd_of_mod_eq_zero both.1) (Nat.dvd_of_mod_eq_zero both.2)
    (Nat.dvd_add (Nat.dvd_of_mod_eq_zero off) (Nat.dvd_mul_right _ _)) (view u hu)
  have bound := Nat.mul_le_mul_left p.size hu
  rw [Nat.mul_succ] at bound
  omega

theorem link (j : Nat) (hj : j < rs.length) {l : LinkSpec} {v : LinkVal l.tagBits}
    (m : Edge l v t.links rs[j].links) :
    linkTargetSound D.kinds l.target l.anchor l.tagBits = true ∧
    ∃ w, v.encode? D.kinds ad l.target l.anchor l.tagBits = some w ∧
      Load s P (b + BitVec.ofNat 64 (t.offset+t.elemSize*j+l.offset)) 8 w := by
  have a := sound h
  simp only [tailSound,linksSound,Bool.and_eq_true] at a
  obtain ⟨mem,w,e,vw⟩ := edgeView (D := D) m (h.holds.2.2.2 j hj).2
  have f := List.all_eq_true.mp a.2.1 l mem
  simp only [linkFieldSound,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at f
  obtain ⟨⟨⟨⟨ge,off⟩,fit⟩,target⟩,_⟩ := f
  have d : 8 ∣ t.elemAlign := by
    have q := a.1.1.1.1.1.1.1.1.1.1.2
    simp at q
    omega
  have u := a.1.1.1.1.1.1.1
  simp only [beq_iff_eq] at u
  exact ⟨target,w,e,recordLoad h j hj _ 8 fit
    (Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero u.1.2))
    (Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero u.2))
    (Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero u.1.1.2))
    (Nat.dvd_of_mod_eq_zero off) vw⟩
omit h

/-- Decoding is separate so clients with no tags can just use the raw word. -/
theorem decode (hg : ShapeGivenAt D s c ad) {target anchor bits : Nat} {v : LinkVal bits}
    {w : W} (snd : linkTargetSound D.kinds target anchor bits = true)
    (e : v.encode? D.kinds ad target anchor bits = some w) :
    lowTag bits w = v.tag ∧
    (match v.to with
    | none => clearLow bits w = 0
    | some i => ∃ a, AddrTable.lookup D.kinds ad target i = some a ∧
        clearLow bits w = a + BitVec.ofNat 64 anchor) ∧
    (clearLow bits w = 0 ↔ v.to = none) := by
  unfold linkTargetSound at snd
  cases t : D.kinds[target]? with
  | none => simp [t] at snd
  | some k =>
    simp only [t,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at snd
    obtain ⟨⟨⟨⟨al,fit⟩,anc⟩,bt⟩,free⟩ := snd
    unfold LinkVal.encode? at e
    cases q : v.to with
    | none =>
      simp only [q,Option.some.injEq] at e
      subst w
      have z := encodeLink_decode (base := none) (tag := v.tag) al fit anc bt free (by simp)
      exact ⟨z.1,z.2.1,by simpa [q] using z.2.2⟩
    | some i =>
      cases ha : AddrTable.lookup D.kinds ad target i with
      | none => simp [q,ha] at e
      | some a =>
        simp only [q,ha,Option.map_some,Option.some.injEq] at e
        subst w
        have z := encodeLink_decode (base := some a) (tag := v.tag) al fit anc bt free
          (by intro x hx; cases hx; exact Uniqueness.good hg.nodes _ _ _ _ t ha)
        exact ⟨z.1,⟨a,ha,z.2.1⟩,by simpa [q] using z.2.2⟩

end CertiFFI.Card.Entry.CallSafety.TailRead
end
