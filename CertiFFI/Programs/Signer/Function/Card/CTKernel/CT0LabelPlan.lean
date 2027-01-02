/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PlanPath
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Assembly
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0DecodeVisit

/-! Assemble local words and timed child calls at the labels of a checked plan. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LabelPlan
open CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.CT0Step CT0Route CT0Timed
open CT0Plan IsaWitness.Std
set_option autoImplicit false

variable {c : Context} {t : Text} {p q u : Point} {i j k n : Nat}

theorem single (h : ordinary (t.flow k) = true) (w : Instruction c t k p q) :
    Exact (instruction w) (1 + 0) := by
  revert w
  unfold instruction Instruction
  generalize t.flow k = f at *
  cases f <;> first | contradiction | exact fun _ => ⟨rfl,trivial⟩

def localStep (pc : At p (c.pc t k)) (w : Word c (t.op k).encode p q)
    (enc : (t.op k).encode = t.words k) (h : ordinary (t.flow k) = true) :
    Step c t k p q 0 := by
  rw [enc] at w
  have a : Instruction c t k p q := by
    unfold Instruction
    generalize t.flow k = f at h ⊢
    cases f <;> first | contradiction | exact w
  exact ⟨pc,a,single h a⟩

structure Child (c : Context) (t : Text) (k : Nat) (callee : Text)
    (u q : Point) (cycles : Nat) where
  entry : At u ((c.child t k).pc callee 0)
  exitPC : At q (c.pc t (k+1))
  run : CT0Assembly.Certified (c.child t k) callee u q cycles

def callStep {callee : Text} {a b : Int} {imm : BitVec 26}
    (pc : At p (c.pc t k)) (w : Word c (t.op k).encode p u)
    (op : t.op k = .bl imm) (_enc : (t.op k).encode = t.words k)
    (flow : t.flow k = .call a b) (_resumeAt : b = (↑(k+1) : Int))
    (_within : k+1 < t.count) (nonempty : 0 < callee.count)
    (target : Card.Walk.Table.destination (c.pc t k) imm = c.pc callee 0)
    (child : Child c t k callee u q n) : Step c t k p q n := by
  have entry : At u (c.pc callee 0) := by
    simpa only [Context.pc,ite_eq_right (Nat.ne_of_lt nonempty),Context.child] using child.entry
  rw [op] at w
  let site : Call c t k callee p u := ⟨imm,target,pc,entry,w⟩
  let x : {inst : Instruction c t k p q // Exact (instruction inst) (1+n)} := by
    unfold instruction Instruction
    rw [flow]
    exact ⟨⟨callee,u,site,child.run.cert⟩,CT0Assembly.invoke site child.run⟩
  exact ⟨pc,x.val,x.property⟩

/-- Public register sets are represented by bits. Outside the set, hide the register. -/
def mask (m i : Nat) : Bool := !m.testBit i

theorem link {callee : Text} {imm : BitVec 26} {delta : BitVec 64}
    (within : k < t.count)
    (offset : CertiFFI.Card.Walk.Table.destination (BitVec.ofNat 64 (4*k)) imm = delta)
    (base : c.pc callee 0 = c.base t + t.entry + delta) :
    CertiFFI.Card.Walk.Table.destination (c.pc t k) imm = c.pc callee 0 := by
  rw [base,← offset]
  unfold CertiFFI.Card.Walk.Table.destination
  rw [Context.pc,ite_eq_right (Nat.ne_of_lt within),BitVec.add_assoc]

structure Labels where
  pubAt : Nat → Nat
  during : Nat → Nat
  restore : Nat → Nat
  childMask : Nat → Nat
  callee : Nat → Text

def subset (m n : Nat) := (m &&& n) == m

theorem subsetAt {a b : Nat} (h : subset a b = true) {r : Nat}
    (bit : a.testBit r = true) : b.testBit r = true := by
  have eq := congrArg (fun n : Nat => n.testBit r) (eq_of_beq h : a &&& b = a)
  simpa [bit] using eq

def permitted (L : Labels) (t : Text) (k : Nat) : Bool :=
  let ok := fun x => subset x (L.during k ||| L.restore k)
  match t.flow k with
  | .next a | .jump a => ok (L.pubAt a.toNat)
  | .branch a b => ok (L.pubAt a.toNat) && ok (L.pubAt b.toNat)
  | .indirect _ => ok (L.pubAt t.count)
  | .jumpReg _ | .callReg _ _ => false
  | .trap => false
  | .call _ _ => ok (L.childMask k)

def checkTarget (L : Labels) (t : Text) (k : Nat) : Bool :=
  match t.flow k with
  | .jumpReg _ | .callReg _ _ => false
  | .call a b =>
    b == (↑(k+1) : Int) && decide (k+1 < t.count) && decide (0 < (L.callee k).count) &&
      match t.op k with
      | .bl imm => Card.Walk.Table.destination (BitVec.ofNat 64 (4*k)) imm ==
          BitVec.ofInt 64 (4*a)
      | _ => false
  | _ => true

def checkAt (L : Labels) (t : Text) (k : Nat) : Bool :=
  subset (L.during k) (L.pubAt k) && permitted L t k && checkTarget L t k

def Labels.check (L : Labels) (t : Text) := (List.range t.count).all (checkAt L t)

def Labels.point (L : Labels) (H : Nat → State → Prop) (a k : Nat) : Point :=
  ⟨mask (L.pubAt k),H a⟩

def Labels.after (L : Labels) (t : Text) (H : Nat → State → Prop) (a k y : Nat) : Point :=
  if ordinary (t.flow k) then L.point H (a+1) y else ⟨mask (L.childMask k),H (a+1)⟩

variable {L : Labels} {H : Nat → State → Prop} {a y : Nat}

theorem allowed (h : permitted L t k = true) (f : follows t k y = true) (r : Nat)
    (pub : (L.after t H a k y).secret r = false) :
    (L.during k ||| L.restore k).testBit r = true := by
  unfold permitted at h
  unfold follows at f
  unfold Labels.after at pub
  generalize t.flow k = v at h f pub
  cases v <;>
    simp only [ordinary, Labels.point, mask, ↓reduceIte, Bool.not_eq_false',
      Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h f pub <;> try contradiction
  · subst_vars; exact subsetAt h pub
  · subst_vars; exact subsetAt h pub
  · rcases f with e | e
    · rw [e] at h; exact subsetAt h.1 pub
    · rw [e] at h; exact subsetAt h.2 pub
  · exact subsetAt h (by simpa [mask] using pub)
  · subst_vars; exact subsetAt h pub

theorem callInfo {d b : Int} (h : checkTarget L t k = true)
    (flow : t.flow k = .call d b) :
    b = (↑(k+1) : Int) ∧ k+1 < t.count ∧ 0 < (L.callee k).count ∧
      ∃ imm : BitVec 26, t.op k = .bl imm ∧
        Card.Walk.Table.destination (BitVec.ofNat 64 (4*k)) imm = BitVec.ofInt 64 (4*d) := by
  unfold checkTarget at h
  rw [flow] at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,?_⟩
  have op := h.2
  split at op
  · exact ⟨_,by assumption,eq_of_beq op⟩
  · contradiction

structure Static (L : Labels) (t : Text) : Prop where
  valid : L.check t = true
  pre : (List.range t.count).all (fun k => CT0Decode.precheck (mask (L.pubAt k)) (t.op k)) = true
  encoded : ∀ k, 0 ≤ k → k < t.count → (t.op k).encode = t.words k
  decode : CT0Decode.checked 0 t.count (fun k => mask (L.during k)) t.op = true

structure Facts (c : Context) (t : Text) (k : Nat) (p q : Point) (restore : Nat) : Prop where
  visit : CT0Decode.Visit c t k p q
  agree : ∀ i : Fin 31, restore.testBit i.val = true →
    ∀ s u, q.holds s → q.holds u → s.regs.gpr[i] = u.regs.gpr[i]

theorem evidence (v : Static L t) (lt : k < t.count) (edge : follows t k y = true)
    (facts : Facts c t k (L.point H a k) (L.after t H a k y) (L.restore k)) :
    CT0Decode.Evidence c t k (L.point H a k) (L.after t H a k y) (mask (L.during k)) := by
  have ok := List.all_eq_true.mp v.valid k (List.mem_range.mpr lt)
  simp only [checkAt,Bool.and_eq_true] at ok
  refine ⟨facts.visit,?_,?_,List.all_eq_true.mp v.pre k (List.mem_range.mpr lt)⟩
  · intro r g
    simp only [Labels.point,mask,Bool.not_eq_true'] at g ⊢
    cases h : (L.during k).testBit r with
    | false => rfl
    | true =>
      have pub := subsetAt ok.1.1 h
      exact pub.symm.trans g
  · intro x m p s u hs hu _
    have h := allowed ok.1.2 edge x.val p
    simp only [mask,Bool.not_eq_true'] at m
    exact facts.agree x (by simpa [m] using h) s u hs hu

def target : Flow Int → Int
  | .call d _ => d
  | _ => 0

def Linked (c : Context) (t : Text) (L : Labels) : Prop :=
  ∀ k, k < t.count → ordinary (t.flow k) = false →
    c.pc (L.callee k) 0 = c.base t + t.entry + BitVec.ofInt 64 (4 * target (t.flow k))

structure Inputs (L : Labels) (path : Path c t i j) (H : Nat → State → Prop) where
  events : CT0Decode.Events
  linked : Linked c t L
  dest : At (L.point H path.cycles j) (c.pc t j)
  facts : ∀ a k y n, path.visit a k y n →
    Facts c t k (L.point H a k) (L.after t H a k y) (L.restore k)
  child : ∀ a k y n, path.visit a k y n → ordinary (t.flow k) = false →
    Child c t k (L.callee k) (L.after t H a k y) (L.point H (a+(1+n)) y) n

theorem isCall (h : ordinary (t.flow k) = false) (edge : follows t k y = true) :
    t.flow k = .call (target (t.flow k)) y := by
  unfold follows at edge
  generalize t.flow k = v at *
  cases v <;> try contradiction
  simp only [beq_iff_eq] at edge
  rw [edge]
  rfl

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable {path : Path c t i j}

def step (v : Static L t) (d : Inputs L path H) (a k y n : Nat) (vis : path.visit a k y n) :
    Step c t k (L.point H a k) (L.point H (a+(1+n)) y) n := by
  obtain ⟨lt,edge,time⟩ := path.edge a k y n vis
  have facts := d.facts a k y n vis
  have pc := facts.visit.pc
  have enc := v.encoded k (Nat.zero_le _) lt
  let w := CT0Decode.word d.events c (t.op k) (L.point H a k) (L.after t H a k y)
    (mask (L.during k)) (CT0Decode.checkedAt v.decode k (Nat.zero_le _) lt)
    ((evidence v lt edge facts).input lt enc)
  cases h : ordinary (t.flow k) with
  | true =>
    rw [time h]
    have eq : L.after t H a k y = L.point H (a+1) y := by simp [Labels.after,h]
    exact localStep pc (eq ▸ w) enc h
  | false =>
    have ok := List.all_eq_true.mp v.valid k (List.mem_range.mpr lt)
    have flow := isCall h edge
    simp only [checkAt,Bool.and_eq_true] at ok
    have info := callInfo (L := L) ok.2 flow
    have site := info.2.2.2.choose_spec
    exact callStep pc w site.1 enc flow info.1 info.2.1 info.2.2.1
      (link lt site.2 (d.linked k lt h)) (d.child a k y n vis h)

def timed (v : Static L t) (d : Inputs L path H) :
    Timed path.route (L.point H 0 i) (L.point H path.cycles j) path.cycles := by
  have build := path.build (L.point H) 0
  rw [Nat.zero_add] at build
  refine build ?_ d.dest
  intro a k y n vis
  rw [Nat.zero_add]
  exact step v d a k y n vis

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LabelPlan
end
