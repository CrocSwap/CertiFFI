# SPDX-License-Identifier: Apache-2.0
"""Connect the two segment families through recorded value induction."""
from .value_visit import Choice


def arm(si, node, entry, depth=0):
    em = si.em
    if isinstance(node, Choice):
        def child(side, rewrite):
            body = arm(si, side, entry, depth+1)
            return f"· rw [{rewrite} h{depth}]\n  " + body.replace("\n", "\n  ")
        return "\n".join([f"by_cases h{depth} : {em.term(node.predicate)}",
                          child(node.yes, "if_pos"), child(node.no, "if_neg")])
    guards = " ".join(f"h{i}" for i in range(depth))
    return (f"exact segment{node.index} l good det s {si.args} {' '.join(si.grants)} low lr "
            + ("" if entry else " ".join(si.values) + " hb ") + guards).rstrip()


def emit(si):
    em = si.em
    sk = em.program.skeleton
    head = f"(site img {sk.head})"
    scope = si.scope
    args = si.args
    params = f"""{{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) {si.binders} {si.assumptions}
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)"""
    calls = f"l good det s {args} {' '.join(si.grants)} low lr"
    def body(entry):
        return arm(si, em.setup if entry else em.body, entry).replace("\n", "\n  ")
    values = " ".join(si.values)
    unpack = ("  rcases v with ⟨" + ", ".join(si.values) + "⟩\n") if len(si.values)>1 else "  let v0 := v\n"
    dom = " → ".join(t for n, t in em.inputs)
    vs = " → ".join("Nat" for _ in si.values)
    curry = f"fun v => let {si.state} := v; "
    # An abstract list can exceed the representable address space. Restrict
    # the value goals to lengths obtained from the existing input grant.
    size = "a0.length ≤ 2^55 → " if si.array else ""
    specialize = f"have ready := goals {args}"
    if si.array:
        specialize += " (by have := inp.low; omega)"
    return f"""def Segment (img : Image) (plan : AccessPlan) (E : Env) (s : State)
    {si.binders} (pc : BitVec 64) (pre : State → Prop) (edge : (Nat ⊕ Values) × Nat) : Prop :=
  match edge.1 with
  | .inl y => Loop.ReturnedN plan E {scope} edge.2 pc pre (Done s y)
  | .inr w => RecordedContractN plan E {scope} edge.2 pc {head} pre (Head s {args} w)

theorem enterSegment {params} :
    Segment img plan E s {args} (site img 0) (atSnap s (initial s)) (start {args}) := by
  unfold start
  {body(True)}

theorem visitSegment {params} (v : Values) (hb : bound {args} v) :
    Segment img plan E s {args} {head} (Head s {args} v) (visit {args} v) := by
{unpack}  unfold visit
  try dsimp only
  {body(False)}

theorem prove (img : Image) (shape : Certify.ValueShape) (model : {si.domain})
    (fit : shape = abi) (inv : {dom} → {vs} → Prop) (rank : {dom} → {vs} → Nat)
    (goals : ∀ {si.binders}, {size}Goals {args} (model {args}).toNat
      ({curry}inv {args} {values}) ({curry}rank {args} {values})) :
    Spec img shape model := by
  refine ⟨fit, ?_⟩
  intro plan E s {args} l good det cur {' '.join(si.grants)} low lr
  {specialize}
  have first := enterSegment {calls}
  have step := visitSegment {calls}
  unfold Segment at first step
  cases e : (start {args}).1 with
  | inl y =>
    rw [e] at first
    have eq := onSkip {args} ready y e
    subst y
    exact ⟨_, first s cur (startSnap s)⟩
  | inr w =>
    rw [e] at first
    have all := ValueLoop.recorded (plan := plan) (scope := {scope}) (E := E)
      (head := {head}) (laws {args} ready w e)
      (fun v => (visit {args} v).2) (Head s {args}) (Done s)
      (by
        intro v y hv e'
        have h := step v hv.1
        rw [e'] at h
        exact h)
      (by
        intro v u hv e'
        have h := step v hv.1
        rw [e'] at h
        exact h)
    exact ⟨_, Loop.returnAfter first all s cur (startSnap s)⟩
"""
