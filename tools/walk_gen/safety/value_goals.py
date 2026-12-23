# SPDX-License-Identifier: Apache-2.0
"""Pure obligations for each decoded arm, including the zero-trip bypass."""
from .value_visit import Choice, product
from .value_bounds import candidates


def emit(em):
    inputs = " ".join(f"({n} : {t})" for n, t in em.inputs)
    args = " ".join(n for n, _ in em.inputs)
    names = [f"v{i}" for i in range(len(em.abi.values))]
    vs = " ".join(names)
    current = product(names)
    constraints = " ∧ ".join(candidates(em)) or "True"
    head = f"∀ {vs} : Nat, ({constraints}) → inv {current} → "
    fields = []

    def name(kind, node):
        return f"{kind}P{node.index}"

    def outcome(node):
        if em.program.paths[node.index].returns:
            return em.term(node.get(em.abi.result))
        return product(em.term(node.get(r)) for r in em.program.skeleton.carried)

    def declare(node, entry, guards=""):
        if isinstance(node, Choice):
            test = em.term(node.predicate)
            declare(node.yes, entry, guards + test + " → ")
            declare(node.no, entry, guards + "¬" + test + " → ")
            return
        result = outcome(node)
        def field(k, goal):
            fields.append(f"  {name(k, node)} : {'' if entry else head}{guards}{goal}")
        if em.program.paths[node.index].returns:
            field("bypass" if entry else "finish", result + " = answer")
        elif entry:
            field("init", "inv " + result)
        else:
            field("preserve", "inv " + result)
            field("decrease", f"rank {result} < rank {current}")

    declare(em.setup, True)
    declare(em.body, False)

    def proof(node, kind, guards="", depth=0):
        if isinstance(node, Choice):
            label = f"h{depth}"
            def arm(child, lemma):
                sub = proof(child, kind, guards + " " + label, depth+1)
                return f"· rw [{lemma} {label}] at e\n  " + sub.replace("\n", "\n  ")
            return "\n".join([f"by_cases {label} : {em.term(node.predicate)}",
                              arm(node.yes, "if_pos"), arm(node.no, "if_neg")])
        if em.program.paths[node.index].returns != (kind in ("finish", "bypass")):
            return "cases e"
        values = "" if kind in ("init", "bypass") else f" {vs} hb hi"
        return f"have result := g.{name(kind, node)}{values}{guards}\ncases e\nexact result"

    def reduce(kind, pad):
        entry = kind in ("init", "bypass")
        lines = []
        if not entry and len(names) > 1:
            lines.append("rcases v with ⟨" + ", ".join(names) + "⟩")
        if not entry and len(names) == 1:
            lines.append("let v0 := v")
        lines.append("unfold " + ("start" if entry else "visit") + " at e")
        lines.append("try dsimp only at e")
        lines.append(proof(em.setup if entry else em.body, kind))
        return ("\n" + " " * pad).join("\n".join(lines).splitlines())

    declarations = "\n".join(fields)
    return f"""
structure Goals {inputs} (answer : Nat) (inv : Values → Prop) (rank : Values → Nat) : Prop where
{declarations}

theorem onSkip {inputs} {{answer : Nat}} {{inv : Values → Prop}} {{rank : Values → Nat}}
    (g : Goals {args} answer inv rank) (y : Nat) (e : (start {args}).1 = .inl y) :
    y = answer := by
  {reduce('bypass', 2)}

theorem laws {inputs} {{answer : Nat}} {{inv : Values → Prop}} {{rank : Values → Nat}}
    (g : Goals {args} answer inv rank) (initial : Values)
    (e : (start {args}).1 = .inr initial) :
    ValueLoop.Laws (fun v => (visit {args} v).1) initial answer
      (fun v => bound {args} v ∧ inv v) rank := by
  refine ⟨⟨entryBound {args} initial e, ?_⟩, ?_, ?_, ?_⟩
  · {reduce('init', 4)}
  · intro v w ⟨hb, hi⟩ e
    refine ⟨stepBound {args} v w hb e, ?_⟩
    {reduce('preserve', 4)}
  · intro v w ⟨hb, hi⟩ e
    {reduce('decrease', 4)}
  · intro v y ⟨hb, hi⟩ e
    {reduce('finish', 4)}
"""
