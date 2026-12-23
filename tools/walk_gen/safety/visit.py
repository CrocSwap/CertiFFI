# SPDX-License-Identifier: Apache-2.0
"""Join a placed call on a supplied prefix to a typed return relation."""
from .assembly import _term


def returned(*, pre, relation, cost, entry, result, kernel, good, det,
             call="edge", ready="ready", name="visit", counted=False):
    """Emit the application only. The caller supplies proofs of the entry
    predicate from the actual BL. With counted=True the contract produces
    a local count, and relation takes that count as its first argument.
    Keep the relational post and snapshot equation at the resumed state.
    """
    if counted:
        output, rule = "n,src,dst,out", "visitCounted"
        params, body = f"(R := {_term(relation)})", _term(result)
    else:
        output, rule = "src,dst,out", "visitReturned"
        params = f"(n := {_term(cost)})"
        body = f"(Assembly.returnedBody (R := {_term(relation)}) {_term(result)})"
    return f"""  obtain ⟨{output},{name}⟩ := Assembly.{rule}
    (A := {_term(pre)}) {params}
    {_term(kernel)} {_term(good)} {_term(det)} {_term(call)} {_term(ready)}
    {_term(entry)} {body}
  obtain ⟨post,view⟩ := {name}.endpoint {_term(kernel)}
  have resumed := {name}.resumed.next
  have complete := {name}.resumed.record log
"""
