# SPDX-License-Identifier: Apache-2.0
"""Join a placed call on a supplied prefix to a typed return relation."""
from .assembly import _term


def returned(*, pre, relation, cost, entry, result, kernel, good, det,
             call="edge", ready="ready", name="visit"):
    """Emit the application only. The caller supplies proofs of the entry
    predicate from the actual BL and of the exact-length returned contract.
    Keep the relational post and snapshot equation at the resumed state.
    """
    return f"""  obtain ⟨src,dst,out,{name}⟩ := Assembly.visitReturned
    (A := {_term(pre)}) (n := {_term(cost)})
    {_term(kernel)} {_term(good)} {_term(det)} {_term(call)} {_term(ready)}
    {_term(entry)} (Assembly.returnedBody (R := {_term(relation)}) {_term(result)})
  obtain ⟨post,view⟩ := {name}.endpoint {_term(kernel)}
  have resumed := {name}.resumed.next
  have complete := {name}.resumed.record log
"""
