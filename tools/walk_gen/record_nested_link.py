# SPDX-License-Identifier: Apache-2.0
"""Apply a placed framed return at the exact state of a recorded child call."""
import re

from .function_entry import _camel_name, require


def finish(parent, child, i, bind):
    require((i, child.spec.symbol) in parent.calls and len(child.returns) == 1 and child.calls,
            "expected one linked framed child")
    post = re.fullmatch(r"([\w.]+)\.Post (\(.*\))", bind.post)
    require(post and bind.pre.endswith(f"{post[1]}.Requirements E {bind.base} {post[2]}"),
            "requirements and post must refer to the same call")
    name = _camel_name(child.spec.symbol)
    frame = child.spec.frame
    reserve = child.depth - frame
    require(reserve > 0 and reserve % 2 == 0, "expected a pair of equal nested frames")
    return f"""  have image := site.image
  have ret := site.ret
  rw [ctx.loc{i}] at req image ret ⊢
  rw [ctx.common]
  have grant := Linked.subBudget (size := {frame}) p (by decide)
  have budget : ByteBudget E c.s₀ ({post[2]}.sp - {reserve}#64) {reserve // 2} := by
    rw [loc.stack]
    unfold SHA.Hmac.stack Linked.ref Call.ref at grant
    rw [show c.sp - {frame}#64 - {reserve}#64 =
      c.sp - {frame}#64 - {reserve // 2}#64 - {reserve // 2}#64 by bv_omega]
    exact grant
  have saved : {post[2]}.init.g[30] = lr := by
    change (linked (pcAt base {i}) {bind.snap}).g[30] = lr
    simp only [linked,Vector.getElem_setIfInBounds,ite_true,lr]
  rw [← saved] at cont low
  have body := Indexed.returned{name} (c := {post[2]}) ctx.placed image req
    cont low ret ctx.code ctx.stores budget z
  rw [saved] at body
  first
  | exact RecordedContract.conseq (by rintro _ rfl; exact ⟨ready,snap⟩) (body k) (fun _ x => x)
  | exact RecordedContract.conseq (by rintro _ rfl; exact ⟨ready,snap⟩) body (fun _ x => x)
"""
