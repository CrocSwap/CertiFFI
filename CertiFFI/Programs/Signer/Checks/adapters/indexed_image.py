# SPDX-License-Identifier: Apache-2.0
"""Map every functional image field to a listing in the ordinary plan."""
from walk_gen.program import program
import re

from walk_gen.function_entry import _camel_name, require


def _members(source, names):
    # The image declaration determines the fields and their order. The plan
    # determines the indices. Lean checks entry, count, words and relocation.
    header = "structure Image (E : Env) (root : BitVec 64) : Prop where"
    require(source.count(header) == 1, "expected one linked image")
    body = source.split(header)[1].strip().split("\n\n", 1)[0]
    fields = re.split(r"\n  (?=\w+ : )", body)
    require(fields[:2] == ["good : E.Safe", "det : CodeDet E.code"], "unexpected image header")
    result = []
    for field in fields[2:]:
        m = re.fullmatch(r"\w+ : mapped E root \w+ Gen\.(\w+)\.entry\s+"
                         r"Gen\.\1\.count Gen\.\1\.words", field)
        require(m and m[1] in names, "unmapped image dependency")
        result.append((m[1], names.index(m[1])))
    require(result and len(set(result)) == len(result), "missing or duplicate image member")
    return result


def emit_stopped_image(envelope, ordinary, source):
    """Hide the selected continuation while retaining the caller's linked image."""
    name = _camel_name(envelope.symbol)
    names = [_camel_name(s.symbol) for s in ordinary]
    require(name not in names and len(names) == len(set(names)), "ambiguous ordinary plan")
    members = _members(source, names)
    ns = program().card + ".EnvelopePlan"
    text = f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}
public import {program().card}.EntryPlacement
public import {program().kernel}.ECDSA.LinkedWitness

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Walk
open {program().kernel} Gen ECDSA.Linked
open CT0Route Standalone {name} {name}Blocks
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {{c : Context}} {{j : Nat}} {{a : CtSignArgs}}

theorem envelopePC (hc : c.base = Shared.base) (hj : j < listing.count) :
    c.pc listing j = pcAt (envBase witnessLayout) j := by
  rw [Context.pc, ite_eq_right (Nat.ne_of_lt hj), hc,
    show Shared.base listing = envBase witnessLayout by decide +kernel]
  rfl

theorem stoppedImage (hc : c.base = Shared.base) (hj : j < listing.count)
    (dis : CtSignDisjoint witnessLayout a) :
    Image (stopAt (imageEnv witnessLayout a witnessImage) (pcAt (envBase witnessLayout) j))
      witnessLayout.textBase := by
  rw [← envelopePC hc hj]
  constructor
  · exact stopAt_safe (imageEnv_safe dis) _
  · exact stopAt_det (imageEnv_det dis) _
"""
    for dep, index in members:
        text += f"""  · exact CT0Recorded.mappedOfMember (stoppedWord hc hj a)
      ⟨Gen.{dep}.listing, List.get_mem Indexed.texts ⟨{index}, by decide⟩, rfl, rfl, rfl, by decide +kernel⟩
"""
    return text + f"\nend {ns}\nend\n"
