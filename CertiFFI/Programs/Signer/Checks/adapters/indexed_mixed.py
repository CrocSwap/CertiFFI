# SPDX-License-Identifier: Apache-2.0
"""Extend the ordinary indexed deck with a single mixed system caller."""
from walk_gen.program import program
from walk_gen.ct0_widths import width
from walk_gen.emit_block import SYS_BLOCK_TAGS
from walk_gen.function_entry import _camel_name, require


def emit_mixed_plan(kernel, head, ordinary, overrides):
    """Keep system words out of ordinary step witnesses, including the tail slot."""
    symbol = head.symbol
    name = _camel_name(symbol)
    members = [s.symbol for s in ordinary]
    require(symbol not in members and len(members) == len(set(members)), "ambiguous mixed deck")
    rows = kernel.rows[symbol]
    calls = [i for i, row in enumerate(rows) if row.tag == "bl"]
    returns = [i for i, row in enumerate(rows) if row.tag == "ret"]
    require(len(calls) == len(returns) == 1, "expected a single call and return")
    call, ret = calls[0], returns[0]
    links = {i: dst for (src, i), dst in kernel.edges.items() if src == symbol}
    require(set(links) == {call} and links[call] in members, "missing linked child")
    require(call + 1 < ret and rows[ret].fields == (30,) and ret + 2 == len(rows)
            and rows[-1].tag == "sb", "expected an internal continuation and RET LR with trailing SB")
    widths = {width(row, overrides.get((symbol, i))) for i, row in enumerate(rows)
              if row.tag not in SYS_BLOCK_TAGS}
    require(widths == {8}, "mixed caller needs the shared default width")
    align, = widths
    return {
        "EnvelopePlan": _plan(name, align),
        "EnvelopeReplay": _replay(name, call, ret),
        "EnvelopeDispatch": _placement(name, call, ret, align),
        "EnvelopePlanDispatch": _dispatch(),
        "EnvelopeLinked": _consumer(name, align),
    }


def _plan(name, align):
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.FunctionalAdapter
public import {program().card}.Standalone.IndexedLayout

/-! Link the ordinary plan to the mixed envelope. A child may change its
return address. All reachable instruction addresses use the same text bases. -/
@[expose] public noncomputable section
namespace {program().card}.EnvelopePlan
open CertiFFI.Card.Walk CertiFFI.Card.Entry
open {program().gen}
open CT0Recorded CT0Route Standalone
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def texts := {name}.listing :: Indexed.texts
def access (c : Context) := planAt c Indexed.width texts

theorem width : Indexed.width {name}.listing = fun _ => {align} := rfl

theorem separated : ranges Shared.base texts = true := by by_distance

theorem included : texts ⊆ AllCT1.allListings := by
  simp only [texts, Indexed.texts, List.cons_subset, List.nil_subset, and_true]
  repeat' apply And.intro
  all_goals simp only [AllCT1.allListings, List.mem_cons, eq_self, or_true, true_or]

variable {{c u : Context}} {{l : Listing.Text}}

theorem placed (hc : c.base = Shared.base) : ranges c.base texts = true := by
  rw [hc]; exact separated

/-- The same lookup supplies the linked image word and the selected alignment,
even when the invocation context uses its own return sentinel. -/
theorem atWord (hc : c.base = Shared.base) (hu : u.base = c.base)
    (mem : l ∈ texts) (i : Nat) (hi : i < l.count) (a : CtSignArgs) :
    (imageEnv Load.layout a witnessImage).code (u.pc l i) (l.words i) ∧
    access c (u.pc l i) = some (l.op i, Indexed.width l i) := by
  have same : u.pc l i = c.pc l i := by
    simp only [Context.pc, ite_eq_right (Nat.ne_of_lt hi), hu]
  rw [same]
  refine ⟨?_, planAt_placed (width := Indexed.width) (placed hc) mem i hi⟩
  rw [Context.pc, ite_eq_right (Nat.ne_of_lt hi), hc]
  have known := included mem
  rw [← Shared.complete] at known
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp known
  exact (Load.symbol row.proof).code (Shared.located row hr) i hi

variable {{j : Nat}}

theorem miss (hc : c.base = Shared.base) (hj : j < {name}.listing.count) :
    Indexed.access c (c.pc {name}.listing j) = none :=
  planAt_miss_head (placed hc) hj

/-- The child's record already omits the continuation used by the return adapter. -/
theorem omit_eq (hc : c.base = Shared.base) (hj : j < {name}.listing.count) :
    omitPC (Indexed.access c) (c.pc {name}.listing j) = Indexed.access c := by
  funext pc
  unfold omitPC
  split
  · rename_i h
    rw [h,miss hc hj]
  · rfl

/-- Hiding an envelope stop preserves every linked child instruction. -/
theorem stoppedWord (hc : c.base = Shared.base) (hj : j < {name}.listing.count)
    (a : CtSignArgs) (l : Listing.Text) (mem : l ∈ Indexed.texts) (i : Nat) (hi : i < l.count) :
    (stopAt (imageEnv Load.layout a witnessImage) (c.pc {name}.listing j)).code
      (Shared.base l + l.entry + BitVec.ofNat 64 (4 * i)) (l.words i) := by
  have pos : c.pc l i = Shared.base l + l.entry + BitVec.ofNat 64 (4 * i) := by
    rw [Context.pc, ite_eq_right (Nat.ne_of_lt hi), hc]
  rw [← pos]
  refine ⟨(atWord (u := c) hc rfl (List.mem_cons_of_mem _ mem) i hi a).1,?_⟩
  intro eq
  have hit := Indexed.bound hc mem i hi
  rw [eq,miss hc hj] at hit
  contradiction

end {program().card}.EnvelopePlan
end
"""


def _replay(name, call, ret):
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().gen}.{name}Blocks
public import CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan

@[expose] public noncomputable section
namespace {program().card}.EnvelopeRows
open CertiFFI.Card.Entry
open {program().kernel}
open Gen.{name} Gen.{name}Blocks
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000


open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan

private def excluded (j : Nat) : Bool :=
  match shape (operands j) with
  | .unsupported => true
  | _ => false

/-- Every plan slot has a replay route. System words are covered by SysRun,
never by an ordinary Retired step. The trailing slot is not executed. -/
theorem replayPrefix : Prefix listing Gen.{name}.count := by
  have ordinary : ∀ i ∈ nonSysIndices, Replayable (operands i) := by
    simp only [nonSysIndices, List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | replay_row | simp
  have split : ∀ j : Fin Gen.{name}.count, j.val ∈ nonSysIndices ∨
      j.val = {call} ∨ j.val = {ret} ∨ excluded j.val := by decide +kernel
  intro i hi
  change Replayable (operands i)
  rcases split ⟨i,hi⟩ with h|h
  · exact ordinary i h
  change i = {call} ∨ i = {ret} ∨ excluded i at h
  rcases h with rfl|rfl|h
  · replay_row
  · replay_row
  intro E P p row
  have access := row.access
  unfold excluded at h
  cases eq : shape (operands i) <;> simp [eq] at h access

end {program().card}.EnvelopeRows
end
"""


def _placement(name, call, ret, align):
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().card}.EnvelopeScrub
public import {program().card}.EnvelopeReplay

@[expose] public noncomputable section
namespace {program().card}.EnvelopeRows
open CertiFFI.Card.Entry
open {program().kernel}
open Gen.{name} Gen.{name}Blocks
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {{base : BitVec 64}} {{plan : AccessPlan}}

theorem placementOfSlots
    (slots : ∀ j < Gen.{name}.count, plan (pcAt base j) = some (operands j,{align})) :
    Placement plan base (fun _ => {align}) ∧ plan (pcAt base {call}) = some (operands {call},{align}) := by
  have bound : ∀ j ∈ nonSysIndices, j < Gen.{name}.count := by decide +kernel
  exact ⟨⟨fun j h => slots j (bound j h), fun _ _ => by decide,
    fun _ _ => by decide, slots {ret} (by decide)⟩, slots {call} (by decide)⟩

end {program().card}.EnvelopeRows
end
"""


def _dispatch():
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().card}.EnvelopePlan
public import {program().card}.EnvelopeReplay
public import {program().card}.Standalone.IndexedDispatch

@[expose] public noncomputable section
namespace {program().card}.EnvelopePlan
open CertiFFI.Card.Walk
open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan {program().card}.CT0ReplayPlan CT0Route Standalone
set_option autoImplicit false

theorem prefixes : ∀ l ∈ texts, Prefix l l.count (Indexed.width l) := by
  intro l mem
  rcases List.mem_cons.mp mem with rfl|tail
  · rw [width]
    exact EnvelopeRows.replayPrefix
  exact Indexed.prefixes l tail

theorem dispatch (c : Context) : Dispatch (access c) := dispatchPlanAt c prefixes

end {program().card}.EnvelopePlan
end
"""


def _consumer(name, align):
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().card}.EnvelopeJoin
public import {program().card}.EnvelopeDispatch
public import {program().card}.EnvelopePlanDispatch
public import {program().card}.NonceStep
public import {program().card}.EntryPlacementWitness
public import {program().card}.LoadInner
public import {program().kernel}.ECDSA.LinkedCard

@[expose] public noncomputable section
namespace {program().card}.EnvelopeRows
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open {program().kernel}
open Gen.{name} Gen.{name}Blocks ECDSA
open {program().runtime} (LaunchRecord)
open OSWitness.Machine OSWitness.Linux IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
variable {{a : CtSignArgs}} {{r : LaunchRecord}} {{k : LinuxK}} {{s : State}}

open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open {program().runtime}.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Standard
open CertiFFI.Card.Walk.FirstReturn
open {program().result}
open {program().result} (Bytes)

theorem sharedBase : Shared.base listing = envBase Load.layout := by same_base

/-- Keep ordinary row checks on the child listings. Extend only the actual
record into the mixed plan, where system slots use separate system steps. -/
theorem Child.withEnvelope {{layout : CT0Route.Context}} {{ls : List Listing.Text}}
    {{width : Listing.Text → Nat → Nat}} {{c : Envelope.Call}}
    (child : Child Load.layout a witnessImage (CT0Recorded.planAt layout width ls) c)
    (apart : CT0Recorded.ranges layout.base (listing :: ls) = true) :
    Child Load.layout a witnessImage (CT0Recorded.planAt layout width (listing :: ls)) c :=
  fun start perms => (child start perms).extend
    (CT0Recorded.planAt_extend apart (List.subset_cons_self listing ls))

/-- Address selection is shared by all invocations. The return sentinel,
exit label and reset registers come from the admitted outer entry. -/
def context (a : CtSignArgs) (s : State) : CT0Route.Context :=
  ⟨Shared.base, a.ret, EntryCT0.ctSignExitSec a s, s.regs⟩

/-- At the linked image only the actual inner record is needed. The
indexed nonce, placement, replay and program use this same invocation. -/
theorem linkedContract {{F : ArmFull.Feature → Bool}} {{es : EcdsaSpec}}
    {{ctx : Bytes 200}} {{sk msg : Bytes 32}} {{nd : Option (Bytes 32)}}
    (prepare : CtSignX Load.layout a witnessImage F sk msg nd r k s → OnCore s →
      EntryY.AccessOK (ctFullScope Load.layout a) k s →
      Child Load.layout a witnessImage (Standalone.Indexed.access (context a s))
        (entryCall s es ctx sk msg nd)) :
    CtSignContract Replay.limit r Load.layout a witnessImage F es
      (nonceRfc6979_as_nonceCallee (Nonce.indexedLoad r a)) ctx sk msg nd k s := by
  let u := context a s
  have slots : ∀ j < Gen.{name}.count,
      EnvelopePlan.access u (pcAt (envBase Load.layout) j) = some (operands j,{align}) := by
    intro j hj
    change j < listing.count at hj
    have h := (EnvelopePlan.atWord (c := u) (u := u) (l := listing) rfl rfl
      List.mem_cons_self j hj a).2
    rw [CT0Route.Context.pc, ite_eq_right (Nat.ne_of_lt hj),
      show u.base listing = envBase Load.layout from sharedBase, EnvelopePlan.width] at h
    exact h
  obtain ⟨place,bl⟩ := placementOfSlots slots
  apply signContract (scalar := Linked.scalarBase) (tab := Linked.table Linked.shaBase)
    (Nonce.indexedLoad r a) witnessPlacement place bl (fun p op d => EnvelopePlan.dispatch u p op d)
  intro x core acc
  exact ⟨Linked.entryProgram es ctx x core acc,
    (prepare x core acc).withEnvelope (EnvelopePlan.placed rfl)⟩

end {program().card}.EnvelopeRows
end
"""


def emit_linked_result(kernel, head, child, modules):
    """Apply the recorded entry theorem at the one actual mixed call boundary."""
    targets = [callee for (parent, _), callee in kernel.edges.items() if parent == head.symbol]
    require(targets == [child.symbol], "unexpected envelope child")
    entry = _camel_name(child.symbol) + "BodyBinding"
    require("Card/CTKernel/Standalone/" + entry + ".lean" in modules, "missing recorded body binding")
    ns = program().card + ".EnvelopeRows"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().card}.EnvelopeLinked
public import {program().card}.SharedFacts
public import {program().card}.Standalone.{entry}

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Walk.FirstReturn CertiFFI.Card.Interrupt
open {program().kernel} ECDSA
open {program().result}
open {program().result} (Bytes)
open {program().runtime} (LaunchRecord)
open {program().runtime}.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Contract OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

section
variable [Load]
variable {{hp : Secp.CoprimeP}} {{cl : Secp.Closed hp}} {{ha : Secp.Assoc hp}}
  {{a : CtSignArgs}} {{r : LaunchRecord}} {{k : LinuxK}} {{s : State}} {{F : ArmFull.Feature → Bool}}
  {{sk msg : Bytes 32}} {{nd : Option (Bytes 32)}}

/-- Both body records use the same entry anchor and ordinary plan. The caller
supplies the actual start and access proofs after the envelope BL. -/
theorem recordedChild (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s) (core : OnCore s)
    (acc : EntryY.AccessOK (ctFullScope Load.layout a) k s) :
    Child Load.layout a witnessImage (Standalone.Indexed.access (context a s))
      (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd) :=
  fun start perms => Inner.recorded_atEntry hs (route := context a s) rfl ctx x core acc
    start perms (Inner.A.recorded_entryBodies hf hs (route := context a s) rfl ctx x perms)

/-- The mixed join derives both physical and uninterrupted return from this
child. Replay and ReturnForms use its record after extension to the outer plan. -/
theorem recordedContract (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200) :
    CtSignContract Replay.limit r Load.layout a witnessImage F (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee (Nonce.indexedLoad r a)) ctx sk msg nd k s :=
  linkedContract (fun x core acc => recordedChild hf hs ctx x core acc)

theorem recordedResult (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s) (core : OnCore s)
    (acc : EntryY.AccessOK (ctFullScope Load.layout a) k s) :
    CtSignResult Replay.limit r Load.layout a (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee (Nonce.indexedLoad r a)) ctx sk msg nd k s :=
  recordedContract (F := F) hf hs ctx ⟨x,core⟩ acc

end
section
attribute [local instance] Load.signed
variable {{hp : Secp.CoprimeP}} {{cl : Secp.Closed hp}} {{ha : Secp.Assoc hp}}

theorem recordedExercise (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (i : Fin 2) :
    CtSignResult Replay.limit Shared.r Load.layout Shared.args (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee (Nonce.indexedLoad Shared.r Shared.args))
      Shared.ctx (Shared.key i) Shared.msg none Shared.k (Shared.state i) :=
  recordedResult hf hs Shared.ctx (Shared.x i) (Shared.core i) (Shared.acc i)

end
end {ns}
end
"""
