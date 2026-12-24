# SPDX-License-Identifier: Apache-2.0
"""Specialize a recorded caller to its actual entry and return instruction."""
from walk_gen.program import program
import re

from walk_gen.function_entry import _camel_name, require


def emit_entry_return(plan, parent, children, edges):
    """Use one plan from entry through the return to the envelope continuation."""
    require(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", children.owner), "bad caller namespace")
    name, outer = _camel_name(plan.spec.symbol), _camel_name(parent)
    calls = [(pc, callee) for (caller, pc), callee in edges.items() if caller == parent]
    require(len(calls) == 1 and calls[0][1] == plan.spec.symbol and calls[0][0] >= 0,
            "expected one linked entry call")
    resume = calls[0][0] + 1
    local = set(children.calls)
    targets = dict(plan.calls)
    require(local and local < targets.keys() and len(targets) == len(plan.calls), "missing body sites")
    require(all(edges.get((plan.spec.symbol, pc)) == dest for pc, dest in plan.calls),
            "unlinked child schedule")
    sites = [b.site.rpartition(".")[2] for b in children.calls.values() if b.site]
    require(sites and all(re.fullmatch(r"[A-Z]\w*Site", key) for key in sites),
            "missing program projection for local children")
    args = " ".join("pr." + key[:-4].lower() for key in sites)
    locs = " ".join("(by same_base)" for pc in targets if pc not in local)
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().card}.Standalone.{name}Sites
public import {program().card}.Standalone.{name}EntryGrant
public import {program().card}.EntryPlacementWitness
public import {program().card}.LiveMapping
public import {program().card}.LoadInner
public import {program().kernel}.ECDSA.LinkedE1

@[expose] public noncomputable section
namespace {program().kernel}.{children.owner}
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt CertiFFI.Card.Walk.OpStep
open {program().card} {program().card}.Standalone
open {program().result}
open {program().result} (Bytes)
open {program().kernel}.Gen.{name}RecordedBlocks (Scope)
open {program().runtime} (LaunchRecord)
open {program().runtime}.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard IsaWitness.Std IsaWitness.Std.Cycle
open Gen.{outer}Blocks
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem recorded_atEntry {{hp : Secp.CoprimeP}} {{cl : Secp.Closed hp}} {{ha : Secp.Assoc hp}}
    (hs : Secp.VerifyKeySound hp cl ha)
    {{a : CtSignArgs}} {{F : ArmFull.Feature → Bool}} {{sk msg : Bytes 32}} {{nd : Option (Bytes 32)}}
    {{r : LaunchRecord}} {{k : LinuxK}} {{s : State}} {{route : CT0Route.Context}}
    (hc : route.base = Shared.base) (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope Load.layout a) k s) :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase Load.layout)
    let E := imageEnv Load.layout a witnessImage
    let P := ctDataScope Load.layout a
    let plan := Indexed.access route
    Start E c → Permissions E c →
    RecordedBodies plan E P (innerBase Load.layout) c →
    RecordedContract plan E (ctFullScope Load.layout a)
      (Gen.{name}Blocks.pcAt (innerBase Load.layout) 0) (pcAt (envBase Load.layout) {resume})
      (atSnap s c.init) (holds s (Post c)) := by
  intro c E P plan start p bodies
  obtain ⟨pr,valid⟩ := Linked.entryE1 hs ctx x core acc
  have root : Shared.base Gen.{name}.listing = innerBase Load.layout := by same_base
  let grant := LocalFrame.ofEntry hc (Secp.spec hp cl ha hs) ctx x p
  have scope := Scope.ofIndexed hc grant.stores root
  have children := grant.children k pr.image start p {args}
  have sites := recorded_composed hc grant.code root {locs}
    scope pr.image p pr.links bodies
  have lr : c.init.g[30] = pcAt (envBase Load.layout) {resume} := by
    simp [c, Envelope.Call.inner, linked, pcAt] <;> bv_omega
  have next : E.code (pcAt (envBase Load.layout) {resume}) (Gen.{outer}.words {resume}) :=
    witnessPlacement.symbol.code (envPlace Load.layout) {resume} (by decide)
  have low : (pcAt (envBase Load.layout) {resume}).toNat < 2^55 :=
    witnessPlacement.symbol.low x.system.disjoint (envPlace Load.layout) {resume} (by decide)
  rw [← lr] at next low
  have run := recorded_returns scope grant.frame children pr start p valid sites next low
  rw [lr] at run
  exact run.widen dataInFull

end {program().kernel}.{children.owner}
end
"""
