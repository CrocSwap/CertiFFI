/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Defs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Ent

/-! D2712. Function-entry contract of the warm small-object allocation
(`lean_alloc_small_object_core`, IsCanonical +0x64, return +0x68). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine OSWitness.Deploy
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed InFootX)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open IsaWitness.Std (State)
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- The bytes the call fetches, loads or stores. -/
def allocWork (e : Alloc.Ent) (v : VA) : Prop :=
  InFootX (e.b + Alloc.entryV2) Alloc.warmBytes v ∨ (∃ r ∈ e.loads, InFootX r.1 r.2 v) ∨ e.foot v

/-- Entry predicate of the warm allocation. `e` names the entry values. `P` is the caller's
working set and must contain the call's own bytes. -/
structure XA (r : LaunchRecord) (P : VA → Prop) (e : Alloc.Ent) (k : LinuxK) (s : State) :
    Prop where
  env : Environment r P k s
  covers : ∀ v, allocWork e v → P v
  system : SysEntry s
  base : e.b = r.base
  ok : e.Ok
  link : e.RetOk
  entry : Alloc.Entry e s

/-- Return facts: `X0` is the popped block, the byte view is the entry view after the seven
stores, the caller continues, and every low byte outside the tag-closed stores keeps its content. -/
def allocPost (r : LaunchRecord) (e : Alloc.Ent) (k : LinuxK) (s t : State) : Prop :=
  t.regs.gpr[0] = e.blk ∧
  (∀ q : VA, CertiFFI.Card.Rules.Release.Export.KitMem.Untagged q →
    IsaWitness.Std.Translate.el0ReadByte? (IsaWitness.Std.Cycle.seeReset t) q =
      e.viewAt Alloc.warmLen q) ∧
  Continues e.foot s t ∧
  CertiFFI.Card.CardFrame r.os.space Low (TagClosed e.foot) 0 k (userSide s) k (userSide t)

/-- D2712 (a), allocation. From every admitted entry, one uninterrupted execution of at most 27
cycles first returns to the caller's `X30`, stays in the 27 words, and changes only tag-closed
store bytes at every step. -/
def AllocProgress : Prop :=
  ∀ r P e k s, XA r P e k s →
    confined r.main Alloc.warmLen e.g0[30] e.Region (fun _ => e.foot) (allocPost r e k s) k s

/-- The entry predicate is inhabited. -/
def AllocWitness : Prop := ∃ r P e k s, XA r P e k s

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
