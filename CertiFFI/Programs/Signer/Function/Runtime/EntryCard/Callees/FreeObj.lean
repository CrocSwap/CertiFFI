/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Defs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Trace

/-! D2712. Function-entry contract of the direct free (`lean_free_object`
into `mi_free`'s local path, IsCanonical +0xa4, return +0xa8). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine OSWitness.Deploy
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed InFootX)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open IsaWitness.Std (State)
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- The PCs of the 30-step path. -/
def freeRegion (e : FreeObj.Ent) (pc : VA) : Prop :=
  ∃ j < FreeObj.fastLen, pc = e.b + FreeObj.pcOf (FreeObj.idx j)

/-- The caller's return address `X30`: 4-aligned, low, outside the path and its writes. -/
def freeLink (e : FreeObj.Ent) : Prop :=
  e.g0[30].toNat % 4 = 0 ∧ e.g0[30].toNat + 4 ≤ 2 ^ 55 ∧ ¬ freeRegion e e.g0[30] ∧
    ∀ j < 4, ¬ e.foot (e.g0[30] + BitVec.ofNat 64 j)

/-- The bytes the call fetches, loads or stores. -/
def freeWork (e : FreeObj.Ent) (v : VA) : Prop :=
  InFootX (e.b + FreeObj.foEntry) FreeObj.foLen v ∨ InFootX (e.b + FreeObj.mfEntry) FreeObj.mfLen v ∨
    (∃ r ∈ e.loads, InFootX r.1 r.2 v) ∨ e.foot v

/-- Entry predicate of the direct free. `e` names the entry values. `FreeObj.Ent.Ok` holds the
guards (constructor tag, page owned by this thread, `used ≥ 2`). `FreeObj.Inv e s 0 s` holds the
machine facts of the entry state. -/
structure XF (r : LaunchRecord) (P : VA → Prop) (e : FreeObj.Ent) (k : LinuxK) (s : State) :
    Prop where
  env : Environment r P k s
  covers : ∀ v, freeWork e v → P v
  system : SysEntry s
  base : e.b = r.base
  pc : s.regs._PC = e.b + FreeObj.foEntry
  ok : e.Ok
  link : freeLink e
  entry : FreeObj.Inv e s 0 s

/-- Return facts: the byte view is the entry view after the three stores (`[pg + 24] := obj`,
`[obj] := head`, `[pg + 16] := used - 1`), the caller continues, and every low byte outside the
tag-closed stores keeps its content. -/
def freePost (r : LaunchRecord) (e : FreeObj.Ent) (k : LinuxK) (s t : State) : Prop :=
  (∀ q : VA, CertiFFI.Card.Rules.Release.Export.KitMem.Untagged q →
    IsaWitness.Std.Translate.el0ReadByte? (IsaWitness.Std.Cycle.seeReset t) q =
      e.viewAt FreeObj.fastLen q) ∧
  Continues e.foot s t ∧
  CertiFFI.Card.CardFrame r.os.space Low (TagClosed e.foot) 0 k (userSide s) k (userSide t)

/-- D2712 (a), direct free. From every admitted entry, one uninterrupted execution of at most 30
cycles first returns to the caller's `X30`, stays in the 30 path words, and changes only
tag-closed store bytes at every step. -/
def FreeObjProgress : Prop :=
  ∀ r P e k s, XF r P e k s →
    confined r.main FreeObj.fastLen e.g0[30] (freeRegion e) (fun _ => e.foot)
      (freePost r e k s) k s

/-- The entry predicate is inhabited. -/
def FreeObjWitness : Prop := ∃ r P e k s, XF r P e k s

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
