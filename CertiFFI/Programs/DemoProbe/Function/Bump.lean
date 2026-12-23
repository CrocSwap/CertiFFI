/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Certify
public import CertiFFI.Card.Entry.CallSafety.Return
public import CertiFFI.Card.Entry.CallSafety.TransferOps

@[expose] public noncomputable section
namespace CertiFFI.Programs.DemoProbe.Function
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Machine
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000

structure Image where
  bumpPC : BitVec 64
  totalPC : BitVec 64

-- Each probe has its own loaded text at the platform entry.
def image : Image := ⟨0x48, 0x48⟩

def initial (s : State) : StateSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, Translate.el0ReadByte? (seeReset s)⟩

theorem startSnap (s : State) : atSnap s (initial s) s :=
  ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩

namespace Demo.bump

def abi : Certify.Shape := ⟨0, none, 0, 0⟩

def add : Listing.Op := .addImm ⟨1,0,0,1,0⟩

structure Loaded (img : Image) (plan : AccessPlan) (E : Env) : Prop where
  first : E.code img.bumpPC 0x91000400
  row : plan img.bumpPC = some (add, 1)
  last : Return.RetRow plan E (img.bumpPC + 4#64)

def result (s : State) (value : BitVec 64) : StateSnap :=
  { initial s with g := s.regs.gpr.setIfInBounds 0 value }

def Spec (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State),
    Loaded img plan E → E.Safe → CodeDet E.code → At E img.bumpPC s →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E 2 s dst ∧ Recorded plan E (fun _ => False) 2 s dst ∧
      dst.regs._PC = E.ret ∧ atSnap s (result s (f s.regs.gpr[0])) dst

theorem prove (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64)
    (fit : shape = abi) (value : ∀ x, x + 1 = f x) : Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s loaded good det start low lr
  have step := stepAddGprTimed good det (s₀ := s) (g := s.regs.gpr)
    (sp := s.regs.SP_EL0) (fl := none) (V := (initial s).V)
    ⟨1,0,0,1,0⟩ loaded.first loaded.last.code (continues_of_ok (by decide +kernel))
    (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel)
  rw [Transfer.addImm _ _ _ _ _ _ (by decide)] at step
  obtain ⟨t, _, run, atRet, post⟩ := step s start (startSnap s)
  have log : Recorded plan E (fun _ => False) 1 s t :=
    Recorded.noData run det start (op := add) (by exact loaded.first) loaded.row
      (by decide +kernel) (by decide +kernel) rfl
  let out := result s (s.regs.gpr[0] + 1)
  have p : Return.Prefix E 1 (img.bumpPC + 4#64) s out t :=
    ⟨run.toSysRun, atRet, post⟩
  have link : out.g[30] = E.ret := by
    simpa [out, result, Vector.getElem_setIfInBounds] using lr
  obtain ⟨dst, _, stop, snap, ret, trace⟩ :=
    Return.terminal (scope := fun _ => False) good det loaded.last p low link
  rw [← value]
  exact ⟨dst, run.append ret, log.append trace, stop, snap⟩

end Demo.bump

open scoped CertiFFI.Card.Entry.CallSafety.Certify
layout Demo from image using AAPCS64

def bump (x : BitVec 64) := x + 1
abbrev U := BitVec 64
certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi
  models bump by rfl

end CertiFFI.Programs.DemoProbe.Function
end
