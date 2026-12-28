/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Walk.Listing
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocsDefs

/-! Shared write and call checks for leaf instructions. A word must pass
the membership test for every matching form, including candidates on retry. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (calls_of_btiL formAvoidsOkPL_mem)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL)
open IsaWitness.Release.Export.Walk (candidates)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LeafForms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk
open CycleKeepsUserOk CycleKeepsUserSplitPL CycleKeepsUserSplitPT S3RebuildCfg S3Rebuild SvebM1b
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Release.Export.MemReadCallOk IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

def memory : List Form :=
  [LoadStore.LdpOffset.form, LoadStore.StpOffset.form, LoadStore.StrbImmU.form,
   LoadStore.LdrImmU.form, LoadStore.StrImmU.form]

def arithmetic : List Form :=
  [AddSubShift.Add.form, AddSubShift.Adds.form, AddSubShift.Sub.form, AddSubImm.Adds.form,
   AddSubCarry.Adc.form, AddSubCarry.Adcs.form, AddSubCarry.Sbc.form, AddSubCarry.Sbcs.form,
   AddSubImm.Add.form, AddSubImm.Sub.form, AddSubImm.Subs.form, AddSubShift.Subs.form]

def data : List Form :=
  [LogicalShift.And.form, LogicalImm.And.form, Bitfield.Sbfm.form, Bitfield.Ubfm.form,
   MoveWide.Movz.form, MoveWide.Movk.form, Conditional.Csel.form, Conditional.Csinc.form,
   LogicalShift.Orr.form, LogicalShift.Orn.form, MoveWide.Movn.form, Reversal.Rev.form]

private def writes (ls : List Loc) (f : Form) : Bool :=
  match fullInventory f with
  | none => true
  | some W => W.effects.writes.all fun x => ls.all fun l => l == .pstate .EL || !x.overlaps l

private def regOK (f : Form) : Bool :=
  writes (rebuildAvoid ++ (walkLocs ++ g4Locs)) f &&
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k => decide (k = .branchTargetException)

private def memOK (f : Form) : Bool :=
  writes (rebuildAvoid ++ walkLocs) f &&
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k =>
      decide (k = .branchTargetException) || decide (k = .spAlignmentFault) ||
        decide (k = .read) || decide (k = .readP) || decide (k = .write) ||
        decide (k = .writeP) || decide (k = .writePO)

private theorem memSafe : ∀ y ∈ memReadOkWrites15, ∀ l ∈ rebuildAvoid ++ walkLocs,
    y.overlaps l = false := by decide +kernel

private theorem memChecked : memory.all memOK = true := by decide +kernel
private theorem arithChecked : arithmetic.all regOK = true := by decide +kernel
private theorem dataChecked : data.all regOK = true := by decide +kernel

def accepts (mem : Bool) (w : BitVec 32) : Bool :=
  (candidates w).all fun f => decide (f ∈ if mem then memory else arithmetic ++ data)

theorem mem {w : BitVec 32} (h : accepts true w = true) :
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ walkLocs) w := by
  unfold accepts at h
  have ok (f : Form) (hf : f ∈ candidates w) :=
    Bool.and_eq_true_iff.mp (show memOK f = true from
      List.all_eq_true.mp memChecked f (of_decide_eq_true (List.all_eq_true.mp h f hf)))
  exact formAvoidsOkPL_mem (List.all_eq_true.mpr fun f hf => (ok f hf).1)
    (List.all_eq_true.mpr fun f hf => (ok f hf).2) memSafe

theorem reg {w : BitVec 32} (h : accepts false w = true) :
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs)) w := by
  have all : (arithmetic ++ data).all regOK = true := by
    rw [List.all_append, arithChecked, dataChecked]; rfl
  unfold accepts at h
  have ok (f : Form) (hf : f ∈ candidates w) :=
    Bool.and_eq_true_iff.mp (show regOK f = true from
      List.all_eq_true.mp all f (of_decide_eq_true (List.all_eq_true.mp h f hf)))
  exact formAvoidsOkPL_of_checkL (List.all_eq_true.mpr fun f hf => (ok f hf).1)
    (calls_of_btiL (List.all_eq_true.mpr fun f hf => (ok f hf).2))

/-- Keep reductions local to one half-open interval of word indices. -/
def Span (ok : Nat → Bool) (lo hi : Nat) :=
  ∀ k, lo ≤ k → k < hi → ok k = true

theorem Span.join {ok : Nat → Bool} {lo hi : Nat} (mid : Nat)
    (a : Span ok lo mid) (b : Span ok mid hi) : Span ok lo hi := by
  intro k l h
  exact (Nat.lt_or_ge k mid).elim (a k l) (fun m => b k m h)

theorem Span.ofAll {ok : Nat → Bool} {lo hi : Nat}
    (h : (List.range (hi - lo)).all (fun j => ok (lo + j)) = true) : Span ok lo hi := by
  intro k l u
  have eq := List.all_eq_true.mp h (k - lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le l] at eq

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LeafForms
end
