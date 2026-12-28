/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Listing
public import CertiFFI.Card.Walk.OpStep

/-! Static facts for the field routines. These routines contain no TLS reads. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop)
open IsaWitness.Release.Export.SvebM1b (writesOkL)
open IsaWitness.Release.Export.Walk (candidates pathCalls)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE.Static
open CertiFFI.Card.Walk hiding Text
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false

def protectedLocs (op : Op) :=
  match op with
  | .ret _ => rebuildAvoid ++ fpLocs
  | _ => rebuildAvoid ++ fpLocs ++ btLocs

def tlsDest : Op → Option (BitVec 5)
  | .mrs x => some x.rt
  | _ => none

def Frame (op : Op) (w : BitVec 32) : Prop :=
  match tlsDest op with
  | some _ => False
  | none => ChecksFor (protectedLocs op) w

def checkFrame (op : Op) (w : BitVec 32) : Bool :=
  match tlsDest op with
  | some _ => false
  | none => writesOkL (protectedLocs op) w && (candidates w).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k => decide (k ∈ pathCalls)

theorem frame_sound {op : Op} {w : BitVec 32} (h : checkFrame op w = true) : Frame op w := by
  unfold checkFrame at h
  unfold Frame
  cases e : tlsDest op with
  | none =>
    rw [e] at h
    rw [Bool.and_eq_true] at h
    exact ⟨h.1,h.2⟩
  | some rt =>
    rw [e] at h
    contradiction

structure StaticAt (t : Text) (i : Nat) : Prop extends t.ValidAt i where
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (t.words i) = true
  notEret : (t.words i).extractLsb' 12 20 ≠ eretTop
  frame : Frame (t.op i) (t.words i)

def checks (t : Text) (i : Nat) : Bool :=
  t.check i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (t.words i) &&
    decide ((t.words i).extractLsb' 12 20 ≠ eretTop) && checkFrame (t.op i) (t.words i)

theorem staticAt {t : Text} (h : (List.range t.count).all (checks t) = true)
    {i : Nat} (hi : i < t.count) : StaticAt t i := by
  have all := List.all_eq_true.mp h
  have base : (List.range t.count).all t.check = true :=
    List.all_eq_true.mpr fun j hj => by
      have row := all j hj
      simp only [checks,Bool.and_eq_true] at row
      exact row.1.1.1
  have row := all i (List.mem_range.mpr hi)
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at row
  exact ⟨Text.valid base hi,row.1.1.2,row.1.2,frame_sound row.2⟩

end CertiFFI.Programs.Signer.Function.CTKernel.FE.Static
end
