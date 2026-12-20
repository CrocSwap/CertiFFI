/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Listing
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.StaticSys
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Listings
open CertiFFI.Card.Walk hiding Text
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.System.Missing11
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 20000

/-- Returns need the indirect frame. A TPIDR read has its own step
theorem because its system calls are outside the ordinary path inventory. -/
def protectedLocs (op : Op) :=
  match op with
  | .ret _ => rebuildAvoid ++ fpLocs
  | _ => rebuildAvoid ++ fpLocs ++ btLocs

def tlsDest : Op → Option (BitVec 5)
  | .mrs x => some x.rt
  | _ => none

def Frame (op : Op) (w : BitVec 32) : Prop :=
  match tlsDest op with
  | some rt => classifyForm w = some Mrs.form ∧ Mrs.encode (Step.tpidrFields rt) = w ∧
      rt.toNat < 31
  | _ => ChecksFor (protectedLocs op) w

def checkFrame (op : Op) (w : BitVec 32) : Bool :=
  match tlsDest op with
  | some rt => decide (classifyForm w = some Mrs.form ∧ Mrs.encode (Step.tpidrFields rt) = w ∧
      rt.toNat < 31)
  | _ => writesOkL (protectedLocs op) w && (candidates w).all fun f =>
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
    exact of_decide_eq_true h

local instance (w : BitVec 32) : Decidable (regFields357S w read357S) := by
  unfold regFields357S read357S SysGen.NotImpDefEnc NotPmxevCntrEnc
  infer_instance

def sysCheck (w : BitVec 32) : Bool :=
  decide (regFields357S w read357S)

def checkWord (w : BitVec 32) : Bool :=
  Push.clsOk w && (Push.miscOk w || (DecRef.miscOkR w && sysCheck w)) &&
    CardNoRetry.NonRaiserWord w && decide (w.extractLsb' 12 20 ≠ eretTop)

structure StaticAt (t : Text) (i : Nat) : Prop extends t.ValidAt i where
  static : LineCert.WordStatic (t.words i)
  nr : CardNoRetry.NonRaiserWord (t.words i) = true
  notEret : (t.words i).extractLsb' 12 20 ≠ eretTop
  frame : Frame (t.op i) (t.words i)

def checks (t : Text) (i : Nat) : Bool :=
  t.check i && checkWord (t.words i) && checkFrame (t.op i) (t.words i)

theorem staticAt {t : Text} (h : (List.range t.count).all (checks t) = true)
    {i : Nat} (hi : i < t.count) : StaticAt t i := by
  have all := List.all_eq_true.mp h
  have row := all i (List.mem_range.mpr hi)
  simp only [checks, Bool.and_eq_true] at row
  have base : (List.range t.count).all t.check = true :=
    List.all_eq_true.mpr fun j hj => by
      have q := all j hj
      simp only [checks, Bool.and_eq_true] at q
      exact q.1.1
  obtain ⟨⟨_,word⟩,frame⟩ := row
  simp only [checkWord, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at word
  obtain ⟨⟨⟨cls,misc⟩,nr⟩,ne⟩ := word
  refine ⟨Text.valid base hi,?_,nr,ne,frame_sound frame⟩
  rcases misc with m | ⟨m,sys⟩
  · exact Push.wordStatic_of_ok cls m
  · exact DecRef.wordStatic_of_okR cls m (of_decide_eq_true sys)

end CertiFFI.Programs.Signer.Runtime.Listings
end
