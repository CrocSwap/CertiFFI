/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemSet2D
public import CertiFFI.Card.Execution.Release.Export.BranchProof
public import CertiFFI.Card.Execution.Release.Export.ExclPairSuccess
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ)
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl
open IsaWitness.Std.Cycle.Proof.S3V2 IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Instruction.Syndrome
open IsaWitness.Std.Translate.Proof

def pairSupport (_ : Footprint) (x : State) : Prop :=
  DataMemoryBacked x ∧ Mem.Store.MemPremises x

abbrev PairOrder := OrderedWith pairSupport

private theorem writeFirst {W : Footprint} {x t : State} (hd : W.Pairwise Exception.Disj)
    (hi : ExecInvW W x t) (g : State → Regs → Regs) (rt : BitVec 5)
    (sub : CensusSet W g (xFp rt)) (fr : ∀ s, (xFp rt).Frames (g s)) :
    ExecInvW W x {t with regs := g t t.regs} := by
  have dis : ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ xFp rt,
      LocAlg.overlap r l = false := by
    have all : ∀ i : Fin 31, ∀ r ∈ Exception.Iesb.entryReadLocs,
        LocAlg.overlap r (.gpr i) = false := by decide +kernel
    unfold xFp
    split
    · simpa only [List.forall_mem_singleton] using all _
    simp
  have leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have hw : ExecW x {t with regs := g t t.regs} :=
    leaves.prog_runOK_execInvTS_sets (E := fun _ => True) (cs := []) (rks := [])
      (Q := fun _ _ => True) (Term := fun _ => False) x W hd
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (.setRegs g (xFp rt) .done) (.inl ⟨dis, trivial⟩) (ProgSetsSatI.setRegs sub .done)
      (.setRegs .done) (.setRegs .done) trivial (.setRegs fr .done) trivial t hi
  have rc : RestoreComposeMono.Facts := inferInstance
  exact ⟨⟨hw, fun k hk => LocAlg.agreeAt_trans (hi.1.2 k hk)
    (LocAlg.agreeAt_symm (LocAlg.frames_unchanged (fr t) (dis k hk) t.regs))⟩,
    rc.restore_trans hd _ _ _ hi.2 (rc.restore_frame_mono sub.1 (fr t t.regs))⟩

private theorem read8 {W : Footprint} {x s : State} (sup : pairSupport W x)
    (hi : ExecInvW W x s) {va : BitVec 64} {a : AccessDescriptor}
    (q : ErrorCallQ s (.mem (.read va 8 a))) : MemReadPremise s va 8 a := by
  have leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have ok : PartTakenQ s (.mem (.read va 8 a)) := q.scope
  exact leaves.memReadPremise_of_readQ_any sup.1 sup.2 hi (readQ_of ok)

theorem exclReads64 (rt rt2 : BitVec 5) (addr : BitVec 64) (a : AccessDescriptor)
    (gpr : a.acctype = .AccessType_GPR) (ex : a.exclusive = true) (al : IsAligned__1 addr 16 = true)
    {p : Prog} (hp : Prog.Returns p) :
    PairOrder (.call (fun _ => .mem (.read (Sail.BitVec.addInt addr 0) 8 a)) fun v =>
      setX rt v (.call (fun _ => .mem (.read (Sail.BitVec.addInt addr 8) 8 a)) fun w =>
        setX rt2 w p)) := by
  have zero : Sail.BitVec.addInt addr 0 = addr := by
    erw [IsaWitness.Std.Mem.Store.addInt_natCast addr 0]
    simp
  rw [zero]
  intro W x ks sup hd he hc hs hf G ha s hi hg
  cases hc with | call hm hk => ?_
  cases hs with | call sk => ?_
  cases hf with | call fk => ?_
  have q := ha.1 s hg
  change RunOK2 _ _ _ (((Call.mem (.read addr 8 a)).run >>= fun v =>
    (setX rt v (.call (fun _ => .mem (.read (Sail.BitVec.addInt addr 8) 8 a))
      fun w => setX rt2 w p)).run) s)
  refine runOK2_bind ((he _ s (hm s) hi q).1 (fun h => h)) ?_
  intro v t hr ht
  cases sk v with | setRegs sub _ => ?_
  cases fk v with | setRegs fr _ => ?_
  let g := fun (_ : State) => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt v
  let u := {t with regs := g t t.regs}
  have hu : ExecInvW W x u := writeFirst hd ht.1 g rt sub fr
  have q2 : ErrorCallQ u (.mem (.read (Sail.BitVec.addInt addr 8) 8 a)) :=
    (ha.2 v).1 u ⟨t, ⟨s, t, hg, hr, rfl⟩, rfl⟩
  obtain ⟨w, y, ok⟩ := exclPairSuccess hi.1.1.1 hu.1.1 (read8 sup hi.1 q)
    (read8 sup hu q2) gpr ex al hr rfl
  change RunOK2 _ _ _ (EStateM.bind (Mem_read (Sail.BitVec.addInt addr 8) 8 a)
    (fun w => (setX rt2 w p).run) u)
  rw [EStateM.bind, ok]
  obtain ⟨z, ret⟩ :=
    hp {y with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt2 w y.regs}
  change (setX rt2 w p).run y = _ at ret
  simp only [ret]
  trivial

end CertiFFI.Card.Execution.Release.Export.Faults
