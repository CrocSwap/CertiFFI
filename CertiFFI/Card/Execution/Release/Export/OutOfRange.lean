/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.OutOfRangeDefs
public import CertiFFI.Card.Execution.Release.Export.FaultQuantity
public import IsaWitness.Release.Export.UserSplitFrame
public import IsaWitness.ModelIface.Step.Export.UserMappedLoad
public import IsaWitness.ModelIface.Step.Export.UserEightRead

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.Release.Instruction.Lanes.Split (ready frame)
namespace CertiFFI.Card.Execution.Memory.Atomic.OutOfRange
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

theorem beyond {a : AccessDescriptor} (kind : a.acctype = .AccessType_GPR)
    (al : Bool) : config.vaOutOfRange (accessOf a al) B = true := by
  unfold accessOf
  rw [kind]
  cases al <;> rfl

theorem scopeAt {a : AccessDescriptor} (sc : InScope start 0#64 a config)
    (kind : a.acctype = .AccessType_GPR) : InScope start B a config where
  cfg := by rw [← sc.cfg]; rfl
  el0 := sc.el0
  nonsecure := sc.nonsecure
  kind := sc.kind
  plain := sc.plain
  s1on := sc.s1on
  execEL0 := sc.execEL0
  aarch64 := sc.aarch64
  aa64el0 := sc.aa64el0
  noA32 := sc.noA32
  curSS := sc.curSS
  noSPE := sc.noSPE
  debugQuiet := sc.debugQuiet
  descMem := by
    intro x h
    simp [translate, beyond kind] at h

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

theorem terminalAt {a : AccessDescriptor} (sc : InScope start B a config)
    (kind : a.acctype = .AccessType_GPR) :
    ∀ x, Frame start x → ∃ ad u,
      AArch64_TranslateAddress B a (IsAligned__1 B 8) 8 x = .ok ad u ∧ IsFault ad = true ∧
      ∃ t, AArch64_Abort B ad.fault u = .error (.User (.Error_ExceptionTaken ())) t ∧
        terminal t := by
  have faults (al : Bool) (alt : Alt)
      (h : alt ∈ (translate config (memOf start) (accessOf a al) B).alts) :
      (∃ k l, alt.outcome = .fault k l) ∧ alt.update = none := by
    simp [translate, beyond kind] at h
    subst alt
    exact ⟨⟨_,_,rfl⟩,rfl⟩
  intro x fr
  obtain ⟨ad,u,tr,bad,t,ab,cfg,pref,trace,alt,ha,mem⟩ :=
    abort_terminal_readyV3 (n := 8) ⟨ready,frame⟩ sc rfl (.inl kind) (IsAligned__1 B 8)
      (fun alt h => (faults _ alt h).1) x fr
  rw [(faults _ alt ha).2] at mem
  exact ⟨ad,u,tr,bad,t,ab,cfg,pref,trace,mem⟩

omit [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Arch.S3Straddle.Facts] in
theorem preserve {t : State} (ht : terminal t) (q : BitVec 64) :
    el0ReadByte? t q = el0ReadByte? start q := by
  have eq : memOf t = memOf start := by unfold memOf; rw [ht.2.2.2]
  unfold el0ReadByte?
  rw [ht.1, eq, ht.2.2.2]

end CertiFFI.Card.Execution.Memory.Atomic.OutOfRange
