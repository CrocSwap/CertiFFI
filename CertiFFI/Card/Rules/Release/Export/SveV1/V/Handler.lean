/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Register
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Walk
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.Internal.TakeException
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme

open IsaWitness.Std.SveV1 (RegisterExit registerPath)
open IsaWitness.Std.SveV1.RegisterExit (normal taken undef)
public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem bodyError {s z : State} {ex : exception} (phase : CycleExecReady s)
    (path : BodyPath s (.error (.User ex) z)) :
    (ex = .Error_Undefined () ∧ z.regs = s.regs) ∨
      (ex = .Error_ExceptionTaken () ∧ BttNotReset z.regs) := by
  haveI := stepSupplier
  have taken (t : State) (same : t.regs = s.regs) (el : BitVec 2) (rec : ExceptionRecord)
      (pc : BitVec 64) (eq : AArch64_TakeException el rec pc 0 t = .error (.User ex) z) :=
    Decode.takeException_user_eq el rec pc 0 t ex z
      (same ▸ phase.1.btt) (same ▸ phase.1.user.aarch64) eq
  cases path with
  | normal _ eq _ _ _ => cases eq
  | undef _ same eq => cases eq; exact .inl ⟨rfl, same⟩
  | vector t same el support eq =>
    obtain ⟨u, level, rec, hu, _, _, _, entry⟩ := vectorEntry t el support
    exact .inr (taken u (hu.trans same) level rec _ (eq.trans entry).symm)
  | fp t same el _ eq =>
    have user := phase.1.user
    obtain ⟨_, u, ⟨rec, level, _, _, rfl⟩, hu, lead⟩ :=
      IsaWitness.ModelIface.Step.S3CallSub.fpTrap_handoff el t
        (same ▸ user.noAArch32Above) (same ▸ user.aa64el0) (same ▸ user.aarch64)
    rw [fpEntry] at eq
    exact .inr (taken u (hu.1.trans same) level rec _ (eq.trans lead).symm)
  | bti t same _ eq =>
    have user := phase.1.user
    obtain ⟨_, u, ⟨rec, _, _, _, rfl⟩, hu, lead⟩ :=
      IsaWitness.Std.Exception.branchTargetException_handoff_with_record (pcBits t) t
        (same ▸ user.el0) (same ▸ user.noAArch32Above.2.2)
    exact .inr (taken u (hu.1.trans same) _ rec _ (eq.trans lead).symm)

variable {real : Type} [SailReal real] {w : BitVec 32} {k : DeltaKey} {s : State}

theorem registerHandler (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ready : Ready k s) (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (inv : ExecInvW [] s s)
    {ex : exception} {z : State}
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    CycleSynchronousEntryConfig z.regs ∧ KernelMaintainedCfg z.regs := by
  haveI := stepSupplier
  have path := registerPath (real := real) key hit ready phase enc matched
  rw [ran] at path
  rcases bodyError (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready k.desc.see phase)
      path with ⟨_, same⟩ | ⟨rfl, _⟩
  · rw [same]
    exact ⟨inv.1.1.2.1.1, seeKernel _ _ inv.1.1.2.2.1⟩
  · cases kind

theorem registerRelease (key : RegisterKey k) {floor : Option Int}
    (act : active w floor k = true) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (select w floor = some (.extra k) ∧
      ∃ p, registerLookup k = some p ∧ WordResult p w s) ∧
    RegisterExit ((__DecodeExecute (real := real) .__A64 w : SailM Unit) s) ∧
    NoME (__DecodeExecute (real := real) .__A64 w) s ∧
    KeepsBtt (__DecodeExecute (real := real) .__A64 w) s := by
  haveI := stepSupplier
  have hit := (activeHit act).1
  have sel := selectIff.mpr (activeHit act)
  have result := registerResult (real := real) key hit ready phase enc matched
  refine ⟨⟨sel, ?_⟩, result, ?_, ?_⟩
  · cases k <;> first | contradiction | skip
    case cntb => exact ⟨_, rfl, cntbSelected sel ready⟩
    case ptrue => exact ⟨_, rfl, ptrueSelected sel ready⟩
    case dup => exact ⟨_, rfl, dupSelected sel ready⟩
    case whilelo => exact ⟨_, rfl, whileloSelected sel ready⟩
  · unfold NoME
    cases result <;> rename_i eq _ <;> rw [eq] <;> rfl
  · intro _
    have path := registerPath (real := real) key hit ready phase enc matched
    cases result with
    | normal _ eq r => rw [eq]; exact r.1.btt
    | undef _ eq r => rw [eq]; exact r.1.btt
    | taken _ eq _ =>
      rw [eq] at path ⊢
      rcases bodyError (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready k.desc.see phase)
          path with ⟨h, _⟩ | ⟨_, btt⟩
      · cases h
      · exact btt

end CertiFFI.Card.Rules.Std.SveV1
