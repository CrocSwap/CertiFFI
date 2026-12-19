/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvQuiet
public import OSWitness.Standard.V1Call
public import OSWitness.Standard.V1RseqIso

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open IsaWitness.Std (State)
open OSWitness.Standard OSWitness.Contract OSWitness.Machine OSWitness.Linux
set_option autoImplicit false

/-- On an asynchronous resume, the same Linux event preserves both
the interrupted view and the conditions needed for a later interrupt. -/
theorem quiet_resume {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {F : VA → Prop} {tid : Nat} {k l : LinuxK} {p t u : State}
    (quiet : LinuxQuiet tid F k (userSide t)) (iso : RseqCsIsolated tid k)
    (async : (entryOf p t).kind ≠ .sync)
    (event : (linuxOS vvar vdso fa).Event p t k tid (.resume u tid l)) :
    ViewKept (linuxOS vvar vdso fa) F k (userSide t) l (userSide u) ∧
      LinuxQuiet tid F l (userSide u) ∧ RseqCsIsolated tid l := by
  have noSvc : (entryOf p t).kind = .sync → (entryOf p t).ec ≠ 0x15#6 :=
    fun h => absurd h async
  have fields := V1RseqIso.linuxOS_event_resume_iso noSvc event
  have out := event_quiet (linuxQuietLaws_spine vvar vdso fa tid F) quiet noSvc
    (linuxOS_async_not_emulated async) event
  rcases out with ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, kept, q⟩
  · cases h
  · cases h
  cases h
  refine ⟨kept, q, ?_⟩
  obtain ⟨reg, regions, sync, owner⟩ := fields
  intro a ha i hi
  rw [reg] at ha
  simp only [VvarByte, regions, sync, owner]
  exact iso a ha i hi

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
