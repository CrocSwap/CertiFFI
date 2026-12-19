/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Never
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

variable {r : LaunchRecord} {s t : State} {c : CycleObs}
  {ys : List State} {cs : List CycleObs}

theorem Replay.of_regs (hs : Replay s)
    (ht : t.regs.bank_BitVec_64 .TCR_EL2 = s.regs.bank_BitVec_64 .TCR_EL2)
    (ht2 : t.regs.bank_BitVec_64 .TCR2_EL2 = s.regs.bank_BitVec_64 .TCR2_EL2)
    (ha : t.regs.bank_BitVec_64 .SCTLR_EL2 = s.regs.bank_BitVec_64 .SCTLR_EL2) :
    Replay t := by
  unfold Replay
  rw [ht, ht2, ha]
  exact hs

theorem Miss.one (hc : c.start = s) (hp : c.post = t)
    (he : s.regs.PSTATE.EL = 0#2) (step : SailCycleV42 Rat s t)
    (hpc : s.regs._PC ≠ r.base + BitVec.ofNat 64 Facts.postSealRootOff)
    (rs : Replay s) (rt : Replay t) (bs : Bare s) (bt : Bare t) :
    Miss r s [t] [c] := by
  subst s t
  refine ⟨⟨c,rfl,rfl⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|j) d hd
    · simp at hd
      subst d
      rfl
    · simp at hd
  · simpa using he
  · simpa using step
  · simpa using (show c.pc ≠ _ from hpc)
  · simp [rs, rt]
  · simp [bs, bt]

theorem Miss.cons (hc : c.start = s) (hp : c.post = t)
    (he : s.regs.PSTATE.EL = 0#2) (step : SailCycleV42 Rat s t)
    (hpc : s.regs._PC ≠ r.base + BitVec.ofNat 64 Facts.postSealRootOff)
    (rs : Replay s) (bs : Bare s) (tail : Miss r t ys cs) :
    Miss r s (t :: ys) (c :: cs) := by
  subst s t
  obtain ⟨_, posts, starts, els, steps, pcs, replays, bares⟩ := tail
  refine ⟨⟨c,rfl,rfl⟩, by rw [List.map_cons, posts], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|j) d hd
    · simp at hd
      subst d
      rfl
    · exact starts j d (by simpa using hd)
  · exact List.forall_mem_cons.mpr ⟨he, els⟩
  · exact List.forall_mem_cons.mpr ⟨step, steps⟩
  · exact List.forall_mem_cons.mpr ⟨hpc, pcs⟩
  · exact List.forall_mem_cons.mpr ⟨rs, replays⟩
  · exact List.forall_mem_cons.mpr ⟨bs, bares⟩

end CertiFFI.Programs.Signer.Runtime.T3
