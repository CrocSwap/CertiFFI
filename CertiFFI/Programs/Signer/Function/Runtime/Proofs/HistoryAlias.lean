/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.HistoryFootprint
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.QuietControl

/-! A local obstruction to deriving WindowBody from Admissible alone.
The state has live read and fetch sets. No deployment is asserted to
execute it. The test changes the footprint without changing those sets. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

private def aliasByte := BitVec.ofNat 64 (2 ^ 56 + rseqW.toNat + 8)

private theorem raw_sep :
    aliasByte.getLsbD 55 = false ∧ ¬ InBuffers [⟨4096, vvarLen⟩] aliasByte ∧
    ¬ InBuffers (linuxRseq rseqW).kernelFields aliasByte ∧
    InBuffersT (linuxRseq rseqW).kernelFields aliasByte := by
  refine ⟨by decide, ?_, ?_, ⟨rseqW + 8, ⟨⟨rseqW + 8, 8⟩, by simp [linuxRseq],
    0, by decide, rfl⟩, by unfold TagAlias; decide⟩⟩
  · rintro ⟨b, hb, i, hi, eq⟩
    simp only [List.mem_singleton] at hb
    subst b
    have he := congrArg BitVec.toNat eq
    have hlen : vvarLen = 16384 := by decide
    simp [aliasByte, rseqW, hlen, BitVec.toNat_add, BitVec.toNat_ofNat] at hi he
    omega
  · rintro ⟨b, hb, i, hi, eq⟩
    simp only [linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    have he := congrArg BitVec.toNat eq
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp [aliasByte, rseqW, BitVec.toNat_add, BitVec.toNat_ofNat] at hi he <;> omega

/-- One kernel, the same EL0 state and two admissible windows. Enlarging
the footprint by just the tagged byte violates quiet. The added byte
is excluded by the signer's tag-closed footprint. -/
theorem admissible_alias (r : LaunchRecord) :
    ∃ (k : LinuxK) (W W' : WinSpec) (va : VA),
      stS.regs.PSTATE.EL = 0#2 ∧ W.entry (userSide stS) ∧ W'.entry (userSide stS) ∧
      W.Rd (userSide stS) 8 ∧ W.Rx (userSide stS) 128 ∧
      W'.Rd = W.Rd ∧ W'.Rx = W.Rx ∧ W'.Rw = W.Rw ∧
      (∀ w, W'.F (userSide stS) w ↔ W.F (userSide stS) w ∨ w = va) ∧
      Admissible 4096 sealLauncher W 1 k stS ∧ Admissible 4096 sealLauncher W' 1 k stS ∧
      LinuxQuiet 1 (W.F (userSide stS)) k (userSide stS) ∧
      ¬ LinuxQuiet 1 (W'.F (userSide stS)) k (userSide stS) ∧
      ¬ SignerFootprint {r with rseqArea := rseqW, vvar := 4096} va := by
  obtain ⟨k, w, ok, reg, rd, rx, quiet, _⟩ := quiet_control r
  let k' := {k with lazyFree := fun _ => False, stackReserve := fun _ => False}
  let W := {w with entry := fun _ => True}
  let W' := {W with F := fun u v => W.F u v ∨ v = aliasByte}
  have good : Admissible 4096 sealLauncher W 1 k' stS :=
    ⟨⟨ok.sealed.filter, ok.sealed.nnp, ok.sealed.dump, ok.sealed.single,
        ok.sealed.handlers, ok.sealed.locked⟩, ok.exec, ok.readOK, ok.writeOK, ok.inF, ok.low, ok.noVvar, ok.noRseq,
      fun _ _ h => h, fun _ _ h => h, ok.residentAtEntry, ok.rseqCsClear⟩
  obtain ⟨low, vvar, raw, tagged⟩ := raw_sep
  refine ⟨k', W, W', aliasByte, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.el,
    trivial, trivial, rd, rx, rfl, rfl, rfl, fun _ => Iff.rfl, good, ?_,
    ⟨quiet.handled, quiet.single, quiet.rseq, quiet.low, fun _ _ h => h⟩, ?_, ?_⟩
  · refine good.extend_footprint aliasByte low vvar ?_ (fun h => h) (fun h => h)
    intro a ha
    have eq := Option.some.inj (ha.symm.trans reg)
    subst a
    exact raw
  · intro h
    exact (h.rseq _ reg).2 aliasByte (.inr rfl) tagged
  · intro h
    obtain ⟨b, hb, alias⟩ := tagged
    exact h.2.2 ⟨b, alias, hb⟩

end CertiFFI.Programs.Signer.Runtime.T3
end
