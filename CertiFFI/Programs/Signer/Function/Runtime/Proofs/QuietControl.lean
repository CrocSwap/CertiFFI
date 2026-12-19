/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.RseqBounds
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.KernelSeal
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)

private def window : WinSpec where
  entry _ := True
  ret _ := 0
  Rd _ a := a = 8
  Rx _ a := a = 128
  Rw _ _ := False
  F _ := FW

private def kernel : LinuxK :=
  { v1QuietK 1 rseqW with
    seccompFilters := sealLauncher.filters
    regions := fun _ => some ⟨⟨true, false, true⟩, .anon⟩ }

private theorem reg {a : VA × Nat × BitVec 32} (h : kernel.rseqReg 1 = some a) :
    a = (rseqW, 32, 0#32) := Option.some.inj h.symm

private theorem small {v : VA} (h : FW v) : v.toNat < 320 := by
  rcases h with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩ <;>
    simp [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

private theorem bounded {v : VA} (h : FW v) :
    ¬ InBuffers [⟨4096, vvarLen⟩] v := by
  have hv := small h
  rintro ⟨b, hb, i, hi, eq⟩
  simp only [List.mem_singleton] at hb
  subst b
  have he := congrArg BitVec.toNat eq
  have hlen : vvarLen = 16384 := by decide
  simp [hlen, BitVec.toNat_add, BitVec.toNat_ofNat] at hi he
  omega

private theorem admitted : Admissible 4096 sealLauncher window 1 kernel stS := by
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_, rfl⟩, ?_, ?_, ?_, ?_, lowHalf_FW,
    fun _ h => bounded h, ?_, fun _ _ h => h, fun _ _ h => h, ?_, ?_⟩
  · refine handled_7_11 (by rfl) ?_
    intro n hd _
    by_cases hn : n = 7 ∨ n = 11
    · exact hn
    · exact (hd (by simp [kernel, v1QuietK, v1Action, hn, sigDfl])).elim
  · exact fun _ _ => ⟨⟨⟨true, false, true⟩, .anon⟩, rfl, rfl⟩
  · exact fun _ _ => ⟨⟨⟨true, false, true⟩, .anon⟩, rfl, rfl⟩
  · exact fun _ h => False.elim h
  · rintro v (rfl | rfl | h)
    · exact .inr ⟨0, by decide, .inl rfl⟩
    · exact .inl ⟨0, by decide, rfl⟩
    · exact False.elim h
  · intro a ha v hv bad
    have e := reg ha
    subst a
    have hW : (kW 1).rseqReg 1 = some (rseqW, 32, 0xd428bc00#32) := rfl
    exact ((linuxQuiet_kW 1).rseq _ hW).2 v hv ⟨v, bad, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, fun _ h => False.elim h⟩
    · rintro v (rfl | rfl | h) hread
      · exact cardEntryS_stS.leafA 0 (by decide) hread
      · rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]
        exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.normalLeaf 128
          (by decide)
      · exact False.elim h
    · rintro _ rfl
      exact cardEntryS_stS.walks 0 (by decide)
    · rintro _ (rfl | rfl | h)
      · exact residentX_stS.1 8 (.inr ⟨0, by decide, .inl rfl⟩)
      · exact residentX_stS.1 128 (.inl ⟨0, by decide, rfl⟩)
      · exact False.elim h
    · rintro _ rfl
      exact residentX_stS.2 0 (by decide)
  · intro a ha
    have e := reg ha
    subst a
    have hm : space.content kernel (userSide stS) = (userSide stS).mem := by
      funext v
      change ((userSide stS).mem v <|> none) = _
      cases (userSide stS).mem v <;> rfl
    rw [hm]
    exact rseqCs_zero

private theorem footprint (r : LaunchRecord) {v : VA} (hv : FW v) :
    SignerFootprint { r with rseqArea := rseqW, vvar := 4096 } v := by
  refine ⟨lowHalf_FW v hv, ?_, ?_⟩
  · rintro ⟨w, he, i, hi, rfl⟩
    have h := small hv
    have hlen : vvarLen = 16384 := by decide
    rw [hlen] at hi
    simp [BitVec.toNat_add, BitVec.toNat_ofNat] at he
    omega
  · rintro ⟨w, he, hw⟩
    have hW : (kW 1).rseqReg 1 = some (rseqW, 32, 0xd428bc00#32) := rfl
    exact ((linuxQuiet_kW 1).rseq _ hW).2 v hv ⟨w, hw, he⟩

/-- Occupied input for quiet_of_entry. This small window exercises a real
read and fetch in stS, a live registration and a nonempty footprint.
It does not instantiate the deployed card or attest a Linux history. -/
theorem quiet_control (r : LaunchRecord) :
    ∃ (k : LinuxK) (W : WinSpec), Admissible 4096 sealLauncher W 1 k stS ∧
      k.rseqReg 1 = some (rseqW, 32, 0#32) ∧ W.Rd (userSide stS) 8 ∧
      W.Rx (userSide stS) 128 ∧ LinuxQuiet 1 (W.F (userSide stS)) k (userSide stS) ∧
      RseqCsIsolated 1 k := by
  refine ⟨kernel, window, admitted, rfl, rfl, rfl, ?_⟩
  refine quiet_of_entry admitted ?_ (fun _ h => footprint r h) ?_ ?_ ?_
  · intro a ha
    rw [reg ha]
    decide
  · exact fun a ha => congrArg Prod.fst (reg ha)
  · rintro w ⟨rg, hr, hb, _⟩
    cases hr
    simp at hb
  · intro a ha i hi
    refine ⟨?_, fun h => h, fun _ _ h => by cases h⟩
    rintro ⟨rg, hr, hb, _⟩
    cases hr
    simp at hb

end CertiFFI.Programs.Signer.Runtime.T3
