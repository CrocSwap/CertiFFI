/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCardWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6WA
/-!
# `Release.Export.CT0T6Joint`: D2049 joint witness of `Export.CT0T6.ct0V_of_words`

For every `real` with `SailReal.Laws`, the premises of `Export.CT0T6.ct0V_of_words` hold together
at `N = 1`: the LDP card word `wW` with labels `LX` (`L0`, `L1`), `DX` and `EW pubX pubMemX`, over
the full inventory (`Release.TwoRun.CT0T6WA`; the two entry states `stK true`/`stK false` with
different secret bytes are related at `L0`, `CT0T6WA.ct0V_witness_nonvacuous`).
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6Joint
open IsaWitness.Release IsaWitness.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate IsaWitness.Std.Leak
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.TwoRun CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6Witness CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6WA
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (pubBound)
set_option autoImplicit false

private theorem rn_mem (hn : CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.x0F.Rn.toNat < 31) :
    Loc.gpr ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.x0F.Rn.toNat, hn⟩ ∈ pubX := by
  have e : (⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.x0F.Rn.toNat, hn⟩ : Fin 31) =
      ⟨1, by decide⟩ :=
    Fin.ext (show CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.x0F.Rn.toNat = 1 by decide)
  rw [e]; decide

private theorem pubX_bound : ∀ l ∈ pubX, l ∈ pubBound := by
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · simp only [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.pubW, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with h | rfl | rfl
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact List.mem_append_left _ (by decide +kernel)
  · exact List.mem_append_left _ (ctlReads_sub_cyclePubP l h)

private theorem ew_bound : ∀ l ∈ (EW pubX pubMemX).lab.pub, l ∈ pubBound := fun _ hl =>
  pubX_bound _ (List.mem_filter.1 (List.mem_filter.1 hl).1).1

/-- **D2049 joint witness of `Export.CT0T6.ct0V_of_words`.** -/
theorem ct0V_of_words_witness (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (inv : InventoryWitnesses) (L D E : Nat → SLab) (w : Nat → BitVec 32) (N : Nat),
      (∀ k, k < N → SPairM eraseValue (D k) (D k) (E k) Eq
        (__DecodeExecute (real := real) .__A64 (w k) : SailM Unit)
        (__DecodeExecute (real := real) .__A64 (w k))) ∧
      (∀ k, k < N → ∀ s, (D k).sinv s →
        ∃ t, (__DecodeExecute (real := real) .__A64 (w k) : SailM Unit) s = .ok () t) ∧
      (∀ k, k < N → ∀ s s', SLow (L k) s s' →
        SLow (D k) (seeReset s) (seeReset s') ∧
          IsaWitness.Release.TwoRun.FetchReady (D k).lab.pubMem (seeReset s) ∧
          IsaWitness.Release.TwoRun.FetchReady (D k).lab.pubMem (seeReset s')) ∧
      (∀ k, k < N → ∀ s t, (L k).sinv s → UserCycle real inv s t → (L (k + 1)).sinv t) ∧
      (∀ k, k < N → ∀ s, (L k).sinv s → ∃ t, UserCycle real inv s t) ∧
      (∀ k, k < N → (E k).lab = (L (k + 1)).lab) ∧
      (∀ k, k < N → ∀ s s', Low (D k).lab s s' → Low (L (k + 1)).lab s s') ∧
      (∀ k, k < N → ∀ r, (L (k + 1)).lab.inv r) ∧
      (∀ k, k < N → ∀ r : Regs, r.PSTATE.BTYPE = 0#2 → (D k).lab.inv r) ∧
      (∀ k, k < N → ∀ s, (D k).sinv s → WordCore (w k) s) ∧
      (∀ k, k < N → ∀ s, (E k).sinv s → EndCore s) ∧
      (∀ k, k < N → ∀ s t, (D k).sinv s → ObsKeep s t → t.mem = s.mem →
        (t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∨
          t.regs.«__ThisInstrEnc» = .__A64) →
        WordCore (w k) t → (D k).sinv t) ∧
      (∀ k, k < N → ∀ s t (c : Cfg) pa upd, (D k).sinv s → ObsKeep s t →
        cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
        okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
        t.regs = fetchInstrRegs s.regs
          (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
        t.mem = applyUpdate c.ee s.mem upd → WordCore (w k) t → (D k).sinv t) ∧
      (∀ k, k < N → ∀ s s', SLow (D k) s s' →
        IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEqHDE s.regs s'.regs) ∧
      (∀ k, k < N → Loc.field ._PC ∈ (D k).lab.pub) ∧
      (∀ k, k < N → CyclePubOK (D k).lab.pub) ∧
      (∀ k, k < N → CyclePubOK (L (k + 1)).lab.pub) ∧
      (∀ k, k < N → ∀ l ∈ ctlReads, l ∈ (D k).lab.pub) ∧
      (∀ k, k < N → ∀ l ∈ (D k).lab.pub, l ∈ pubBound) ∧
      (∀ k, k ≤ N → ∀ l ∈ (L k).lab.pub, l ∈ pubBound) := by
  refine ⟨IsaWitness.Release.Export.FormInventory.fullInventory, LX, fun _ => DX,
    fun _ => EW pubX pubMemX, fun _ => wW, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro k hk
  rotate_left 19
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · exact pubX_bound
    · exact ew_bound
  all_goals obtain rfl : k = 0 := by omega
  · exact hdecW (by decide) (by decide) hsubPX higpX rn_mem
  · exact fun s hs => hokW s hs
  · exact hseeX
  · exact fun s t hs hc => hupX s t hs hc
  · exact fun s hs => hprogX s hs
  · exact l1_lab.symm
  · exact fun s s' h => hDlowW s s' h
  · exact fun _ => trivial
  · exact fun r h => hDinvW r h
  · exact fun s hs => hcoreW s hs
  · exact fun s hs => hendW s hs
  · exact hfrRW (fun s t h hk hc => CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W2J.jX_obsKeep h hk hc)
  · exact hfrFW (fun s t h hk hc => CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W2J.jX_obsKeep h hk hc)
  · exact hwalkW hsubPX higpX
  · exact hpcPubX
  · exact hpubX
  · exact hpubLX
  · exact hpubRX
  · exact pubX_bound

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6Joint
