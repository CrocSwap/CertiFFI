/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Visible
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.B.Fold
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.B.Mask
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.Forms.Export.SveV1.B

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

variable [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts] [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]

variable [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]

theorem storePass {W : Footprint} {sX s t : State}
    {p : BytePlan} {ids : List Nat} {src : Nat → BitVec 8} {acc : AccessDescriptor}
    (rd : acc.read = false)
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (sub : ids ⊆ p.lanes)
    (fold : ByteFold (fun i u v => ∃ b, Mem_set (p.va i) 1 acc (src i) u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ExecInvW W sX t ∧ t.regs = s.regs ∧ EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = p.rows true ids ∧
    (DescDisjoint sX → El0PAInjOn sX (fun a => a ∈ p.lanes.map p.va) →
      ∀ i ∈ p.lanes, ∀ pa, el0WritePA? sX (p.va i) = some pa →
        t.mem.get? pa = if i ∈ ids then some (src i) else s.mem.get? pa) := by
  induction ids generalizing s with
  | nil =>
    cases fold
    refine ⟨inv, rfl, EventsPrefix.refl _, ?_, by simp⟩
    simp [eventDelta, BytePlan.rows, dataVATraceV3]
  | cons j js ih =>
    cases fold with
    | next run rest =>
      obtain ⟨⟨⟩, run⟩ := run
      obtain ⟨mid, regs, pre, log, c, alt, y, a, g, b, cfg, ha, ok, mem⟩ :=
        storeByteInv kind wr el ns plain ram inv memory wb host run
      obtain ⟨last, hr, post, rows, seen⟩ :=
        ih mid (fun _ h => sub (List.mem_cons_of_mem _ h)) rest
      refine ⟨last, hr.trans regs, pre.trans post, ?_, ?_⟩
      · rw [pre.eventDelta_append post, dataVATraceV3_append, log, rows]
        rfl
      intro sep inj i hi pa addr
      rw [seen sep inj i hi pa addr]
      by_cases tail : i ∈ js
      · simp [tail]
      obtain ⟨lane, value, away⟩ :=
        storeVisible kind wr rd inv.1.1.2.2.2.2.2 cfg ha ok mem
      by_cases eq : j = i
      · subst j
        rw [lane] at addr
        cases addr
        simpa only [tail, ite_false, List.mem_cons, true_or, ite_true] using value
      have ne : y ≠ pa := by
        rintro rfl
        have hj := sub (List.mem_cons_self (a := j) (l := js))
        have same := inj _ _ _ (List.mem_map_of_mem hj) (List.mem_map_of_mem hi) lane addr
        obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp hj
        obtain ⟨l, hl, el⟩ := List.mem_iff_getElem.mp hi
        let xs := p.lanes.map fun z => (p.va z).toNat
        have hk' : k < xs.length := by simpa [xs]
        have hl' : l < xs.length := by simpa [xs]
        have hkl : xs[k] = xs[l] := by
          simp only [xs, List.getElem_map, ek, el, same]
        have kl := p.noDup.getElem_inj.mp hkl
        subst l
        exact eq (ek.symm.trans el)
      simpa only [List.mem_cons, Ne.symm eq, tail, or_self, ite_false] using away sep _ _ addr ne

end CertiFFI.Card.Rules.Std.SveV1
