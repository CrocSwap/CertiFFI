/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Fetch
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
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
open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local instance] stepSupplier

theorem storeMapped {sX s t : State} {p : BytePlan} {src : Nat → BitVec 8}
    {ids : List Nat} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true) (rd : acc.read = false)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW [] sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (fold : ByteFold (fun i u v => ∃ b, Mem_set (p.va i) 1 acc (src i) u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ∀ i ∈ ids, ∃ pa, el0WritePA? sX (p.va i) = some pa := by
  induction ids generalizing s with
  | nil => simp
  | cons j js ih =>
    cases fold with
    | next pass rest =>
      obtain ⟨⟨⟩, run⟩ := pass
      obtain ⟨iu, _, _, _, c, alt, pa, _, _, _, cfg, ha, ok, mem⟩ :=
        storeByteInv kind wr el ns plain ram inv memory wb host run
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ⟨pa, (storeVisible kind wr rd inv.1.1.2.2.2.2.2 cfg ha ok mem).1⟩
      · exact ih iu rest _ h

theorem storeReadback {sX s t : State} {p : BytePlan} {src : Nat → BitVec 8}
    {tag : Bool} {seed : AccessDescriptor}
    (ram : DataMemoryBacked sX) (inv : ExecInvW [] sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : StoreRun p src (accSVEV2 .MemOp_STORE false true tag seed s.regs) s (.ok () t)) :
    t.regs = s.regs ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = p.rows true p.lanes ∧
    (DescDisjoint sX → El0PAInjOn sX (fun a => a ∈ p.lanes.map p.va) →
      ∀ i ∈ p.lanes, ∃ pa, el0WritePA? sX (p.va i) = some pa ∧ t.mem.get? pa = some (src i)) := by
  let acc := accSVEV2 .MemOp_STORE false true tag seed s.regs
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  rcases run with ⟨z, fold, ok⟩ | ⟨_, _, _, _, _, _, _, _, _, err⟩
  · cases ok
    obtain ⟨_, hr, pre, log, read⟩ :=
      storePass (p := p) (src := src) rfl rfl rfl el ns plain ram inv memory wb host
        (fun _ h => h) fold
    refine ⟨hr, pre, log, ?_⟩
    intro sep inj i hi
    obtain ⟨pa, addr⟩ := storeMapped (p := p) (src := src) rfl rfl rfl el ns plain ram inv
      memory wb host fold i hi
    exact ⟨pa, addr, (read sep inj i hi pa addr).trans (ite_eq_left hi)⟩
  · cases err

end CertiFFI.Card.Rules.Std.SveV1
