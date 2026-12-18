/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Abort
public import IsaWitness.Release.Export.SveV1.S.Finish
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Pass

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

open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def StorePrefix (sX s t : State) (p : BytePlan) (src : Nat → BitVec 8) (ids : List Nat) : Prop :=
  EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = p.rows true ids ∧
  (DescDisjoint sX → El0PAInjOn sX (fun a => a ∈ p.lanes.map p.va) →
    ∀ i ∈ p.lanes, ∀ pa, el0WritePA? sX (p.va i) = some pa →
      t.mem.get? pa = if i ∈ ids then some (src i) else s.mem.get? pa)

def StoreExit (W : Footprint) (sX s : State) (p : BytePlan) (src : Nat → BitVec 8)
    (acc : AccessDescriptor) (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, res = .ok () t ∧ ExecInvW W sX t ∧ t.regs = s.regs ∧ StorePrefix sX s t p src p.lanes) ∨
  ∃ done i rest u t, p.lanes = done ++ i :: rest ∧
    res = .error (.User (.Error_ExceptionTaken ())) t ∧
    ExecInvW W sX u ∧ u.regs = s.regs ∧ StorePrefix sX s u p src done ∧
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = p.rows true done ∧
    SveAbortTrace (p.va i) acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false ∧
    ∃ c alt, cfgAt sX (p.va i) = some c ∧
      alt ∈ (translate c (memOf u) (accessOf acc true) (p.va i)).alts ∧
      t.mem = applyUpdate c.ee u.mem alt.update

theorem storeRunExit {W : Footprint} {sX s : State} {p : BytePlan} {src : Nat → BitVec 8}
    {tag : Bool} {seed : AccessDescriptor} {res : EStateM.Result (Sail.Error exception) State Unit}
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : StoreRun p src (accSVEV2 .MemOp_STORE false true tag seed s.regs) s res) :
    StoreExit W sX s p src (accSVEV2 .MemOp_STORE false true tag seed s.regs) res := by
  let acc := accSVEV2 .MemOp_STORE false true tag seed s.regs
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  rcases run with ⟨t, fold, ok⟩ | ⟨done, i, rest, u, e, t, eq, fold, last, bad⟩
  · exact .inl ⟨t, ok, storePass (p := p) (src := src) rfl rfl rfl el ns plain ram inv
      memory wb host (fun _ h => h) fold⟩
  have sub : done ⊆ p.lanes := by rw [eq]; exact List.subset_append_left _ _
  obtain ⟨iu, regs, pre, log, seen⟩ :=
    storePass (p := p) (src := src) rfl rfl rfl el ns plain ram inv memory wb host sub fold
  change Mem_set (p.va i) 1 acc (src i) u = .error e t at last
  rcases storeByteOutcome (va := p.va i) (src i) rfl rfl el ns plain ram iu memory wb host with
    ⟨_, ok⟩ | ⟨z, abort, post, quiet, trace, idle, frame⟩
  · rw [ok] at last
    cases last
  rw [abort] at last
  cases last
  rw [regs] at trace
  refine .inr ⟨done, i, rest, u, _, eq, bad, iu, regs, ⟨pre, log, seen⟩, pre.trans post,
    ?_, trace, idle, frame⟩
  rw [pre.eventDelta_append post, dataVATraceV3_append, log, quiet, List.append_nil]

theorem storeFinishExit
    [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
    {W : Footprint} {sX s : State} (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20) :
    let p := planOf s w true imm
    let res := (storeFinish w imm p.vlBits).run s
    let rn := w.extractLsb' 5 5
    ∃ u seed, u = { s with choiceOcc := u.choiceOcc } ∧
      (StoreExit W sX u p (sourceByte s w p)
        (accSVEV2 .MemOp_STORE false true (if imm then rn.toNat != 31 else true) seed s.regs)
        res ∨ (rn.toNat = 31 ∧ LdstKit.spBad s.regs = true ∧
          res = AArch64_SPAlignmentFault () u)) := by
  obtain ⟨u, seed, same, run⟩ := storeFinishRun s w imm valid
  refine ⟨u, seed, same, ?_⟩
  rcases run with walk | fault
  · left
    have regs : u.regs = s.regs := congrArg (·.regs) same
    have iu : ExecInvW W sX u :=
      readSame regs (congrArg (·.mem) same) (congrArg (·.tags) same) inv
    have desc (tag : Bool) : accSVEV2 .MemOp_STORE false true tag seed s.regs =
        accSVEV2 .MemOp_STORE false true tag seed u.regs := by rw [regs]
    rw [desc] at walk ⊢
    exact storeRunExit ram iu memory wb host walk
  · exact .inr fault

end CertiFFI.Card.Rules.Std.SveV1
