/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Walk
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.StraddleWriteP
public import IsaWitness.Release.Export.UserReadGates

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

theorem storeSingleInv {W : Footprint} {sX s t : State}
    {va : BitVec 64} {acc : AccessDescriptor} {v : BitVec 8} {al pair : Bool}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : AArch64_MemSingle_set__1 va 1 acc al pair v s = .ok () t) :
    ExecInvW W sX t ∧ t.regs = s.regs ∧ EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, true)] ∧
    ∃ c alt pa a g p, cfgAt sX va = some c ∧
      alt ∈ (translate c (memOf s) (accessOf acc al) va).alts ∧
      alt.outcome = .ok pa a g p ∧ t.mem = (applyUpdate c.ee s.mem alt.update).insert pa v := by
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram inv
  obtain ⟨pre, log, m, ad, tr, good, regs, tags, mem⟩ :=
    storeSingleTrace kind wr el ns plain ram inv memory wb host run
  obtain ⟨_, _, eq, alt, halt, evs, agree, frame, _⟩ :=
    Translate.Proof.translateAddressV2 scope scope.kind al 1
  rw [tr] at eq
  cases eq
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
  have base : leafBase acc (translate c (memOf s) (accessOf acc al) va) s = s := by
    unfold leafBase
    split <;> simp [regsAt, nf]
  rw [base] at frame
  have hr := regs.trans frame.1
  have ti := inv.1.1.2.2.2.2.2
  have cfg := (inv.1.1.2.2.2.2.1 va).symm.trans scope.cfg
  have mid : TakenInv sX m := by
    cases h : alt.update with
    | none => exact takenInv_congr' (e := s) (by rw [frame.2.1, h]; rfl) frame.2.2.2.2.2.2 ti
    | some upd =>
      exact takenInv_update_at' ti cfg halt h frame.2.2.2.2.2.2 (by rw [frame.2.1, h])
  have result := agree.2
  cases outcome : alt.outcome with
  | fault k l =>
    rw [outcome] at result
    have status : ad.fault.statuscode = k.code := result.1
    unfold IsFault at good
    rw [status] at good
    cases k <;> contradiction
  | ok pa a g p =>
    rw [outcome] at result
    have addr : ad.paddress.address.toNat = pa := result.2.1
    rw [addr] at mem
    refine ⟨dc.execInvW_same_regs hr ?_ inv, hr, pre, log, c, alt, pa, a, g, p, cfg, halt,
      outcome, by rw [mem, frame.2.1]⟩
    obtain ⟨b, hb, ok⟩ := (takenInv_translate' ti cfg _).2 alt halt pa a g p outcome
    have data : (accessOf acc al).fetch = false := by unfold accessOf; rw [kind]; rfl
    refine takenInv_store' ram mid cfg data wr hb ok (n := 1) v ?_ tags ?_
    · intro i hi
      rw [show i = 0 by omega, Nat.add_zero]
    · simp [mem, Mem.Store.storeBytes, List.ofFn_succ]

end CertiFFI.Card.Rules.Std.SveV1
