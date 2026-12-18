/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Inv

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

theorem storeByteInv {W : Footprint} {sX s t : State}
    {va : BitVec 64} {acc : AccessDescriptor} {v : BitVec 8}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : Mem_set va 1 acc v s = .ok () t) :
    ExecInvW W sX t ∧ t.regs = s.regs ∧ EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, true)] ∧
    ∃ c alt pa a g p, cfgAt sX va = some c ∧
      alt ∈ (translate c (memOf s) (accessOf acc true) va).alts ∧
      alt.outcome = .ok pa a g p ∧ t.mem = (applyUpdate c.ee s.mem alt.update).insert pa v := by
  have user := inv.1.1.1.1.user
  have nv : (acc.acctype == AccessType.AccessType_NV2) = false := by rw [kind]; rfl
  obtain ⟨u, fr, eq⟩ := storeCall s va acc v kind
    ⟨user.el0, user.aarch64, user.noAArch32Above, user.aa64el0⟩
    (bigEndian_false_of_execInvW' ram inv _ nv) (memPremises_of_execInvW' ram inv memory).lse2
  rw [eq] at run
  have iu : ExecInvW W sX u := readSame fr.1 fr.2.1 rfl inv
  obtain ⟨it, hr, pre, log, c, alt, pa, a, g, p, cfg, halt, out, mem⟩ :=
    storeSingleInv kind wr el ns plain ram iu memory wb host run
  rw [show memOf u = memOf s by unfold memOf; rw [fr.2.1]] at halt
  rw [fr.2.1] at mem
  refine ⟨it, hr.trans fr.1, (EventsPrefix.of_eq fr.2.2.1).trans pre, ?_,
    c, alt, pa, a, g, p, cfg, halt, out, mem⟩
  simpa only [eventDelta, fr.2.2.1] using log

end CertiFFI.Card.Rules.Std.SveV1
