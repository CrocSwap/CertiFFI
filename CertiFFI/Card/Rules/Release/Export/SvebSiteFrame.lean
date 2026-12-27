/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebSiteFrame
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrameDefs
public import IsaWitness.Release.Export.SvebReachFrame
public import CertiFFI.Card.Execution.Release.Export.ReadVisible
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView
/-!
# LDP site facts from the view (B2, F2b/F3b)

`site_view`: at the state an instruction's case program starts in (the executing state with `SEE`
set), the EL0 read view and the read/descriptor separation are the cycle start's, and so are the
GPRs. `ldp_value_of_view`: a 16-byte planned read there returns the two 64-bit values whose bytes
the view holds at the cycle start (the card's LDP value binding).
-/
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost eq_of_bytes plannedRead_view site_view)
@[expose] public section
open CertiFFI.Card.Execution.Memory.Translation
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open CertiFFI.Card.Rules.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- The low and high halves of `pair16 lo hi`. -/
theorem pair16_halves (lo hi : BitVec 64) :
    (pair16 lo hi).extractLsb' 0 64 = lo ∧ (pair16 lo hi).extractLsb' 64 64 = hi := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
    simp only [pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append] <;>
    simp [hj]

/-- **F3b, an LDP site's value binding from the view.** When the 16 bytes at `va` are EL0-readable
at the cycle start with the bytes of `pair16 lo hi` (little-endian), every planned 16-byte read at
`va` from a state the case program starts in (`SEE` set at the executing state) returns halves
`lo`, `hi`. `NormalLeaf` at the read state is D-NORMALLEAF's form (unaligned reads translate as
aligned ones). -/
theorem ldp_value_of_view [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) {va lo hi : BitVec 64}
    (hb : ∀ i < 16,
      el0ReadByte? s (va + BitVec.ofNat 64 i) = some ((pair16 lo hi).extractLsb' (8 * i) 8))
    {st t1 : State} {see : Int} {v : BitVec (16 * 8)}
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem)
    (hn : ∀ i < 16,
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf st (va + BitVec.ofNat 64 i))
    (hp : PlannedReadPost st va 16 v t1) :
    v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi := by
  obtain ⟨rd, dis, -⟩ := site_view hCL hS4 H reach sep hr hm
  have hr' : ∀ i < 16, (el0ReadByte? st (va + BitVec.ofNat 64 i)).isSome := fun i hi => by
    rw [rd, hb i hi]; rfl
  have pv := plannedRead_view hp dis hr'
    (fun _ i hi => IsaWitness.Release.Export.ReadReadyView.unalignedReadOk_of_normal (hr' i hi)
      (hn i hi))
  have hv : v = pair16 lo hi := eq_of_bytes fun i hi' => by
    have e := (pv i hi').symm.trans ((rd _).trans (hb i hi'))
    exact Option.some.inj e
  rw [hv]
  exact pair16_halves lo hi

end CertiFFI.Card.Rules.Release.Export.SvebM1b
