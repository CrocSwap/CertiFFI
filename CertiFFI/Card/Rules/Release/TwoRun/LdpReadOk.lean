/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadOkDefs
public import CertiFFI.Card.Rules.Release.Export.SvebLdpRead

/-!
# `Release.TwoRun.LdpReadOk`: the `LDP` paired read returns normally from a readable view (E3)

`ldp_hcall_of_view` gives `LdpWord.ldpWord_spair`'s `hcall` (the paired read returns normally from
every post-prefix state: registers `SEE.set seeIndex s.regs`, memory `s.mem`, any oracle state)
from view facts at `s'`, the state with the post-prefix registers: backed data memory, memory
premises, read/descriptor separation, the machine scope of every EL0 GPR load descriptor
(Non-secure, no transaction), the 16 bytes EL0-readable and unaligned-readable, and below `2^55`.
Through `ReadReadyView.readReady_of_view`, `readReady_congr` and `SvebM1b.plannedRead_run`.
Not a CT0 claim.
-/

open IsaWitness.Release.Export.ReadReadyView (MachineScope UnalignedReadOk readReady_congr readReady_of_view)
@[expose] public noncomputable section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView CertiFFI.Card.Rules.Release.Export.ReadReadyView
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- **`hcall` from a readable view** at the post-prefix registers. -/
theorem ldp_hcall_of_view
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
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
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (s : State)
    (hb : DataMemoryBacked (postSee s)) (hm : Mem.Store.MemPremises (postSee s))
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (postSee s))
    (hms : ∀ D : AccessDescriptor, MachineScope (postSee s) (ldpAcc D (postSee s).regs))
    (hss : IsaWitness.Forms.Impl.Mem.security0 (postSee s).regs = SecurityState.SS_NonSecure)
    (htme : IsaWitness.Forms.Impl.Mem.tmeFlag (postSee s).regs = false)
    (hrd : ∀ i < 16, (el0ReadByte? (postSee s) (ldpVA x s.regs + BitVec.ofNat 64 i)).isSome)
    (hua : ∀ i < 16, UnalignedReadOk (postSee s) (ldpVA x s.regs + BitVec.ofNat 64 i))
    (hlow : (ldpVA x s.regs).toNat + 16 ≤ 2 ^ 55) :
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set seeI s.regs →
      st.mem = s.mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP (ldpVA x s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (ldpAcc D (Register.SEE.set seeI s.regs))
        true)).run st = .ok v t := by
  intro st D h1 h2
  have h16 : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16 := by decide
  have RR := readReady_of_view (postSee s) (ldpVA x s.regs) (ldpAcc D (postSee s).regs) 16 true
    hb hm sep (dataLoadAcc_accGPR0 D _) (accScope_accGPR0 D _ hss htme) (hms D) hrd
    (fun _ => hua) (by simp) (by simp)
    (by simp [IsaWitness.Forms.Impl.Mem.accGPR0, IsaWitness.Forms.Impl.Mem.accGPR]) hlow
  have RR' := readReady_congr (s := postSee s) (t := st) h1 h2 RR
  rw [h16]
  obtain ⟨v, t, hrun, -⟩ := CertiFFI.Card.Rules.Release.Export.SvebM1b.plannedRead_run RR'
  exact ⟨v, t, hrun⟩

end CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk
