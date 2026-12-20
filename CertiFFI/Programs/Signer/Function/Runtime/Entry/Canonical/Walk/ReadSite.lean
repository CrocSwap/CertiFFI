/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Block
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LoadImm

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open KitMem
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open Forms.LoadStore
variable {C : Context} {d : SegB.Ent} {s t : State} {i : Nat}

open IsaWitness.Forms.Impl.LdstKit (dbytes)
attribute [local instance] SveV1Closed.arch_S3Fetch SveV1Closed.modelFacts_Kit_Memory_Security
  SveV1Closed.arch_ArchFacts_Translate SveV1Closed.arch_ArchFacts_Fetch_FetchWord
  SveV1Closed.step_S3ExecSet SveV1Closed.step_S3ExecChain SveV1Closed.step_S3MemHelpers

structure ReadSite (s : State) (a : VA) (n : Nat) (v : BitVec (n*8)) : Prop where
  bytes : BytesAt (userMem s) a v
  normal : ∀ j < n, NormalLeaf (seeReset s) (a + BitVec.ofNat 64 j)
  low : a.toNat + n ≤ 2^55
  al : a.toNat % n = 0

theorem ReadSite.guard {see : Int} {sz : Nat} {rn : BitVec 5} {off a : VA}
    {v : BitVec (dbytes sz * 8)} (h : ReadSite s a (dbytes sz) v) (cur : C.At i s)
    (hw : Continues (word i)) (nr : CardNoRetry.NonRaiserWord (word i) = true)
    (sp : rn.toNat = 31 → s.regs.SP_EL0.toNat % 16 = 0)
    (size : dbytes sz = 1 ∨ dbytes sz = 2 ∨ dbytes sz = 4 ∨ dbytes sz = 8 ∨ dbytes sz = 16)
    (addr : KitLdpPost.baseVal rn s.regs + off = a) :
    LoadView s (word i) see sz rn off v := by
  refine ⟨nr,(cur.guard hw nr).av,?_,cur.sep,fun eq => spAligned _ (sp eq),size,
    ?_,by rw [addr];exact h.normal,by rw [addr];exact h.low,?_⟩
  · rintro u ⟨f,draw,reach⟩
    obtain ⟨_,_,_,B⟩ := cur.ready.start
    exact SvebM1b.site_bti IsaWitness.Export.S4.s4_fetchInstr see B.H reach cur.bt
  · intro j hj
    rw [addr,el0ReadByte_seeReset]
    exact h.bytes j (by omega)
  · rw [addr]
    simpa only [Mem.Store.isAligned,beq_iff_eq] using h.al

theorem loaded {rt : BitVec 5} {v : VA}
    (cur : C.At i s) (hi : i+1 < 57) (hw : Continues (word i))
    (st : LineCert.WordStatic (word (i+1))) (h : LoadPost s t rt v) :
    C.Read 1 s t ∧ C.At (i+1) t :=
  Context.readStep cur (by omega) hi hw st h.cycle h.kept.2 h.kept.1.2.2.2.2.2.2
    (by rw [h.pc,cur.ready.atPC,C.next]) h.frame

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
