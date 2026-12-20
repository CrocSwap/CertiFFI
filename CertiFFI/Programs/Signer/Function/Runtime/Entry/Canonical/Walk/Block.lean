/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Allocated
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB.GAt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid5
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid6
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem3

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

structure Building (C : Context) (d : SegB.Ent) (i : Nat) (s : State) : Prop where
  cur : C.At (26 + i) s
  g : s.regs.gpr = d.gAt i
  sp : s.regs.SP_EL0 = d.sp
  view : View s (d.viewAt i)

structure BlockSpace (d : SegB.Ent) (s : State) : Prop where
  al : d.blk.toNat % 8 = 0
  low : d.blk.toNat + 40 ≤ 2^55
  alias : ∀ q, InFootX d.blk 40 q → WriteNoAlias (seeReset s) q 1
  wr : ∀ q, InFootX d.blk 40 q → (el0Write? (seeReset s) q).isSome
  nl : ∀ q, InFootX d.blk 40 q → NormalLeaf (seeReset s) q

theorem BlockSpace.keep (h : BlockSpace d s) (walk : KeepsWalk s t) : BlockSpace d t :=
  ⟨h.al,h.low,fun q v => walk (fun u => WriteNoAlias u q 1) (fun x y => y.wna x) (h.alias q v),
    fun q v => walk (fun u => (el0Write? u q).isSome) (fun x y => y.writable x) (h.wr q v),
    fun q v => walk (fun u => NormalLeaf u q)
      (fun x y => SvebLeafFlags.normalLeaf_of_taken y.1 y.2 x) (h.nl q v)⟩

theorem BlockSpace.guard {j : Nat} {rn : BitVec 5} (h : BlockSpace d s)
    (cur : C.At i s) (hw : Continues (word i))
    (nr : CardNoRetry.NonRaiserWord (word i) = true) (base : rn.toNat ≠ 31)
    (atPair : j = 8 ∨ j = 24) :
    WriteHalfGuard s (word i) rn (d.blk + BitVec.ofNat 64 j) 16 := by
  have span : ∀ k < 16, InFootX d.blk 40 (d.blk + BitVec.ofNat 64 j + BitVec.ofNat 64 k) :=
    fun k hk => ⟨j+k,by omega,by rw [BitVec.add_assoc,BitVec.ofNat_add]⟩
  refine ⟨nr,(cur.guard hw nr).av,cur.bt,cur.small,cur.sep,
    aliasOfBytes (fun k hk => h.alias _ (span k hk)),fun x => (base x).elim,
    fun k hk => h.wr _ (span k hk),fun k hk => h.nl _ (span k hk),?_,?_⟩
  · have low := h.low
    have := h.al
    simp only [Mem.Store.isAligned,beq_iff_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · have := h.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
