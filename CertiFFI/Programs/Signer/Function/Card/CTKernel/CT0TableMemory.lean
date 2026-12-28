/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableEntry
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage

open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

noncomputable abbrev bytes (s : State) := el0ReadByte? (seeReset s)
def Filled (V : CertiFFI.Card.Walk.Bytes) := ∀ q, scope q → (V q).isSome
structure Live (s : State) : Prop where
  budget : CalleeFrame.ByteBudget env s bottom 4128
  normal : ∀ q, scope q → IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) q
  present : Filled (bytes s)

variable {s t : State} {V : CertiFFI.Card.Walk.Bytes} {p : VA} {n : Nat}

theorem inside {q : VA} (h : scope q) : ctDataScope Shared.layout Shared.args q := by
  rcases h with ⟨j,hj,hq⟩|ro
  · exact .inr (.inl ⟨j,by omega,hq⟩)
  exact .inl ro

theorem low {q : VA} (h : scope q) : Untagged q := by
  have := (Shared.system 0).disjoint.low_half q (.inr (inside h))
  unfold Untagged
  omega

theorem firstLive (i : Fin 2) : Live (start i) := by
  refine ⟨stack i,fun q h => (front i).normal ((Shared.x i).normal (inside h)),?_⟩
  intro q h
  have rd := (Shared.resident i).read q (.inr (inside h))
  have eq := (redirectFrame (CtTableSelectBlocks.pcAt base 0) registers top (Shared.state i)).cfg q
  change cfgAt (seeReset (start i)) q = cfgAt (seeReset (Shared.state i)) q at eq
  have mem : (seeReset (start i)).mem = (seeReset (Shared.state i)).mem := rfl
  unfold bytes el0ReadByte? memOf
  rw [eq,mem,Shared.reset]
  exact rd

theorem Filled.patchAt (h : Filled V) {f : Nat → BitVec 8} : Filled (patch V p n f) := by
  intro q hq
  unfold patch
  split
  · rfl
  exact h q hq

theorem Live.next (h : Live s) (w : Walks (seeReset s) (seeReset t))
    (eq : ∀ q, Untagged q → bytes t q = V q) (fill : Filled V) : Live t := by
  refine ⟨h.budget.carry w,fun q hq => w.normal (h.normal q hq),?_⟩
  intro q hq
  rw [eq q (low hq)]
  exact fill q hq

theorem Live.jump (h : Live s) (w : Walks (seeReset s) (seeReset t))
    (eq : ∀ q, el0ReadByte? t q = bytes s q) : Live t :=
  h.next w (fun q _ => (IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset t q).trans (eq q)) h.present

theorem Live.word (h : Live s) (fill : Filled V) (span : SpanAt scope p 8 8) :
    ∃ d, ReadOK s V p 8 d := by
  let f (j : Nat) := if j < 8 then V (p + BitVec.ofNat 64 j) else some 0
  have all : ∀ i < 16, (f i).isSome := by
    intro i hi; unfold f; split
    · exact fill _ (span.covers i (by omega))
    rfl
  obtain ⟨a,b,hb⟩ := CT0Decode.pairBytes all
  refine ⟨a,?_,fun j hj => h.normal _ (span.covers j hj),span.low⟩
  intro j hj
  have eq := hb j (by omega)
  change (if j < 8 then V (p + BitVec.ofNat 64 j) else some 0) =
    some ((b ++ a).extractLsb' (8*j) 8) at eq
  rw [ite_eq_left hj,BitVec.extractLsb'_append_eq_of_add_le (by omega)] at eq
  exact eq

theorem Live.pair (h : Live s) (fill : Filled V) (span : SpanAt scope p 16 8) :
    ∃ a b, ReadOK s V p 16 (pair16 a b) := by
  obtain ⟨a,b,eq⟩ := CT0Decode.pairBytes (f := fun j => V (p + BitVec.ofNat 64 j))
    (fun j hj => fill _ (span.covers j hj))
  exact ⟨a,b,eq,fun j hj => h.normal _ (span.covers j hj),span.low⟩

noncomputable def row (i : Nat) := Shared.layout.rodataBase + 72#64 + BitVec.ofNat 64 (72 * i)

structure ScanInv (i : Nat) (a : State) : Prop where
  live : Live a
  sp : a.regs.SP_EL0 = top - 128#64
  out : a.regs.gpr[19] = bottom
  ptr : a.regs.gpr[21] = row i
  count : a.regs.gpr[22] = BitVec.ofNat 64 (i+1)
  saved : ∃ lo, ReadOK a (bytes a) (top - 48#64) 16 (pair16 lo env.ret)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
