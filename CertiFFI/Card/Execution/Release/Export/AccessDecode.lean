/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.AccessOrdering

/-! # User L2 (M9) Decode a checked FP form at its actual execution or retry state. -/

@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Cycle.Proof.User.Syndrome (FormExitFP)
open IsaWitness.Forms IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false

def AccessForm {f : Form} (w : FormWitness f) : Prop :=
  ∀ {W : Footprint} {x : State}, Loc.bInt .SEE ∈ W → W.Pairwise Exception.Disj →
    ∀ cs ∈ w.spec.cases, ∀ (R : Type) [SailReal R] [SailReal.Laws R] a,
      AccessExit W x (cs.prog R a)

def CheckedAccess (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → AccessForm w

theorem CheckedAccess.nil : CheckedAccess [] := fun _ h => nomatch h

theorem CheckedAccess.append {fs gs : List Form} (a : CheckedAccess fs) (b : CheckedAccess gs) :
    CheckedAccess (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (a f) (b f)

variable [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreComposeMono.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]

theorem AccessExit.decodePrefix {W : Footprint} {x : State}
    (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (see : Int) {p : Prog} (h : AccessExit W x p) :
    AccessExit W x (Impl.BtiStep.decodePrefix see [] p) := by
  intro G hG t hg hi u
  let z := {t with regs := Register.SEE.set see t.regs}
  have hc : CensusSet W (fun _ => Register.SEE.set see) [.bInt .SEE] :=
    ⟨by simpa using hs, Or.inl (by decide +kernel)⟩
  have hz : ExecInvP W x z :=
    set_census hd _ _ hc see_disjoint_projection (fun _ => Impl.BtiStep.see_frames see) t hi
  have eq := (projRegs_of_execInvP hz).trans (projRegs_of_execInvP hi).symm
  obtain ⟨bad, taken⟩ := h _ hG z ⟨t, hg, rfl⟩ hz u
  exact ⟨fun e he hk hw => (bad e he hk hw).trans eq,
    fun he nz => ⟨(taken he nz).1,
      (IsaWitness.Cycle.Proof.User.projEndFP_congr eq).1 (taken he nz).2⟩⟩

/-- Resolve both BTI flags and the dependent witness from the canonical inventory. -/
theorem CheckedAccess.realCons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d) (D : Sign.RealEndOfDecode.Program d.Fields)
    (casesEq : d.cases = Sign.RealEndOfDecode.cases D f.seeIndex)
    (body : ∀ {W : Footprint} {x : State} (R : Type) [SailReal R] [SailReal.Laws R] b a,
      AccessExit W x (D R b a)) (rest : CheckedAccess fs) : CheckedAccess (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · have can : fullInventory g = some (fullInstance.valid g d eq).toWitness := by
      unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
      split
      · rename_i d' hd
        cases Option.some.inj (hd.symm.trans eq)
        rfl
      · rename_i hd
        rw [eq] at hd
        cases hd
    obtain rfl := Option.some.inj (can.symm.trans hw)
    intro W x hs hd cs hc R _ _ a
    change Case d.Fields at cs
    change cs ∈ d.cases at hc
    rw [casesEq] at hc
    simp only [Sign.RealEndOfDecode.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact AccessExit.decodePrefix hd hs _ (body R false a)
    · exact AccessExit.decodePrefix hd hs _ (body R true a)
  · exact rest _ tail _ hw

omit [RestoreComposeMono.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves] in
theorem CheckedAccess.at_case {fs : List Form} (checked : CheckedAccess fs)
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory] [RestoreAlg.Facts]
    [RestoreCompose.Facts] {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields} (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x drawn w) (form : ExecForm real inv w x r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ fs) : FormExitFP (cs.prog real d.fields) x r := by
  have cen := hF.census_enc_v2 inv s c acc H _ _ d.inInv
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have access : AccessForm d.witness := checked d.form mem _ (H.invCanon _ _ d.inInv)
  exact access (W := censusWritesFp d.witness) List.mem_insert_self cen.1.2.2.2.1
    cs form.1 real d.fields _ (Prog.CallArgs.and args structural) r trivial
    (formGapCtx H reach form).2

end CertiFFI.Card.Execution.Release.Export.Access
