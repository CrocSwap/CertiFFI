/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Translation.Scope357.Keys
public import CertiFFI.Card.Execution.Memory.Translation.Scope357.SysOps
public import IsaWitness.Release.Export.Memory.Translation.Scope357.Immediate
public import CertiFFI.Card.Execution.Memory.Translation.Scope357.Exclusive
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.Scope357.Kinds

open IsaWitness.Release.Export.Memory.Translation.Scope357 (Scoped msri_scoped)
@[expose] public noncomputable section
open IsaWitness.Release.Instruction.Translation.Scope357
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Execution.Memory.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000


open IsaWitness.Forms.Table.SeeCleanData

theorem scoped_special {f : Form} {d : FormData f} (hd : fullData f = some d)
    (mem : f ∈ special) : Scoped d := by
  simp only [special, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hd; exact ldaxp_scoped
  · cases hd; exact ldxp_scoped
  · cases hd; exact mrs_scoped
  · cases hd; exact msr_scoped
  · cases hd; exact msri_scoped
  · cases hd; exact sys_scoped
  · cases hd; exact sysl_scoped
  · cases hd; exact sysp_scoped

theorem scoped_instance {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hdata : I.data = fullData)
    (f : Form) (W : FormWitness f) (hi : I.inventory f = some W) :
    ∀ cs ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      WordOK357S (W.spec.encode x) → (cs.prog real x).CallArgs @LandScopeQ357S (fun _ => True) := by
  unfold IsaWitness.Forms.Api.Instance.inventory at hi
  split at hi
  · rename_i d hd
    cases hi
    have hdf : fullData f = some d := hdata ▸ hd
    intro cs hcs real _ x hw
    by_cases mem : f ∈ special
    · exact scoped_special hdf mem cs hcs real x hw
    · exact ordinary_calls hdf mem ((I.valid f d hd).calls_ok cs hcs real x)
  · cases hi


end CertiFFI.Card.Execution.Memory.Translation.Scope357
