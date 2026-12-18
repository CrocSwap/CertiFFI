/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.Runtime.Defs.ContractsPool
public import CertiFFI.Generic.Card.Runtime.Proofs.HeapNonVacuity

@[expose] public section
namespace CertiFFI.Generic.Runtime
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call
set_option autoImplicit false

variable {St : Type} {step : St → St → Prop} {proj : St → CallViewW}
  {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
  {Terminal : St → Prop} {entry : VA} {M : HeapModel} {sz K : Nat} {s : St} {g : Heap}

/-- On an immediate return the same byte would have to be both private at entry and
nonprivate on return. This uses no assumptions on the step relation or heap model. -/
theorem alloc_no_immediate_return
    (he : CallEntryW proj Resv entry (AllocSmall M sz K) s entry g)
    (nt : ¬ Terminal s) :
    ¬ SatisfiesSafeW step proj content KW Resv Terminal entry (AllocSmall M sz K) := by
  intro safe
  have ret : ReturnedW proj s s entry := ⟨(callEntryW_unfold he).1, rfl⟩
  obtain ⟨_, post, _⟩ := ((safe s entry g he 0 s (.zero s)).resolve_left nt).resolve_left
    (fun h => h ret)
  have mem : InBlock ((proj s).gpr 0, sz) (addr ((proj s).gpr 0) 0) :=
    ⟨0, (callEntryW_pre he).2.1, rfl⟩
  have byte := post.2.1 _ mem
  exact byte.2.2.2.2 byte.1

/-- The pool restriction does not rule out the same counterexample. -/
theorem allocIn_no_immediate_return {Pool : VA → Prop}
    (he : CallEntryW proj Resv entry (AllocSmallIn M sz K Pool) s entry g)
    (nt : ¬ Terminal s) :
    ¬ SatisfiesSafeW step proj content KW Resv Terminal entry (AllocSmallIn M sz K Pool) := by
  intro safe
  exact alloc_no_immediate_return (step := step) (content := content) (KW := KW)
    (M := M) (sz := sz) (K := K) he nt (by
      intro u r k e n t run
      rcases safe u r k e n t run with term | early | ⟨g', post, rest⟩
      · exact .inl term
      · exact .inr (.inl early)
      · exact .inr (.inr ⟨g', post.1, rest⟩))

end CertiFFI.Generic.Runtime
end
