module
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.SeeResetPair

/-!
# [X] `Release.Export.TwoRunRegAgree` (D2122 X3b)

Register agreement read back per bank: from `Agree ls r r'` and a bank location in `ls`, the two
register files hold the same value there (X3 `agree_pstate` does PSTATE fields). Plus `Agree`'s
reflexivity and `FetchReady` across `seeReset`. Generic: no card notions.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
open CertiFFI.Card.Rules.Std.Cycle
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
set_option autoImplicit false

/-- A register-map update read back at a key (by `rfl`; rwcheck C9). -/
private theorem setRead {κ α : Type} [DecidableEq κ] (f : κ → α) (k : κ) (v : α) (k' : κ) :
    Sail.ConcurrencyInterfaceV1.RegMap.set f k v k' = if k' = k then v else f k' := rfl

/-- `Agree` is reflexive. -/
theorem agree_refl (ls : List Loc) (r : Regs) : Agree ls r r :=
  fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l r

theorem agree_bank64 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {reg : Bank_BitVec_64}
    (hm : Loc.bBitVec_64 reg ∈ ls) : r.bank_BitVec_64 reg = r'.bank_BitVec_64 reg := by
  have hc := congrArg (fun q : Regs => q.bank_BitVec_64 reg) (h _ hm)
  simpa [Loc.copy, setRead] using hc

theorem agree_bank128 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {reg : Bank_BitVec_128}
    (hm : Loc.bBitVec_128 reg ∈ ls) : r.bank_BitVec_128 reg = r'.bank_BitVec_128 reg := by
  have hc := congrArg (fun q : Regs => q.bank_BitVec_128 reg) (h _ hm)
  simpa [Loc.copy, setRead] using hc

theorem agree_bank32 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {reg : Bank_BitVec_32}
    (hm : Loc.bBitVec_32 reg ∈ ls) : r.bank_BitVec_32 reg = r'.bank_BitVec_32 reg := by
  have hc := congrArg (fun q : Regs => q.bank_BitVec_32 reg) (h _ hm)
  simpa [Loc.copy, setRead] using hc

theorem agree_bankSignal {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {reg : Bank_Signal}
    (hm : Loc.bSignal reg ∈ ls) : r.bank_Signal reg = r'.bank_Signal reg := by
  have hc := congrArg (fun q : Regs => q.bank_Signal reg) (h _ hm)
  simpa [Loc.copy, setRead] using hc

theorem agree_bankBool {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {reg : Bank_Bool}
    (hm : Loc.bBool reg ∈ ls) : r.bank_Bool reg = r'.bank_Bool reg := by
  have hc := congrArg (fun q : Regs => q.bank_Bool reg) (h _ hm)
  simpa [Loc.copy, setRead] using hc

theorem agree_bankVecBool32 {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    {reg : Bank_Vector_Bool_32} (hm : Loc.bVector_Bool_32 reg ∈ ls) :
    r.bank_Vector_Bool_32 reg = r'.bank_Vector_Bool_32 reg := by
  have hc := congrArg (fun q : Regs => q.bank_Vector_Bool_32 reg) (h _ hm)
  simpa [Loc.copy, setRead] using hc

theorem agree_bankOptIrq {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    {reg : Bank_Option_InterruptID} (hm : Loc.bOption_InterruptID reg ∈ ls) :
    r.bank_Option_InterruptID reg = r'.bank_Option_InterruptID reg := by
  have hc := congrArg (fun q : Regs => q.bank_Option_InterruptID reg) (h _ hm)
  simpa [Loc.copy, setRead] using hc

/-- `FetchReady` across `seeReset` (it writes only `SEE`). -/
theorem fetchReady_seeReset {pubMem : Nat → Prop} {s : State}
    (hF : IsaWitness.Release.TwoRun.FetchReady pubMem s) :
    IsaWitness.Release.TwoRun.FetchReady pubMem (seeReset s) :=
  IsaWitness.Release.TwoRun.fetchReady_seeReset hF

end CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
