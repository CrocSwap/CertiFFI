/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveGateFrame
public import CertiFFI.Card.Execution.Release.Export.SveBaseLog
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Decode
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.SimdLength IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Step.SveV1
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem byteDispatchRun {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (fields : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (invalid : Bool) (k : Nat → Prog)
    (form : ∀ b, body b fields = withVL fun vl => gate b (EodCases.eodW b
      (if invalid then undefinedBody else checkSVE (k vl))))
    (finish : invalid = false → ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u →
      ExecInvW [] u u → ∀ e t, (k (lengthAt u.regs).toNat).run u = .error (.User e) t →
        e = .Error_ExceptionTaken ()) :
    let s := {x with regs := Register.SEE.set key.desc.see x.regs}
    let b := featureAt x.regs .FEAT_BTI
    (__DecodeExecute (real := real) .__A64 (p.encode fields) : SailM Unit) x =
      (withVL fun vl => gate b (EodCases.eodW b
        (if invalid then undefinedBody else checkSVE (k vl)))).run s := by
  let s : State := {x with regs := Register.SEE.set key.desc.see x.regs}
  let b := featureAt x.regs .FEAT_BTI
  let c := IsaWitness.Forms.Impl.EodCases.caseB body key.desc.see [] b
  have hc : c ∈ p.cases := by
    rw [casesEq]
    unfold c IsaWitness.Forms.Impl.EodCases.cases
    cases b <;> simp
  have ctx : c.ctx.Holds x.regs := by
    intro a ha
    change a ∈ [Atom.feature .FEAT_BTI b] at ha
    rw [List.mem_singleton.mp ha]
    simp [Atom.holds, b]
  have run : (__DecodeA64 (real := real) x.regs._PC.toNat (p.encode fields) : SailM Unit) x =
      (body b fields).run s := step c hc real fields _ x ready ctx
  have phase := inv.1.1.1
  have seen : CycleExecReady s :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see phase
  have chip : MatchesChipFull gb10 s.regs := matched
  have tail (ok : invalid = false) (u : State) (same : GateFrame s u)
      {e : exception} {t : State}
      (err : (k (lengthAt s.regs).toNat).run u = .error (.User e) t) :
      e = .Error_ExceptionTaken () := by
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      same.1 seen
    obtain ⟨backed, memory, state⟩ := sveWalkFrame (see := key.desc.see) ram mem inv
      same.1 same.2.1 live
    apply finish ok u backed memory state e t
    rw [same.1]
    exact err
  dsimp only
  rw [decodeNoRetry _ x phase, run, form]
  intro e t err
  rw [run, form] at err
  rcases bytePath k invalid b s chip with ⟨v, same, _, pre⟩ | ⟨ok, u, same, eq⟩
  · rw [err] at pre
    cases beforeTerminal (idx := key.desc.see) ⟨phase.1.off, phase.1.user⟩
        inv.1.1.2.1 phase.2.2.1 same.1 pre with
    | normal _ eq _ => cases eq
    | undef _ eq _ => cases eq; exact .inl rfl
    | taken _ eq _ _ => cases eq; exact .inr rfl
  · exact .inr (tail ok u same (eq.symm.trans err))

theorem byteDispatchBy {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (fields : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (invalid : Bool) (k : Nat → Prog)
    (form : ∀ b, body b fields = withVL fun vl => gate b (EodCases.eodW b
      (if invalid then undefinedBody else checkSVE (k vl))))
    (finish : invalid = false → ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u →
      ExecInvW [] u u → ∀ e t, (k (lengthAt u.regs).toNat).run u = .error (.User e) t →
        e = .Error_ExceptionTaken ())
    (stop : State → EStateM.Result (Sail.Error exception) State Unit → Prop)
    (path : ∀ (b : Bool) (s : State), CycleExecReady s → MatchesChipFull gb10 s.regs →
      let result := (withVL fun vl => gate b (EodCases.eodW b
        (if invalid then undefinedBody else checkSVE (k vl)))).run s
      stop s result ∨ (invalid = false ∧ ∃ u, GateFrame s u ∧
        result = (k (lengthAt s.regs).toNat).run u)) :
    let s := {x with regs := Register.SEE.set key.desc.see x.regs}
    let result := (__DecodeExecute (real := real) .__A64 (p.encode fields) : SailM Unit) x
    stop s result ∨
      (invalid = false ∧ ∃ u, GateFrame s u ∧
        result = (k (lengthAt u.regs).toNat).run u) := by
  let s : State := {x with regs := Register.SEE.set key.desc.see x.regs}
  have seen : CycleExecReady s :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see inv.1.1.1
  have chip : MatchesChipFull gb10 s.regs := matched
  dsimp only
  rw [byteDispatchRun p step body casesEq fields x ready matched ram mem inv invalid k form finish]
  rcases path (featureAt x.regs .FEAT_BTI) s seen chip with first | ⟨ok, u, same, eq⟩
  · exact .inl first
  · exact .inr ⟨ok, u, same, by rw [same.1]; exact eq⟩

theorem byteDispatch {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (fields : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (invalid : Bool) (k : Nat → Prog)
    (form : ∀ b, body b fields = withVL fun vl => gate b (EodCases.eodW b
      (if invalid then undefinedBody else checkSVE (k vl))))
    (finish : invalid = false → ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u →
      ExecInvW [] u u → ∀ e t, (k (lengthAt u.regs).toNat).run u = .error (.User e) t →
        e = .Error_ExceptionTaken ()) :
    let s := {x with regs := Register.SEE.set key.desc.see x.regs}
    let result := (__DecodeExecute (real := real) .__A64 (p.encode fields) : SailM Unit) x
    (∃ v, GateFrame s v ∧ BodyPath v result ∧ BeforeEntry v result) ∨
      (invalid = false ∧ ∃ u, GateFrame s u ∧
        result = (k (lengthAt u.regs).toNat).run u) := by
  exact byteDispatchBy p step body casesEq fields x ready matched ram mem inv invalid k form
    finish (fun s result => ∃ v, GateFrame s v ∧ BodyPath v result ∧ BeforeEntry v result)
      (fun b s _ => bytePath k invalid b s)

end CertiFFI.Card.Rules.Std.SveV1
