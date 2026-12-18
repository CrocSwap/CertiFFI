/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Transfer
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Gate
public import CertiFFI.Card.Rules.Release.Export.SveV1.B.Dispatch
public import CertiFFI.Card.Execution.Release.Export.SveStoreDecode
public import CertiFFI.Card.Execution.Release.Export.SveLoadDecode
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.Pattern
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1.Pattern
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.SimdLength Exception IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Step.SveV1
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private theorem stop {s : State} {res : EStateM.Result (Sail.Error exception) State Unit}
    {ld : Bool} {w : BitVec 32} (h : ByteStopL s res) : ByteExit ld w s res := by
  rcases h with ⟨t, fr, rfl⟩ | ⟨u, el, rec, frame, ctx, quiet, rfl⟩
  · refine ⟨fun _ eq => (by cases eq), ?_, fun _ eq => (by cases eq)⟩
    intro z eq
    cases eq
    exact fr.2.1
  · have h := _root_.IsaWitness.Std.Exception.Iesb.takeException_observed
      el rec u.regs._PC 0 u ctx quiet
    refine ⟨fun z eq => (h.1 () z eq).elim, ?_, ?_⟩
    · intro z eq
      cases (h.2 _ _ eq).1
    · intro z eq
      rw [frame.1] at eq
      exact directEntry frame.1 frame.2.1 ctx quiet eq

theorem dispatch {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (a : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ld imm invalid : Bool) (k : Nat → Prog)
    (form : ∀ b, body b a = withVL fun vl => gate b (EodCases.eodW b
      (if invalid then undefinedBody else checkSVE (k vl))))
    (program : k = if ld then loadFinish (p.encode a) imm else storeFinish (p.encode a) imm)
    (valid : invalid = false → imm = false → ((p.encode a).extractLsb' 16 5).toNat ≠ 31) :
    ByteExit ld (p.encode a) {x with regs := Register.SEE.set key.desc.see x.regs}
      ((__DecodeExecute (real := real) .__A64 (p.encode a) : SailM Unit) x) := by
  subst k
  have route := byteDispatchBy (real := real) p step body casesEq a x ready matched ram mem inv
    invalid _ form (by
      intro ok u ru mu iu e t bad
      rcases transferResult ld imm (p.encode a) (valid ok) ru mu iu with
        ⟨_, ran, _⟩ | ⟨_, ran, _⟩
      · cases bad.symm.trans ran
      · cases bad.symm.trans ran
        rfl) ByteStopL (byteGateL _ invalid)
  rcases route with h | ⟨ok, u, same, eq⟩
  · exact stop h
  have phase := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see inv.1.1.1
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1 phase
  obtain ⟨ru, mu, iu⟩ := sveWalkFrame (see := key.desc.see) ram mem inv same.1 same.2.1 live
  rw [eq]
  rcases transferResult ld imm (p.encode a) (valid ok) ru mu iu with
    ⟨z, ran, good⟩ | ⟨z, ran, bad⟩
  · rw [ran]
    refine ⟨?_, fun _ err => (by cases err), fun _ err => (by cases err)⟩
    intro t equal
    cases equal
    unfold ByteWrite at good
    rw [same.1] at good
    exact good
  · rw [ran]
    refine ⟨fun _ err => (by cases err), fun _ err => (by cases err), ?_⟩
    intro t equal
    cases equal
    unfold IsaWitness.Std.SveV1.Pattern.Taken at bad
    rw [same.1, same.2.1] at bad
    exact bad

end CertiFFI.Card.Rules.Std.SveV1.Pattern
