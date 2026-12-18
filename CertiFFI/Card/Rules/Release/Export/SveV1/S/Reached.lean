/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Entry
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Dispatch
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Gate
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.UserSveReady

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open Leak
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

theorem selectedStoreBi {real : Type} [SailReal real] {x : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 x.regs) (ram : DataMemoryBacked x)
    (memory : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ready : Ready .st1bBi x) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value) :
    let res := (__DecodeExecute (real := real) .__A64 w : SailM Unit) x
    let s := {x with regs := Register.SEE.set DeltaKey.st1bBi.desc.see x.regs}
    ByteStopL s res ∨ ∃ u, GateFrame s u ∧
      res = (storeFinish w true (lengthAt u.regs).toNat).run u := by
  obtain ⟨a, eq⟩ := St1bBi.encode_onto w hit
  subst w
  let k := storeFinish (St1bBi.encode a) true
  have run := byteDispatchBy (real := real) _ st1bBiStep
    IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body rfl a x ready chip ram memory inv false k
    (by
      intro b
      simp only [k, storeFinish, ite_true, St1bBi.field_size, St1bBi.field_imm4,
        St1bBi.field_pg, St1bBi.field_rn, St1bBi.field_zt]
      rfl)
    (fun _ => storeFinishError _ true (by intro h; cases h)) ByteStopL (byteGateL k false)
  exact run.imp_right fun h => h.2

theorem reachedStoreBi {real : Type} [SailReal real]
    {s f x : State} {w : BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : FetchHyp s c acc) (start : TransferStart .st1bBi s w)
    (reach : ReachExec s f x drawn w) :
    let res := (__DecodeExecute (real := real) .__A64 w : SailM Unit) x
    let p := planOf s w true true
    ByteStopL {x with regs := Register.SEE.set DeltaKey.st1bBi.desc.see x.regs} res ∨
      StoreEffectWith (fun t => TransferFault dataVATraceV3 x t p true) s x w p res := by
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase, ram, memory, inv⟩ := sveFetchFrame H reach mem
  obtain ⟨chip, _⟩ := reachedMatch H start.matched reach
  have ready := (reachedReady H reach).1 .st1bBi
  rcases selectedStoreBi (real := real) chip ram memory inv ready start.hit with
    stop | ⟨u, same, result⟩
  · exact .inl stop
  · right
    rw [result]
    exact storeEntryExact H reach chip ram memory inv same true (by intro h; cases h)
      start.wb start.host

end CertiFFI.Card.Rules.Std.SveV1
