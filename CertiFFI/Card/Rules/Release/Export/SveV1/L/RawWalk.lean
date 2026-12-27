/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveLoadDecode
public import IsaWitness.Release.Export.SveAbortExit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FoldControl

open IsaWitness.Std.SveV1 (RegisterExit RegisterRelease TerminalExit abortExit loadRawFold loadedPhase)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.RegisterExit
open IsaWitness.Std.SveV1.TerminalExit
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open Bytes IsaWitness.Std.SimdLength IsaWitness.Std.LdstKit
set_option autoImplicit false
set_option maxRecDepth 16000

theorem loadRawWalk {W : Footprint} {sX s : State} {p vl : Nat}
    (mask : BitVec p) (zt : Fin 32) (lanes : Nat) (addr : Int → BitVec 64)
    (data : BitVec 8) (init : BitVec vl) (acc : AccessDescriptor)
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = s.regs.PSTATE.EL ∨ acc.el = EL0)
    (ss : acc.ss = Mem.security0 s.regs ∨ acc.ss = .SS_NonSecure)
    (tx : acc.transactional = Mem.tmeFlag s.regs ∨ acc.transactional = false)
    (plain : acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
      acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let action := (load mask zt lanes addr acc data init).run
    RegisterRelease s DeltaKey.ld1bBi.desc.see action ∧
    ((∃ t v, action s = .ok () t ∧ t.regs = SimdReg.updateZ zt v s.regs ∧
      t.regs.FeatureImpl = s.regs.FeatureImpl) ∨
      ∃ t, action s = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t ∧ BttNotReset t.regs) := by
  intro action
  have close (out : RegisterExit (action s))
      (term : TerminalExit s DeltaKey.ld1bBi.desc.see (action s)) :
      RegisterRelease s DeltaKey.ld1bBi.desc.see action := by
    obtain ⟨⟨safe, retry⟩, kept⟩ := IsaWitness.Std.SveV1.TerminalExit.release term
    exact ⟨out, term, safe, retry, kept⟩
  rcases loadRawFold mask zt lanes addr data init acc kind el ss tx plain ram inv memory with
    ⟨t, v, ok, regs⟩ | ⟨t, va, bad, trace⟩
  · have ready := loadedPhase (t := t) inv.1.1.1 regs
    exact ⟨close (.normal t ok ready) (.normal t ok fun _ => ready.1.btt),
      .inl ⟨t, v, ok, regs, by rw [regs]; rfl⟩⟩
  · obtain ⟨live, kept, upper⟩ := abortExit inv.1.1.1 inv.1.1.2.1 kind trace
    exact ⟨close (.taken t bad live) (.taken t bad (fun _ => kept) upper),
      .inr ⟨t, bad, live, kept⟩⟩

theorem loadTransferCut (x : Ld1bBi.Fields) (vl : Nat) (s : State)
    (safe : x.rn.toNat ≠ 31 ∨ spBad s.regs = false) :
    let n := Sail.Int.toNatChecked (Int.ediv vl 8)
    let mask := pValue (Ld1bBi.pg x) n s.regs
    ∃ (t : State) (init : BitVec vl) (data : BitVec 8) (seed : AccessDescriptor),
      t = {s with choiceOcc := t.choiceOcc} ∧
      (Ld1bBi.finish x vl).run s =
        (load mask (Ld1bBi.zt x) n (Ld1bBi.address x.imm4.toInt n (base x.rn s.regs))
          (accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed s.regs) data init).run t := by
  obtain ⟨t, seed, init, data, same, cut⟩ := Ld1bBi.finishCut x vl s
  refine ⟨t, init, data, seed, same, ?_⟩
  rcases cut with ok | ⟨rn, bad, _⟩
  · exact ok
  rcases safe with ne | good
  · exact (ne rn).elim
  · rw [good] at bad
    contradiction

end CertiFFI.Card.Rules.Std.SveV1
