/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveTop
public import IsaWitness.Chip.Interface.SveV1.C.Pattern.Normal
public import IsaWitness.Release.Export.SveV1.C.Pattern.Byte
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Value
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts

open IsaWitness.Std.SveV1 (fetchQuery)
open IsaWitness.Std.SveV1.Pattern (byteAt)
public section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1 IsaWitness.Std.SveV1.Pattern
namespace CertiFFI.Card.Rules.Std.SveV1.Pattern
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
variable {real : Type} [SailReal real] {s f x z : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

private theorem vectorNormal {t : Regs} (r : Regs) (w : BitVec 32)
    (key : k = .dup ∨ k = .ld1bBr ∨ k = .ld1bBi)
    (eq : ∃ v, t = SimdReg.updateZ (w.extractLsb' 0 5).toFin v
      (Register.SEE.set k.desc.see r)) : Normal k w r t := by
  obtain ⟨val, rfl⟩ := eq
  refine ⟨.inr rfl, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, ?_⟩
  intro i h
  refine ⟨key, Classical.byContradiction fun other => h ?_⟩
  change (r._Z.set (w.extractLsb' 0 5).toFin val)[i.val] = _
  apply Vector.getElem_set_ne <;>
    first | exact other | exact Ne.symm other | exact i.isLt | exact (w.extractLsb' 0 5).isLt

theorem normalAt (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () z) :
    Normal k w x.regs z.regs := by
  haveI := stepSupplier
  obtain ⟨mt, enc⟩ := reachedMatch H matched reach
  have ready := (reachedReady H reach).1 k
  have phase := (reachedPhase H reach).1
  have sel := (fetchQuery hit).1
  by_cases reg : RegisterKey k
  · cases k <;> try contradiction
    case cntb =>
      obtain ⟨_, hp, hz, hg⟩ := cntbFrame sel ready phase enc mt ok
      obtain ⟨_, _, _, eq, _⟩ := cntbValue sel ready phase enc mt ok
      refine ⟨.inr ?_, fun i h => ⟨rfl, Classical.byContradiction fun ne => h (hg i ne)⟩,
        fun i h => (h (by rw [hp])).elim, fun i h => (h (by rw [hz])).elim⟩
      rw [eq]
      unfold IsaWitness.Std.Forms.AddSubShift.writeX64
      split <;> rfl
    case whilelo =>
      obtain ⟨g, hz, hp⟩ := whileloFrame sel ready phase enc mt ok
      exact ⟨.inl rfl, fun i h => (h (by rw [g])).elim,
        fun i h => ⟨.inl rfl, Classical.byContradiction fun ne => h (hp i ne)⟩,
        fun i h => (h (by rw [hz])).elim⟩
    case dup =>
      obtain ⟨a, rfl⟩ := Dup.encode_onto w hit
      obtain ⟨u, fr, ran⟩ := dupSuccess (real := real) a x z ready phase enc mt ok
      obtain ⟨_, val, run, regs⟩ := Finish.dup_finish_returns (Dup.destination a)
        (lengthAt x.regs).toNat (Dup.width a) a.rn u
      cases ran.symm.trans run
      rw [fr.1] at regs
      apply vectorNormal _ _ (.inl rfl)
      rw [Dup.field_zd]
      exact ⟨val, regs⟩
    case ptrue =>
      obtain ⟨_, hp⟩ := ptrueFrame sel ready phase enc mt ok
      obtain ⟨a, rfl⟩ := Ptrue.encode_onto w hit
      obtain ⟨u, fr, ran⟩ := ptrueSuccess (real := real) a x z ready phase enc mt ok
      obtain ⟨_, _, run, regs, _⟩ := Finish.ptrue_finish_returns (Ptrue.destination a)
        (lengthAt x.regs).toNat (Ptrue.width a) a.pattern u
      cases ran.symm.trans run
      rw [fr.1] at regs
      refine ⟨.inr ?_, ?_, fun i h =>
        ⟨.inr rfl, Classical.byContradiction fun ne => h (hp i ne)⟩, ?_⟩
      · rw [regs]; rfl
      · rw [regs]; exact fun _ h => (h rfl).elim
      · rw [regs]; exact fun _ h => (h rfl).elim
  · have good := (byteAt (real := real) H matched reach hit reg).1 z ok
    cases k <;> try exact (reg trivial).elim
    case ld1bBr => exact vectorNormal _ _ (.inr (.inl rfl)) good
    case ld1bBi => exact vectorNormal _ _ (.inr (.inr rfl)) good
    all_goals
      unfold ByteWrite at good
      rw [good]
      exact ⟨.inr rfl, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩

end CertiFFI.Card.Rules.Std.SveV1.Pattern
