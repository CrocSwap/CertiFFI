/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.User
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.LibcEffect
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Value

open IsaWitness.Std.SveV1 (fetchQuery)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Forms.Impl.Forms.Sve
open Exception.SvcDecode
open IsaWitness.Std.Translate IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}

open IsaWitness.ModelIface.Decode.FormsStep

theorem whileloCycle (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.whilelo.desc.mask = DeltaKey.whilelo.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧ FetchedMemory c s t ∧
    t.regs.gpr = s.regs.gpr ∧ t.regs._Z = s.regs._Z ∧
    (∀ i : Fin 16, i.val ≠ (w.extractLsb' 0 4).toNat →
      t.regs._P[i.val] = s.regs._P[i.val]) ∧
    ∃ a : Whilelo.Fields, Whilelo.encode a = w ∧
      Finish.CompareResult (Whilelo.destination a) (lengthAt s.regs).toNat
        (Whilelo.width a) (Whilelo.rsize a) a.rn a.rm s t := by
  obtain ⟨seen, pc, mem, x, u, ready, phase, enc, mt, dec, _, gp, zb, pb, len,
    g, p, z, n, zero, carry, neg⟩ :=
    registerUser H matched aligned view (k := .whilelo) trivial hit ok user
  have sel := (fetchQuery hit).1
  obtain ⟨gpr, bank, other⟩ := whileloFrame (real := real) sel ready phase enc mt dec
  obtain ⟨_, a, y, eq, regs, _, _, write⟩ := whileloValue (real := real) sel ready phase enc mt dec
  refine ⟨seen, pc, mem, g.trans (gpr.trans gp), z.trans (bank.trans zb), ?_, a, eq, ?_⟩
  · intro i h
    rw [p, other i h, pb]
  · rw [len] at write
    exact Finish.compareResult write (by rw [regs]; exact gp) (by rw [regs]; exact pb)
      p n zero carry neg

theorem whileloSiteCycle (rn : BitVec 5) (pd : BitVec 4)
    (site : w = Whilelo.encode ⟨0, 2, 1, rn, pd⟩)
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    let i := Whilelo.destination ⟨0, 2, 1, rn, pd⟩
    let n := (lengthAt s.regs).toNat / 8
    let ps := (IntKit.setNZCV (WhileloBits.byteFlags n rn 2 s.regs) s.regs).PSTATE
    t.regs._PC = s.regs._PC + 4#64 ∧ FetchedMemory c s t ∧
    t.regs.gpr = s.regs.gpr ∧ t.regs._Z = s.regs._Z ∧
    (∃ value, t.regs._P = s.regs._P.set i value) ∧
    (∀ j : Nat, j < n → j < 256 → t.regs._P[i].getLsbD j =
      decide ((Whilelo.operand 64 rn s.regs).toNat + j < (Whilelo.operand 64 2 s.regs).toNat)) ∧
    (t.regs.PSTATE.N, t.regs.PSTATE.Z, t.regs.PSTATE.C, t.regs.PSTATE.V) =
      (ps.N, ps.Z, ps.C, ps.V) := by
  have hit : w &&& DeltaKey.whilelo.desc.mask = DeltaKey.whilelo.desc.value := by
    rw [site]
    have masks : ∀ (r : BitVec 5) (p : BitVec 4),
        Whilelo.encode ⟨0, 2, 1, r, p⟩ &&& DeltaKey.whilelo.desc.mask =
          DeltaKey.whilelo.desc.value := by decide +kernel
    exact masks rn pd
  obtain ⟨_, pc, mem, x, u, ready, phase, enc, mt, dec, _, gp, zb, pb, len,
    g, p, z, n, zero, carry, neg⟩ :=
    registerUser H matched aligned view (k := .whilelo) trivial hit ok user
  obtain ⟨gpr, bank, _, _, flags, ⟨value, update⟩, low⟩ :=
    whileloSite (real := real) w rn pd site ready phase enc mt dec
  have operand (idx : BitVec 5) :
      Whilelo.operand 64 idx x.regs = Whilelo.operand 64 idx s.regs := by
    unfold Whilelo.operand
    rw [gp]
  refine ⟨pc, mem, g.trans (gpr.trans gp), z.trans (bank.trans zb), ⟨value, ?_⟩, ?_, ?_⟩
  · rw [p, update, pb]
  · rw [p]
    simpa only [len, operand] using low
  · rw [n, zero, carry, neg, flags, len]
    simp only [WhileloBits.byteFlags, operand, IntKit.setNZCV]

end CertiFFI.Card.Rules.Std.SveV1
