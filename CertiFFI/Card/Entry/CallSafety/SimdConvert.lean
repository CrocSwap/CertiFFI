/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdCompare
public import IsaWitness.Release.Export.FpValueRound
public import IsaWitness.Release.Export.TwoRunFpValueRegisterBits

/-! A recorded SCVTF step reads a signed integer from a vector register.
For doubles `scvtfVecDFormula` computes the result. Both widths use the value returned by the model.
FPCR starts and ends at zero. FPSR may change. -/
@[expose] public section
noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Release.Export.FpValue
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Release.Export
open IsaWitness.Std.Simd SimdUnscaledFromFixed
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 900000

/-- Writing `d` updates the bank and preserves the general registers and memory. -/
theorem writeEffect {w : Nat} (d : BitVec 5) (x : BitVec w) (u m : State) (see : Int)
    (same : ∃ f, m.regs = { (seen see u).regs with FPSR := f }) (hm : m.mem = u.mem)
    (a : Snap) (hg : u.regs.gpr = a.core.g) (hv : bank u = a.v) (out : BitVec 128) (val : x.zeroExtend 128 = out) :
    EffectF u (writeEnd d.toFin x m) none a.core.g (put a.v d out) := by
  obtain ⟨f, hr⟩ := same
  obtain ⟨z, hz⟩ := writeRegs d.toFin x m
  rw [hr] at hz
  refine ⟨?_, ?_, ?_, ?_, (writeMem _ _ _).trans hm, ?_, ?_, ?_, ?_⟩
  · rw [hz]; rfl
  · rw [hz]; rfl
  · rw [hz]; rfl
  · rw [hz]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hz]; rfl
  · rw [hz]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [hz]; exact hg
  · have hmv : bank m = a.v := by unfold bank; rw [hr]; exact hv
    rw [writeBankRd, hmv, val]

theorem vecPrefix (fmt : Format) (unsigned : Bool) (d n : BitVec 5) (a : Snap)
    (see : Int) (u : State) (hu : Enabled u) (hv : bank u = a.v) (hc : u.regs.FPCR = 0#64) :
    ∃ r q : State, r.regs = (seen see u).regs ∧ r.mem = u.mem ∧ SameButFpsr r q ∧
      (SimdFromFixed.unscaledProgram (real := Rat) fmt (.scalar fmt) unsigned d.toFin n.toFin).run (seen see u)
        = (oneLane fmt unsigned d (readFloat fmt a.v n)).run q := by
  have en : Enabled (seen see u) := hu.see _ see rfl
  obtain ⟨r, fp, rr, rm⟩ := en.checkAdvSimd
    (Prog.peek (IsaWitness.Forms.Impl.SimdReg.readV n.toFin fmt.bits) fun input =>
      Prog.peek fpcrAt fun fpcr =>
        SimdFromFixed.unscaledMergeProg (real := Rat) fmt (.scalar fmt) unsigned fpcr input d.toFin)
  have hbank : bank r = a.v := by unfold bank; rw [rr]; exact hv
  have hcr : fpcrAt r.regs = 0#64 := by
    unfold fpcrAt
    rw [rr]
    change u.regs.FPCR &&& _ = _
    rw [hc]
    rfl
  obtain ⟨p, same, merge⟩ := merging 0#64 rfl
    (SimdFromFixed.unscaledResultProg (real := Rat) fmt (.scalar fmt) unsigned 0#64 (readFloat fmt a.v n) d.toFin) r
  refine ⟨r, bumpState 4761 p, rr, rm, same.trans (.bump _ _), fp.trans ?_⟩
  rw [IsaWitness.Std.Prog.run_peek, IsaWitness.Std.Prog.run_peek, readFloat_eq, hbank, hcr]
  exact merge

/-- The scalar lane writes the model result to the destination and clears the upper bits. -/
theorem vecIntRun (fmt : Format) (unsigned : Bool) (d n : BitVec 5) (a : Snap)
    (y : BitVec fmt.bits) (value : EveryPath (fromVector fmt unsigned a.v n) (· = y))
    (see : Int) (u : State) (hu : Enabled u) (hg : u.regs.gpr = a.core.g)
    (hv : bank u = a.v) (hc : u.regs.FPCR = 0#64) :
    ∃ t, (SimdFromFixed.unscaledProgram (real := Rat) fmt (.scalar fmt) unsigned d.toFin n.toFin).run
      (seen see u) = .ok () t ∧ EffectF u t none a.core.g (put a.v d (y.zeroExtend 128)) := by
  obtain ⟨r, q, rr, rm, beforeLane, first⟩ := vecPrefix fmt unsigned d n a see u hu hv hc
  rw [oneLaneEq] at first
  obtain ⟨v, t, rfl, same, go⟩ := lower_run _ (vecFinish fmt d) _ value q
  have unchanged := beforeLane.trans same
  obtain ⟨fpsr, regs⟩ := unchanged.regs
  rw [rr] at regs
  let bits := IsaWitness.Forms.Impl.VectorLanes.insert (0#128) 0 fmt.bits v
  refine ⟨writeEnd d.toFin bits t, first.trans (go.trans ?_), writeEffect d _ u t see ⟨fpsr, regs⟩ (unchanged.mem.trans rm) a hg hv _ ?_⟩
  · exact writeRun d.toFin (fun _ => bits) t
  · unfold bits
    rw [insertLow fmt]
    simp

/-- Both decoding cases of SCVTF have the same register effect. -/
theorem scvtfVecCases (w : FpWidth) (x : ScvtfScalarFloat.Fields) (a : Snap) (ok : x.sz = w.sz)
    (y : BitVec w.fmt.bits) (value : EveryPath (fromVector w.fmt false a.v x.rn) (· = y)) :
    ∀ c ∈ ScvtfScalarFloat.data.cases, CaseFp a 0#64 none a.core.g (put a.v x.rd (y.zeroExtend 128)) (c.prog Rat x) := by
  have body (b : Bool) : CaseFp a 0#64 none a.core.g (put a.v x.rd (y.zeroExtend 128))
      ((Sign.RealEndOfDecode.caseB ScvtfScalarFloat.body ScvtfScalarFloat.form.seeIndex b).prog Rat x) := by
    intro u hu hg hv _ hc hb _
    let see := ScvtfScalarFloat.form.seeIndex
    obtain ⟨t, go, eff⟩ := vecIntRun w.fmt false x.rd x.rn a y value see u hu hg hv hc
    refine ⟨t, ?_, eff⟩
    change (ScvtfScalarFloat.body Rat b x).run (seen see u) = _
    unfold ScvtfScalarFloat.body
    rw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    have selected : converted Rat b false false false x.rd.toFin x.rn.toFin
        (if x.sz == 0#1 then .single else .double) =
        accepted Rat b (.scalar w.fmt) false x.rd.toFin x.rn.toFin := by
      rw [ok]
      cases w <;> rfl
    change (converted Rat b false false false x.rd.toFin x.rn.toFin
      (if x.sz == 0#1 then .single else .double)).run (seen see u) = _
    rw [selected]
    unfold accepted
    exact (eodRun b _ _ (hb see _ rfl)).trans go
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact body false
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact body true
    · exact False.elim (List.not_mem_nil hc)

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Simd OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Release.Export.FpValue CertiFFI.Card.Walk.Simd
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

open SimdUnscaledFromFixed

/-- The scalar result replaces the destination register and clears its upper bits. -/
def scalarResult {n : Nat} (x : Simd.Snap) (d : BitVec 5) (y : BitVec n) : Simd.Snap :=
  ⟨x.core, put x.v d (y.zeroExtend 128)⟩

/-- SCVTF records the single or double returned on every path of the conversion. -/
theorem scvtfVecValue (b : FpWidth) (f : ScvtfScalarFloat.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : ScvtfScalarFloat.data.encode f = w) (cf : classifyForm w = some ScvtfScalarFloat.form)
    (ok : f.sz = b.sz) (y : BitVec b.fmt.bits)
    (value : EveryPath (fromVector b.fmt false x.v f.rn) (· = y)) :
    Contract plan E scope 1 pc next (atFp s x) (atFp s (scalarResult x f.rd y)) :=
  recordScalar h x ScvtfScalarFloat.form ScvtfScalarFloat.data rfl rfl cf f enc (scvtfVecCases b f x ok y value)

/-- SCVTF rounds the signed integer in the source register to the nearest double. -/
theorem scvtfVecDFormula (f : ScvtfScalarFloat.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : ScvtfScalarFloat.data.encode f = w) (cf : classifyForm w = some ScvtfScalarFloat.form)
    (ok : f.sz = 1#1) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (doubleOfInt (readDouble x.v f.rn).toInt))) :=
  scvtfVecValue .d f h x enc cf ok _ (doubleOfInt_everyPath (readDouble x.v f.rn))

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
end
