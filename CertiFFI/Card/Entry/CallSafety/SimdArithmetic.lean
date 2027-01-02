/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdConvert
public import IsaWitness.Release.Export.TwoRunFpValueGeneral
public import IsaWitness.Release.Export.FpValueSinglePrecision
public import IsaWitness.Release.Export.FpValueSingleSum
public import IsaWitness.Release.Export.FpValueSum
public import IsaWitness.Release.Export.FpValueProduct
public import IsaWitness.Release.Export.FpValueUnary
public import IsaWitness.Release.Export.FpValueSingleUnary
public import IsaWitness.Release.Export.FpValueSingleProduct

/-! Scalar register steps with FPCR zero. FPSR is allowed to change. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Release.Export FpValue
open IsaWitness.Std.Simd
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

/-- Unscaled integer source, including register 31 as zero. -/
theorem fromIntRun (fmt : Format) (size : Convert.IntSize) (unsigned : Bool) (d n : BitVec 5)
    (a : Snap) (y : BitVec fmt.bits) (value : EveryPath (Convert.integerToFloatAt (real := Rat) fmt size unsigned (intSrc size a.core.g n) 0#64 (Convert.zeroFraction size)) (· = y))
    (see : Int) (u m : State) (hr : m.regs = (seen see u).regs) (hm : m.mem = u.mem)
    (hu : Enabled u) (hg : u.regs.gpr = a.core.g) (hv : bank u = a.v) (hc : u.regs.FPCR = 0#64) :
    ∃ t, (Convert.program (real := Rat) fmt size d.toFin n unsigned).run m = .ok () t ∧
      EffectF u t none a.core.g (put a.v d (y.zeroExtend 128)) := by
  have en : Enabled m := hu.see m see hr
  let k := fun fpcr merge => Convert.transfer (real := Rat) fmt size d.toFin n unsigned merge fpcr
    4196 4197 (Convert.zeroFraction size)
  obtain ⟨r, fp, rr, rm⟩ := en.checkFpen (Prog.peek fpcrAt fun fpcr => askMerging (fun _ => fpcr) (k fpcr))
  have hcr : fpcrAt r.regs = 0#64 := by
    unfold fpcrAt
    rw [rr, hr]
    change u.regs.FPCR &&& _ = _
    rw [hc]
    rfl
  obtain ⟨p, preserved, merge⟩ := merging 0#64 rfl (k 0#64) r
  obtain ⟨_, pr⟩ := preserved.regs
  let q := bumpState 4197 (bumpState 4196 p)
  have hq : q.regs.gpr = a.core.g := by
    change p.regs.gpr = _
    rw [pr, rr, hr]
    exact hg
  obtain ⟨v, t, rfl, same, go⟩ := lower_run _ (Convert.writeback fmt d.toFin false 0) _ value q
  have all := ((preserved.trans (.bump 4196 p)).trans (.bump 4197 _)).trans same
  obtain ⟨f, regs⟩ := all.regs
  rw [rr, hr] at regs
  refine ⟨writeEnd d.toFin v t, fp.trans ?_, writeEffect d _ u t see ⟨f, regs⟩ (all.mem.trans (rm.trans hm)) a hg hv _ rfl⟩
  · rw [IsaWitness.Std.Prog.run_peek, hcr]
    refine merge.trans ?_
    change (Prog.peek (Convert.readInt size n) (fun z => Prog.peek (Convert.seedAt d.toFin false)
      (fun seed => (Convert.integerToFloatAt (real := Rat) fmt size unsigned z 0#64
        (Convert.zeroFraction size)).lower (Convert.writeback fmt d.toFin false seed)))).run q = _
    rw [IsaWitness.Std.Prog.run_peek, IsaWitness.Std.Prog.run_peek, readIntSrc, hq]
    rw [show Convert.seedAt d.toFin false q.regs = 0 from rfl]
    refine go.trans ?_
    rw [convertEnd]
    exact writeRun d.toFin (fun _ => v) t

theorem scvtfCases (w : FpWidth) (x : Scvtf.Fields) (a : Snap) (ok : x.ftype = w.code)
    (y : BitVec w.fmt.bits)
    (value : EveryPath (Convert.integerToFloatAt (real := Rat) w.fmt (Scvtf.size x) false
      (intSrc (Scvtf.size x) a.core.g x.rn) 0#64 (Convert.zeroFraction (Scvtf.size x))) (· = y)) :
    ∀ c ∈ Scvtf.data.cases, CaseFp a 0#64 none a.core.g (put a.v x.rd (y.zeroExtend 128)) (c.prog Rat x) := by
  have body (b : Bool) : CaseFp a 0#64 none a.core.g (put a.v x.rd (y.zeroExtend 128))
      ((Sign.RealEndOfDecode.caseB Scvtf.body Scvtf.form.seeIndex b).prog Rat x) := by
    intro u hu hg hv _ hc hb _
    let see := Scvtf.form.seeIndex
    let m := bumpState 4237 (bumpState 4236 (bumpState 4235 (seen see u)))
    obtain ⟨t, go, eff⟩ := fromIntRun w.fmt (Scvtf.size x) false x.rd x.rn a y value see u m rfl rfl hu hg hv hc
    refine ⟨t, ?_, eff⟩
    change (Scvtf.body Rat b x).run (seen see u) = _
    unfold Scvtf.body
    rw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    change (Scvtf.tail Rat b x).run m = _
    have selected : Scvtf.tail Rat b x = Scvtf.valid Rat b w.fmt x := by
      unfold Scvtf.tail
      rw [ok]
      cases w <;> rfl
    rw [selected]
    unfold Scvtf.valid
    exact (eodRun b _ m (hb see m rfl)).trans go
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact body false
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact body true
    · exact False.elim (List.not_mem_nil hc)

theorem ucvtfCases (w : FpWidth) (x : Ucvtf.Fields) (a : Snap) (ok : x.ftype = w.code)
    (y : BitVec w.fmt.bits)
    (value : EveryPath (Convert.integerToFloatAt (real := Rat) w.fmt (Ucvtf.size x) true
      (intSrc (Ucvtf.size x) a.core.g x.rn) 0#64 (Convert.zeroFraction (Ucvtf.size x))) (· = y)) :
    ∀ c ∈ Ucvtf.data.cases, CaseFp a 0#64 none a.core.g (put a.v x.rd (y.zeroExtend 128)) (c.prog Rat x) := by
  have body (b : Bool) : CaseFp a 0#64 none a.core.g (put a.v x.rd (y.zeroExtend 128))
      ((Sign.RealEndOfDecode.caseB Ucvtf.body Ucvtf.form.seeIndex b).prog Rat x) := by
    intro u hu hg hv _ hc hb _
    let see := Ucvtf.form.seeIndex
    let m := bumpState 4240 (bumpState 4239 (bumpState 4238 (seen see u)))
    obtain ⟨t, go, eff⟩ := fromIntRun w.fmt (Ucvtf.size x) true x.rd x.rn a y value see u m rfl rfl hu hg hv hc
    refine ⟨t, ?_, eff⟩
    change (Ucvtf.body Rat b x).run (seen see u) = _
    unfold Ucvtf.body
    rw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    change (Ucvtf.tail Rat b x).run m = _
    have selected : Ucvtf.tail Rat b x = Ucvtf.valid Rat b w.fmt x := by
      unfold Ucvtf.tail
      rw [ok]
      cases w <;> rfl
    rw [selected]
    unfold Ucvtf.valid
    exact (eodRun b _ m (hb see m rfl)).trans go
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact body false
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact body true
    · exact False.elim (List.not_mem_nil hc)
/-- The shared scalar calculation with merging disabled. Only FPSR and the destination may change. -/
theorem calcBody {α : Type} (fmt : Format) (d : BitVec 5) (src : Fin 32)
    (get : ArmFull.Regs → α) (arith : α → BitVec 64 → Effects (BitVec fmt.bits))
    (see : Int) (a : Snap) (args : α) (y : BitVec fmt.bits)
    (operands : ∀ r : State, r.regs.gpr = a.core.g → bank r = a.v → get r.regs = args)
    (value : EveryPath (arith args 0#64) (· = y)) :
    FloatBody a none a.core.g (put a.v d (y.zeroExtend 128)) see
      (calculation fmt d.toFin src get arith) := by
  intro u hu hg hv _ hc
  have en : Enabled (seen see u) := hu.see _ see rfl
  obtain ⟨r, fp, rr, rm⟩ := en.checkFpen (Prog.peek get fun z =>
    Prog.peek fpcrAt fun fpcr => accumulate fmt d.toFin fpcr src (arith z))
  have hbank : bank r = a.v := by unfold bank; rw [rr]; exact hv
  have hgpr : r.regs.gpr = a.core.g := by rw [rr]; exact hg
  have hcr : fpcrAt r.regs = 0#64 := by
    unfold fpcrAt
    rw [rr]
    change u.regs.FPCR &&& _ = _
    rw [hc]
    rfl
  obtain ⟨p, preserved, merge⟩ := merging 0#64 rfl (fun merge =>
    let calculate := fun seed => Prog.peek fpcrAt fun current =>
      (arith args current).lower (finish fmt d.toFin seed)
    if merge then Prog.peek (IsaWitness.Forms.Impl.SimdReg.readV src 128) calculate
    else calculate (ArmFull.Functions.Zeros (n := 128))) r
  obtain ⟨_, pr⟩ := preserved.regs
  have hcp : fpcrAt p.regs = 0#64 := by rw [pr]; exact hcr
  obtain ⟨v, t, rfl, same, go⟩ := lower_run _ (finish fmt d.toFin (ArmFull.Functions.Zeros (n := 128))) _ value p
  have all := preserved.trans same
  obtain ⟨f, regs⟩ := all.regs
  rw [rr] at regs
  refine ⟨writeEnd d.toFin (IsaWitness.Forms.Impl.VectorLanes.insert (0#128) 0 fmt.bits v) t,
    fp.trans ?_, writeEffect d _ u t see ⟨f, regs⟩ (all.mem.trans rm) a hg hv _ ?_⟩
  · rw [IsaWitness.Std.Prog.run_peek, IsaWitness.Std.Prog.run_peek, hcr, operands r hgpr hbank]
    refine merge.trans ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [IsaWitness.Std.Prog.run_peek, hcp]
    refine go.trans ?_
    exact writeRun d.toFin (fun _ => IsaWitness.Forms.Impl.VectorLanes.insert (0#128) 0 fmt.bits v) t
  · rw [insertLow fmt]
    simp

theorem binaryBody (fmt : Format) (d n m : BitVec 5)
    (op : BitVec fmt.bits → BitVec fmt.bits → BitVec 64 → Effects (BitVec fmt.bits))
    (see : Int) (a : Snap) (y : BitVec fmt.bits)
    (value : EveryPath (op (readFloat fmt a.v n) (readFloat fmt a.v m) 0#64) (· = y)) :
    FloatBody a none a.core.g (put a.v d (y.zeroExtend 128)) see
      (calculation fmt d.toFin n.toFin (binaryOperands fmt n.toFin m.toFin)
        (fun z => op z.1 z.2)) := by
  refine calcBody fmt d _ _ _ see a (readFloat fmt a.v n, readFloat fmt a.v m) y ?_ value
  intro r _ hv
  unfold binaryOperands
  rw [readFloat_eq, readFloat_eq, hv]

theorem unaryBody (src dst : Format) (d n : BitVec 5)
    (op : BitVec src.bits → BitVec 64 → Effects (BitVec dst.bits))
    (see : Int) (a : Snap) (y : BitVec dst.bits)
    (value : EveryPath (op (readFloat src a.v n) 0#64) (· = y)) :
    FloatBody a none a.core.g (put a.v d (y.zeroExtend 128)) see
      (calculation dst d.toFin d.toFin (IsaWitness.Forms.Impl.SimdReg.readV n.toFin src.bits) op) := by
  refine calcBody dst d _ _ _ see a (readFloat src a.v n) y ?_ value
  intro r _ hv
  rw [readFloat_eq, hv]

theorem precisionCases (i o : FpWidth) (x : Fcvt.Fields) (a : Snap)
    (ok : Fcvt.formats x = some (i.fmt, o.fmt)) (y : BitVec o.fmt.bits)
    (value : EveryPath (Precision.convert (real := Rat) i.fmt o.fmt (readFloat i.fmt a.v x.val.rn) 0#64) (· = y)) :
    ∀ c ∈ Fcvt.data.cases, CaseFp a 0#64 none a.core.g
      (put a.v x.val.rd (y.zeroExtend 128)) (c.prog Rat x) := by
  have body (b : Bool) : CaseFp a 0#64 none a.core.g (put a.v x.val.rd (y.zeroExtend 128))
      ((Sign.RealEndOfDecode.caseB Fcvt.body Fcvt.form.seeIndex b).prog Rat x) := by
    intro u hu hg hv hf hc hb _
    let see := Fcvt.form.seeIndex
    obtain ⟨t, go, eff⟩ := unaryBody i.fmt o.fmt x.val.rd x.val.rn
      (Precision.convert (real := Rat) i.fmt o.fmt) see a y value u hu hg hv hf hc
    refine ⟨t, ?_, eff⟩
    change (Fcvt.body Rat b x).run (seen see u) = _
    unfold Fcvt.body
    rw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    change (Fcvt.tail Rat b x).run (seen see u) = _
    unfold Fcvt.tail
    rw [ok]
    change (Fcvt.valid Rat b i.fmt o.fmt x).run (seen see u) = _
    unfold Fcvt.valid
    exact (eodRun b _ _ (hb see _ rfl)).trans go
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact body false
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact body true
    · exact False.elim (List.not_mem_nil hc)

theorem formatBinary (w : FpWidth) (ft : BitVec 2) (ok : ft = w.code) (d n m : BitVec 5)
    (op : (fmt : Format) → BitVec fmt.bits → BitVec fmt.bits → BitVec 64 → Effects (BitVec fmt.bits))
    (see : Int) (a : Snap) (y : BitVec w.fmt.bits)
    (value : EveryPath (op w.fmt (readFloat w.fmt a.v n) (readFloat w.fmt a.v m) 0#64) (· = y)) :
    FloatBody a none a.core.g (put a.v d (y.zeroExtend 128)) see
      (formatProgram ft (fun fmt =>
        calculation fmt d.toFin n.toFin (binaryOperands fmt n.toFin m.toFin)
          (fun z => op fmt z.1 z.2))) := by
  subst ft
  have h := binaryBody w.fmt d n m (op w.fmt) see a y value
  cases w <;> exact h
end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Simd OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Release.Export.FpValue CertiFFI.Card.Walk.Simd
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem faddValue (b : FpWidth) (f : Fadd.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fadd.data.encode f = w) (cf : classifyForm w = some Fadd.form)
    (ok : f.ftype = b.code) (y : BitVec b.fmt.bits)
    (value : EveryPath (fpAdd (real := Rat) b.fmt (readFloat b.fmt x.v f.rn) (readFloat b.fmt x.v f.rm) 0#64 true) (· = y)) :
    Contract plan E scope 1 pc next (atFp s x) (atFp s (scalarResult x f.rd y)) := by
  refine recordScalar h x Fadd.form Fadd.data rfl rfl cf f enc (out := none)
    (g := x.core.g) (v := put x.v f.rd (y.zeroExtend 128)) ?_
  apply floatCases Fadd.exec.total f Fadd.form.seeIndex
  change FloatBody _ _ _ _ _ ((Case.ofLawful [] Fadd.exec.prog .done).prog Rat f)
  rw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
  exact formatBinary b _ ok f.rd f.rn f.rm
    (fun fmt l r c => fpAdd (real := Rat) fmt l r c true) _ x y value

theorem fsubValue (b : FpWidth) (f : Fsub.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fsub.data.encode f = w) (cf : classifyForm w = some Fsub.form)
    (ok : f.ftype = b.code) (y : BitVec b.fmt.bits)
    (value : EveryPath (fpSub (real := Rat) b.fmt (readFloat b.fmt x.v f.rn) (readFloat b.fmt x.v f.rm) 0#64 true) (· = y)) :
    Contract plan E scope 1 pc next (atFp s x) (atFp s (scalarResult x f.rd y)) := by
  refine recordScalar h x Fsub.form Fsub.data rfl rfl cf f enc (out := none)
    (g := x.core.g) (v := put x.v f.rd (y.zeroExtend 128)) ?_
  apply floatCases Fsub.exec.total f Fsub.form.seeIndex
  change FloatBody _ _ _ _ _ ((Case.ofLawful [] Fsub.exec.prog .done).prog Rat f)
  rw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
  exact formatBinary b _ ok f.rd f.rn f.rm
    (fun fmt l r c => fpSub (real := Rat) fmt l r c true) _ x y value

theorem fdivValue (b : FpWidth) (f : Fdiv.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fdiv.data.encode f = w) (cf : classifyForm w = some Fdiv.form)
    (ok : f.ftype = b.code) (y : BitVec b.fmt.bits)
    (value : EveryPath (fpDiv (real := Rat) b.fmt (readFloat b.fmt x.v f.rn) (readFloat b.fmt x.v f.rm) 0#64) (· = y)) :
    Contract plan E scope 1 pc next (atFp s x) (atFp s (scalarResult x f.rd y)) := by
  refine recordScalar h x Fdiv.form Fdiv.data rfl rfl cf f enc (out := none)
    (g := x.core.g) (v := put x.v f.rd (y.zeroExtend 128)) ?_
  apply floatCases Fdiv.exec.total f Fdiv.form.seeIndex
  change FloatBody _ _ _ _ _ ((Case.ofLawful [] Fdiv.exec.prog .done).prog Rat f)
  rw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
  exact formatBinary b _ ok f.rd f.rn f.rm
    (fun fmt l r c => fpDiv (real := Rat) fmt l r c) _ x y value

theorem scvtfValue (b : FpWidth) (f : Scvtf.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Scvtf.data.encode f = w) (cf : classifyForm w = some Scvtf.form)
    (ok : f.ftype = b.code) (y : BitVec b.fmt.bits)
    (value : EveryPath (Convert.integerToFloatAt (real := Rat) b.fmt (Scvtf.size f) false
      (intSrc (Scvtf.size f) x.core.g f.rn) 0#64 (Convert.zeroFraction (Scvtf.size f))) (· = y)) :
    Contract plan E scope 1 pc next (atFp s x) (atFp s (scalarResult x f.rd y)) :=
  recordScalar h x Scvtf.form Scvtf.data rfl rfl cf f enc (scvtfCases b f x ok y value)

theorem ucvtfValue (b : FpWidth) (f : Ucvtf.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Ucvtf.data.encode f = w) (cf : classifyForm w = some Ucvtf.form)
    (ok : f.ftype = b.code) (y : BitVec b.fmt.bits)
    (value : EveryPath (Convert.integerToFloatAt (real := Rat) b.fmt (Ucvtf.size f) true
      (intSrc (Ucvtf.size f) x.core.g f.rn) 0#64 (Convert.zeroFraction (Ucvtf.size f))) (· = y)) :
    Contract plan E scope 1 pc next (atFp s x) (atFp s (scalarResult x f.rd y)) :=
  recordScalar h x Ucvtf.form Ucvtf.data rfl rfl cf f enc (ucvtfCases b f x ok y value)

theorem fcvtValue (i o : FpWidth) (f : Fcvt.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fcvt.data.encode f = w) (cf : classifyForm w = some Fcvt.form)
    (ok : Fcvt.formats f = some (i.fmt, o.fmt)) (y : BitVec o.fmt.bits)
    (value : EveryPath (Precision.convert (real := Rat) i.fmt o.fmt (readFloat i.fmt x.v f.val.rn) 0#64) (· = y)) :
    Contract plan E scope 1 pc next (atFp s x) (atFp s (scalarResult x f.val.rd y)) :=
  recordScalar h x Fcvt.form Fcvt.data rfl rfl cf f enc (precisionCases i o f x ok y value)

open IsaWitness.Release.Export.FpValueSingle (doubleToFloat doubleToFloat_everyPath floatToDouble floatToDouble_everyPath floatAdd floatAdd_everyPath
  floatSub floatSub_everyPath floatDiv floatDiv_everyPath floatOfInt floatOfInteger_everyPath)

theorem scvtfDFormula (f : Scvtf.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Scvtf.data.encode f = w) (cf : classifyForm w = some Scvtf.form)
    (ok : f.ftype = 1#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (doubleOfInt (intSrc (Scvtf.size f) x.core.g f.rn).toInt))) :=
  scvtfValue .d f h x enc cf ok _ (doubleOfInteger_everyPath _ false _)

theorem scvtfSFormula (f : Scvtf.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Scvtf.data.encode f = w) (cf : classifyForm w = some Scvtf.form)
    (ok : f.ftype = 0#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (floatOfInt (intSrc (Scvtf.size f) x.core.g f.rn).toInt))) :=
  scvtfValue .s f h x enc cf ok _ (floatOfInteger_everyPath _ false _)

theorem ucvtfDFormula (f : Ucvtf.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Ucvtf.data.encode f = w) (cf : classifyForm w = some Ucvtf.form)
    (ok : f.ftype = 1#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (doubleOfInt (intSrc (Ucvtf.size f) x.core.g f.rn).toNat))) :=
  ucvtfValue .d f h x enc cf ok _ (doubleOfInteger_everyPath _ true _)

theorem ucvtfSFormula (f : Ucvtf.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Ucvtf.data.encode f = w) (cf : classifyForm w = some Ucvtf.form)
    (ok : f.ftype = 0#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (floatOfInt (intSrc (Ucvtf.size f) x.core.g f.rn).toNat))) :=
  ucvtfValue .s f h x enc cf ok _ (floatOfInteger_everyPath _ true _)

theorem fcvtSFormula (f : Fcvt.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fcvt.data.encode f = w) (cf : classifyForm w = some Fcvt.form)
    (ok : Fcvt.formats f = some (.double, .single)) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.val.rd (doubleToFloat (readDouble x.v f.val.rn)))) :=
  fcvtValue .d .s f h x enc cf ok _ (doubleToFloat_everyPath _)

theorem fcvtDFormula (f : Fcvt.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fcvt.data.encode f = w) (cf : classifyForm w = some Fcvt.form)
    (ok : Fcvt.formats f = some (.single, .double)) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.val.rd (floatToDouble (readFloat .single x.v f.val.rn)))) :=
  fcvtValue .s .d f h x enc cf ok _ (floatToDouble_everyPath _)

theorem faddSFormula (f : Fadd.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fadd.data.encode f = w) (cf : classifyForm w = some Fadd.form)
    (ok : f.ftype = 0#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (floatAdd (readFloat .single x.v f.rn) (readFloat .single x.v f.rm)))) :=
  faddValue .s f h x enc cf ok _ (floatAdd_everyPath _ _)

theorem faddDFormula (f : Fadd.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fadd.data.encode f = w) (cf : classifyForm w = some Fadd.form)
    (ok : f.ftype = 1#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (doubleAdd (readDouble x.v f.rn) (readDouble x.v f.rm)))) :=
  faddValue .d f h x enc cf ok _ (doubleAdd_everyPath _ _)

theorem fsubDFormula (f : Fsub.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fsub.data.encode f = w) (cf : classifyForm w = some Fsub.form)
    (ok : f.ftype = 1#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (doubleSub (readDouble x.v f.rn) (readDouble x.v f.rm)))) :=
  fsubValue .d f h x enc cf ok _ (doubleSub_everyPath _ _)

theorem fsubSFormula (f : Fsub.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fsub.data.encode f = w) (cf : classifyForm w = some Fsub.form)
    (ok : f.ftype = 0#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (floatSub (readFloat .single x.v f.rn) (readFloat .single x.v f.rm)))) :=
  fsubValue .s f h x enc cf ok _ (floatSub_everyPath _ _)

theorem fdivDFormula (f : Fdiv.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fdiv.data.encode f = w) (cf : classifyForm w = some Fdiv.form)
    (ok : f.ftype = 1#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (doubleDiv (readDouble x.v f.rn) (readDouble x.v f.rm)))) :=
  fdivValue .d f h x enc cf ok _ (doubleDiv_everyPath _ _)

theorem fdivSFormula (f : Fdiv.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fdiv.data.encode f = w) (cf : classifyForm w = some Fdiv.form)
    (ok : f.ftype = 0#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (scalarResult x f.rd (floatDiv (readFloat .single x.v f.rn) (readFloat .single x.v f.rm)))) :=
  fdivValue .s f h x enc cf ok _ (floatDiv_everyPath _ _)

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
