/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdReturn
public import CertiFFI.Card.Entry.CallSafety.SimdMoves
public import OSWitness.Standard.V1CallLinuxDefs
public import CertiFFI.Card.Entry.CallSafety.SimdFloatCycle
public import IsaWitness.Release.Export.FpValueCompare
public import IsaWitness.Release.Export.TwoRunFpValueRegisters
/-! FCMP and FCMPE as steps of a proof by hand. The flags are `compareFlags` of the two doubles, so a branch behind it can be decided from the numbers.
Every step here starts and ends with FPCR = 0 (`atFp`). -/
@[expose] public section


noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Simd OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Release.Export.FpValue CertiFFI.Card.Walk.Simd
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The state shows the snapshot `x`, and the whole of FPCR is 0, as in a program that Linux has just started. The value of a floating-point instruction depends on FPCR (rounding, small numbers as zero, alternative rules), so each step needs this and hands it on. -/
def atFp (s : State) (x : Simd.Snap) (t : State) : Prop :=
  Simd.atSnap s x t ∧ t.regs.FPCR = 0#64

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

/-- A step or a way of ordinary instructions (`Contract.lift`) keeps FPCR = 0. So it can stand before or behind a comparison of doubles. -/
theorem withFp {n : Nat} {x z : Simd.Snap} (h : Contract plan E scope n pc next (Simd.atSnap s x) (Simd.atSnap s z)) :
    Contract plan E scope n pc next (atFp s x) (atFp s z) := by
  intro u site pre
  obtain ⟨t, log, here, post⟩ := h u site pre.1
  exact ⟨t, log, here, post, log.run.extra.1.trans pre.2⟩

/-- Carry the bank equality through RET so the caller can read the scalar result. -/
theorem finishFp {base : VA} {text : Listing.Text} {width : Nat → Nat}
    {i k : Nat} {u : State} {out : Simd.Snap}
    (loaded : Layout.Placed plan E base text width) (good : E.Safe) (det : CodeDet E.code) (ok : Layout.retOK text i = true)
    (cursor : At E (Layout.pc base text i) u) (snap : atFp s out u) (log : Log plan E scope k s u)
    (low : E.ret.toNat < 2^55) (lr : out.core.g[30] = E.ret) :
    ∃ dst, Log plan E scope (k + 1) s dst ∧ dst.regs._PC = E.ret ∧ atFp s out dst := by
  have row := Layout.checkedRet loaded ok
  obtain ⟨_, placed⟩ := row.placed
  obtain ⟨dst, ret, stop, result, trace⟩ := Recorded.stepReturn (P := scope) (v := out.core)
    good det row.code (by rwa [lr]) lr cursor snap.1.1 placed
  have all : Simd.atSnap s out dst :=
    scalarSnap (OSWitness.Standard.v1QuietK 0 0) det row.code
      (Or.inl ⟨retNoRaise, retKeepsControls⟩) cursor ret snap.1 result
  exact ⟨dst, log.append (.ofScalar ret trace), stop, all, ret.extra.1.trans snap.2⟩

end CertiFFI.Card.Entry.CallSafety.SimdRecord

namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Release.Export.FpValue
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Simd CertiFFI.Card.Walk.Region IsaWitness.Release.Export
open IsaWitness.Std.Simd
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

/-- From every state that shows the snapshot, with FPCR = 0, the program `p` ends normally and leaves these flags, general registers and vector registers. -/
def FloatBody (a : Snap) (out : Option (BitVec 4)) (g : Vector (BitVec 64) 31) (v : Bank)
    (see : Int) (p : Prog) : Prop :=
  ∀ u : State, Enabled u → u.regs.gpr = a.core.g → bank u = a.v →
    OpStep.flagsMatch a.core.fl u → u.regs.FPCR = 0#64 →
    ∃ t, p.run (seen see u) = .ok () t ∧ EffectF u t out g v

/-- It is enough to prove `FloatBody` once: the cases with and without the branch target check follow. -/
theorem floatCases {F : Type} (e : RealBtiStep.ExecSpec F) (x : F) (see : Int)
    {a : Snap} {out : Option (BitVec 4)} {g : Vector (BitVec 64) 31} {v : Bank}
    (main : FloatBody a out g v see (e.prog Rat x)) :
    ∀ c ∈ RealBtiStep.cases e see [], CaseFp a 0#64 out g v (c.prog Rat x) := by
  intro c hc u hu hg hv hf hcr hb _
  obtain ⟨t, go, eff⟩ := main u hu hg hv hf hcr
  refine ⟨t, ?_, eff⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact go
  · rcases List.mem_cons.mp hc with rfl | hc
    · change (Prog.test IsaWitness.Std.btiFault _ (e.prog Rat x)).run (seen see u) = _
      rw [IsaWitness.Std.Prog.run_test, hb _ _ rfl]
      exact go
    · exact False.elim (List.not_mem_nil hc)

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Simd OSWitness.Machine
open CertiFFI.Card.Walk.Simd IsaWitness.Release.Export.FpValue
set_option autoImplicit false
set_option maxRecDepth 20000
variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

/-- The recorded step of an instruction that uses registers only, from what its cases do. -/
theorem recordScalar (h : Site plan E pc next (.plain w)) (a : Simd.Snap)
    (form : Form) (D : FormData form) (data : IsaWitness.Forms.Export.Inventory.fullData form = some D)
    (reg : registerOnly form = true) (cf : classifyForm w = some form)
    (f : D.Fields) (enc : D.encode f = w)
    {out : Option (BitVec 4)} {g : Vector (BitVec 64) 31} {v : Bank}
    (cases : ∀ c ∈ D.cases, CaseFp a 0#64 out g v (c.prog Rat f)) :
    Contract plan E scope 1 pc next (atFp s a)
      (atFp s ⟨{a.core with g := g, fl := nextFlags a out}, v⟩) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have sh : shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then Shape.noData else Shape.unsupported) = .noData
    rw [cf]
    simp [reg]
  exact noData h.placed h.det h.code c n sh
    (fpTimed (s₀ := s) (w := w) h.good h.det h.code after c n h.step k form D data cf f enc cases)
end CertiFFI.Card.Entry.CallSafety.SimdRecord

namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Release.Export.FpValue
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Simd CertiFFI.Card.Walk.Region IsaWitness.Release.Export
open IsaWitness.Release.Export.SvebM1b (ExtraKept)
open IsaWitness.Std.Simd
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The second operand: a register, or the constant 0. -/
def compareRight (fmt : Format) (v : Bank) (m : BitVec 5) (zero : Bool) : BitVec fmt.bits :=
  if zero then 0 else readFloat fmt v m

/-- A run of the model's comparison: the flags are `fl`, the general and vector registers stay. -/
theorem compareRun (fmt : Format) (zero : Bool) (a : Snap) (n m : BitVec 5) (signal : Bool) (fl : BitVec 4) (c0 : BitVec 64) (u q : State) (see : Int)
    (hu : Enabled u) (hg : u.regs.gpr = a.core.g) (hv : bank u = a.v) (hc : u.regs.FPCR = c0)
    (value : EveryPath (Compare.value (real := Rat) fmt (readFloat fmt a.v n) (compareRight fmt a.v m zero) signal (c0 &&& ~~~18446744073575391224#64)) (· = fl))
    (hq : q = seen see u) :
    ∃ t, (Compare.program (real := Rat) (.uncond zero) fmt n.toFin m.toFin signal).run q = .ok () t ∧
      EffectF u t (some fl) a.core.g a.v := by
  subst hq
  have en : Enabled (seen see u) := hu.see _ see rfl
  obtain ⟨r, fp, rr, rm⟩ := en.checkFpen (Compare.calculate (real := Rat) fmt n.toFin m.toFin zero signal none)
  have hbank : bank r = a.v := by unfold bank; rw [rr]; exact hv
  have hcr : fpcrAt r.regs = c0 &&& ~~~18446744073575391224#64 := by unfold fpcrAt; rw [rr]; exact congrArg (· &&& _) hc
  obtain ⟨f, t, rfl, same, go⟩ := lower_run _ (Compare.finish none) _ value r
  obtain ⟨s, h1⟩ := same.regs
  have hs : t.regs = { (seen see u).regs with FPSR := s } := by rw [h1, rr]
  have hm : t.mem = (seen see u).mem := same.mem.trans rm
  refine ⟨{ t with regs := IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV f t.regs }, ?_, ?_⟩
  · refine fp.trans ?_
    unfold Compare.calculate
    rw [IsaWitness.Std.Prog.run_peek, IsaWitness.Std.Prog.run_peek, IsaWitness.Std.Prog.run_peek, hcr]
    have right : Compare.operand fmt m.toFin zero r.regs = compareRight fmt a.v m zero := by
      cases zero
      · exact (readFloat_eq fmt r m).trans (by rw [hbank]; rfl)
      · cases fmt <;> rfl
    rw [right, readFloat_eq, hbank]
    refine go.trans ?_
    unfold Compare.finish
    rw [IsaWitness.Std.Prog.run_setRegs]
    rfl
  · refine ⟨?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, hm, ?_, ?_, ?_, ?_⟩
    all_goals simp only [IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV, hs]
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact hg
    · exact hv

/-- FCMP, each case of its decoding. -/
theorem fcmpCases (w : FpWidth) (x : Fcmp.Fields) (a : Snap) (fl : BitVec 4) (ok : x.ftype = w.code)
    (value : EveryPath (Compare.value (real := Rat) w.fmt (readFloat w.fmt a.v x.rn) (compareRight w.fmt a.v x.rm (x.zero == 1#1)) false 0#64) (· = fl)) :
    ∀ c ∈ Fcmp.data.cases, CaseFp a 0#64 (some fl) a.core.g a.v (c.prog Rat x) := by
  have body (b : Bool) : CaseFp a 0#64 (some fl) a.core.g a.v ((Sign.RealEndOfDecode.caseB Fcmp.body Fcmp.form.seeIndex b).prog Rat x) := by
    intro u hu hg hv _ hc hb _
    obtain ⟨t, go, eff⟩ := compareRun w.fmt (x.zero == 1#1) a x.rn x.rm false fl 0#64 u _ Fcmp.form.seeIndex hu hg hv hc value rfl
    refine ⟨t, ?_, eff⟩
    change (Fcmp.body Rat b x).run (seen Fcmp.form.seeIndex u) = _
    have selected : Fcmp.body Rat b x = Fcmp.valid Rat b w.fmt x := by
      unfold Fcmp.body
      rw [ok]
      cases w <;> rfl
    rw [selected]
    unfold Fcmp.valid
    exact (eodRun b _ _ (hb _ _ rfl)).trans go
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact body false
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact body true
    · exact False.elim (List.not_mem_nil hc)
/-- FCMPE, each case of its decoding. -/
theorem fcmpeCases (w : FpWidth) (x : Fcmpe.Fields) (a : Snap) (fl : BitVec 4) (ok : x.ftype = w.code)
    (value : EveryPath (Compare.value (real := Rat) w.fmt (readFloat w.fmt a.v x.rn) (compareRight w.fmt a.v x.rm (x.zero == 1#1)) true 0#64) (· = fl)) :
    ∀ c ∈ Fcmpe.data.cases, CaseFp a 0#64 (some fl) a.core.g a.v (c.prog Rat x) := by
  have body (b : Bool) : CaseFp a 0#64 (some fl) a.core.g a.v ((Sign.RealEndOfDecode.caseB Fcmpe.body Fcmpe.form.seeIndex b).prog Rat x) := by
    intro u hu hg hv _ hc hb _
    obtain ⟨t, go, eff⟩ := compareRun w.fmt (x.zero == 1#1) a x.rn x.rm true fl 0#64 u _ Fcmpe.form.seeIndex hu hg hv hc value rfl
    refine ⟨t, ?_, eff⟩
    change (Fcmpe.body Rat b x).run (seen Fcmpe.form.seeIndex u) = _
    have selected : Fcmpe.body Rat b x = Fcmpe.valid Rat b w.fmt x := by
      unfold Fcmpe.body
      rw [ok]
      cases w <;> rfl
    rw [selected]
    unfold Fcmpe.valid
    exact (eodRun b _ _ (hb _ _ rfl)).trans go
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

/-- The snapshot after a comparison: only the flags are new. -/
def compared (x : Simd.Snap) (fl : BitVec 4) : Simd.Snap :=
  ⟨{x.core with fl := some fl}, x.v⟩

/-- The step of FCMP for double and single: the flags are the value that the model's comparison has on every path. -/
theorem fcmpValue (b : FpWidth) (f : Fcmp.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fcmp.data.encode f = w) (cf : classifyForm w = some Fcmp.form)
    (ok : f.ftype = b.code) (fl : BitVec 4)
    (value : EveryPath (Compare.value (real := Rat) b.fmt (readFloat b.fmt x.v f.rn)
      (compareRight b.fmt x.v f.rm (f.zero == 1#1)) false 0#64) (· = fl)) :
    Contract plan E scope 1 pc next (atFp s x) (atFp s (compared x fl)) :=
  recordScalar h x Fcmp.form Fcmp.data rfl rfl cf f enc (fcmpCases b f x fl ok value)

/-- The step of FCMP for doubles: the flags are `compareFlags` of the two numbers. -/
theorem fcmpDFormula (f : Fcmp.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fcmp.data.encode f = w) (cf : classifyForm w = some Fcmp.form)
    (ok : f.ftype = 1#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (compared x (compareFlags (readDouble x.v f.rn) (compareRight .double x.v f.rm (f.zero == 1#1))))) :=
  fcmpValue .d f h x enc cf ok _ (compare_everyPath (readDouble x.v f.rn) (compareRight .double x.v f.rm (f.zero == 1#1)) false)

/-- The step of FCMPE for double and single, as `fcmpValue`. -/
theorem fcmpeValue (b : FpWidth) (f : Fcmpe.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fcmpe.data.encode f = w) (cf : classifyForm w = some Fcmpe.form)
    (ok : f.ftype = b.code) (fl : BitVec 4)
    (value : EveryPath (Compare.value (real := Rat) b.fmt (readFloat b.fmt x.v f.rn)
      (compareRight b.fmt x.v f.rm (f.zero == 1#1)) true 0#64) (· = fl)) :
    Contract plan E scope 1 pc next (atFp s x) (atFp s (compared x fl)) :=
  recordScalar h x Fcmpe.form Fcmpe.data rfl rfl cf f enc (fcmpeCases b f x fl ok value)

/-- The step of FCMPE for doubles: the flags are `compareFlags` of the two numbers. -/
theorem fcmpeDFormula (f : Fcmpe.Fields) (h : Site plan E pc next (.plain w))
    (x : Simd.Snap) (enc : Fcmpe.data.encode f = w) (cf : classifyForm w = some Fcmpe.form)
    (ok : f.ftype = 1#2) :
    Contract plan E scope 1 pc next (atFp s x)
      (atFp s (compared x (compareFlags (readDouble x.v f.rn) (compareRight .double x.v f.rm (f.zero == 1#1))))) :=
  fcmpeValue .d f h x enc cf ok _ (compare_everyPath (readDouble x.v f.rn) (compareRight .double x.v f.rm (f.zero == 1#1)) true)

end CertiFFI.Card.Entry.CallSafety.SimdRecord
