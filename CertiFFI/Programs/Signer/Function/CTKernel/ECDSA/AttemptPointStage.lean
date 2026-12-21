/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptChecks
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! From the checked nonce through the point calls to the reduced x-coordinate. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open EC FE CertiFFI.Math.WeierstrassJac
open V (Curve TableView Effect Affine encoded transfer)

variable {d k m : Octets} {i n : Nat} {a : GeVal}

structure Context (s : State) (v : StateSnap) (d k m : Octets) (t : StateSnap) : Prop where
  frame : Frame s v t
  valid : Validity d k t
  key : Reads s t.V (t.sp + 360#64) (scFromBytes d).1
  nonce : Reads s t.V (t.sp + 296#64) (scFromBytes k).1
  msg : Reads s t.V (t.sp + 328#64) (scFromBytes m).1

theorem Context.after (h : Context s v d k m t) (e : Effect t i n u) (fit : i+n ≤ 296) :
    Context s v d k m u := by
  refine ⟨h.frame.after e (by omega),⟨?_,?_,?_,?_,?_⟩,e.move 360 (by decide) (.inr (by omega)) h.key,
    e.move 296 (by decide) (.inr fit) h.nonce,e.move 328 (by decide) (.inr (by omega)) h.msg⟩
  · exact (e.regs 21 (by decide) (by decide)).trans h.valid.one
  · exact (e.regs 22 (by decide) (by decide)).trans h.valid.dRange
  · exact (e.regs 23 (by decide) (by decide)).trans h.valid.dNZ
  · exact (e.regs 24 (by decide) (by decide)).trans h.valid.kRange
  · exact (e.regs 25 (by decide) (by decide)).trans h.valid.kNZ

theorem preservePoint (e : Effect t i n u) (sep : 104 ≤ i ∨ i+n ≤ 32)
    (rd : Affine s t.V (t.sp + 32#64) a) :
    Affine s u.V (u.sp + 32#64) a := by
  have y := rd.y
  have inf := rd.inf
  rw [BitVec.add_assoc] at y inf
  refine ⟨e.move 32 (by decide) (by omega) rd.x,?_,?_⟩
  · rw [BitVec.add_assoc]; exact e.move 64 (by decide) (by omega) y
  · rw [e.sp,BitVec.add_assoc]; exact transfer inf (e.locals 96 8 (by decide) (by omega))

theorem setup33 (im : Code E base) (t : StateSnap) :
    ∃ u, Contract E (pcAt base 33) (pcAt base 35) (atSnap s t) (atSnap s u) ∧
      Effect t 0 0 u ∧ u.sp = t.sp ∧ u.V = t.V ∧
      u.g[0] = u.sp + 32#64 ∧ u.g[1] = u.sp + 104#64 := by
  refine ⟨block6_out base t.g t.sp t.fl t.V,
    block6 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,?_⟩,fun _ _ _ _ _ _ => rfl,fun _ _ => rfl⟩,rfl,rfl,affineArgs base t⟩
  intro r lo hi
  simp (disch := omega) [block6_out,b6_g_35,b6_g_34]

theorem setup36 (im : Code E base) (t : StateSnap) :
    ∃ u, Contract E (pcAt base 36) (pcAt base 38) (atSnap s t) (atSnap s u) ∧
      Effect t 0 0 u ∧ u.sp = t.sp ∧ u.V = t.V ∧
      u.g[0] = u.sp + 0#64 ∧ u.g[1] = u.sp + 32#64 := by
  refine ⟨block7_out base t.g t.sp t.fl t.V,
    block7 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,?_⟩,fun _ _ _ _ _ _ => rfl,fun _ _ => rfl⟩,rfl,rfl,bytesArgs base t⟩
  intro r lo hi
  simp (disch := omega) [block7_out,b7_g_38,b7_g_37]

theorem setup39 (im : Code E base) (t : StateSnap) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 39) (pcAt base 41) (atSnap s t) (atSnap s u) ∧
      Effect t 0 0 u ∧ u.sp = t.sp ∧ u.V = t.V ∧
      u.g[0] = u.sp + 264#64 ∧ u.g[1] = u.sp + 0#64 := by
  refine ⟨block8_out base t.g t.sp t.fl t.V,
    block8 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,?_⟩,fun _ _ _ _ _ _ => rfl,fun _ _ => rfl⟩,rfl,rfl,rArgs base h.fp⟩
  intro r lo hi
  simp (disch := omega) [block8_out,b8_g_41,b8_g_40]

variable {α : Type} [FieldLaw Fp] {b fe : BitVec 64}

structure At42 (s : State) (v : StateSnap) (d k m : Octets) (pt : AffPt Fp)
    (u : StateSnap) : Prop extends Context s v d k m u where
  point : ∃ a, Affine s u.V (u.sp + 32#64) a ∧ GeCanonical a ∧ a.toAffPt = pt ∧
    Reads s u.V (u.sp + 264#64) (scFromBytes (encoded a.x)).1 ∧
    u.g[0] = (scFromBytes (encoded a.x)).2

theorem pointStage (mach : Machine E base sc b fe) (curve : Curve α)
    (acc : AttemptAccess E s v) (table : TableView s v (tableAddress b)) (h : At32 s v d k m t) :
    Contract E (pcAt base 32) (pcAt base 42) (atSnap s t)
      (holds s (At42 s v d k m (curve.embed (smul curve.law (scFromBytes k).1.val curve.G)))) := by
  have startCtx : Context s v d k m t := ⟨h.frame,h.valid,h.key,h.nonce,h.msg⟩
  refine Contract.seq (genCall mach.code mach.points curve acc h.frame.toLive table h.dst h.src h.nonce)
    (fromHolds ?_)
  intro w hw
  obtain ⟨j,jr,_,eq⟩ := hw.point
  obtain ⟨x,r1,e1,sp1,v1,d1,p1⟩ := setup33 (s := s) mach.code w
  have cx := (startCtx.after hw.toEffect (by decide)).after e1 (by decide)
  have aff := affineCall mach.code mach.points acc cx.frame.toLive d1 p1
    (j := j) (by rw [sp1,v1]; exact jr)
  refine Contract.seq (r1.seq aff) (fromHolds ?_)
  intro y hy
  obtain ⟨a,ar,ca,ae⟩ := hy.point
  obtain ⟨z,r2,e2,_,_,d2,p2⟩ := setup36 (s := s) mach.code y
  have cz := (cx.after hy.toEffect (by decide)).after e2 (by decide)
  have az := preservePoint e2 (by decide) ar
  have ser := serialize mach.code mach.points.image.fe mach.bytes acc cz.frame.toLive d2 p2 az.x
  refine Contract.seq (r2.seq ser) (fromHolds ?_)
  intro l hl
  have cl := cz.after hl.toEffect (by decide)
  obtain ⟨o,r3,e3,sp3,v3,d3,p3⟩ := setup39 mach.code l cl.frame
  have co := cl.after e3 (by decide)
  obtain ⟨q,r4,_,e4,ov⟩ := importSlot mach.code mach.imports acc co.frame 41 (by decide)
    33 (by decide) d3 (encoded a.x) (by rw [p3,v3,sp3]; exact hl.bytes)
  refine establish (t := q) (r3.seq r4)
    ⟨co.after e4.toEffect (by decide),a,?_,ca,ae.trans eq,?_,ov⟩
  · exact preservePoint e4.toEffect (by decide)
      (preservePoint e3 (by decide) (preservePoint hl.toEffect (by decide) az))
  · rw [e4.sp]; exact e4.result

theorem throughPoint {c : Call} {nonce : Bytes 32}
    (mach : Machine E base sc b fe) (curve : Curve α)
    (access : AttemptAccess E c.s₀ v) (args : AttemptArgs c nonce v)
    (table : TableView c.s₀ v (tableAddress b)) :
    Contract E (pcAt base 0) (pcAt base 42) (atSnap c.s₀ v)
      (holds c.s₀ (At42 c.s₀ v (input c.a.sk) (input nonce) (input c.a.msg)
        (curve.embed (smul curve.law (scFromBytes (input nonce)).1.val curve.G)))) := by
  obtain ⟨t,run,h⟩ := decode mach.code mach.imports access args
  refine Contract.seq (run.seq (checks mach.code mach.tests h)) (fromHolds ?_)
  exact fun _ at32 => pointStage mach curve access table at32

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
