/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.VectorMemoryRegs

/-! Vector loads read the current byte view. A post-index address uses
the old base, then writes the signed displacement back to Xn or SP. -/
open IsaWitness.Std.Simd (KeepsControls readElement singlePrefixRun writeMem writeThen)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorImmediateMode VectorPairAddressing
  signedVectorProg vectorImmediatePrefix loadVectorThen vectorPairExit)
open CertiFFI.Card.Walk.Region (Env)
open KitMem
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- The Normal byte view supplies the translation proof at any data alignment. -/
abbrev ReadGrant (s₀ : State) (V : Bytes) (va : BitVec 64) (n : Nat) (d : BitVec (n * 8)) :=
  OpStep.ReadOK s₀ V va n d

def address (x : Snap) (rn : BitVec 5) := OpStep.baseOf x.core.g x.core.sp rn

theorem elementWidth (sz : VectorTransferSize) : Table.Width sz.bytes := by
  unfold Table.Width
  cases sz <;> decide +kernel

variable {s₀ s a u b t : State} {x y : Snap} {pc nextPC : BitVec 64}
  {w nextW : BitVec 32} {see : Int} {E : Env}

theorem TransferSite.readFrame (site : TransferSite s₀ x s a u pc w see)
    (mem : b.mem = t.mem) (cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q)
    (rd : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (view : y.core.V = x.core.V) : TransferBytes E s b y := by
  intro z hm hc
  have eq : ∀ q : BitVec 64, q.getLsbD 55 = false →
      el0ReadByte? z q = el0ReadByte? (seeReset s) q := fun q hq =>
    (IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
      (fun p => (hc p).trans (cfg p).symm) (hm.trans mem) q).trans (rd q hq)
  refine ⟨fun q hq _ => (eq q hq).trans (Site.el0ReadByte_seeReset s q), ?_⟩
  intro q hq
  rw [Site.el0ReadByte_seeReset, eq q hq.low, view]
  exact site.pre.1.2.2.2.2 q hq

theorem withBase_view (x : Snap) (wb : Bool) (rn : BitVec 5) (addr : BitVec 64) :
    (withBase x wb rn addr).core.V = x.core.V := by
  unfold withBase
  split
  · split <;> rfl
  · rfl

theorem withBase_flags (x : Snap) (wb : Bool) (rn : BitVec 5) (addr : BitVec 64) :
    (withBase x wb rn addr).core.fl = x.core.fl := by
  unfold withBase
  split
  · split <;> rfl
  · rfl

def ldrVPostResult (x : Snap) (f : SimdFpImmediate.LdrPost.Fields) {bits : Nat} (d : BitVec bits) :
    Snap :=
  withBase (withLoad x f.rt d) true f.rn (address x f.rn + sign_extend f.imm 64)

open SimdFpImmediate in
private theorem ldrPostShape (f : LdrPost.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz) :
    ∀ c ∈ LdrPost.data.cases, BtiShape LdrPost.form.seeIndex []
      (signedVectorProg .postIndexed sz true f.rn f.rt.toFin (sign_extend f.imm 64))
      (c.prog Rat f) := by
  have hp : immediateProg .postIndexed true f.rt f.rn f.imm
      (SimdFpUnsigned.transferSize f.high f.size) =
      signedVectorProg .postIndexed sz true f.rn f.rt.toFin (sign_extend f.imm 64) := by
    unfold immediateProg
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

theorem stepLdrVPost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpImmediate.LdrPost.Fields)
    (cf : classifyForm w = some SimdFpImmediate.LdrPost.form)
    (enc : SimdFpImmediate.LdrPost.encode f = w)
    (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (stack : OpStep.stackOK x.core.sp f.rn) (d : BitVec (sz.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (address x f.rn) sz.bytes d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (ldrVPostResult x f d)) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpImmediate.LdrPost.data rfl
    cf f enc _ _ _ (ldrPostShape f sz size) (withBase_flags (withLoad x f.rt d) _ _ _) ?_
  intro s a u site
  unfold signedVectorProg
  let addr := address x f.rn + sign_extend f.imm 64
  let k := fun acc base => loadVectorThen sz f.rt.toFin base acc (vectorPairExit .postIndexed
    f.rn (base + sign_extend f.imm 64))
  obtain ⟨st, D, er, em, run⟩ := singlePrefixRun VectorImmediateMode.postIndexed.first
    VectorImmediateMode.postIndexed.second .MemOp_LOAD f.rn true k u site.enabled (site.spOk stack)
  obtain ⟨t, hr, post, rd, cfg⟩ := readElement site.ready.start site.sep site.exec
    (site.element (elementWidth sz) grant)
    (st := st) (er.trans site.regs) (em.trans site.mem) true D
  have start := site.start.same (post.1.trans er)
  obtain ⟨b, he, mb, out⟩ := (start.load f.rt d).exit .postIndexed f.rn addr
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans (writeMem ..)) cfg rd
    (withBase_view (withLoad x f.rt d) _ _ _))⟩
  change (vectorImmediatePrefix _ _ .MemOp_LOAD f.rn true k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by
    rw [er]; exact site.base f.rn
  rw [base]
  unfold k loadVectorThen
  rw [run_call _ _ _ d t hr, writeThen]
  exact he

end CertiFFI.Card.Walk.Simd
end
