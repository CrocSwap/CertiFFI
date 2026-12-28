/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroCert
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Linked

open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
open Sail ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtScIsZeroBlocks CT0KernelEnv CT0Linked
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- The only data read by the leaf, specified before the call. -/
def ScalarReads (s : State) : Prop :=
  s.regs.gpr[0].toNat % 8 = 0 ∧ ∃ a b c d : BitVec 64,
    ReadOK s (el0ReadByte? (seeReset s)) s.regs.gpr[0] 16 (pair16 a b) ∧
    ReadOK s (el0ReadByte? (seeReset s)) (s.regs.gpr[0] + 16#64) 16 (pair16 c d)

theorem ScalarReads.call {s t : State} {x : BitVec 26}
    (r : ScalarReads s) (bp : BlPost s t x) (w : Walks (seeReset s) (seeReset t)) :
    ScalarReads t := by
  have mem : el0ReadByte? (seeReset t) = el0ReadByte? (seeReset s) := by
    funext q
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bp.frame]
  have ptr : t.regs.gpr[0] = s.regs.gpr[0] := by rw [bp.gpr]; simp
  obtain ⟨al, a, b, c, d, l, h⟩ := r
  unfold ScalarReads
  rw [mem, ptr]
  exact ⟨al, a, b, c, d, ⟨l.bytes, fun i hi => w.normal (l.normal i hi), l.low⟩,
    ⟨h.bytes, fun i hi => w.normal (h.normal i hi), h.low⟩⟩

theorem start_of_reads {E : Env} {base retPC : BitVec 64} {s : State}
    (hat : At E (pcAt base 0) s) (reads : ScalarReads s) (lr : s.regs.gpr[30] = retPC) :
    scIsZeroStart E base retPC s := by
  obtain ⟨_, a, b, c, d, l, h⟩ := reads
  refine ⟨hat, s.regs.gpr, s.regs.SP_EL0, none, el0ReadByte? (seeReset s), a, b, c, d,
    ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · change ReadOK _ _ (s.regs.gpr[0] + 0#64) _ _
    simpa using l
  · change ReadOK _ _ ((b0_g_1 base s.regs.gpr s.regs.SP_EL0 none
      (el0ReadByte? (seeReset s)) a b c d)[0] + 16#64) _ _
    simpa [b0_g_1, Vector.setIfInBounds] using h
  · simp [block0_out, b0_g_7, b0_g_6, b0_g_5, b0_g_4, b0_g_3, b0_g_2, b0_g_1,
      IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands,
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands,
      lr]

theorem entry_of_call {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc base : BitVec 64} (call : LinkedCall E pc (pcAt base 0))
    {s t : State} {sec : Nat → Prop} {r0 : Regs}
    (hat : At E pc s) (reads : ScalarReads s) (img : PublicImage sec base (seeReset s))
    (cyc : UserCycle Rat fullInventory s t) (setup : Setup r0 (seeReset t)) :
    Entry E base (pc + 4#64) sec r0 t := by
  obtain ⟨u, _, target, bp, w⟩ := step_bl_at good det call.site hat
  cases userCycle_det cyc bp.cycle
  have r := reads.call bp w
  refine ⟨start_of_reads target r ?_, setup, r.1, img.transport w⟩
  rw [bp.gpr, hat.1]
  simp

/-- A caller may carry unrelated secrets in all GPRs apart from the scalar
pointer. BL itself replaces LR at the shared call site. The two post-BL states
only need agreement on non-GPR locations, choice state and public memory. -/
theorem callLow {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc base : BitVec 64} (call : LinkedCall E pc (pcAt base 0))
    {s t u v : State} {sec : Nat → Prop} {r0 : Regs}
    (hs : At E pc s) (ht : At E pc t)
    (rs : ScalarReads s) (rt : ScalarReads t)
    (imgS : PublicImage sec base (seeReset s)) (imgT : PublicImage sec base (seeReset t))
    (cs : UserCycle Rat fullInventory s u) (ct : UserCycle Rat fullInventory t v)
    (su : Setup r0 (seeReset u)) (sv : Setup r0 (seeReset v))
    (ptr : s.regs.gpr[0] = t.regs.gpr[0])
    (post : Low (kernelLab (fun _ => true) sec) u v) :
    SLow (kernelLLab (callerGpr (fun _ => true) 0) sec
      (reached (Entry E base (pc + 4#64) sec r0) 0)) u v := by
  rw [reached_zero]
  refine ⟨⟨?_, post.choice, post.occ, post.mem, trivial, trivial⟩,
    entry_of_call good det call hs rs imgS cs su, entry_of_call good det call ht rt imgT ct sv⟩
  intro l hl
  obtain ⟨hm, hkeep⟩ := List.mem_filter.mp hl
  by_cases other : ∀ i, l ≠ .gpr i
  · exact post.regs l (List.mem_filter.mpr ⟨hm, kernelKeep_of_ne _ other⟩)
  obtain ⟨i, eq⟩ := Classical.not_forall.mp other
  have e := Classical.byContradiction eq
  subst l
  have casesG : i = 0 ∨ i = 30 := by
    simp [kernelKeep, callerGpr, scIsZeroSecGpr] at hkeep
    omega
  obtain ⟨a, _, _, bp, _⟩ := step_bl_at good det call.site hs
  obtain ⟨b, _, _, bq, _⟩ := step_bl_at good det call.site ht
  cases userCycle_det cs bp.cycle
  cases userCycle_det ct bq.cycle
  have geq : u.regs.gpr[i] = v.regs.gpr[i] := by
    rw [bp.gpr, bq.gpr, hs.1, ht.1]
    rcases casesG with rfl | rfl <;> simp [ptr, show (30 : Fin 31).val = 30 from rfl]
  simp only [Loc.copy, geq]
  have g : v.regs.gpr.set i.val v.regs.gpr[i] i.isLt = v.regs.gpr := by
    ext j hj
    by_cases e : i.val = j
    · subst j; simp
    · simp
  rw [g]

open CertiFFI.Card.Rules.Std.Cycle (RunG)
open IsaWitness.Std.Leak

theorem finishes {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    {s : State} (h : scIsZeroStart E base retPC s) :
    ∃ t, RunG (UserCycle Rat fullInventory) 8 s t ∧ At E retPC t := by
  obtain ⟨hat, g, sp, fl, V, a, b, c, d, st, ok, lr⟩ := h
  exact scIsZero_run E good det s base g sp fl V a b c d code ok back lr s ⟨hat, st⟩

/-- Both scalar inputs may differ. No external execution or post-state witness
is needed to obtain the two returning runs and their observation equality. -/
theorem returnsTogether {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    {hidden : Nat → Bool} {sec : Nat → Prop} {r0 : Regs} {s u : State}
    (h : SLow (kernelLLab (callerGpr hidden 0) sec
      (reached (Entry E base retPC sec r0) 0)) s u) :
    ∃ t v, RunG (UserCycle Rat fullInventory) 8 s t ∧
      RunG (UserCycle Rat fullInventory) 8 u v ∧ SameObs eraseValue s t u v ∧
      At E retPC t ∧ At E retPC v ∧
      SLow (kernelLLab (callerGpr hidden 8) sec
        (reached (Entry E base retPC sec r0) 8)) t v := by
  let C := (scIsZeroCert hidden E good det code back sec r0).lock
  have n : C.steps = 8 := by rfl
  have init := h
  rw [reached_zero] at init
  obtain ⟨t, run, atT⟩ := finishes good det code back init.2.1.start
  obtain ⟨w, runW, atW⟩ := finishes good det code back init.2.2.start
  have hh := C.toCT0ClaimV
  unfold CertiFFI.Card.Rules.Release.TwoRun.CT0ClaimV at hh
  rw [C.tailEq, C.headEq, n] at hh
  obtain ⟨v, runV, obs, post⟩ := hh s u t h run
  have eq := same_run runV runW
  subst w
  exact ⟨t, v, run, runV, obs, atT, atW, post⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
end
