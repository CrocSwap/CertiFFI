/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdSigned
public import CertiFFI.Card.Entry.CallSafety.WorksVectorCall

/-! A called function with `WorksVectorSigned` comes back to the caller -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SignedCall
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.Walk (Ready BranchOk)
open IsaWitness.Release.Export.Walk.Pac (btc_self link_run no_bti pad_run see_get see_twice)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open Sail ArmFull ArmFull.Functions
open OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open CertiFFI.Card.Entry.CallSafety.Claim (Code Loaded only)
open CertiFFI.Card.Entry.CallSafety.PathCall (Entry Supplied Left WorksAt calleeAreas)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
private theorem lastVectorSigning {E : Env} {main : Nat} {k l : LinuxK} {b z : State} {xs ks os}
    (path : PathOf (cycleEdge main) k b xs ks os l z)
    (each : ∀ st ∈ xs, Within E st ∧ ∃ w, E.code st.pre.regs._PC w ∧ Pac.KeyOk w)
    (K : Pac.Signing (seeReset b).regs) (ne : xs ≠ []) :
    ∃ p ∈ xs, p.post = z ∧ SailCycleV42 Rat p.pre p.post ∧ p.post.regs.PSTATE.EL = 0#2 ∧
      Pac.Signing (seeReset p.pre).regs := by
  induction path with
  | nil => exact absurd rfl ne
  | cons pre edge tail ih =>
    subst pre
    cases tail with
    | nil =>
      exact ⟨_, List.mem_cons_self .., rfl, edge.2.2.2.2.2.1, edge.2.2.2.2.2.2.2, K⟩
    | cons pre' edge' tail' =>
      have A := Pac.path_keeps (.cons rfl edge (.nil _ _))
        (fun x hx => by cases List.mem_singleton.mp hx; exact each _ (List.mem_cons_self ..)) K
      obtain ⟨p, mp, rest⟩ := ih
        (fun st hst => each st (List.mem_cons_of_mem _ hst)) (Pac.signing_keeps A K) (by simp)
      exact ⟨p, List.mem_cons_of_mem _ mp, rest⟩

theorem comesBackVectorSigned {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {steps : Option Nat}
    {next : BitVec 64} {w : BitVec 32} {f : Code} {reaches : List Code} {v : State}
    {Post : State → Prop}
    (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (back : ∀ c ∈ f :: reaches, returnsToSigned c next = true)
    (keyRows : ∀ q op d, plan q = some (op, d) → Pac.KeyOk op.encode)
    (signV : Pac.Signing (seeReset v).regs) (resume : E.code next w)
    (start : At E (Layout.pc f.pc f.text 0) v) (link : v.regs.gpr[30] = next)
    (enabled : IsaWitness.Std.Simd.Enabled v)
    (claim : VectorEnded steps plan (only E (f :: reaches) next) v scope Post) :
    ∃ n t, (∀ m, steps = some m → n = m) ∧ SimdRecord.Log plan E scope n v t ∧ At E next t ∧
      Simd.Frame (IsaWitness.Std.Simd.bank v) (IsaWitness.Std.Simd.bank t) ∧ IsaWitness.Std.Simd.Enabled t ∧ Pac.SameKey v t ∧ Post t := by
  have low : next.toNat < 2^55 := by have := good.low _ _ resume; omega
  obtain ⟨n, t, count, log, stop, frame, still, post⟩ := claim enabled low link
  have ran := log.run
  obtain ⟨_, _, _, first⟩ := start
  have up := fun main k xs ks os (path : PathOf (cycleEdge main) k v xs ks os k t) =>
    Claim.lift (plan := plan) (scope := scope) (fs := f :: reaches) (next := next) good first.image path
  have paths : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k v xs ks os k t ∧ xs.length = n ∧ ∀ p ∈ xs,
      Within E p ∧ Walks (seeReset v) (seeReset p.pre) ∧ ∃ op m, plan p.pre.regs._PC = some (op, m) ∧ Retired E scope p op m := by
    intro main k
    obtain ⟨xs, ks, os, path, len, each⟩ := log.visits main k
    exact ⟨xs, ks, os, path, len, fun p m => (up main k xs ks os path each p m).1⟩
  have bare : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k v xs ks os k t ∧ xs.length = n ∧ ∀ p ∈ xs, Within E p := by
    intro main k
    obtain ⟨xs, ks, os, path, len, each⟩ := paths main k
    exact ⟨xs, ks, os, path, len, fun p m => (each p m).1⟩
  have lifted : SimdRecord.Log plan E scope n v t :=  ⟨⟨bare, ran.walk, ran.agree, ran.extra, ran.frame⟩, paths⟩
  obtain ⟨k⟩ : Nonempty LinuxK := ⟨OSWitness.Standard.v1QuietK 0 0⟩
  obtain ⟨xs, ks, os, path, _, each⟩ := log.visits 0 k
  have ne : xs ≠ [] := by
    rintro rfl
    cases path
    exact (returnsToSigned_at (back f (List.mem_cons_self ..)) live).1 (first.ready.atPC.symm.trans stop)
  have eachKey : ∀ st ∈ xs, Within (only E (f :: reaches) next) st ∧
      ∃ w', (only E (f :: reaches) next).code st.pre.regs._PC w' ∧ Pac.KeyOk w' := by
    intro st hst
    obtain ⟨win, _, op, d, row, ret⟩ := each st hst
    exact ⟨win, op.encode, ret.code, keyRows _ op d row⟩
  have sameKey : Pac.SameKey v t := ⟨ran.agree, Pac.path_keeps path eachKey signV⟩
  refine ⟨n, t, count, lifted, ?_, frame, still, sameKey, post⟩
  obtain ⟨p, m, last, cycle, el, signP⟩ := lastVectorSigning path eachKey signV ne
  obtain ⟨⟨⟨_, _, own, _⟩, _, op, _, _, r⟩, clear, c, hc, i, hi, here⟩ := up 0 k xs ks os path each p m
  have test := returnsToSigned_at (back c hc) hi
  have same : c.text.words i = op.encode :=
    det _ _ _ ((Claim.loaded_mem _ loaded c hc).code i hi) (here ▸ r.code)
  subst last
  have notPac : op.encode ≠ Listing.Op.paciasp.encode ∧ op.encode ≠ Listing.Op.autiasp.encode := by
    have elimPac : ∀ (hw : Pac.signWord = op.encode ∨ Pac.checkWord = op.encode), False := by
      intro hw
      have cyc : UserCycle Rat fullInventory p.pre p.post :=
        Pac.cycle_of_run r.cursor.ready (fun sF sX drawn d cs e s1 hre cl hc er see => by
          rcases hw with h | h
          · rw [← h] at cl ⊢
            obtain ⟨_, z, er', hz, -⟩ := Pac.first_pass d cl cs hc sX
            rw [er'] at er; cases er
            rw [hz, see_get]; exact Pac.second_pass
          · have hready : Ready p.pre p.pre.regs._PC Pac.checkWord := h ▸ r.cursor.ready
            rw [← h] at hre cl
            exfalso
            rcases Pac.check_word hready r.cursor.bt signP hre d cs cl hc with ⟨_, er', -⟩ | ⟨_, er', -⟩
            · rw [er'] at er; cases er
            · rw [er'] at er; cases er; cases see) cycle el
      have hpc := pac_cycle_pc r.cursor.ready r.cursor.bt signP hw cyc
      have hnext : Layout.pc c.pc c.text i + 4#64 = next := by
        rw [← here, ← hpc]; exact stop
      rcases hw with h | h <;> exact test.2.1 (by rw [same, ← h]; decide +kernel) hnext
    exact ⟨fun e => elimPac (.inl ((by decide +kernel : Pac.signWord = Listing.Op.paciasp.encode).trans e.symm)),
           fun e => elimPac (.inr ((by decide +kernel : Pac.checkWord = Listing.Op.autiasp.encode).trans e.symm))⟩
  have notBti : ¬ Pac.BtiWord op.encode := by
    intro hbti
    obtain ⟨u, post, -⟩ := Pac.btiStep r.cursor.ready r.cursor.bt r.cursor.sep hbti
    have eqU : u = p.post := by
      have x : SailCycleV42 Rat p.pre u := post.cycle.1
      unfold SailCycleV42 at x cycle
      injection x.symm.trans cycle
    have hnext : Layout.pc c.pc c.text i + 4#64 = next := by
      rw [← here, ← r.cursor.ready.atPC, ← post.pc, eqU]; exact stop
    have hhint : isHintStep (c.text.words i) = true := by
      rw [same]
      rcases hbti with h | h | h | h <;> simp [isHintStep, h]
    exact test.2.1 hhint hnext
  refine Claim.land good r.cursor r.nr (fun h => ?_) (fun h => ?_) (by have := good.low _ _ r.code; omega)
    cycle el clear own stop resume
  · rw [here]
    exact test.2.1 (by rw [same, h]; decide +kernel)
  · rw [← same]
    refine test.2.2 ?_
    have neNop : op.encode ≠ Listing.Op.nop.encode := fun e => by
      have plain : ¬ op.single = true := by
        intro s
        unfold Listing.Op.single at s
        split at s
        · exact h rfl
        · exact notPac.1 rfl
        · exact notPac.2 rfl
        · cases s
      have raise := r.nr.ordinary plain
      rw [e] at raise
      exact absurd raise (by decide +kernel)
    rw [same]
    simp only [isHintStep, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨neNop, fun e => notBti (.inl e)⟩, fun e => notBti (.inr (.inl e))⟩,
      fun e => notBti (.inr (.inr (.inl e)))⟩, fun e => notBti (.inr (.inr (.inr e)))⟩, notPac.1⟩, notPac.2⟩

end CertiFFI.Card.Entry.CallSafety.SignedCall
end
