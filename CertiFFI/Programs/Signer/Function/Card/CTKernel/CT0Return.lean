/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT2
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Loops

/-! Pass from the envelope schedule to the grade's first-return observations.
Only the caller can supply progress equivalence *after* the final RET. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT2
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.TwoRun IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk.RegionRelLoop CertiFFI.Grades CT0Route CT0KernelEnv
set_option autoImplicit false

variable {s u t v : State} {ret : BitVec 64} {n m : Nat} {o z : TraceObs}

private theorem delta {es : List Sail.ConcurrencyInterfaceV1.Event}
    (h : t.events.toList = s.events.toList ++ es) : gradeEventDelta s t = es := by
  simp only [gradeEventDelta, Array.toList_extract, List.extract_eq_take_drop]
  rw [h, ← Array.length_toList, ← Array.length_toList, h]
  simp

private theorem slot (pc : s.regs._PC = u.regs._PC) (same : SameObs eraseValue s t u v) :
    gradeCycleObs s t = gradeCycleObs u v := by
  obtain ⟨a, b, ha, hb, eq⟩ := same
  unfold gradeCycleObs
  rw [pc, delta ha, delta hb]
  exact congrArg (fun l => (u.regs._PC, l)) eq

private theorem compareRuns {A B : SLab} (K : Schedule A B) (pc : Visible K)
    (a : RunToHalt cycle (ReturnTo ret) n s t o)
    (b : RunToHalt cycle (ReturnTo ret) m u v z)
    (i : Nat) (len : i + n = K.steps) (low : SLow (K.sched i) s u) :
    n = m ∧ o = z ∧ t.regs._PC = v.regs._PC ∧ SLow B t v := by
  induction a generalizing m u z i with
  | done endA =>
    have eq := IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_PC low.1.regs (pc i (by omega))
    cases b with
    | done =>
      have last : i = K.steps := by omega
      rw [last, K.tailEq] at low
      exact ⟨rfl, rfl, eq, low⟩
    | step pre _ _ => exact (pre (eq.symm.trans endA)).elim
  | step pre stepA _ ih =>
    have eq := IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_PC low.1.regs (pc i (by omega))
    cases b with
    | done endB => exact (pre (eq.trans endB)).elim
    | step _ stepB tail =>
      obtain ⟨same, next⟩ := K.stepPairs i (by omega) _ _ _ _ low stepA stepB
      obtain ⟨count, obs, fin⟩ := ih tail (i+1) (by omega) next
      exact ⟨congrArg Nat.succ count, by rw [slot eq same, obs], fin⟩

private def Enabled (s : State) : Prop := ∃ t, cycle s t

private theorem prefixes
    (a : RunToHalt cycle (ReturnTo ret) n s t o)
    (b : RunToHalt cycle (ReturnTo ret) n u v z) (sameTrace : o = z)
    (terminal : Enabled t ↔ Enabled v)
    {k : Nat} {x y : State} {l r : TraceObs}
    (p : RunNBeforeHalt cycle (ReturnTo ret) k s x l)
    (q : RunNBeforeHalt cycle (ReturnTo ret) k u y r) :
    l = r ∧ x.regs._PC = y.regs._PC ∧ (Enabled x ↔ Enabled y) := by
  induction p generalizing n u o z r with
  | zero =>
    cases q
    cases a with
    | done ha =>
      cases b with
      | done hb => exact ⟨rfl, Eq.trans ha (Eq.symm hb), terminal⟩
    | step _ sa _ =>
      cases b with
      | step _ sb _ =>
        exact ⟨rfl, congrArg Prod.fst (List.cons.inj sameTrace).1, fun _ => ⟨_,sb⟩, fun _ => ⟨_,sa⟩⟩
  | succ pre ps _ ih =>
    cases q with
    | succ _ qs qt =>
      cases a with
      | done h => exact (pre h).elim
      | step _ sa rest =>
        cases b with
        | step _ sb other =>
          cases userCycle_det ps sa
          cases userCycle_det qs sb
          obtain ⟨same, fin⟩ := ih rest other (List.cons.inj sameTrace).2 qt
          exact ⟨by rw [(List.cons.inj sameTrace).1, same], fin⟩

open CT0Envelope CT0Loops CertiFFI.Programs.Signer.Function.CTKernel.Gen

variable {c : Context} {p q : Point}

private theorem chainVis (S : Nat → Point) (l : Nat)
    (h : ∀ a, a < l → Exact c 1 (S a) (S (a+1))) :
    Visible (Exact.chain S l h).lock := by
  induction l with
  | zero => exact Visible.short _ (by rw [(Exact.chain S 0 h).steps]; decide)
  | succ l ih =>
    rw [Exact.chain]
    exact Visible.join (ih _) (Visible.short _ (Nat.le_of_eq (h l (by omega)).steps))

private theorem wordsVis {i j : Nat} (h : Words c i n j p q) : Visible h.run.lock := by
  rcases h with ⟨S, rfl, rfl, pc, next, baseline, step⟩
  exact chainVis S n (fun a ha => ⟨(step a ha).one.lock, rfl⟩)

private theorem loopVis (S : Nat → Point) (l : Nat)
    (h : ∀ a, a < l → Exact c n (S (a+1)) (S a))
    (vis : ∀ a ha, Visible (h a ha).lock) :
    Visible (Exact.loop S l h).lock := by
  change Visible (LockstepCert.loop (fun a => (S a).lab c) l (fun a ha => (h a ha).lock))
  induction l with
  | zero => rw [LockstepCert.loop]; exact Visible.short _ (Nat.zero_le 1)
  | succ l ih =>
    rw [LockstepCert.loop]
    exact Visible.join (vis l _) (ih _ (fun a ha => vis a (Nat.lt_succ_of_lt ha)))

private theorem scrubVis (h : Scrub c p q) : Visible h.run.lock := by
  rcases h with ⟨head, rfl, back, exit⟩
  exact Visible.join (loopVis head 255 (fun a ha => (back a ha).run)
    (fun a ha => wordsVis (back a ha))) (wordsVis exit)
variable {d : Layout} {pub : List Loc} {pubMem : Nat → Prop} {inv : State → Prop}

/-- The inner certificate may have an arbitrary schedule. Its endpoints are
kernel labels, but its intermediate labels must also keep the PC public.
The last field concerns the caller at the return PC, never a kernel step. -/
structure Boundary (d : Layout) (s u : State) (n : Nat) where
  pair : Paired d.base d.frame s u n
  pc : Visible pair.inner.lock
  caller : ∀ t v, SLow (pair.q.lab pair.c) t v → ReturnTo d.args.ret t →
    ((∃ x, cycle t x) ↔ (∃ y, cycle v y))

def signChild (c : Context) := c.child CtEcdsaSignEnvelope.listing 7

theorem signChild_return (c : Context) :
    (signChild c).pc CtEcdsaSignInner.listing CtEcdsaSignInner.count =
      c.pc CtEcdsaSignEnvelope.listing 8 :=
  c.child_return CtEcdsaSignEnvelope.listing 7 CtEcdsaSignInner.listing (by decide)

/-- Regression: sharing the context would make the inner RET hit the
outer halt PC before executing the scrub. Neither equal contexts nor an
inner return using the outer sentinel can satisfy this separation. -/
theorem reject_shared_context (c : Context)
    (sep : c.pc CtEcdsaSignEnvelope.listing 8 ≠ c.ret) :
    signChild c ≠ c ∧
    c.pc CtEcdsaSignInner.listing CtEcdsaSignInner.count ≠
      c.pc CtEcdsaSignEnvelope.listing 8 := by
  have bad : c.pc CtEcdsaSignInner.listing CtEcdsaSignInner.count ≠
      c.pc CtEcdsaSignEnvelope.listing 8 := by
    change c.pc CtEcdsaSignInner.listing CtEcdsaSignInner.listing.count ≠ _
    rw [Context.pc, ite_eq_left rfl]
    exact Ne.symm sep
  refine ⟨fun eq => bad ?_, bad⟩
  have h := signChild_return c
  rw [eq] at h
  exact h

/-- Specialize to the concrete inner route. The inner RET resumes at
envelope word 8. Only nested calls owe their own PC proofs. The length counts every dynamic callee and the 806 outer steps. -/
def Boundary.ofSign {entry resume : Point}
    (env : Inputs c p entry resume q) (_ret : c.ret = d.args.ret)
    (_sep : c.pc CtEcdsaSignEnvelope.listing 8 ≠ c.ret) (exit : SignExit)
    (path : (ctEcdsaSignInnerRoute (signChild c) exit).Input entry resume)
    (calls : ((ctEcdsaSignInnerRoute (signChild c) exit).build path).calleePC)
    (base : c.base = d.base) (low : SLow (p.lab c) s u)
    (status : Loc.gpr 0 ∈ (q.lab c).lab.pub)
    (saved : ∀ pa, d.frame pa → (q.lab c).lab.pubMem pa)
    (caller : ∀ t v, SLow (q.lab c) t v → ReturnTo d.args.ret t →
      ((∃ x, cycle t x) ↔ (∃ y, cycle v y))) :
    Boundary d s u (806 + ((ctEcdsaSignInnerRoute (signChild c) exit).localSteps +
      ((ctEcdsaSignInnerRoute (signChild c) exit).build path).calls)) :=
  ⟨⟨c, base, p, entry, resume, q, env, ctEcdsaSignInnerCert (signChild c) exit path,
      congrArg (806 + ·) ((ctEcdsaSignInnerRoute (signChild c) exit).build path).exactSteps,
      low, status, saved⟩,
    (ctEcdsaSignInnerRoute (signChild c) exit).cert_visible CtEcdsaSignInner.ct1_spec path calls, caller⟩

private theorem Boundary.visible (h : Boundary d s u n) :
    Visible (envelopeCert h.pair.env h.pair.inner).lock := by
  let e := h.pair.env
  have bl : Visible e.bl.step.one.lock := Visible.short _ (by exact Nat.le_refl 1)
  have inner : Visible h.pair.inner.lock := h.pc
  have pre := ((wordsVis e.prologue).join bl).join inner
  exact ((pre.join (wordsVis e.setup)).join (scrubVis e.scrub)).join (wordsVis e.epilogue)

private theorem reached (a : RunToHalt cycle (ReturnTo ret) n s t o) : ReturnTo ret t := by
  induction a with
  | done h => exact h
  | step _ _ _ ih => exact ih

theorem Boundary.compare (h : Boundary d s u n)
    (a : RunToHalt cycle (ReturnTo d.args.ret) n s t o)
    (b : RunToHalt cycle (ReturnTo d.args.ret) m u v z) :
    n = m ∧ o = z ∧ t.regs._PC = v.regs._PC ∧ ((∃ x, cycle t x) ↔ (∃ y, cycle v y)) := by
  let K := (envelopeCert h.pair.env h.pair.inner).lock
  have length : K.steps = n :=
    (envelopeCert_steps h.pair.env h.pair.inner).trans h.pair.count
  have low : SLow (K.sched 0) s u := by rw [K.headEq]; exact h.pair.low
  obtain ⟨count, obs, pc, last⟩ :=
    compareRuns K h.visible a b 0 ((Nat.zero_add n).trans length.symm) low
  exact ⟨count, obs, pc, h.caller t v last (reached a)⟩

/-- Keep liveness, the one-run first-RET connection and caller obligations
explicit. No premise here equates the lengths or traces of two executions. -/
structure Runs (d : Layout) (pub : List Loc) (pubMem : Nat → Prop) (inv : State → Prop) : Prop where
  live : ∀ s, inv s → ∃ n t obs, RunToHalt cycle (ReturnTo d.args.ret) n s t obs
  returned : ∀ n s t obs, inv s → RunToHalt cycle (ReturnTo d.args.ret) n s t obs →
    RunToReturn cycle d.image s n s t obs
  boundary : ∀ s u n t obs, inv s → inv u → LowEq (SecPolicy.ofLocs pub pubMem) s u →
    RunToReturn cycle d.image s n s t obs → Nonempty (Boundary d s u n)

theorem Runs.ct0 (r : Runs d pub pubMem inv) : CT0Return cycle pub pubMem inv d.args.ret := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs halt
    have zero := r.returned 0 s s [] hs (.done halt)
    cases zero
  · intro n m s u t v o z hs hu low a b
    obtain ⟨h⟩ := r.boundary s u n t o hs hu low (r.returned n s t o hs a)
    obtain ⟨len, same, pc, _⟩ := h.compare a b
    exact ⟨len, same, pc⟩
  · intro s u hs hu _
    exact ⟨fun _ => r.live u hu, fun _ => r.live s hs⟩
  · intro k s u x y l j hs hu low p q
    obtain ⟨n, t, o, a⟩ := r.live s hs
    obtain ⟨m, v, z, b⟩ := r.live u hu
    obtain ⟨h⟩ := r.boundary s u n t o hs hu low (r.returned n s t o hs a)
    obtain ⟨len, same, _, terminal⟩ := h.compare a b
    subst m
    exact prefixes a b same terminal p q

theorem Runs.translated (r : Runs d pub pubMem inv)
    (entry : ∀ s, inv s → d.Entry s)
    (post : ∀ n s t obs, inv s → RunToReturn cycle d.image s n s t obs → ReturnFacts d s t)
    (writes : ∀ n s t obs, inv s → RunToReturn cycle d.image s n s t obs →
      ∀ pa, writtenPA obs pa → ∃ va, ctWriteScope d.args va ∧ el0WritePA? s va = some pa)
    (distinct : ∃ s u, inv s ∧ inv u ∧ LowEq (SecPolicy.ofLocs pub pubMem) s u ∧
      ∃ pa, ¬ pubMem pa ∧ s.mem.get? pa ≠ u.mem.get? pa)
    (fetch : ∀ n s t obs, inv s → RunToHalt cycle (ReturnTo d.args.ret) n s t obs →
      ∀ slot ∈ obs, Fetched d s slot) : Translated d pub pubMem inv :=
  ⟨⟨entry, fun s u n t obs hs hu low a =>
    by obtain ⟨h⟩ := r.boundary s u n t obs hs hu low a; exact ⟨h.pair⟩, post, writes⟩,
    r.ct0, distinct, r.live, r.returned, fetch⟩
end CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT2
end
