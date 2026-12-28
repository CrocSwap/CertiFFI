/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Run

/-! Generic Single-Entry Single-Exit (SESE) region contracts over `CertiFFI.Card.Walk`
(D2872 / D2874 / D2883).

Instead of enumerating exponentially many instruction trajectories (`Table`), a function with
branching SESE diamonds (such as Lean reference-count fast/slow paths) or repeated calls is
verified by chaining `Region.Contract` sequentially (`Contract.seq`), merging diamonds
(`Contract.branch`, `Contract.branch3`), and invoking opaque callee contracts (`Contract.call`).

D2874 CT/secrecy hook: `Region.Run` retains the full `PathOf (cycleEdge main)` with exact step
counts and per-step `Cursor` witnesses, and `Region.RelContract` provides relational composition
(`RelContract.seq`, `RelContract.branch` under public-determined branch conditions) so CT/secrecy
can be layered on later without redoing functional chunk proofs. -/

open IsaWitness.Release.Export.KitMem (OwnWritesView)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_refl extraKept_trans)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Region
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open KitMem S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

/-- Execution environment for a region: code image, allowed PC region, write allowance,
and return target that must not be hit strictly inside the region. -/
structure Env where
  code : Text
  region : BitVec 64 → Prop
  writes : BitVec 64 → Prop
  ret : BitVec 64
  /-- Every step ends with `BTYPE = 0`. A program that jumps through a register (`BR`) to an
  unguarded page sets this to `False`; its next `Cursor` then rests on the page alone. -/
  clears : Prop := True

/-- Static safety of a region environment: every code address is inside `region`,
distinct from `ret`, in the low half of the address space, and disjoint from `writes`. -/
structure Env.Safe (E : Env) : Prop where
  region : ∀ p w, E.code p w → E.region p
  miss : ∀ p w, E.code p w → p ≠ E.ret
  low : ∀ p w, E.code p w → p.toNat + 4 ≤ 2 ^ 55
  clear : ∀ p w, E.code p w → ∀ j < 4, ¬ TagClosed E.writes (p + BitVec.ofNat 64 j)

/-- A state positioned at `pc` with an active `Cursor` in `E.code`. -/
def At (E : Env) (pc : BitVec 64) (s : State) : Prop :=
  s.regs._PC = pc ∧ ∃ w, E.code pc w ∧ Cursor E.code s pc w

/-- Each step of a region run stays inside `E.region`, avoids `E.ret`, obeys `E.writes`,
carries an active `Cursor` at its pre-state PC, and ends with `BTYPE = 0` if `E.clears`. -/
def Within (E : Env) (st : RunStep) : Prop :=
  st.pre.regs._PC ≠ E.ret ∧ E.region st.pre.regs._PC ∧
    OwnWritesView st.pre st.post (TagClosed E.writes) ∧
    ∃ w, Cursor E.code st.pre st.pre.regs._PC w ∧
      (E.clears → st.post.regs.PSTATE.BTYPE = 0#2)

/-- A step-bounded uninterrupted user run of `n` steps from `s` to `t` within `E`, preserving the
exact `PathOf (cycleEdge main)` witness, translation walks, rebuild-register agreement, extra
frame, vector frame, and write-set frame. -/
structure Run (E : Env) (n : Nat) (s t : State) : Prop where
  path : ∀ (main : Nat) (k : LinuxK), ∃ xs ks os,
    PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = n ∧ ∀ st ∈ xs, Within E st
  walk : Walks (seeReset s) (seeReset t)
  agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs
  extra : ExtraKept s.regs t.regs
  vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128
  frame : OwnWritesView s t (TagClosed E.writes)

theorem Run.refl (E : Env) (s : State) : Run E 0 s s :=
  ⟨fun main k => ⟨[], [k], [], .nil _ _, rfl, fun _ h => by cases h⟩,
    .refl _, IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _, extraKept_refl _, fun _ => rfl, fun _ _ _ => rfl⟩

theorem Run.append {E : Env} {i j : Nat} {s t u : State} (x : Run E i s t) (y : Run E j t u) :
    Run E (i + j) s u := by
  refine ⟨?_, x.walk.trans y.walk, agree_comp x.agree y.agree,
    extraKept_trans x.extra y.extra, fun r => (y.vec r).trans (x.vec r),
    fun q lo out => (y.frame q lo out).trans (x.frame q lo out)⟩
  intro main k
  obtain ⟨xs, _, _, p, len, each⟩ := x.path main k
  obtain ⟨ys, _, _, r, size, all⟩ := y.path main k
  obtain ⟨ms, ns, join⟩ := Table.concat p r
  refine ⟨xs ++ ys, ms, ns, join, by rw [List.length_append, len, size], ?_⟩
  intro st mem
  rcases List.mem_append.mp mem with h | h
  · exact each st h
  · exact all st h

/-- Lift a single uninterrupted user cycle into a 1-step `Region.Run`. -/
theorem Run.ofStep {E : Env} {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (good : E.Safe) (mem : E.code pc w) (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w)
    (cyc : UserCycle Rat IsaWitness.Release.Export.FormInventory.fullInventory s t)
    (walk : Walks (seeReset s) (seeReset t))
    (agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (extra : ExtraKept s.regs t.regs)
    (vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128)
    (frame : OwnWritesView s t (TagClosed E.writes))
    (clear : E.clears → t.regs.PSTATE.BTYPE = 0#2) : Run E 1 s t := by
  refine ⟨?_, walk, agree, extra, vec, frame⟩
  intro main k
  let st : RunStep := ⟨main, false, .cycle, s, t⟩
  have action : cycleEdge main k st .user k :=
    ⟨rfl, rfl, rfl, rfl, rfl, cyc.1, cur.ready.el, cyc.2.2.2⟩
  refine ⟨[st], [k, k], [.user], .cons rfl action (.nil _ _), rfl, ?_⟩
  intro x hx
  cases List.mem_singleton.mp hx
  exact ⟨atPC.symm ▸ good.miss pc w mem, atPC.symm ▸ good.region pc w mem,
    frame, w, atPC.symm ▸ cur, clear⟩

/-- Extract the step-bounded `PathOf (cycleEdge main)` with per-step write bounds. -/
theorem Run.bounded {E : Env} {n : Nat} {s t : State} (x : Run E n s t) (main : Nat) (k : LinuxK) :
    ∃ xs ks os, PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = n ∧
      (∀ st ∈ xs, st.pre.regs._PC ≠ E.ret ∧ E.region st.pre.regs._PC) ∧
      ∀ left st right, xs = left ++ st :: right →
        ∀ q : BitVec 64, q.getLsbD 55 = false → userMem st.pre q ≠ userMem st.post q →
          TagClosed E.writes q := by
  obtain ⟨xs, ks, os, p, len, each⟩ := x.path main k
  refine ⟨xs, ks, os, p, len, fun st h => ⟨(each st h).1, (each st h).2.1⟩, ?_⟩
  intro left st right split q lo diff
  have mem : st ∈ xs := by rw [split]; simp
  exact Classical.byContradiction fun out => diff ((each st mem).2.2.1 q lo out).symm

/-- A Single-Entry Single-Exit (SESE) region contract from `entryPC` to `exitPC`. -/
def Contract (E : Env) (entryPC exitPC : BitVec 64) (P Q : State → Prop) : Prop :=
  ∀ s, At E entryPC s → P s → ∃ n t, Run E n s t ∧ At E exitPC t ∧ Q t

theorem Contract.refl (E : Env) (pc : BitVec 64) (P : State → Prop) :
    Contract E pc pc P P :=
  fun s hAt hP => ⟨0, s, Run.refl E s, hAt, hP⟩

theorem Contract.conseq {E : Env} {pc₀ pc₁ : BitVec 64} {P P' Q Q' : State → Prop}
    (hPre : ∀ s, P' s → P s) (c : Contract E pc₀ pc₁ P Q) (hPost : ∀ t, Q t → Q' t) :
    Contract E pc₀ pc₁ P' Q' := by
  intro s hAt hP'
  obtain ⟨n, t, run, hAt', hQ⟩ := c s hAt (hPre s hP')
  exact ⟨n, t, run, hAt', hPost t hQ⟩

theorem Contract.seq {E : Env} {pc₀ pc₁ pc₂ : BitVec 64} {P M Q : State → Prop}
    (c₁ : Contract E pc₀ pc₁ P M) (c₂ : Contract E pc₁ pc₂ M Q) :
    Contract E pc₀ pc₂ P Q := by
  intro s hAt₀ hP
  obtain ⟨n₁, m, r₁, hAt₁, hM⟩ := c₁ s hAt₀ hP
  obtain ⟨n₂, t, r₂, hAt₂, hQ⟩ := c₂ m hAt₁ hM
  exact ⟨n₁ + n₂, t, r₁.append r₂, hAt₂, hQ⟩

/-- Two-way SESE branch / diamond merge. -/
theorem Contract.branch {E : Env} {pc₀ pcM : BitVec 64} {P Q : State → Prop}
    (cond : State → Prop)
    (cT : Contract E pc₀ pcM (fun s => P s ∧ cond s) Q)
    (cF : Contract E pc₀ pcM (fun s => P s ∧ ¬ cond s) Q) :
    Contract E pc₀ pcM P Q := by
  intro s hAt hP
  by_cases h : cond s
  · exact cT s hAt ⟨hP, h⟩
  · exact cF s hAt ⟨hP, h⟩

/-- Three-way SESE diamond merge (directly matches Lean RC `IncDiamond` and `DecDiamond`:
fast path, persistent no-op, and cold runtime call). -/
theorem Contract.branch3 {E : Env} {pc₀ pcM : BitVec 64} {P Q : State → Prop}
    (c₁ c₂ c₃ : State → Prop)
    (cover : ∀ s, P s → c₁ s ∨ c₂ s ∨ c₃ s)
    (h₁ : Contract E pc₀ pcM (fun s => P s ∧ c₁ s) Q)
    (h₂ : Contract E pc₀ pcM (fun s => P s ∧ c₂ s) Q)
    (h₃ : Contract E pc₀ pcM (fun s => P s ∧ c₃ s) Q) :
    Contract E pc₀ pcM P Q := by
  intro s hAt hP
  rcases cover s hP with h | h | h
  · exact h₁ s hAt ⟨hP, h⟩
  · exact h₂ s hAt ⟨hP, h⟩
  · exact h₃ s hAt ⟨hP, h⟩

/-- Opaque callee call composition (`CallStep`): combines a `bl` step (`pc₀ → target`),
an opaque callee `Run` (`target → pc₀ + 4`), and resumption at `pc₀ + 4` without unfolding
the callee body. -/
theorem Contract.call {E : Env} {pc₀ target retPC : BitVec 64} {P Pre Post Q : State → Prop}
    (blStep : ∀ s, At E pc₀ s → P s → ∃ n₁ u, Run E n₁ s u ∧ u.regs._PC = target ∧ Pre u)
    (callee : ∀ u, u.regs._PC = target → Pre u →
      ∃ n₂ t, Run E n₂ u t ∧ At E retPC t ∧ Post t)
    (post : ∀ t, Post t → Q t) :
    Contract E pc₀ retPC P Q := by
  intro s hAt hP
  obtain ⟨n₁, u, r₁, hTgt, hPre⟩ := blStep s hAt hP
  obtain ⟨n₂, t, r₂, hAt', hPost⟩ := callee u hTgt hPre
  exact ⟨n₁ + n₂, t, r₁.append r₂, hAt', post t hPost⟩

/-! ## D2874 Relational CT / Secrecy Hook -/

/-- Relational companion to `Contract` (D2874): given two entries related by `Rel` (e.g. `Low`),
produces two `Region.Run`s with equal step counts `n`, matching exit relation `Rel'`, and
two-run observation relation `Obs` (e.g. `SameObs eraseValue`). -/
def RelContract (E : Env) (entryPC exitPC : BitVec 64)
    (P Q : State → Prop)
    (Rel Rel' : State → State → Prop)
    (Obs : State → State → State → State → Prop) : Prop :=
  ∀ s₁ s₂, At E entryPC s₁ → At E entryPC s₂ → P s₁ → P s₂ → Rel s₁ s₂ →
    ∃ n t₁ t₂, Run E n s₁ t₁ ∧ Run E n s₂ t₂ ∧ At E exitPC t₁ ∧ At E exitPC t₂ ∧
      Q t₁ ∧ Q t₂ ∧ Rel' t₁ t₂ ∧ Obs s₁ t₁ s₂ t₂

theorem RelContract.refl (E : Env) (pc : BitVec 64) (P : State → Prop)
    (Rel : State → State → Prop)
    (Obs : State → State → State → State → Prop)
    (obsRefl : ∀ s₁ s₂, Rel s₁ s₂ → Obs s₁ s₁ s₂ s₂) :
    RelContract E pc pc P P Rel Rel Obs :=
  fun s₁ s₂ h₁ h₂ hP₁ hP₂ hRel =>
    ⟨0, s₁, s₂, Run.refl E s₁, Run.refl E s₂, h₁, h₂, hP₁, hP₂, hRel, obsRefl s₁ s₂ hRel⟩

theorem RelContract.seq {E : Env} {pc₀ pc₁ pc₂ : BitVec 64}
    {P M Q : State → Prop} {Rel₀ Rel₁ Rel₂ : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂, Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)
    (c₁ : RelContract E pc₀ pc₁ P M Rel₀ Rel₁ Obs)
    (c₂ : RelContract E pc₁ pc₂ M Q Rel₁ Rel₂ Obs) :
    RelContract E pc₀ pc₂ P Q Rel₀ Rel₂ Obs := by
  intro s₁ s₂ hAt₁ hAt₂ hP₁ hP₂ hRel₀
  obtain ⟨n₁, m₁, m₂, r₁, r₂, hM₁, hM₂, hPM₁, hPM₂, hRel₁, hObs₁⟩ :=
    c₁ s₁ s₂ hAt₁ hAt₂ hP₁ hP₂ hRel₀
  obtain ⟨n₂, t₁, t₂, r₁', r₂', hT₁, hT₂, hQ₁, hQ₂, hRel₂, hObs₂⟩ :=
    c₂ m₁ m₂ hM₁ hM₂ hPM₁ hPM₂ hRel₁
  exact ⟨n₁ + n₂, t₁, t₂, r₁.append r₁', r₂.append r₂', hT₁, hT₂, hQ₁, hQ₂, hRel₂,
    obsTrans s₁ m₁ t₁ s₂ m₂ t₂ hObs₁ hObs₂⟩

/-- Relational branch composition under a **public-determined** branch condition:
when `Rel s₁ s₂ → (cond s₁ ↔ cond s₂)` (such as reading a public Lean object header `m_rc`),
both runs take the identical arm of the diamond. -/
theorem RelContract.branch {E : Env} {pc₀ pcM : BitVec 64}
    {P Q : State → Prop} {Rel Rel' : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (cond : State → Prop)
    (pubCond : ∀ s₁ s₂, P s₁ → P s₂ → Rel s₁ s₂ → (cond s₁ ↔ cond s₂))
    (cT : RelContract E pc₀ pcM (fun s => P s ∧ cond s) Q Rel Rel' Obs)
    (cF : RelContract E pc₀ pcM (fun s => P s ∧ ¬ cond s) Q Rel Rel' Obs) :
    RelContract E pc₀ pcM P Q Rel Rel' Obs := by
  intro s₁ s₂ hAt₁ hAt₂ hP₁ hP₂ hRel
  by_cases h₁ : cond s₁
  · have h₂ : cond s₂ := (pubCond s₁ s₂ hP₁ hP₂ hRel).mp h₁
    exact cT s₁ s₂ hAt₁ hAt₂ ⟨hP₁, h₁⟩ ⟨hP₂, h₂⟩ hRel
  · have h₂ : ¬ cond s₂ := mt (pubCond s₁ s₂ hP₁ hP₂ hRel).mpr h₁
    exact cF s₁ s₂ hAt₁ hAt₂ ⟨hP₁, h₁⟩ ⟨hP₂, h₂⟩ hRel

end CertiFFI.Card.Walk.Region
end
