/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksVector
public import CertiFFI.Card.Entry.CallSafety.JointPathAfter
public import CertiFFI.Card.Entry.CallSafety.SimdScalar
import OSWitness.Standard.V1CallLinuxDefs

/-! BL, callee, RET for a callee that has only `WorksVector`. The caller goes on with: the callee's results, the kept
registers, the stack pointer and the memory outside the callee's areas (as after a callee with `Works`), the lower 64 bits of v8 to v15, and vector
instructions still enabled. Of v0 to v7, v16 to v31 and the upper halves of v8 to v15 it learns nothing. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false

/-- `Recorded.widen` for a run with vector instructions. -/
theorem Log.widen {plan : AccessPlan} {E : Env} {P Q : BitVec 64 → Prop} {n : Nat} {s t : State} (h : Log plan E P n s t)
    (sub : ∀ q, P q → Q q) : Log plan E Q n s t := by
  refine ⟨h.run, fun main k => ?_⟩
  obtain ⟨xs, ks, os, path, len, each⟩ := h.visits main k
  refine ⟨xs, ks, os, path, len, fun p mem => ?_⟩
  obtain ⟨inside, walk, op, d, row, cert⟩ := each p mem
  exact ⟨inside, walk, op, d, row, cert.widen sub⟩
end CertiFFI.Card.Entry.CallSafety.SimdRecord

namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open OSWitness.Linux (LinuxK)
open OSWitness.Standard.SealStep (PathOf)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {next : BitVec 64} {w : BitVec 32}
  {f : Code} {reaches : List Code} {v : State} {Post : State → Prop} {steps : Option Nat}

/-- `comesBack` for a vector function. The proof is that of `comesBack`: it never used that the vector registers are kept. -/
theorem comesBackVector (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (back : ∀ c ∈ f :: reaches, c.returnsTo next = true) (resume : E.code next w)
    (start : At E (Layout.pc f.pc f.text 0) v) (link : v.regs.gpr[30] = next) (enabled : IsaWitness.Std.Simd.Enabled v)
    (claim : Memory.VectorEnded steps plan (only E (f :: reaches) next) v scope Post) :
    ∃ n t, (∀ m, steps = some m → n = m) ∧ SimdRecord.Log plan E scope n v t ∧ At E next t ∧
      Simd.Frame (IsaWitness.Std.Simd.bank v) (IsaWitness.Std.Simd.bank t) ∧ IsaWitness.Std.Simd.Enabled t ∧ Post t := by
  have low : next.toNat < 2^55 := by have := good.low _ _ resume; omega
  obtain ⟨n, t, count, log, stop, frame, still, post⟩ := claim enabled low link
  have ran := log.run
  obtain ⟨_, _, _, first⟩ := start
  have up := fun main k xs ks os (path : PathOf (cycleEdge main) k v xs ks os k t) =>
    lift (plan := plan) (scope := scope) (fs := f :: reaches) (next := next) good first.image path
  have paths : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k v xs ks os k t ∧ xs.length = n ∧ ∀ p ∈ xs,
      Within E p ∧ Walks (seeReset v) (seeReset p.pre) ∧ ∃ op m, plan p.pre.regs._PC = some (op, m) ∧ Retired E scope p op m := by
    intro main k
    obtain ⟨xs, ks, os, path, len, each⟩ := log.visits main k
    exact ⟨xs, ks, os, path, len, fun p m => (up main k xs ks os path each p m).1⟩
  have bare : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k v xs ks os k t ∧ xs.length = n ∧ ∀ p ∈ xs, Within E p := by
    intro main k
    obtain ⟨xs, ks, os, path, len, each⟩ := paths main k
    exact ⟨xs, ks, os, path, len, fun p m => (each p m).1⟩
  refine ⟨n, t, count, ⟨⟨bare, ran.walk, ran.agree, ran.extra, ran.frame⟩, paths⟩, ?_, frame, still, post⟩
  -- the last step
  obtain ⟨k⟩ : Nonempty LinuxK := ⟨OSWitness.Standard.v1QuietK 0 0⟩
  obtain ⟨xs, ks, os, path, _, each⟩ := log.visits 0 k
  have ne : xs ≠ [] := by
    rintro rfl
    cases path
    exact (Code.returnsTo_at (back f (List.mem_cons_self ..)) live).1 (first.ready.atPC.symm.trans stop)
  obtain ⟨p, m, last, cycle, el⟩ := lastStep path ne
  obtain ⟨⟨⟨_, _, own, _⟩, _, op, _, _, r⟩, clear, c, hc, i, hi, here⟩ := up 0 k xs ks os path each p m
  have test := Code.returnsTo_at (back c hc) hi
  have same : c.text.words i = op.encode := det _ _ _ ((loaded_mem _ loaded c hc).code i hi) (here ▸ r.code)
  subst last
  refine land good r.cursor r.nr (fun h => ?_) (fun h => ?_) (by have := good.low _ _ r.code; omega) cycle el clear own stop resume
  · rw [here]
    exact test.2.1 (by rw [same, h])
  · rw [← same]
    refine test.2.2 fun e => ?_
    have plain : ¬ op.single = true := by
      intro s
      unfold Listing.Op.single at s
      split at s
      · exact h rfl
      · rw [same] at e; exact absurd e (by decide +kernel)
      · rw [same] at e; exact absurd e (by decide +kernel)
      · cases s
    have raise := r.nr.ordinary plain
    rw [← same, e] at raise
    exact absurd raise (by decide +kernel)
end CertiFFI.Card.Entry.CallSafety.Claim

namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open OSWitness.Linux (LinuxK)
open Claim (Code Loaded only)
open Claim.Memory
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {base target pc : BitVec 64}
  {t : Listing.Text} {width : Nat → Nat} {i : Nat} {f : Code} {reaches : List Code}
  {s u v : State} {out : Simd.Snap}

/-- The same entry of the callee, told from an earlier state of the caller. -/
theorem Entry.since {o : StateSnap} (enter : Entry E target pc u o v) (walk : Walks (seeReset s) (seeReset u)) : Entry E target pc s o v :=
  ⟨⟨enter.regs.cursor, walk.trans enter.regs.walks, enter.regs.sp, enter.regs.link, enter.regs.regs⟩, walk.trans enter.snap.1, enter.snap.2⟩

/-- BL, callee, RET for any claim of the form `VectorEnded`. `n` does not count the BL. The BL leaves the vector registers as they are. -/
theorem callVector {steps : State → Option Nat} {Post : State → State → Prop}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count) (hi : i < t.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (keeps : (IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (t.words i) && IsaWitness.Std.Simd.checkControls (t.words i)) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (snap : Simd.atSnap s out u)
    (claim : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v → IsaWitness.Std.Simd.bank v = out.v →
      VectorEnded (steps v) plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v scope (Post v)) :
    ∃ v d n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v ∧ IsaWitness.Std.Simd.bank v = out.v ∧ (∀ m, steps v = some m → n = m) ∧
      SimdRecord.Log plan E scope (n + 1) u d ∧ At E (Layout.pc base t i + 4#64) d ∧
      Simd.Frame out.v (IsaWitness.Std.Simd.bank d) ∧ IsaWitness.Std.Simd.Enabled d ∧ Post v d := by
  obtain ⟨kernel⟩ : Nonempty LinuxK := ⟨OSWitness.Standard.v1QuietK 0 0⟩
  obtain ⟨row, w, resume⟩ := Layout.checkedCall caller (Claim.loaded_mem _ loaded f (List.mem_cons_self ..)) good ok live
  have here : atSnap u out.core u := ⟨.refl _, snap.1.2⟩
  obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det row (Return.Prefix.start cursor here)
  have first : f.pc + f.text.entry = Layout.pc f.pc f.text 0 := by simp [Layout.pc]
  have enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v := by
    rw [← first]
    exact (Entry.ofEntered ent).since snap.1.1
  simp only [Bool.and_eq_true] at keeps
  have after := SimdRecord.scalarSnap kernel det (caller.code i hi) (Or.inl ⟨keeps.1, IsaWitness.Std.Simd.keeps_of_check keeps.2⟩) cursor ent.run snap enter.snap
  obtain ⟨n, d, count, log, atNext, frame, still, post⟩ :=
    Claim.comesBackVector good det loaded live back resume enter.regs.cursor enter.regs.link after.2.2 (claim v enter after.2.1)
  refine ⟨v, d, n, enter, after.2.1, count, ?_, atNext, ?_, still, post⟩
  · rw [Nat.add_comm n 1]
    exact (SimdRecord.Log.ofScalar ent.run ent.log).append log
  · rw [← after.2.1]
    exact frame

/-- `callWorks` for a callee that has only `WorksVector`. `w` is the caller's next snapshot of registers and memory: `Left` says the same as after a
callee with `Works`. Of the vector registers only `Frame` is known. -/
theorem callWorksVector {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
    {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count) (hi : i < t.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (keeps : (IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (t.words i) && IsaWitness.Std.Simd.checkControls (t.words i)) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (snap : Simd.atSnap s out u)
    (cert : WorksVector f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (saves : kept ≤ 30) (xs : Ins blocks) (ys : Rows arrays)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v →
      Supplied blocks arrays inputs meet allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys)
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys) q → scope q) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v ∧
      (∀ m, steps.map (fun k => k v xs ys) = some m → n = m) ∧
      SimdRecord.Log plan E scope (n + 1) u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
      Simd.Frame out.v (IsaWitness.Std.Simd.bank d) ∧ IsaWitness.Std.Simd.Enabled d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out.core w xs ys (value v xs ys) := by
  obtain ⟨v, d, n, enter, _, count, log, atNext, frame, still, done⟩ :=
    callVector (scope := scope) (steps := fun v => steps.map (fun k => k v xs ys))
      (Post := fun v z => ∃ g V, atState v g v.regs.SP_EL0 none V z ∧ KeptAbi free18 kept v g ∧
        answer.Holds v g (value v xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧
        OthersUnchanged v (calleeAreas blocks arrays (stack v xs ys) v xs ys) V ∧
        BlocksAfter v V blocks xs (value v xs ys).2.1 ∧ ArraysAfter v V arrays ys (value v xs ys).2.2)
      caller good det loaded live hi ok keeps back cursor snap (by
      intro v enter _ enabled low link
      have h := given v enter
      obtain ⟨m, d, count, log, stop, frame, still, rest⟩ := cert plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v
        (Claim.only_loaded loaded) (Claim.only_safe good back) (Claim.only_det det) (Claim.only_at live enter.regs.cursor)
        h.numbers xs h.structs ys h.rows h.permitted h.lent h.apart enabled low link
      exact ⟨m, d, count, log.widen (inside v enter), stop, frame, still, rest⟩)
  obtain ⟨w, after, left⟩ := Left.ofEnd enter rfl saves done
  exact ⟨v, d, w, n, enter, count, log, atNext, after, frame, still, left⟩

/-- `Versions.Apart`, seen from the other side. -/
theorem apartTurn {p q : BitVec 64} {n m : Nat} (h : Versions.Apart p n q m) : Versions.Apart q m p n := by
  intro i hi
  refine Nat.le_of_not_lt fun near => ?_
  have far := h _ near
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm q, BitVec.sub_add_cancel, BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
  exact absurd (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi) (Nat.not_lt.mpr far)

/-- `passNow` for a callee that fills the struct: `c.use = .fill`. What the struct holds now is not known and not asked. The caller must be allowed to
write it, so it has the struct as `.fill` or `.update`. `off`: the callee gets the part of the struct from byte `off` on. -/
theorem passFill {b c : Block} {x : Contents b.parts} {y : Contents c.parts} {o : StateSnap} {off r : Nat} {fs : List Code} {next : BitVec 64}
    (enter : Entry E target pc s o v) (given : BlockGiven b E s x) (may : b.use ≠ .read) (fill : c.use = .fill) (place : c.place = .reg r) (ne : r ≠ 30)
    (pointer : Claim.reg 64 o.g r = b.base s + BitVec.ofNat 64 off) (fit : off + c.size ≤ b.size) (unit : b.align % c.align = 0)
    (lane : off % c.align = 0) : BlockGiven c (only E fs next) v y := by
  have low := given.low
  have start : (b.base s + BitVec.ofNat 64 off).toNat = (b.base s).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have some : (b.base s).toNat ≠ 0 := fun zero => given.some (BitVec.eq_of_toNat_eq zero)
  have at' : c.base v = b.base s + BitVec.ofNat 64 off := by
    rw [Block.base, place]
    exact (enter.argAt ne 64).trans pointer
  refine ⟨?_, ?_, ?_, fun reads => ?_, fun _ => ?_⟩
  · rw [at']
    intro zero
    have e := congrArg BitVec.toNat zero
    rw [start] at e
    have z : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · rw [at', start]
    omega
  · rw [at', start]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero unit) (Nat.dvd_of_mod_eq_zero given.aligned)) (Nat.dvd_of_mod_eq_zero lane))
  · rw [fill] at reads
    exact absurd reads (by decide)
  · rw [at']
    exact writeGrantAt enter ((given.write may).sub off c.size fit)

/-- The caller's next vector snapshot: the general registers and memory of `Left`, and whatever the callee left in the vector registers. -/
theorem nextSnap {w : StateSnap} {d : State} (after : atSnap s w d) (still : IsaWitness.Std.Simd.Enabled d) : Simd.atSnap s ⟨w, IsaWitness.Std.Simd.bank d⟩ d :=
  ⟨after, rfl, still⟩

end CertiFFI.Card.Entry.CallSafety.PathCall
end
