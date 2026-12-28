/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunEntryCallSafetyLibraryByHand
public import CertiFFI.Card.Entry.CallSafety.LibraryCalls
public import CertiFFI.Card.Entry.CallSafety.Return
public import CertiFFI.Card.Entry.CallSafety.LayoutEdge
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
import OSWitness.Standard.V1CallLinuxDefs   -- `v1QuietK`: `Way` says `∀ main k, …`, so one `k`

/-! FOR A PROOF BY HAND of a function that calls `memcpy`, `memset`, `memcmp` or another function with
a `Contract`, of which only the contract is ASSUMED. A result made with this file is CONDITIONAL: name the assumed functions in the first line of the report.

Everything is said with SNAPSHOTS, like the `pathK.body` theorems. `Reached … s pc out`: from the entry `s` the run has come to the instruction at `pc`, and there
the registers and the memory are those of `out`. Four steps:
  `Reached.start`                    you stand at the first instruction
  `Reached.own  path`                own instructions, `path` is a `pathK.body …`
  `Reached.memcpy / memset / memcmp` over a BL; `Reached.call` for any other contract
  `Reached.finish`                   the return; gives `EndedLibrary`
Behind a call you know x19 to x29, the stack pointer, the memory and what the contract gives. x1 to x18 and the flags are NOT known. -/
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open OSWitness.Linux (LinuxK)
open OSWitness.Standard.SealStep (PathOf)
set_option autoImplicit false

/-! ## Runs: joining, and only one first return -/
section
variable {top : BitVec 64} {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {library : List (BitVec 64)} {n m k : Nat} {s t u : State}

theorem Way.append {D : State → Prop} (a : Way D n s t) (b : Way D m t u) : Way D (n + m) s u := by
  intro main k
  obtain ⟨xs, _, _, p, hx, nx⟩ := a main k
  obtain ⟨ys, _, _, q, hy, ny⟩ := b main k
  obtain ⟨ms, ns, j⟩ := Table.concat p q
  refine ⟨xs ++ ys, ms, ns, j, by rw [List.length_append, hx, hy], fun st mem => ?_⟩
  rcases List.mem_append.mp mem with h | h
  · exact nx st h
  · exact ny st h

theorem step_unique {main : Nat} {k l l' : LinuxK} {a b : RunStep} {o o'}
    (x : cycleEdge main k a o l) (y : cycleEdge main k b o' l') (eq : a.pre = b.pre) : a = b := by
  obtain ⟨_, n1, k1, e1, _, c1, _, _⟩ := x
  obtain ⟨_, n2, k2, e2, _, c2, _, _⟩ := y
  have post : a.post = b.post := by
    have c2' : SailCycleV42 Rat a.pre b.post := eq ▸ c2
    have e := Eq.trans (Eq.symm (show IsaWitness.Std.Cycle.machineTop Rat (resetSeeV42 a.pre) = .ok () a.post from c1))
      (show IsaWitness.Std.Cycle.machineTop Rat (resetSeeV42 a.pre) = .ok () b.post from c2')
    injection e
  cases a; cases b
  simp_all

theorem first_unique {main : Nat} {D : State → Prop} {k l l' : LinuxK} {s t u : State} {xs ys : List RunStep}
    {ks ls : List LinuxK} {os ps} (p : PathOf (cycleEdge main) k s xs ks os l t)
    (q : PathOf (cycleEdge main) k s ys ls ps l' u) (nx : ∀ st ∈ xs, ¬ D st.pre) (ny : ∀ st ∈ ys, ¬ D st.pre)
    (dt : D t) (du : D u) : t = u ∧ xs.length = ys.length := by
  induction p generalizing ys ls ps with
  | nil =>
    cases q with
    | nil => exact ⟨rfl, rfl⟩
    | cons pre _ _ => exact absurd (pre ▸ dt) (ny _ (List.mem_cons_self ..))
  | cons pre e _ ih =>
    cases q with
    | nil => exact absurd (pre ▸ du) (nx _ (List.mem_cons_self ..))
    | cons pre' e' tail =>
      cases step_unique e e' (pre.trans pre'.symm)
      cases e.2.2.2.2.1
      cases e'.2.2.2.2.1
      obtain ⟨a, b⟩ := ih tail (fun st h => nx st (List.mem_cons_of_mem _ h))
        (fun st h => ny st (List.mem_cons_of_mem _ h)) dt
      exact ⟨a, by simp [b]⟩

/-- V8 to V15 over the whole way: the own pieces from the certificate, the calls from the contract. -/
theorem Mixed.floats (h : Mixed plan E scope library top n s t) : LowFloats s t := by
  induction h with
  | nil => exact fun _ _ _ => rfl
  | own run _ _ ih =>
    intro r a b
    have own := congrArg (fun z : BitVec 128 => z.extractLsb' 0 64) (run.vec r)
    simp only [BitVec.extractLsb'_extractLsb'_of_le (show 0 + 64 ≤ 128 by decide)] at own
    exact (ih r a b).trans own
  | far _ call _ _ _ _ low _ ih =>
    intro r a b
    have own := congrArg (fun z : BitVec 128 => z.extractLsb' 0 64) (call.step.vec r)
    simp only [BitVec.extractLsb'_extractLsb'_of_le (show 0 + 64 ≤ 128 by decide)] at own
    exact (ih r a b).trans ((low r a b).trans own)

/-- The pieces are one run of the machine, without a jump. -/
theorem Mixed.path (h : Mixed plan E scope library top n s t) : Way (fun _ => False) n s t := by
  have join : ∀ {a b : Nat} {x y z : State}, Way (fun _ => False) a x y → Way (fun _ => False) b y z → Way (fun _ => False) (a + b) x z := by
    intro a b x y z p q main k
    obtain ⟨xs, _, _, p, hx, _⟩ := p main k
    obtain ⟨ys, _, _, q, hy, _⟩ := q main k
    obtain ⟨ms, ns, j⟩ := Table.concat p q
    exact ⟨xs ++ ys, ms, ns, j, by rw [List.length_append, hx, hy], fun _ _ h => h⟩
  have own : ∀ {a : Nat} {x y : State}, Run E a x y → Way (fun _ => False) a x y := fun r main k => by
    obtain ⟨xs, ks, os, p, hx, _⟩ := r.path main k
    exact ⟨xs, ks, os, p, hx, fun _ _ h => h⟩
  induction h with
  | nil s => exact fun _ k => ⟨[], [k], [], .nil _ _, rfl, fun _ h => by cases h⟩
  | own r _ _ ih => exact join (own r) ih
  | far _ call _ _ _ way _ _ ih =>
    refine join (join (own call.step) fun main k => ?_) ih
    obtain ⟨xs, ks, os, p, hx, _⟩ := way main k
    exact ⟨xs, ks, os, p, hx, fun _ _ h => h⟩

/-- One level: the caller's own return is a place where a called function would stray. So the first text's `Home` is covered, without being named. -/
theorem home_strays (good : E.Safe) {v x : State} (below : v.regs.SP_EL0.toNat < s.regs.SP_EL0.toNat) (home : Home E s x) : Strays E v x :=
  ⟨by rw [home.2]; exact below, fun ⟨w, code⟩ => good.miss _ w code home.1⟩

/-- So the whole run in pieces does not pass the caller's return on its calls. -/
theorem way_home (good : E.Safe) {v : State} (below : v.regs.SP_EL0.toNat < s.regs.SP_EL0.toNat) (way : Way (Until E v) n v t) : Way (Home E s) n v t :=
  fun main k => by
    obtain ⟨xs, ks, os, p, hx, no⟩ := way main k
    exact ⟨xs, ks, os, p, hx, fun st h bad => no st h (.inr (home_strays good below bad))⟩

/-! ## One call as a piece of the run -/
/-- Certified instructions never stand at the own return before their end. -/
theorem quiet (run : Run E k u t) : Way (Home E s) k u t := fun main l => by
  obtain ⟨xs, ks, os, p, len, each⟩ := run.path main l
  exact ⟨xs, ks, os, p, len, fun st mem d => (each st mem).1 d.1⟩

theorem Mixed.append (a : Mixed plan E scope library top n s t) (b : Mixed plan E scope library top m t u) :
    Mixed plan E scope library top (n + m) s u := by
  induction a with
  | nil => simpa using b
  | own r l _ ih => rw [Nat.add_assoc]; exact .own r l (ih b)
  | far h c l p r w f _ ih => rw [Nat.add_assoc]; exact .far h c l p r w f (ih b)

/-- The function comes to its own return for the FIRST time at `t`. -/
theorem Mixed.first {x : State} (good : E.Safe) (h : Mixed plan E scope library x.regs.SP_EL0 n s t) : Way (Home E x) n s t := by
  induction h with
  | nil s => exact fun _ k => ⟨[], [k], [], .nil _ _, rfl, fun _ h => by cases h⟩
  | own r _ _ ih => exact Way.append (quiet r) ih
  | far _ call _ below _ way _ _ ih => exact Way.append (Way.append (quiet call.step) (way_home good below way)) ih

/-- One call, from the BL to the return, as a piece of the run. -/
theorem call {c : Contract} {room : Nat} {pc target : BitVec 64} {out : StateSnap} (good : E.Safe) (det : CodeDet E.code)
    (row : Return.CallRow plan E pc target) (named : target ∈ library) (resume : ∃ w, E.code (pc + 4#64) w) (cursor : At E pc u)
    (snap : atSnap u out u) (stack : ByteBudget E u (out.sp - BitVec.ofNat 64 room) room)
    (below : out.sp.toNat < top.toNat) (level : out.sp.toNat % 16 = 0)
    (owes : ∀ v, Return.Entered plan E scope pc target u out u v → c.Owes room E v)
    (assume : ∀ v, Calls E target u v → Supplied E target room v → c.Owes room E v → Behaves c E room v) :
    ∃ v n d, Return.Entered plan E scope pc target u out u v ∧ Mixed plan E scope library top n u d ∧ At E (pc + 4#64) d ∧ Back c E room v d := by
  obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det row ⟨(Run.refl E u).toSysRun, cursor, snap⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have calls : Calls E target u v := ⟨ent.run, ent.cursor, by rw [link, cursor.1]⟩
  have supplied : Supplied E target room v :=
    ⟨ent.cursor, by rw [link]; exact resume, by rw [ent.snap.2.2.1]; exact stack.carry ent.snap.1, by rw [ent.snap.2.2.1]; exact level⟩
  obtain ⟨n, d, ret, way, back⟩ := assume v calls supplied (owes v ent)
  exact ⟨v, _, d, ent, .far named calls ent.log (by rw [ent.snap.2.2.1]; exact below) ret way back.float (.nil d), link ▸ back.ready, back⟩

end

/-! ## The four steps of a proof -/
variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {library : List (BitVec 64)} {s : State} {pc target : BitVec 64} {out : StateSnap}
  {room : Nat} {sites : List (BitVec 64)}

/-- From the entry `s` the run has come to the instruction at `pc`, and there registers and memory are those of `out`. -/
def Reached (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (library : List (BitVec 64)) (s : State) (pc : BitVec 64) (out : StateSnap) : Prop :=
  ∃ n u, Mixed plan E scope library s.regs.SP_EL0 n s u ∧ At E pc u ∧ atSnap s out u

theorem Reached.start (here : At E pc s) (snap : atSnap s out s) : Reached plan E scope library s pc out := ⟨0, s, .nil s, here, snap⟩

/-- Own instructions. `path` is a `pathK.body` with its conditions filled in. -/
theorem Reached.own {next : BitVec 64} {after : StateSnap} {n : Nat} (here : Reached plan E scope library s pc out)
    (path : RecordedContractN plan E scope n pc next (atSnap s out) (atSnap s after)) : Reached plan E scope library s next after := by
  obtain ⟨m, u, way, cursor, snap⟩ := here
  obtain ⟨v, run, there, snap', log⟩ := path u cursor snap
  exact ⟨_, v, way.append (.own run log (.nil v)), there, snap'⟩

/-- What the caller must know of itself at a BL: the BL leads to `target`, there is code behind it, `room` bytes below the stack pointer are free for the
callee, and the caller has moved its own stack pointer down. -/
structure Site (plan : AccessPlan) (E : Env) (library : List (BitVec 64)) (s : State) (pc target : BitVec 64) (room : Nat) (out : StateSnap) : Prop where
  row : Return.CallRow plan E pc target
  named : target ∈ library
  resume : ∃ w, E.code (pc + 4#64) w
  stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room
  below : out.sp.toNat < s.regs.SP_EL0.toNat
  level : out.sp.toNat % 16 = 0

/-- The callee's stack, seen from the caller. -/
abbrev Lent (room : Nat) (out : StateSnap) : BitVec 64 → Prop := InFootX (out.sp - BitVec.ofNat 64 room) room

/-- What is as before behind every call. -/
structure Behind (room : Nat) (out : StateSnap) (Changes : BitVec 64 → Prop) (w : StateSnap) : Prop where
  sp : w.sp = out.sp
  saved : ∀ j (h : j < 31), 19 ≤ j → j ≠ 30 → w.g[j] = out.g[j]
  same : ∀ q, ¬ Changes q → ¬ Lent room out q → w.V q = out.V q

/-- Over a BL, for any contract. `v` is the entry of the callee, `d` its return. -/
theorem Reached.call {c : Contract} (good : E.Safe) (det : CodeDet E.code) (assume : AssumedAt c E room s target sites) (listed : pc ∈ sites)
    (site : Site plan E library s pc target room out) (owes : ∀ v, PathCall.Entry E target pc s out v → c.Owes room E v)
    (here : Reached plan E scope library s pc out) :
    ∃ v d w, PathCall.Entry E target pc s out v ∧ c.Gives v d ∧ w.g = d.regs.gpr ∧ (∀ q, Untagged q → w.V q = memory d q) ∧
      Behind room out (c.Changes v) w ∧ Reached plan E scope library s (pc + 4#64) w := by
  obtain ⟨m, u, way, cursor, snap⟩ := here
  have entry : ∀ v, Return.Entered plan E scope pc target u out u v → PathCall.Entry E target pc s out v := fun v ent =>
    .ofEntered (u := u) ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  obtain ⟨v, n, d, ent, way', ready, back⟩ := Library.call (top := s.regs.SP_EL0) (scope := scope) (library := library) good det site.row site.named site.resume cursor
    ⟨.refl _, snap.2⟩ (site.stack.carry snap.1) site.below site.level (fun v ent => owes v (entry v ent))
    (fun v calls supplied owed => assume.2 pc listed v ⟨m, u, way.first good, cursor, calls⟩ supplied owed)
  have height : v.regs.SP_EL0 = out.sp := ent.snap.2.2.1
  classical
  let w : StateSnap := ⟨d.regs.gpr, out.sp, none, fun q => if Untagged q then memory d q else out.V q⟩
  have plain : ∀ q, Untagged q → w.V q = memory d q := fun q h => ite_eq_left h
  refine ⟨v, d, w, entry v ent, back.gives, rfl, plain, ⟨rfl, ?_, ?_⟩, _, d, way.append way', ready,
    ⟨snap.1.trans (ent.snap.1.trans back.walk), rfl, back.sp.trans height, trivial, fun q h => (plain q h).symm⟩⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    simp only [ent.snap.2.1]
    exact Return.link_arg pc out ⟨j, hj⟩ ne
  · intro q no far
    by_cases h : Untagged q
    · refine (plain q h).trans ((back.same q h no ?_).trans (ent.snap.2.2.2.2 q h))
      unfold Stack
      rw [height]
      exact far
    · exact ite_eq_right h

/-! ## Areas, seen from the caller -/
/-- `xs` stands in memory from `p` on when the BL is reached, readable, and outside the callee's stack. -/
structure Source (s : State) (room : Nat) (out : StateSnap) (p : BitVec 64) (xs : List (BitVec 8)) : Prop where
  low : p.toNat + xs.length ≤ 2^55
  read : ∀ i (h : i < xs.length), ReadOK s out.V (p + BitVec.ofNat 64 i) 1 xs[i]
  clear : ∀ i < xs.length, ¬ Lent room out (p + BitVec.ofNat 64 i)

/-- The `n` bytes from `p` on may be written and lie outside the callee's stack. -/
structure Target (E : Env) (s : State) (room : Nat) (out : StateSnap) (p : BitVec 64) (n : Nat) : Prop where
  low : p.toNat + n ≤ 2^55
  write : ∀ i < n, WriteNormalOK E s (p + BitVec.ofNat 64 i) 1
  clear : ∀ i < n, ¬ Lent room out (p + BitVec.ofNat 64 i)

theorem untagged_at {p : BitVec 64} {n i : Nat} (low : p.toNat + n ≤ 2^55) (h : i < n) : Untagged (p + BitVec.ofNat 64 i) := by
  unfold Untagged
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem lent_stack {v : State} (enter : PathCall.Entry E target pc s out v) (q : BitVec 64) : Stack room v q ↔ Lent room out q := by
  unfold Stack
  rw [enter.regs.sp]

theorem Source.area {v : State} {p : BitVec 64} {xs : List (BitVec 8)} (h : Source s room out p xs) (enter : PathCall.Entry E target pc s out v) : Area room v p xs := by
  refine ⟨h.low, fun i hi => ?_, fun i hi bad => h.clear i hi ((lent_stack enter _).1 bad)⟩
  have old := h.read i hi
  refine ⟨fun j hj => ?_, fun j hj => enter.regs.walks.normal (old.normal j hj), old.low⟩
  obtain rfl : j = 0 := by omega
  have plain : Untagged (p + BitVec.ofNat 64 i + BitVec.ofNat 64 0) := by rw [BitVec.add_zero]; exact untagged_at h.low hi
  exact (enter.memoryAt plain).trans (old.bytes 0 (by decide))

theorem Area.none {v : State} {p : BitVec 64} {xs : List (BitVec 8)} (h : Area room v p xs) : Area 0 v p xs :=
  ⟨h.low, h.read, fun _ _ ⟨_, lt, _⟩ => absurd lt (Nat.not_lt_zero _)⟩

theorem Target.space {v : State} {p : BitVec 64} {n : Nat} (h : Target E s room out p n) (enter : PathCall.Entry E target pc s out v) : Space room E v p n :=
  ⟨h.low, fun i hi => ⟨⟨(h.write i hi).access.carry enter.regs.walks, (h.write i hi).inW⟩, fun j hj => enter.regs.walks.normal ((h.write i hi).normal j hj)⟩,
    fun i hi bad => h.clear i hi ((lent_stack enter _).1 bad)⟩

theorem Area.byte {v : State} {p : BitVec 64} {xs : List (BitVec 8)} (h : Area room v p xs) {i : Nat} (hi : i < xs.length) : memory v (p + BitVec.ofNat 64 i) = some xs[i] := by
  have b := (h.read i hi).bytes 0 (by decide)
  rw [BitVec.add_zero] at b
  exact b.trans (congrArg some (BitVec.eq_of_toNat_eq (by simp)))

/-! ## A caller with a frame of `F` bytes that lends `room` bytes more to its callees
Your claim has the premise `StackGiven (F + room) E s`. At the BL the stack pointer is `F` lower than at the entry. -/
section
variable {F : Nat}

theorem StackGiven.small (stack : StackGiven (F + room) E s) : F + room ≤ 2^55 := Nat.le_trans stack.room stack.low

/-- The frame may be read and written: this is the `grant` of the lemmas in `FrameSlots`. -/
theorem StackGiven.frame (stack : StackGiven (F + room) E s) (part : room % 16 = 0) (whole : F % 16 = 0) : ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 F) F := by
  have small := StackGiven.small stack
  have g := stack.bytes.slice (room / 16) F (by omega)
  have e : below s (F + room) + BitVec.ofNat 64 (16 * (room / 16)) = s.regs.SP_EL0 - BitVec.ofNat 64 F := by
    unfold below
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rwa [e] at g

theorem lower_frame (x : BitVec 64) (a b j : Nat) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 j = x - BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 (b + j) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.sub_sub, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem lower_lent (x : BitVec 64) (a b j : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b + BitVec.ofNat 64 j = x - BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, ← BitVec.sub_sub]

theorem frame_stack {q : BitVec 64} (h : IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame F s q) : Stack (F + room) s q := by
  obtain ⟨j, hj, e⟩ := h
  exact ⟨room + j, Nat.add_comm F room ▸ Nat.add_lt_add_left hj room, e.trans (lower_frame _ F room j)⟩

theorem lent_in (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) {q : BitVec 64} (h : Lent room out q) : Stack (F + room) s q := by
  obtain ⟨j, hj, e⟩ := h
  rw [sp] at e
  exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_left ..), e.trans (lower_lent _ F room j)⟩

theorem frame_apart (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) (small : F + room ≤ 2^55) {q : BitVec 64} (h : IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame F s q) : ¬ Lent room out q := by
  obtain ⟨j, hj, rfl⟩ := h
  rintro ⟨i, hi, e⟩
  rw [sp] at e
  have n := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at n
  omega

/-- `FrameSlots.effect` says which bytes the own stores left alone. This is the form that the lemmas below want. -/
theorem outside_frame {V U : Bytes} (h : Versions.Effect V U (s.regs.SP_EL0 - BitVec.ofNat 64 F) F) :
    ∀ q, ¬ Stack (F + room) s q → U q = V q := by
  intro q far
  refine h q (Nat.le_of_not_lt fun lt => far (frame_stack ⟨_, lt, ?_⟩))
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- `Site` from the listing. `ok` is closed by `decide +kernel`; `there` is `assume.1`. -/
theorem Site.of {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat} (l : Layout.Placed plan E base t width) (good : E.Safe)
    (ok : Layout.callOK base t i target = true) (there : ∃ w, E.code target w) (named : target ∈ library) (stack : StackGiven (F + room) E s)
    (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) (framed : 0 < F) (whole : F % 16 = 0) (part : room % 16 = 0) :
    Site plan E library s (Layout.pc base t i) target room out := by
  have small := StackGiven.small stack
  have fits' := stack.room
  have low := stack.low
  have aligned := stack.aligned
  simp only [Layout.callOK, Bool.and_eq_true] at ok
  obtain ⟨⟨fit, continues⟩, goes⟩ := ok
  have fits := of_decide_eq_true fit
  have hi := Nat.lt_trans (Nat.lt_succ_self i) fits
  refine ⟨?_, named, l.resume fits, ?_, ?_, ?_⟩
  · split at goes
    · rename_i imm op
      exact Return.CallRow.ofListing good (l.valid i hi) op (l.code i hi) (l.planAt i hi) continues (of_decide_eq_true goes) there
    · contradiction
  · have g := stack.bytes.slice 0 room (by omega)
    have e : Memory.below s (F + room) + BitVec.ofNat 64 (16 * 0) = out.sp - BitVec.ofNat 64 room := by
      rw [sp]
      unfold Memory.below
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rwa [e] at g
  · rw [sp]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [sp]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- An area of the claim, given at the entry, is a `Source` at the BL if nothing outside the stack was written since. -/
theorem Source.ofEntry {p : BitVec 64} {xs : List (BitVec 8)} (h : Area (F + room) s p xs) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (far : ∀ q, ¬ Stack (F + room) s q → out.V q = memory s q) : Source s room out p xs := by
  refine ⟨h.low, fun i hi => ⟨fun j hj => ?_, (h.read i hi).normal, (h.read i hi).low⟩, fun i hi bad => h.clear i hi (lent_in sp bad)⟩
  have old := (h.read i hi).bytes j hj
  obtain rfl : j = 0 := by omega
  rw [BitVec.add_zero] at old ⊢
  exact (far _ (h.clear i hi)).trans old

theorem Target.ofEntry {p : BitVec 64} {n : Nat} (h : Space (F + room) E s p n) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) :
    Target E s room out p n :=
  ⟨h.low, h.write, fun i hi bad => h.clear i hi (lent_in sp bad)⟩

/-- A saved register in the frame is still there behind the call. `apart`: the callee does not change the frame. -/
theorem Behind.slot {Changes : BitVec 64 → Prop} {w : StateSnap} {k : Nat} {x : BitVec 64} (h : Behind room out Changes w) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (small : F + room ≤ 2^55) (apart : ∀ q, Changes q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame F s q) (fit : k + 8 ≤ F)
    (slot : Saved.Spill out.V (s.regs.SP_EL0 - BitVec.ofNat 64 F + BitVec.ofNat 64 k) 8 x) :
    Saved.Spill w.V (s.regs.SP_EL0 - BitVec.ofNat 64 F + BitVec.ofNat 64 k) 8 x := by
  intro i hi
  have inside : IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame F s (s.regs.SP_EL0 - BitVec.ofNat 64 F + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    ⟨k + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  exact (h.same _ (fun c => apart _ c inside) (frame_apart sp small inside)).trans (slot i hi)
end

/-! ## The three functions -/
section
variable (good : E.Safe) (det : CodeDet E.code) (listed : pc ∈ sites) (site : Site plan E library s pc target room out) (here : Reached plan E scope library s pc out)
include good det listed site here

/-- `memcpy(x0, x1, x2)`. `apart`: source and target share no byte. Behind it the target holds `xs`, x0 is as before. -/
theorem Reached.memcpy {xs : List (BitVec 8)} (assume : AssumedAt Library.memcpy E room s target sites) (count : out.g[2].toNat = xs.length)
    (source : Source s room out out.g[1] xs) (dest : Target E s room out out.g[0] xs.length)
    (apart : ∀ i < xs.length, ∀ j < xs.length, out.g[0] + BitVec.ofNat 64 i ≠ out.g[1] + BitVec.ofNat 64 j) :
    ∃ w, w.g[0] = out.g[0] ∧ (∀ i (h : i < xs.length), w.V (out.g[0] + BitVec.ofNat 64 i) = some xs[i]) ∧
      Behind room out (InFootX out.g[0] xs.length) w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (e : PathCall.Entry E target pc s out v) => e.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (e : PathCall.Entry E target pc s out v) => e.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (e : PathCall.Entry E target pc s out v) => e.regs.regs 2 (by decide) (by decide)
  obtain ⟨v, d, w, enter, gives, regs, mem, behind, there⟩ := here.call good det assume listed site fun v e => by
    have len : v.regs.gpr[2].toNat = xs.length := by rw [a2 e]; exact count
    have src : Area room v v.regs.gpr[1] xs := by rw [a1 e]; exact source.area e
    have dst : Space room E v v.regs.gpr[0] v.regs.gpr[2].toNat := by rw [a0 e, len]; exact dest.space e
    have far : ∀ i < v.regs.gpr[2].toNat, ∀ j < v.regs.gpr[2].toNat, v.regs.gpr[0] + BitVec.ofNat 64 i ≠ v.regs.gpr[1] + BitVec.ofNat 64 j := by
      rw [a0 e, a1 e, len]; exact apart
    exact ⟨⟨xs, src, len.symm⟩, dst, far⟩
  have g : d.regs.gpr[0] = v.regs.gpr[0] ∧ ∀ i < v.regs.gpr[2].toNat, memory d (v.regs.gpr[0] + BitVec.ofNat 64 i) = memory v (v.regs.gpr[1] + BitVec.ofNat 64 i) := gives
  rw [a0 enter, a1 enter, a2 enter, count] at g
  have changes : Library.memcpy.Changes v = InFootX out.g[0] xs.length := by
    show InFootX v.regs.gpr[0] v.regs.gpr[2].toNat = _
    rw [a0 enter, a2 enter, count]
  refine ⟨w, by rw [regs]; exact g.1, fun i hi => ?_, changes ▸ behind, there⟩
  exact (mem _ (untagged_at dest.low hi)).trans ((g.2 i hi).trans ((source.area enter).byte hi))

/-- `memset(x0, x1, x2)`. Behind it each byte of the target is the lowest byte of x1, and x0 is as before. -/
theorem Reached.memset {n : Nat} (assume : AssumedAt Library.memset E room s target sites) (count : out.g[2].toNat = n) (dest : Target E s room out out.g[0] n) :
    ∃ w, w.g[0] = out.g[0] ∧ (∀ i < n, w.V (out.g[0] + BitVec.ofNat 64 i) = some (out.g[1].setWidth 8)) ∧
      Behind room out (InFootX out.g[0] n) w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (e : PathCall.Entry E target pc s out v) => e.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (e : PathCall.Entry E target pc s out v) => e.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (e : PathCall.Entry E target pc s out v) => e.regs.regs 2 (by decide) (by decide)
  obtain ⟨v, d, w, enter, gives, regs, mem, behind, there⟩ := here.call good det assume listed site fun v e => by
    show Space room E v v.regs.gpr[0] v.regs.gpr[2].toNat
    rw [a0 e, a2 e, count]; exact dest.space e
  have g : d.regs.gpr[0] = v.regs.gpr[0] ∧ ∀ i < v.regs.gpr[2].toNat, memory d (v.regs.gpr[0] + BitVec.ofNat 64 i) = some (v.regs.gpr[1].setWidth 8) := gives
  rw [a0 enter, a1 enter, a2 enter, count] at g
  have changes : Library.memset.Changes v = InFootX out.g[0] n := by
    show InFootX v.regs.gpr[0] v.regs.gpr[2].toNat = _
    rw [a0 enter, a2 enter, count]
  exact ⟨w, by rw [regs]; exact g.1, fun i hi => (mem _ (untagged_at dest.low hi)).trans (g.2 i hi), changes ▸ behind, there⟩

/-- `memcmp(x0, x1, x2)`. Only the SIGN of w0 is known behind it; of the upper half of x0 nothing. No byte outside the callee's stack changes. -/
theorem Reached.memcmp {xs ys : List (BitVec 8)} (assume : AssumedAt Library.memcmp E room s target sites) (count : out.g[2].toNat = xs.length)
    (long : ys.length = xs.length) (first : Source s room out out.g[0] xs) (second : Source s room out out.g[1] ys) :
    ∃ w, ((w.g[0].setWidth 32).toInt = 0 ↔ xs = ys) ∧ ((w.g[0].setWidth 32).toInt < 0 ↔ List.Lex (fun a b => a.toNat < b.toNat) xs ys) ∧
      Behind room out (fun _ => False) w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (e : PathCall.Entry E target pc s out v) => e.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (e : PathCall.Entry E target pc s out v) => e.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (e : PathCall.Entry E target pc s out v) => e.regs.regs 2 (by decide) (by decide)
  have one := fun {v} (e : PathCall.Entry E target pc s out v) => (show Area room v v.regs.gpr[0] xs by rw [a0 e]; exact first.area e)
  have two := fun {v} (e : PathCall.Entry E target pc s out v) => (show Area room v v.regs.gpr[1] ys by rw [a1 e]; exact second.area e)
  have len := fun {v} (e : PathCall.Entry E target pc s out v) => (show xs.length = v.regs.gpr[2].toNat by rw [a2 e]; exact count.symm)
  obtain ⟨v, d, w, enter, gives, regs, _, behind, there⟩ := here.call good det assume listed site fun v e => ⟨xs, ys, one e, two e, len e, long.trans (len e)⟩
  have g : Order d xs ys := gives xs ys (one enter).none (two enter).none (len enter) (long.trans (len enter))
  exact ⟨w, by rw [regs]; exact g.equal, by rw [regs]; exact g.less, behind, there⟩
end

/-- The return. `lr`: x30 holds again what it held at the entry. `post`: what you claim, from the last snapshot. -/
theorem Reached.finish {f : BitVec 64} {fs : List (BitVec 64)} {Done : State → Prop} (good : E.Safe) (det : CodeDet E.code) (ret : Return.RetRow plan E pc)
    (here : Reached plan E scope (f :: fs) s pc out) (lr : out.g[30] = s.regs.gpr[30]) (post : ∀ t, atSnap s out t → Done t) :
    EndedLibrary (f :: fs) none plan E s scope Done := by
  intro low link
  obtain ⟨n, u, way, cursor, snap⟩ := here
  obtain ⟨_, placed⟩ := ret.placed
  obtain ⟨t, run, stop, snap', log⟩ := Recorded.stepReturn (P := scope) (v := out) good det ret.code (by rwa [lr, link]) (lr.trans link) cursor snap placed
  have whole := way.append (.own run log (.nil t))
  exact ⟨_, t, whole, stop, whole.floats, post t snap'⟩

/-- From one entry there is only ONE return, whatever claim the run was found with. So a right theorem refutes every wrong one with the same premises. -/
theorem Mixed.one_return {plan' : AccessPlan} {scope' : BitVec 64 → Prop} {library' : List (BitVec 64)} {n m : Nat} {t u : State} (good : E.Safe)
    (a : Mixed plan E scope library s.regs.SP_EL0 n s t) (b : Mixed plan' E scope' library' s.regs.SP_EL0 m s u) (ta : Home E s t) (ub : Home E s u) : t = u := by
  obtain ⟨_, _, _, p, _, np⟩ := a.first good 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨_, _, _, q, _, nq⟩ := b.first good 0 (OSWitness.Standard.v1QuietK 0 0)
  exact (first_unique (D := Home E s) p q np nq ta ub).1

end CertiFFI.Card.Entry.CallSafety.Claim.Library
end
