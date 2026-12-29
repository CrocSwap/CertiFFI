/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ThroughStep
public import CertiFFI.Card.Entry.CallSafety.NowAssumed

/-! The caller's side of a call through a pointer: from the state before the `BLR` to the state behind it, by the assumption `Target.Holds`; the end of the caller; and `Target.Holds` proved for a
function of the same program that has a proof. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Through
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open OSWitness.Machine
open OSWitness.Linux (LinuxK)
open OSWitness.Standard.SealStep (PathOf)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- What the caller knows of the state behind its `BLR`; `out` is its snapshot just before. As `PathCall.Entry`, without the condition on the page. -/
structure Came (E : Env) (target pc : BitVec 64) (s : State) (out : StateSnap) (v : State) : Prop where
  ready : Landed E target v
  walk : Walks (seeReset s) (seeReset v)
  gpr : v.regs.gpr = out.g.set 30 (pc + 4#64) (by decide)
  sp : v.regs.SP_EL0 = out.sp
  mem : ∀ q, Untagged q → memory v q = out.V q

theorem Came.reg {E : Env} {target pc : BitVec 64} {s : State} {out : StateSnap} {v : State}
    (e : Came E target pc s out v) (r : Nat) (hr : r < 31) (ne : r ≠ 30) : v.regs.gpr[r] = out.g[r] := by
  rw [e.gpr, Vector.getElem_set_ne (h := ne.symm)]

theorem Came.link {E : Env} {target pc : BitVec 64} {s : State} {out : StateSnap} {v : State}
    (e : Came E target pc s out v) : v.regs.gpr[30] = pc + 4#64 := by
  rw [e.gpr, Vector.getElem_set_self]

/-- On a page that is not guarded, the state behind the `BLR` is an ordinary one. -/
theorem Landed.at_ {E : Env} {pc : BitVec 64} {s : State} (h : Landed E pc s) (page : el0FetchGuarded? (seeReset s) pc = some false) : At E pc s := by
  obtain ⟨here, _, w, code, ready, small_, sep, image⟩ := h
  exact ⟨here, w, code, ⟨ready, small_, .inr (by rw [← IsaWitness.Release.Export.IndirectBranch.fetchGuarded_seeReset, here]; exact page), sep, image⟩⟩
/-- No instruction of `g` lies in a code of `fs`. -/
def AllApart (g : Code) (fs : List Code) : Prop := ∀ f ∈ fs,
  (Layout.pc g.pc g.text 0).toNat + 4 * g.text.count ≤ (Layout.pc f.pc f.text 0).toNat ∨ (Layout.pc f.pc f.text 0).toNat + 4 * f.text.count ≤ (Layout.pc g.pc g.text 0).toNat

theorem Mixed.floats {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {targets : List (BitVec 64)} {top : BitVec 64} {n : Nat} {s t : State}
    (h : Mixed plan E scope targets top n s t) : Library.LowFloats s t := by
  induction h with
  | nil => exact fun _ _ _ => rfl
  | own hrun _ _ ih =>
    intro r a b
    have own := congrArg (fun z : BitVec 128 => z.extractLsb' 0 64) (hrun.vec r)
    simp only [BitVec.extractLsb'_extractLsb'_of_le (show 0 + 64 ≤ 128 by decide)] at own
    exact (ih r a b).trans own
  | far _ call _ _ _ low _ ih =>
    intro r a b
    have own := congrArg (fun z : BitVec 128 => z.extractLsb' 0 64) (call.step.vec r)
    simp only [BitVec.extractLsb'_extractLsb'_of_le (show 0 + 64 ≤ 128 by decide)] at own
    exact (ih r a b).trans ((low r a b).trans own)

theorem Mixed.append {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {targets : List (BitVec 64)} {top : BitVec 64} {n m : Nat} {s t u : State}
    (a : Mixed plan E scope targets top n s t)
    (b : Mixed plan E scope targets top m t u) :
    Mixed plan E scope targets top (n + m) s u := by
  induction a with
  | nil => simpa using b
  | own r l _ ih => rw [Nat.add_assoc]; exact .own r l (ih b)
  | far h c p r w f _ ih => rw [Nat.add_assoc]; exact .far h c p r w f (ih b)

private theorem quiet_relax {E : Env} {k : Nat} {s u t : State} (hrun : Run (anyBranch E) k u t) :
    Library.Way (Library.Home E s) k u t := fun main l => by
  obtain ⟨xs, ks, os, p, len, each⟩ := hrun.path main l
  exact ⟨xs, ks, os, p, len, fun st mem d => (each st mem).1 d.1⟩

theorem Mixed.first {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {targets : List (BitVec 64)} {n : Nat} {x s t : State}
    (good : E.Safe) (h : Mixed plan E scope targets x.regs.SP_EL0 n s t) :
    Library.Way (Library.Home E x) n s t := by
  induction h with
  | nil s => exact fun _ k => ⟨[], [k], [], .nil _ _, rfl, fun _ h => by cases h⟩
  | own r _ _ ih => exact Library.Way.append (Library.quiet r) ih
  | far _ call below _ way _ _ ih =>
    exact Library.Way.append (Library.Way.append (quiet_relax call.step) (Library.way_home good below way)) ih

theorem Mixed.one_return {plan plan' : AccessPlan} {E : Env} {scope scope' : BitVec 64 → Prop}
    {targets targets' : List (BitVec 64)} {n m : Nat} {s t u : State} (good : E.Safe)
    (a : Mixed plan E scope targets s.regs.SP_EL0 n s t)
    (b : Mixed plan' E scope' targets' s.regs.SP_EL0 m s u)
    (ta : Library.Home E s t) (ub : Library.Home E s u) : t = u := by
  obtain ⟨_, _, _, p, _, np⟩ := Mixed.first good a 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨_, _, _, q, _, nq⟩ := Mixed.first good b 0 (OSWitness.Standard.v1QuietK 0 0)
  exact (Library.first_unique (D := Library.Home E s) p q np nq ta ub).1

/-- From entry `s`, the caller has reached `pc` with registers and memory given by `out`,
making any indirect calls only to addresses in `targets`. -/
def Reached (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop)
    (targets : List (BitVec 64)) (s : State) (pc : BitVec 64) (out : StateSnap) : Prop :=
  ∃ n u, Mixed plan E scope targets s.regs.SP_EL0 n s u ∧ At E pc u ∧ atSnap s out u

theorem Reached.start {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {targets : List (BitVec 64)} {s : State} {pc : BitVec 64} {out : StateSnap}
    (here : At E pc s) (snap : atSnap s out s) :
    Reached plan E scope targets s pc out :=
  ⟨0, s, .nil s, here, snap⟩

theorem Reached.own {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {targets : List (BitVec 64)} {s : State} {pc next : BitVec 64} {out after : StateSnap} {n : Nat}
    (here : Reached plan E scope targets s pc out)
    (path : RecordedContractN plan E scope n pc next (atSnap s out) (atSnap s after)) :
    Reached plan E scope targets s next after := by
  obtain ⟨m, u, way, cursor, snap⟩ := here
  obtain ⟨v, hrun, there, snap', log⟩ := path u cursor snap
  exact ⟨_, v, Mixed.append way (.own hrun log (.nil v)), there, snap'⟩

/-- What the caller knows of itself at a `BLR Xn` site. -/
structure Site (E : Env) (targets : List (BitVec 64)) (s : State)
    (pc target : BitVec 64) (rn : BitVec 5) (room : Nat) (out : StateSnap) : Prop where
  code : E.code pc (Branch.BLR.encode ⟨rn⟩)
  hrn : rn.toNat < 31
  reg : out.g[rn.toNat] = target
  named : target ∈ targets
  resume : ∃ w, E.code (pc + 4#64) w
  stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room
  below : out.sp.toNat < s.regs.SP_EL0.toNat
  level : out.sp.toNat % 16 = 0

/-- What a target behind a pointer leaves, seen by the caller (counterpart to `LeftAssumed`).
As with `BL`, `x30` is NOT preserved (`j ≠ 30`). -/
structure Left (b : Target) (m : b.Model) (v : State) (out w : StateSnap)
    (xs : Ins b.blocks) (ys : Rows b.arrays) : Prop where
  sp : w.sp = out.sp
  result : b.answer.Holds v w.g (m v xs ys).1 (lengths b.arrays ys)
  saved : ∀ j (hj : j < 31), 19 ≤ j → j ≠ 30 → w.g[j] = out.g[j]
  others : ∀ q,
    (∀ c ∈ PathCall.calleeAreas b.blocks b.arrays b.room v xs ys, c.written = true → ¬ bytes c.start c.size q) →
    w.V q = out.V q
  written : ∃ V : Bytes, (∀ q, Untagged q → w.V q = V q) ∧
    BlocksAfter v V b.blocks xs (m v xs ys).2.1 ∧
    ArraysAfter v V b.arrays ys (m v xs ys).2.2

theorem Target.shape {callerBlocks : List Block} {callerArrays : List ArrayArg}
    {b : Target} (h : b.sound callerBlocks callerArrays = true) :
    (∀ blk ∈ b.blocks, partsSound blk.size 0 blk.parts = true ∧ blk.size ≤ 2^55 ∧ blk.use.reads = true) ∧
    (∀ arr ∈ b.arrays, arr.tied = true) ∧
    b.answer.simple = true := by
  simp only [Target.sound, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, header⟩, blocks⟩, arrays⟩, answer⟩ := h
  have each : b.blocks.all (Block.sound b.blocks) = true := by
    simp only [Works.headerSound, Bool.and_eq_true] at header
    exact header.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨fun blk m => ?_, List.all_eq_true.1 arrays, answer⟩
  have one := List.all_eq_true.1 each blk m
  simp only [Block.sound, Bool.and_eq_true, decide_eq_true_eq] at one
  refine ⟨by simp only [one], ?_, List.all_eq_true.1 blocks blk m⟩
  have : blk.size ≤ 65536 := by simp only [one]
  omega

/-- Step over a `BLR Xn` using a `Target` assumption `b.Holds` (counterpart to `Reached.assumed`). -/
theorem Reached.through {callerBlocks : List Block} {callerArrays : List ArrayArg}
    {b : Target} {m : b.Model} (sound : b.sound callerBlocks callerArrays = true)
    {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {targets : List (BitVec 64)}
    {base pc : BitVec 64} {rn : BitVec 5} {s : State} {out : StateSnap} {fs : List Code}
    (good : E.Safe) (det : CodeDet E.code)
    (assume : b.Holds m base E s fs) (some : b.pointer.address s ≠ 0#64)
    (listed : pc ∈ b.sites.map fun d => base + BitVec.ofNat 64 d)
    (site : Site E targets s pc (b.pointer.address s) rn b.room out)
    (xs : Ins b.blocks) (ys : Rows b.arrays)
    (given : ∀ v, Came E (b.pointer.address s) pc s out v →
      PathCall.Supplied b.blocks b.arrays b.inputs [] b.allowed (fun _ _ _ => b.room) E v xs ys)
    (here : Reached plan E scope targets s pc out) :
    ∃ v w, Came E (b.pointer.address s) pc s out v ∧
      Left b m v out w xs ys ∧
      Reached plan E scope targets s (pc + 4#64) w ∧ b.Used m base E s := by
  obtain ⟨shape, rows, _⟩ := Target.shape sound
  obtain ⟨targetCode, _, behaves⟩ := assume some
  obtain ⟨before, u, way, cursor, snap⟩ := here
  obtain ⟨v, calls, walk_, gpr_, sp_, mem_⟩ := stepBlr good det site.code targetCode site.hrn site.reg cursor snap
  have enter : Came E (b.pointer.address s) pc s out v := ⟨calls.there, walk_, gpr_, sp_, mem_⟩
  have hlink : v.regs.gpr[30] = pc + 4#64 := enter.link
  have hsupplied : Supplied E (b.pointer.address s) b.room v :=
    ⟨enter.ready, hlink ▸ site.resume, enter.sp ▸ site.stack.carry enter.walk, enter.sp ▸ site.level⟩
  have hgiven := given v enter
  have howes : (b.contract m).Owes b.room E v :=
    ⟨hgiven.numbers, xs, ys, hgiven.structs, hgiven.rows, hgiven.permitted, hgiven.apart⟩
  have henters : Enters E s pc (b.pointer.address s) v :=
    ⟨before, u, Mixed.first good way, cursor, calls, walk_⟩
  obtain ⟨n, d, ret, wayD, back⟩ := behaves pc listed v henters hsupplied howes
  obtain ⟨hres, hblocks, harrays⟩ := back.gives E xs ys hgiven.structs hgiven.rows hgiven.permitted
  classical
  let w : StateSnap := ⟨d.regs.gpr, out.sp, none, fun q => if Untagged q then memory d q else out.V q⟩
  have plain : ∀ q, Untagged q → w.V q = memory d q := fun q h => ite_eq_left h
  have way' : Mixed plan E scope targets s.regs.SP_EL0 (1 + n + 0) u d :=
    .far site.named calls (enter.sp ▸ site.below) ret wayD back.float (.nil d)
  refine ⟨v, w, enter, ⟨rfl, hres, ?_, ?_, memory d, plain, hblocks, harrays⟩,
    ⟨_, d, Mixed.append way way', hlink ▸ back.ready,
    ⟨enter.walk.trans back.walk, rfl, back.sp.trans enter.sp, trivial, fun q h => (plain q h).symm⟩⟩, some, pc, listed, v, henters, hsupplied, howes⟩
  · intro j hj ge ne
    exact (back.saved j hj ge ne).trans (enter.reg j hj ne)
  · intro q far
    by_cases hq : Untagged q
    · refine (plain q hq).trans ((back.same q hq ?_ ?_).trans (enter.mem q hq))
      · rintro ⟨E', xs', ys', c, r, _, area, hmem, hwr, hbytes⟩
        obtain rfl := ins_one b.blocks (fun blk m => (shape blk m).2.2) hgiven.structs c
        obtain rfl := rows_one b.arrays rows hgiven.rows r
        exact far area (List.mem_cons_of_mem _ hmem) hwr hbytes
      · intro hlent
        have : bytes (below v b.room) b.room q := hlent
        exact far _ List.mem_cons_self rfl this
    · exact ite_eq_right hq

/-- Return from a caller with indirect calls (`Reached`), producing `Ended`. -/
theorem Reached.finish {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {targets : List (BitVec 64)} {s : State} {pc : BitVec 64} {out : StateSnap}
    {Done : State → Prop}
    (good : E.Safe) (det : CodeDet E.code) (ret : Return.RetRow plan E pc)
    (here : Reached plan E scope targets s pc out)
    (lr : out.g[30] = s.regs.gpr[30]) (post : ∀ t, atSnap s out t → Done t) :
    Ended targets plan E s scope Done := by
  intro low link
  obtain ⟨n, u, way, cursor, snap⟩ := here
  obtain ⟨_, placed⟩ := ret.placed
  obtain ⟨t, hrun, stop, snap', log⟩ :=
    Recorded.stepReturn (P := scope) (v := out) good det ret.code (by rwa [lr, link]) (lr.trans link) cursor snap placed
  have whole := Mixed.append way (.own hrun log (.nil t))
  exact ⟨_, t, whole, stop, Mixed.floats whole, post t snap'⟩

/-! ## 5. Discharging `Target.Holds` with a proved function `g` in the same program -/

private theorem path_det {main : Nat} {k l1 l2 : LinuxK} {s t1 t2 : State}
    {xs ys : List RunStep} {ks1 ks2 : List LinuxK} {os1 os2}
    (p : PathOf (cycleEdge main) k s xs ks1 os1 l1 t1)
    (q : PathOf (cycleEdge main) k s ys ks2 os2 l2 t2)
    (hlen : xs.length = ys.length) : t1 = t2 := by
  induction p generalizing ys ks2 os2 l2 with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ _ => simp at hlen
  | cons pre e _ ih =>
    cases q with
    | nil => simp at hlen
    | cons pre' e' tail =>
      cases Library.step_unique e e' (pre.trans pre'.symm)
      cases e.2.2.2.2.1
      cases e'.2.2.2.2.1
      exact ih tail (by simpa using hlen)

private theorem allToOnly {E : Env} {fs : List Code} {next : BitVec 64} {v : State} :
    {bs : List Block} → {x : Ins bs} → All E v bs x → All (only E fs next) v bs x
  | [], _, _ => trivial
  | b :: _, x, h => by
    refine ⟨?_, allToOnly h.2⟩
    have one := h.1
    revert one
    cases OrNull.option b.null x.1 with
    | none => exact id
    | some y => exact fun g => ⟨g.some, g.low, g.aligned, g.read,
        fun w => ⟨(g.write w).toNormal, (g.write w).byte, (g.write w).inW⟩⟩

private theorem supplyToOnly {E : Env} {fs : List Code} {next : BitVec 64} {v : State} :
    {arrs : List ArrayArg} → {y : Rows arrs} → Supply E v arrs y → Supply (only E fs next) v arrs y
  | [], _, _ => trivial
  | _ :: _, _, h => by
    refine ⟨?_, supplyToOnly h.2⟩
    exact ⟨h.1.count, h.1.low, h.1.aligned, h.1.read, fun w =>
      ⟨(h.1.write w).toNormal, (h.1.write w).byte, (h.1.write w).inW⟩⟩

private theorem stackGiven_of_supplied {E : Env} {target : BitVec 64} {room : Nat} {v : State}
    (sup : Supplied E target room v) (hsmall : room ≤ 2^55) :
    StackGiven room E v := by
  have hlow := sup.stack.low
  have hroom : room ≤ v.regs.SP_EL0.toNat := by
    refine Decidable.byContradiction fun hlt => ?_
    have h1 : v.regs.SP_EL0.toNat < room := Nat.lt_of_not_le hlt
    have hsub : (v.regs.SP_EL0 - BitVec.ofNat 64 room).toNat = 2^64 + v.regs.SP_EL0.toNat - room := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : room % 2^64 = room := Nat.mod_eq_of_lt (by omega)
      rw [this]
      have : v.regs.SP_EL0.toNat < 2^64 := v.regs.SP_EL0.isLt
      omega
    omega
  have hvlow : v.regs.SP_EL0.toNat ≤ 2^55 := by
    have hsub : (v.regs.SP_EL0 - BitVec.ofNat 64 room).toNat = v.regs.SP_EL0.toNat - room := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : room % 2^64 = room := Nat.mod_eq_of_lt (by omega)
      rw [this]
      have : v.regs.SP_EL0.toNat < 2^64 := v.regs.SP_EL0.isLt
      omega
    omega
  exact ⟨sup.stack, hroom, hvlow, sup.aligned⟩

private theorem bytes_below_mono {v : State} {n room : Nat} {q : BitVec 64}
    (hle : n ≤ room) (_hroom : room ≤ v.regs.SP_EL0.toNat) (_hlow : v.regs.SP_EL0.toNat ≤ 2^55)
    (hq : bytes (below v n) n q) : bytes (below v room) room q := by
  obtain ⟨i, hi, rfl⟩ := hq
  refine ⟨(room - n) + i, by omega, ?_⟩
  unfold below
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have : v.regs.SP_EL0.toNat < 2^64 := v.regs.SP_EL0.isLt
  omega

private theorem apartAll_shrink_stack {v : State} {n room : Nat} {rest : List Area}
    (hle : n ≤ room) (hroom : room ≤ v.regs.SP_EL0.toNat) (hlow : v.regs.SP_EL0.toNat ≤ 2^55)
    (h : ApartAll [] (⟨true, below v room, room⟩ :: rest)) :
    ApartAll [] (⟨true, below v n, n⟩ :: rest) := by
  refine CertiFFI.Card.Entry.CallSafety.PathCall.calleeApart id h (fun i hi => ⟨hi, ?_⟩)
    (fun i j _ _ hlt heq => absurd heq (Nat.ne_of_lt hlt))
  cases i with
  | zero => exact ⟨id, fun _ hq => bytes_below_mono hle hroom hlow hq⟩
  | succ i => exact ⟨id, fun _ hq => hq⟩

/-- A proved function `g` in the same program discharges `b.Holds` WITHOUT any assumption.
Works for any `kept ≤ 19`, any `free18`, and either `g_steps = some k` or `g_steps = none`. -/
theorem Target.ofWorks {callerBlocks : List Block} {callerArrays : List ArrayArg}
    {b : Target} {m : b.Model} (sound : b.sound callerBlocks callerArrays = true)
    {plan : AccessPlan} {E : Env} {base : BitVec 64} {s : State} {fs : List Code}
    {g : Code} {greaches : List Code} {free18 : Bool} {kept : Nat}
    {g_stack : State → Ins b.blocks → Rows b.arrays → Nat}
    {g_steps : Option (State → Ins b.blocks → Rows b.arrays → Nat)}
    (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (g :: greaches))
    (live : 0 < g.text.count)
    (hkept : kept ≤ 19)
    (hroomSmall : b.room ≤ 2^55)
    (hroomAlign : b.room % 16 = 0)
    (hptr : b.pointer.address s = Layout.pc g.pc g.text 0)
    (hdisj : AllApart g fs)
    (hback : ∀ c ∈ g :: greaches, ∀ pc ∈ b.sites.map (fun d => base + BitVec.ofNat 64 d),
      c.returnsTo (pc + 4#64) = true)
    (hunguarded : el0FetchGuarded? (seeReset s) (Layout.pc g.pc g.text 0) = some false)
    (hbound : ∀ E' v xs ys,
      (∀ w ∈ b.inputs, w.ok v.regs.gpr) → All E' v b.blocks xs → Supply E' v b.arrays ys → b.allowed v xs ys →
      g_stack v xs ys ≤ b.room ∧ g_stack v xs ys % 16 = 0)
    (hworks : Works g greaches b.blocks b.arrays b.inputs [] free18 kept b.answer []
      b.allowed g_stack g_steps m) :
    b.Holds m base E s fs := by
  obtain ⟨shape, rows, _⟩ := Target.shape sound
  have hcode0 : E.code (Layout.pc g.pc g.text 0) (g.text.words 0) :=
    (loaded_mem (g :: greaches) loaded g (List.mem_cons_self ..)).code 0 live
  refine fun _ => ⟨⟨g.text.words 0, hptr ▸ hcode0⟩, ?_, ?_⟩
  · intro f hf
    rw [hptr]
    rcases hdisj f hf with h1 | h2
    · left; omega
    · right; exact h2
  · intro pc hpc v henters hsup howes
    rw [hptr] at henters hsup
    obtain ⟨k0, u0, _, atU0, callsU0, walks0⟩ := henters
    have ready : At E (Layout.pc g.pc g.text 0) v := hsup.ready.at_ (walks0.unguarded hunguarded)
    have hlink : v.regs.gpr[30] = pc + 4#64 := by rw [callsU0.link, atU0.1]
    let next := pc + 4#64
    obtain ⟨wNext, hNext⟩ := hlink ▸ hsup.back
    have hbackPc : ∀ c ∈ g :: greaches, c.returnsTo next = true := fun c hc => hback c hc pc hpc
    let E' := only E (g :: greaches) next
    have hSafe' : E'.Safe := only_safe good hbackPc
    have hDet' : CodeDet E'.code := only_det det
    have hLoad' : Loaded plan E' (g :: greaches) := only_loaded loaded
    have hAt' : At E' (Layout.pc g.pc g.text 0) v := only_at live ready
    obtain ⟨hinputs, xs, ys, hall, hsupply, hmay, hapart⟩ := howes
    have hsgRoom : StackGiven b.room E v := stackGiven_of_supplied hsup hroomSmall
    have ⟨hnLe, hnMod⟩ := hbound E' v xs ys hinputs (allToOnly hall) (supplyToOnly hsupply) hmay
    have hsgN : g_stack v xs ys ≠ 0 → StackGiven (g_stack v xs ys) E' v := fun _ =>
      have hsgRoom' : StackGiven b.room E' v :=
        ⟨only_budget hsgRoom.bytes, hsgRoom.room, hsgRoom.low, hsgRoom.aligned⟩
      StackGiven.less hsgRoom' hnLe hnMod hroomAlign
    have hapart' := apartAll_shrink_stack hnLe hsgRoom.room hsgRoom.low hapart
    have hended := hworks plan E' v hLoad' hSafe' hDet' hAt' hinputs xs (allToOnly hall) ys (supplyToOnly hsupply) hmay hsgN hapart'
    let n := g_stack v xs ys
    let all := (⟨true, below v n, n⟩ : Area) :: (areas v b.blocks xs ++ arrayAreas v b.arrays ys)
    have hlowNext : next.toNat < 2^55 := by have := good.low next wNext hNext; omega
    let Post : State → Prop := fun t =>
      ∃ g' V, atState v g' v.regs.SP_EL0 none V t ∧ KeptAbi free18 kept v g' ∧
        b.answer.Holds v g' (m v xs ys).1 (lengths b.arrays ys) ∧
        (∀ w ∈ ([] : List RegBits), w.ok g') ∧
        OthersUnchanged v all V ∧
        BlocksAfter v V b.blocks xs (m v xs ys).2.1 ∧
        ArraysAfter v V b.arrays ys (m v xs ys).2.2
    -- Extract the concrete step count, `Recorded E'`, and `ComesBack` from `hended`
    have hcb : ∃ steps_n t, Recorded plan E' (InAreas all) steps_n v t ∧ Run E steps_n v t ∧ At E next t ∧ Post t := by
      cases hst : g_steps with
      | some kfn =>
        rw [hst] at hended
        have hret : Returns plan E' v (InAreas all) (kfn v xs ys) Post := hended
        obtain ⟨t1, hrun1, hlog1, _, _⟩ := hret hlowNext hlink
        obtain ⟨t2, hrun2, hat2, hpost2, _⟩ :=
          comesBack good det loaded live hbackPc hNext ready hlink hret
        have heq : t1 = t2 := by
          obtain ⟨xs1, _, _, p1, l1, _⟩ := hrun1.path 0 (OSWitness.Standard.v1QuietK 0 0)
          obtain ⟨xs2, _, _, p2, l2, _⟩ := hrun2.path 0 (OSWitness.Standard.v1QuietK 0 0)
          exact path_det p1 p2 (l1.trans l2.symm)
        subst heq
        exact ⟨kfn v xs ys, t1, hlog1, hrun2, hat2, hpost2⟩
      | none =>
        rw [hst] at hended
        have hstop : Stops plan E' v (InAreas all) Post := hended
        obtain ⟨steps_n, t1, hrun1, hlog1, hpc1, hpost1⟩ := hstop hlowNext hlink
        have hret : Returns plan E' v (InAreas all) steps_n Post :=
          fun _ _ => ⟨t1, hrun1, hlog1, hpc1, hpost1⟩
        obtain ⟨t2, hrun2, hat2, hpost2, _⟩ :=
          comesBack good det loaded live hbackPc hNext ready hlink hret
        have heq : t1 = t2 := by
          obtain ⟨xs1, _, _, p1, l1, _⟩ := hrun1.path 0 (OSWitness.Standard.v1QuietK 0 0)
          obtain ⟨xs2, _, _, p2, l2, _⟩ := hrun2.path 0 (OSWitness.Standard.v1QuietK 0 0)
          exact path_det p1 p2 (l1.trans l2.symm)
        subst heq
        exact ⟨steps_n, t1, hlog1, hrun2, hat2, hpost2⟩
    obtain ⟨steps_n, t, hlog', hrun, hatNext, g', V, hatSt, hkeptAbi, hans, _, hothers, hblocks, harrays⟩ := hcb
    have hway : Library.Way (Library.Until E v) steps_n v t := by
      intro main k
      obtain ⟨xs_p, ks_p, os_p, path_p, len_p, each_p⟩ := hlog'.visits main k
      refine ⟨xs_p, ks_p, os_p, path_p, len_p, fun st hmem hbad => ?_⟩
      obtain ⟨hw, _, op, m, _, hret_st⟩ := each_p st hmem
      rcases hbad with ⟨hretPc, _⟩ | ⟨_, hnocode⟩
      · exact hw.1 (hretPc.trans hlink)
      · exact hnocode ⟨op.encode, hret_st.code.1⟩
    refine ⟨steps_n, t, ⟨hatNext.1.trans hlink.symm, hatSt.2.2.1⟩, hway,
      ⟨hlink ▸ hatNext, hrun.walk, hatSt.2.2.1, ?_, ?_, ?_, ?_⟩⟩
    · intro j hj ge ne
      rw [hatSt.2.1]
      cases hfree : free18 with
      | false =>
        rw [hfree] at hkeptAbi
        exact hkeptAbi j hj (by omega)
      | true =>
        rw [hfree] at hkeptAbi
        exact hkeptAbi j hj (by omega) (by omega)
    · intro r hlo hhi
      have own := congrArg (fun z : BitVec 128 => z.extractLsb' 0 64) (hrun.vec r)
      simp only [BitVec.extractLsb'_extractLsb'_of_le (show 0 + 64 ≤ 128 by decide)] at own
      exact own
    · intro q hq hnochg hnostk
      have hmemT : memory t q = V q := hatSt.2.2.2.2 q hq
      have hmemV : V q = memory v q := hothers q fun a ha hwr hbq => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hnostk (bytes_below_mono hnLe hsgRoom.room hsgRoom.low hbq)
        · exact hnochg ⟨E, xs, ys, hall, hsupply, hmay, a, ha', hwr, hbq⟩
      exact hmemT.trans hmemV
    · intro E'' xs' ys' hall' hsupply' _
      obtain rfl := ins_one b.blocks (fun blk m => (shape blk m).2.2) hall hall'
      obtain rfl := rows_one b.arrays rows hsupply hsupply'
      have hpos : ∀ arr ∈ b.arrays, 0 < arr.size := fun arr m => by
        have := rows arr m
        simp only [ArrayArg.tied, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.1
      refine ⟨hatSt.2.1 ▸ hans, ?_, ?_⟩
      · exact BlocksAfter.onAreas b.blocks xs _ (fun blk m => (shape blk m).1)
          (fun a m _ q hq => hatSt.2.2.2.2 q (areas_low b.blocks xs hall a m q hq)) hblocks
      · exact ArraysAfter.onAreas b.arrays ys _ hpos
          (fun a m _ q hq => hatSt.2.2.2.2 q (arrayAreas_low b.arrays ys hsupply a m q hq)) harrays

end CertiFFI.Card.Entry.CallSafety.Claim.Through
end
