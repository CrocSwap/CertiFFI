/- SPDX-License-Identifier: Apache-2.0 -/
/-
This regression file has no module header, and nothing imports it. Like `PageOneInterrupted.lean` it
imports two program folders: `CertiFFI/Programs/CallerDemo`, whose function `pick` calls `scale`, and
`CertiFFI/Programs/Signer`.
The example here runs on the signer's kernel record, machine and memory image, not on ones of its own.
The 14 instructions of `pick` and `scale` and the kernel's return instruction are added to that memory.
The signer has no such functions, and the file states nothing about the signer.

What it checks: the premises of the generated theorem `Demo.pick.interrupted` can hold together. They
hold in one state of that machine, for the call `pick 7 100`. For every number n there is an execution in
which the call is interrupted n times inside `scale`, each time before the second instruction of `scale`,
and returns 126. There is no interrupt handler: the kernel only enters and returns.
The example is about our model. It does not show that a real call meets the premises.
-/
import CertiFFI.Programs.CallerDemo.Function.Gen.Interrupted
import CertiFFI.Programs.CallerDemo.Function.Run
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Place
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Theorem
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Theorem

noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn (Returned)
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open CertiFFI.Card.Interrupt.Replay (CleanSpan)
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness (entry)
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.Std.MemModel IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CtSign (Open)
open CtSign.Inside (Return)
open HandlerRun (placePC)
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

abbrev img : CertiFFI.Programs.CallerDemo.Function.Image := CertiFFI.Programs.CallerDemo.Function.image
abbrev plan : AccessPlan := CertiFFI.Programs.CallerDemo.Function.Demo.pick.jointPlan
abbrev Known (z : StateSnap) : Prop := CertiFFI.Programs.CallerDemo.Function.Demo.pick.Mid img sC z
variable {s x u t : State} {n : Nat}

theorem place : CertiFFI.Programs.CallerDemo.Function.Demo.scale.site img 1 = placePC := by decide +kernel
theorem entryPC : CertiFFI.Programs.CallerDemo.Function.Demo.pick.site img 0 = pcC := by decide +kernel
theorem grant : CalleeFrame.ByteBudget env sC (CertiFFI.Programs.CallerDemo.Function.Demo.pick.bottom sC) CertiFFI.Programs.CallerDemo.Function.Demo.pick.abi.frame := by
  change CalleeFrame.ByteBudget env sC (sC.regs.SP_EL0 - BitVec.ofNat 64 32) 32
  rw [sC_bottom]; exact budget
theorem dataDeclared : ∀ v, CertiFFI.Programs.CallerDemo.Function.Demo.pick.stackScope sC v → Declared v := by
  intro v h
  change KitMem.InFootX (sC.regs.SP_EL0 - BitVec.ofNat 64 32) 32 v at h
  rw [sC_bottom] at h; exact .inr h
theorem x0 : sC.regs.gpr[0] = 7#64 := by
  have h : (Vector.ofFn callX)[0] = callX ⟨0, by decide⟩ := Vector.getElem_ofFn _
  have g : sC.regs.gpr = Vector.ofFn callX := by rw [sC_regs]; exact s0_gpr
  simp only [g]; exact h
theorem x1 : sC.regs.gpr[1] = 100#64 := by
  have h : (Vector.ofFn callX)[1] = callX ⟨1, by decide⟩ := Vector.getElem_ofFn _
  have g : sC.regs.gpr = Vector.ofFn callX := by rw [sC_regs]; exact s0_gpr
  simp only [g]; exact h
theorem startPick : Region.At env (CertiFFI.Programs.CallerDemo.Function.Demo.pick.site img 0) sC := by rw [entryPC]; exact atStart

theorem linked : CertiFFI.Programs.CallerDemo.Function.Demo.pick.Linked CertiFFI.Programs.CallerDemo.Function.image CertiFFI.Programs.CallerDemo.Function.Demo.pick.jointPlan env := by
  refine CertiFFI.Programs.CallerDemo.Function.Demo.pick.linked ?_ ?_
  · have h : ∀ i : Fin 11, CertiFFI.Programs.CallerDemo.Function.Demo.pick.site CertiFFI.Programs.CallerDemo.Function.image i.val = pcC + BitVec.ofNat 64 (4 * i.val) ∧
        CertiFFI.Programs.CallerDemo.Function.Demo.pick.listing.words i.val = wordsC.getD i.val 0 := by decide +kernel
    intro i hi
    have hi' : i < 11 := hi
    exact ⟨⟨i, by omega⟩, by change i ≠ 11; omega, (h ⟨i, hi'⟩).1, (h ⟨i, hi'⟩).2⟩
  · have h : ∀ i : Fin 3, CertiFFI.Programs.CallerDemo.Function.Demo.scale.site CertiFFI.Programs.CallerDemo.Function.image i.val = pcC + BitVec.ofNat 64 (4*(12 + i.val)) ∧
        CertiFFI.Programs.CallerDemo.Function.Demo.scale.listing.words i.val = wordsC.getD (12 + i.val) 0 := by decide +kernel
    intro i hi
    have hi' : i < 3 := hi
    exact ⟨⟨12 + i, by omega⟩, by change 12 + i ≠ 11; omega, (h ⟨i, hi'⟩).1, (h ⟨i, hi'⟩).2⟩

/-! ## The run in two parts -/
theorem inside : ∃ x z, Run env 7 sC x ∧ Recorded plan env (CertiFFI.Programs.CallerDemo.Function.Demo.pick.stackScope sC) 7 sC x ∧
    Region.At env placePC x ∧ atSnap sC z x ∧ Known z := by
  rw [← place]
  exact CertiFFI.Programs.CallerDemo.Function.Demo.pick.front linked safe det startPick grant CertiFFI.Programs.CallerDemo.Function.Demo.pick.inImage
    (by rw [x0, x1]; decide +kernel)
theorem home (at_ : Region.At env placePC u) (snap : ∃ z, Known z ∧ atSnap sC z u) :
    ∃ w, Run env 7 u w ∧ Recorded plan env (CertiFFI.Programs.CallerDemo.Function.Demo.pick.stackScope sC) 7 u w ∧ w.regs._PC = entry := by
  obtain ⟨z, k, a⟩ := snap
  exact CertiFFI.Programs.CallerDemo.Function.Demo.pick.back linked safe det grant retLow link (by rw [place]; exact at_) a k

/-- Every instruction of a recorded part may be interrupted and tried again. -/
theorem supplied (log : Recorded plan env (CertiFFI.Programs.CallerDemo.Function.Demo.pick.stackScope sC) n s u)
    (zero : s.regs.PSTATE.BTYPE = 0#2) :
    ∃ xs ks os, PathOf (cycleEdge record.main) kernel s xs ks os kernel u ∧ xs.length = n ∧
      (∀ p ∈ xs, Within env p) ∧
      Supported Declared (entryConfig record Declared (MachineProfile sC)) kernel xs := by
  obtain ⟨xs, ks, os, path, len, each⟩ := (log.widen dataDeclared).visits record.main kernel
  have inn : ∀ p ∈ xs, Within env p := fun p hp => (each p hp).1
  refine ⟨xs, ks, os, path, len, inn, fun p hp => ?_⟩
  have edge := edgeOfMem path p hp
  obtain ⟨_, _, op, d, row, seen⟩ := each p hp
  have low := safe.low _ _ seen.code
  have ref : Reference Declared p op.encode :=
    Reference.ofReady seen.cursor.ready edge low (codeDeclared _ _ seen.code)
  have clean : CleanSpan p p.pre.regs._PC 4 := fun i hi =>
    ((inn p hp).2.2.1 _ (ref.byteLow hi) (safe.clear _ _ seen.code i hi)).symm
  obtain ⟨plain, nr, site⟩ :=
    (RetryPlan.both CertiFFI.Programs.CallerDemo.Function.Demo.pick.retries CertiFFI.Programs.CallerDemo.Function.Demo.scale.retries) _ _ _ row seen
  have ev : OpenEvidence Declared p op.encode := .ofReady ref seen.cursor.ready clean seen.cursor.bt nr plain
  have res : FullResidue sC Declared p op.encode := by
    refine .inl (.inl ?_)
    rcases site with branch | other
    · exact branch.residue
    · exact SiteProof.residue other
  have bt := clearBefore path trivial zero inn p hp
  exact supplyOfForm (liveForm (tid := record.tidOf record.main) ⟨ev, bt⟩ res entryC.core.facts)

/-- The last step clears `BTYPE`. -/
theorem zeroEnd {k l : LinuxK} {xs : List RunStep} {ks os}
    (path : PathOf (cycleEdge n) k s xs ks os l u) (each : ∀ p ∈ xs, Within env p)
    (zero : s.regs.PSTATE.BTYPE = 0#2) : u.regs.PSTATE.BTYPE = 0#2 := by
  induction path with
  | nil => exact zero
  | cons _ _ _ ih =>
    obtain ⟨_,_,_,_,_,clear⟩ := each _ List.mem_cons_self
    exact ih (fun r hr => each r (List.mem_cons_of_mem _ hr)) (clear trivial)

/-! ## What holds each time the call goes on inside `scale` -/
structure Here (x u : State) : Prop where
  config : entryConfig record Declared (MachineProfile sC) kernel u
  same : CertiFFI.Card.Interrupt.Entry.Same Declared kernel x kernel u
  el : u.regs.PSTATE.EL = 0#2
  btype : u.regs.PSTATE.BTYPE = 0#2
  at_ : Region.At env placePC u
  snap : ∃ z, Known z ∧ atSnap sC z u
  «open» : Open u

theorem Here.profile (h : Here x u) : MachineProfile sC u := by
  have c := h.config
  unfold entryConfig EntryY.Config at c
  rw [ite_eq_left h.el] at c
  exact c.1.2

theorem snapAgain {z : StateSnap} (h : Returned s t) (el : s.regs.PSTATE.EL = 0#2)
    (elt : t.regs.PSTATE.EL = 0#2) (a : atSnap sC z s) : atSnap sC z t := by
  have H : Returned (seeReset s) (seeReset t) := h.reset
  obtain ⟨walks, g, p, fl, bytes⟩ := a
  have u := h.user
  have gpr : t.regs.gpr = s.regs.gpr := by
    apply Vector.ext
    intro j hj
    exact congrFun (congrArg (fun q : OSWitness.Machine.UserRegs => q.gpr) u) ⟨j, hj⟩
  have sp : t.regs.SP_EL0 = s.regs.SP_EL0 := congrArg (fun q : OSWitness.Machine.UserRegs => q.sp) u
  have get {α : Type} (f : OSWitness.Machine.UserRegs → α) :
      f (OSWitness.Machine.userRegs t) = f (OSWitness.Machine.userRegs s) := congrArg f u
  have en := get (·.n)
  have ez := get (·.z)
  have ec := get (·.c)
  have ev := get (·.v)
  simp only [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, el, elt,
    beq_self_eq_true, ite_true] at en ez ec ev
  refine ⟨.snoc walks (CtSign.Inside.Returned.hop h), gpr.trans g, sp.trans p, ?_, ?_⟩
  · unfold flagsMatch at fl ⊢
    rw [en, ez, ec, ev]; exact fl
  · intro q hq
    refine Eq.trans ?_ (bytes q hq)
    simp only [el0ReadByte?, H.cfg, H.memo, H.mem]

theorem Here.again (h : Here x u) (b : Return u t) : Here x t := by
  have side := b.back.side
  have elt := b.back.el.trans h.el
  have bt : t.regs.PSTATE.BTYPE = 0#2 :=
    (CertiFFI.Programs.Signer.Function.Card.LessThanBit.el0_regs_of_userSide h.el elt
      (congrArg (·.regs) side)).2.2.trans h.btype
  obtain ⟨v, q, a⟩ := h.snap
  refine ⟨b.back.config h.el h.config, ⟨h.same.regs.trans b.back.user.symm, fun w hw => ?_⟩, elt, bt,
    CtSign.Inside.Returned.at_ b.back h.at_ h.el b.idle bt (b.back.profile h.profile),
    ⟨v, q, snapAgain b.back h.el elt a⟩,
    ⟨b.unmasked, (congrArg UserSide.map side).trans h.open.map, fun i hi =>
      (congrFun (congrArg UserSide.mem side) _).trans (h.open.zero i hi)⟩⟩
  refine (h.same.bytes w hw).trans ?_
  change (userMem u w <|> OSWitness.Linux.space.stored kernel w) =
    (userMem t w <|> OSWitness.Linux.space.stored kernel w)
  rw [show userMem t = userMem u from congrArg UserSide.mem side]

theorem Here.one (D : DeploymentConstraints record.os) (h : Here x u) (b : Return u t) :
    ∃ e, Round record D Declared (entryControls (MachineProfile sC)) (Here x) kernel u t
      (arrival u) (handled u t) e := by
  have again := h.again b
  obtain ⟨eq, w, mem, cur⟩ := h.at_
  have clean : NoResidual.AtFetch u := by
    rw [← eq] at cur; exact _root_.CertiFFI.Programs.Signer.Function.Card.CTKernel.SystemFetch.atFetch cur
  exact filled D h.config h.el h.btype h.open.unmasked (by rw [eq]; exact cur.ready.aligned)
    (by rw [eq]; exact codeDeclared _ _ mem) clean h.open.map h.open.zero b.back.side b.keys again.config again.el
    b.resume again

/-! ## The states along the run -/
section States
variable {M : RealSys} {k l : LinuxK} {ks : List LinuxK} {xs ys : List RunStep}
  {ls ms : List (Option CycleObs × OSWitness.Standard.V1ProcessFrame.Source)}

/-- The kernel state after every step that comes back from the kernel is `k`. -/
def Back (k : LinuxK) (ks : List LinuxK)
    (ls : List (Option CycleObs × OSWitness.Standard.V1ProcessFrame.Source)) : Prop :=
  ∀ i o e, ls[i]? = some o → o.2 = .entry e → ks[i+1]? = some k

theorem lastPost (path : RealPath M k s xs ks ls l u) :
    ∀ m, xs.length = m + 1 → ∃ st, xs[m]? = some st ∧ st.post = u := by
  induction path with
  | nil => intro m h; simp at h
  | @cons _ _ _ _ _ st _ rest _ _ _ _ tail ih =>
    intro m h
    cases m with
    | zero =>
      have e : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst e
      cases tail
      exact ⟨st, rfl, rfl⟩
    | succ m =>
      obtain ⟨p, at_, eq⟩ := ih m (by simpa using h)
      exact ⟨p, by simpa using at_, eq⟩

theorem headState (path : RealPath M k s xs ks ls l u) : ks[0]? = some k := by
  cases path <;> rfl

theorem Back.users (all : ∀ o ∈ ls, o.2 = .user) : Back k ks ls := by
  intro i o e at_ eq
  rw [all o (List.mem_of_getElem? at_)] at eq; cases eq

theorem Back.append {q : LinuxK} {qs : List LinuxK} (a : RealPath M k s xs ks ls l t)
    (all : ∀ o ∈ ls, o.2 = .user) (b : RealPath M l t ys qs ms q u) (back : Back q qs ms) :
    ∃ ps, RealPath M k s (xs ++ ys) ps (ls ++ ms) q u ∧ Back q ps (ls ++ ms) := by
  induction a with
  | nil => exact ⟨_, b, back⟩
  | cons eq step _ ih =>
    obtain ⟨ps, rest, h⟩ := ih (fun o m => all o (List.mem_cons_of_mem _ m)) b
    refine ⟨_, .cons eq step rest, ?_⟩
    intro i o e at_ src
    cases i with
    | zero =>
      have w : _ = o := Option.some.inj at_
      rw [← w, all _ List.mem_cons_self] at src; cases src
    | succ i => exact h i o e at_ src

theorem Back.rounds {D : DeploymentConstraints record.os} {P : VA → Prop} {controls Ready : State → Prop}
    {steps : List (RunStep × OSWitness.Standard.V1ProcessFrame.Source)} {qs : List LinuxK}
    (h : Rounds record D P controls Ready k n s steps t)
    (edges : ∀ a ∈ steps, M.step k a.1 (none,a.2) k)
    (b : RealPath M k t ys qs ms k u) (all : ∀ o ∈ ms, o.2 = .user) :
    ∃ ps, RealPath M k s (steps.map (·.1) ++ ys) ps (steps.map (fun a => (none,a.2)) ++ ms) k u ∧
      Back k ps (steps.map (fun a => ((none : Option CycleObs),a.2)) ++ ms) := by
  induction h with
  | done => exact ⟨_, b, Back.users all⟩
  | @round _ _ _ _ arrive taken _ _ one _ ih =>
    obtain ⟨ps, rest, h⟩ := ih (fun a m => edges a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) b
    have e1 := edges _ List.mem_cons_self
    have e2 := edges _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨_, .cons one.start e1 (.cons one.next e2 (one.stop.symm ▸ rest)), ?_⟩
    intro i o e at_ src
    match i with
    | 0 =>
      have w : _ = o := Option.some.inj at_
      rw [← w] at src; cases src
    | 1 => exact headState rest
    | i + 2 => exact h i o e at_ src
end States

/-- `pick 7 100` is interrupted `n` times inside `scale`, for every `n`, on one model machine that meets
`Physical`, and returns 126 each time. `x` is the state after seven instructions, at the second
instruction of `scale`: the seventh step of the run ends in `x`, and the interrupts come next. After each
of them the kernel returns to the state `t`, at the same instruction, with the same user registers and
declared memory as `x`. The kernel's own record is then the same as at the start. The value comes from the
generated theorem. This holds for every deployment `D` and chip memory setting `C`.
Artificial: 56 bytes of code (`pick` and `scale`) and the kernel's return instruction are added to the
signer's memory; that instruction is fetched from a page of the signer's image. There is no interrupt
handler. All `n` interruptions are the same: the kernel does nothing and returns to the state `t`. -/
theorem pickInterrupted (D : DeploymentConstraints record.os) (C : ChipMemConfig) :
    CertiFFI.Card.Entry.Interrupted.Entry Declared kernel sC ∧ sC.regs._PC = CertiFFI.Programs.CallerDemo.Function.image.pickPC ∧
    sC.regs.gpr[0] = 7#64 ∧ sC.regs.gpr[1] = 100#64 ∧
    ∃ x t : State, Run env 7 sC x ∧ x.regs._PC = CertiFFI.Programs.CallerDemo.Function.image.scalePC + 4#64 ∧
    t.regs._PC = CertiFFI.Programs.CallerDemo.Function.image.scalePC + 4#64 ∧
    CertiFFI.Card.Interrupt.Entry.Same Declared kernel x kernel t ∧
    ∃ M : RealSys, CertiFFI.Card.Entry.Interrupted.Physical record Declared D M C sC ∧ ∀ n,
      ∃ xs ks ls u, RealPath M kernel sC xs ks ls kernel u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = n ∧
        (∃ st, xs[6]? = some st ∧ st.post = x) ∧
        (∃ os us : List OSWitness.Standard.V1ProcessFrame.Source, (∀ o ∈ os, o = .user) ∧
          (∀ o ∈ us, o = .user) ∧ os.length = 7 ∧ Interrupts n os us xs (ls.map Prod.snd)) ∧
        (∀ i st l e, xs[i]? = some st → ls[i]? = some l → l.2 = .entry e →
          st.post = t ∧ ks[i+1]? = some kernel) ∧
        CardReturned entry u ∧ (∀ st ∈ xs, ¬ CardReturned entry st.pre) ∧
        u.regs.gpr[0] = 126#64 ∧
        attempts (fun _ => env.writes) xs (ls.map Prod.snd) := by
  obtain ⟨x, z, front, log, place', snap, known⟩ := inside
  have bt0 := sC_bt
  obtain ⟨xs, ks, os, p, len, each, all1⟩ := supplied log bt0
  have init : entryConfig record Declared (MachineProfile sC) kernel sC := entryC.config atStart
  have el0 : sC.regs.PSTATE.EL = 0#2 := sC_run.el0
  have cx := CtSign.Inside.carried p all1 init
  have elx := CtSign.Inside.lastLevel p el0
  have btx : x.regs.PSTATE.BTYPE = 0#2 := zeroEnd p each bt0
  obtain ⟨z', back, log2, stop⟩ := home place' ⟨z, known, snap⟩
  obtain ⟨ys, qs, ns, q, _, each', all2⟩ := supplied log2 btx
  have done : CardReturned env.ret z' := ⟨CtSign.Inside.lastLevel q elx, stop⟩
  have h0 : Here x x := ⟨cx, ⟨rfl, fun _ _ => rfl⟩, elx, btx, place', ⟨z, known, snap⟩, open_ front⟩
  obtain ⟨f, flags⟩ := CtSign.Inside.someFlags x
  obtain ⟨t, b⟩ := goesBack (HandlerRun.afterCall f) front (reached front h0.profile place'.1 btx flags)
  have h1 := h0.again b
  obtain ⟨_, first⟩ := h0.one D b
  obtain ⟨_, more⟩ := h1.one D b.again
  obtain ⟨atomic, machine, rounds⟩ := RoundMachine.machine first more
  have m := machine C
  have phys : CertiFFI.Card.Entry.Interrupted.Physical record Declared D _ C sC :=
    ⟨m.shape, m.isa, m.labels, m.c2, m.single, m.y⟩
  have core : CertiFFI.Card.Interrupt.Entry.OnCore sC := ⟨_, startCore⟩
  obtain ⟨ls, real, labels⟩ := recordedPath (atomic := atomic) core.facts p init all1
  have before : RoundMachine.Part (recordedSys record.main atomic) kernel entry sC xs ls x :=
    ⟨⟨_, real⟩, fun o h => CtSign.Inside.userOnly p _ (labels ▸ List.mem_map_of_mem h),
      fun st h => FirstReturn.Replay.clean (each st h), fun st h e => (each st h).1 e.2⟩
  refine ⟨entryC, sC_pc, x0, x1, x, t, front, place'.1.trans (by decide +kernel), h1.at_.1.trans (by decide +kernel), h1.same, _, phys, fun n => ?_⟩
  obtain ⟨steps, w, turns, _, kernelEdges, ends⟩ := rounds n
  have hw := turns.ready h0
  obtain ⟨_, on', _, stop'⟩ := home hw.at_ hw.snap
  obtain ⟨us, _, _, own, _, eachU⟩ := on'.path record.main kernel
  obtain ⟨_, ms, path, users, cleans, ret, firsts⟩ := CtSign.Inside.follow (E := env) (atomic := atomic) core.facts q done
    (fun st h e => (each' st h).1 e.2) all2 cx hw.config hw.same hw.el own eachU stop'
  obtain ⟨zs, ts, rfl, rfl, _, fetch, count, inter, only, never⟩ :=
    RoundMachine.assembly before turns kernelEdges h0 (fun _ h => h.el)
      (fun v h eq => absurd (h.at_.1.symm.trans eq) (by decide +kernel)) ⟨⟨_, path⟩, users, cleans, firsts⟩
  obtain ⟨_, middle, backs⟩ := Back.rounds turns kernelEdges path users
  obtain ⟨js, whole, backs⟩ := Back.append real before.users middle backs
  obtain ⟨st, seventh, ends7⟩ := lastPost real 6 len
  obtain ⟨_, dst, _, pc, value, result⟩ := CertiFFI.Programs.CallerDemo.Function.Demo.pick.interrupted.2 record Declared kernel env sC linked safe det
    startPick grant spRange retLow link codeDeclared dataDeclared entryC
  obtain ⟨same', wrote⟩ := result D _ C phys _ _ _ _ _ whole fetch ret never
  refine ⟨_, js, _, _, whole, fetch, count,
    ⟨st, by rw [List.getElem?_append_left (by omega)]; exact seventh, ends7⟩,
    ⟨ls.map Prod.snd, ms.map Prod.snd, ?_, ?_, ?_, inter⟩, ?_, ret, never, ?_, wrote⟩
  · intro o mem
    obtain ⟨a, at_, rfl⟩ := List.mem_map.mp mem
    exact before.users a at_
  · intro o mem
    obtain ⟨a, at_, rfl⟩ := List.mem_map.mp mem
    exact users a at_
  · rw [List.length_map, ← RoundMachine.lengths real, len]
  · intro i st l e at_ lab src
    refine ⟨ends (st, l.2) (only _ (List.mem_of_getElem? (i := i) ?_) e src) e src, backs i l e lab src⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨at_, by rw [List.getElem?_map, lab]; rfl⟩
  · have dv : dst.regs.gpr[0] = 126#64 := by
      obtain ⟨g, V, st, _, _, ans⟩ := value
      have e : dst.regs.gpr = g := st.2.1
      simp only [e, ans, x0, x1]; decide +kernel
    refine Eq.trans ?_ dv
    exact (congrFun (congrArg (fun q : OSWitness.Machine.UserRegs => q.gpr) same'.regs) ⟨0, by decide⟩).symm
/--
info: 'CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.pickInterrupted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pickInterrupted
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
