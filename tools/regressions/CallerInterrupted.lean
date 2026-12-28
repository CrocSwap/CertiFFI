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
`pickWritten` is the same with a write by others after the interrupts, directly below the stack frame of `pick`.
The example is about our model. It does not show that a real call meets the premises.
-/
import CertiFFI.Card.Entry.InterruptedShared
import CertiFFI.Card.Interrupt.Entry.Interrupted.OthersWrite
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Written
import CertiFFI.Programs.CallerDemo.Function.Gen.Interrupted
import CertiFFI.Programs.CallerDemo.Function.Run
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Place
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Theorem
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Theorem

noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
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

/-! ## Others write next to the stack frame while the call waits inside `scale` -/
section Others
open CertiFFI.Card.Entry.Interrupted
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Written (atWritten)
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness

/-- The byte directly below the 32 stack bytes of `pick`, on the same page. -/
def below : VA := 0x7000efdf#64
theorem belowLow : below.getLsbD 55 = false := by decide +kernel
theorem belowOut : ¬ TagClosed Declared below := by
  rintro ⟨_, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, eq⟩
  · have none : ∀ i : Fin 60, IsaWitness.Release.Export.KitMem.untag below ≠ IsaWitness.Release.Export.KitMem.untag (pcC + BitVec.ofNat 64 i.val) := by decide +kernel
    exact none ⟨i, hi⟩ eq
  · have none : ∀ i : Fin 32, IsaWitness.Release.Export.KitMem.untag below ≠ IsaWitness.Release.Export.KitMem.untag (low + BitVec.ofNat 64 i.val) := by decide +kernel
    exact none ⟨i, hi⟩ eq

/-- The declared memory and that byte. Only used to follow the permissions of the byte along the run. -/
def Wider (v : VA) : Prop := Declared v ∨ v = below
theorem widerBelow : TagClosed Wider below := KitMem.le_tagClosed (.inr rfl)

theorem permissions {s : State} {v : VA} {m : MapEntry} (h : userMap s v = some m) :
    m.perms.read = (el0ReadPA? s v).isSome ∧ m.perms.write = (el0Write? s v).isSome := by
  unfold userMap at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, _, ⟨pa, a⟩, _, e⟩ := h
  cases e
  exact ⟨rfl, rfl⟩

theorem belowBoot : ∃ m, userMap state below = some m ∧ m.perms.read = true ∧ m.perms.write = true := by
  have cls : pageClass (vpn below * 4096) = some (true, false) := by decide +kernel
  have small : ArchWitness.untag below < 2^31 := by decide +kernel
  obtain ⟨rd, wr, _⟩ := views (bt := .seal) small cls
  have acc : EntryY.AccessOK (fun _ => True) kernel state := accessOfResetWalk (bt := .seal) (.refl _)
  obtain ⟨_, _, m, map, _⟩ := acc.ram below _ trivial (.inl rd)
  obtain ⟨r, w⟩ := permissions map
  exact ⟨m, map, by rw [r]; exact (congrArg Option.isSome rd).trans rfl, by rw [w]; exact (congrArg Option.isSome wr).trans rfl⟩

/-- In a state with the mapping of the start, the program can read and write the byte, at one place in ordinary memory. -/
theorem belowHere {u : State} (config : entryConfig record Wider (MachineProfile sC) kernel u)
    (el : u.regs.PSTATE.EL = 0#2) (map : userMap u = userMap state) :
    ∃ p, Leak.el0WritePA? u below = some p ∧ el0ReadPA? u below = some p ∧ isMMIO p = false := by
  unfold entryConfig EntryY.Config at config
  rw [ite_eq_left el] at config
  have acc := config.2
  obtain ⟨m, here, r, w⟩ := belowBoot
  rw [← map] at here
  obtain ⟨r', w'⟩ := permissions here
  rw [r] at r'; rw [w] at w'
  obtain ⟨p, rd⟩ := Option.isSome_iff_exists.mp r'.symm
  obtain ⟨⟨q, f⟩, wr⟩ := Option.isSome_iff_exists.mp w'.symm
  have can : Leak.el0WritePA? u below = some q := by unfold Leak.el0WritePA?; rw [wr]; rfl
  obtain ⟨ram, _, m1, e1, p1, _⟩ := acc.ram below p widerBelow (.inl rd)
  obtain ⟨_, _, m2, e2, p2, _⟩ := acc.ram below q widerBelow (.inr (.inl can))
  have same : p = q := by
    rw [e1] at e2; cases e2; exact p1.symm.trans p2
  subst same
  exact ⟨p, can, rd, ram.2⟩

/-- A write by others is a step that keeps the translation. -/
theorem writeHop {u : State} {p : Nat} {b : BitVec 8} {v : VA} (free : NoTable u p)
    (can : Leak.el0WritePA? u v = some p) :
    Step.Hop (seeReset u) (seeReset (written u p b)) := by
  have fr := WalkFrame.reset u
  have free' : NoTable (seeReset u) p := by
    intro y c hc a d hd i hi
    have hc := (fr.cfg y).symm.trans hc
    have hd : d ∈ (translate c (memOf (resetSeeV42 u)) a y).reads := hd
    rw [fr.reads y c hc a] at hd
    exact free y c hc a d hd i hi
  refine ⟨⟨rfl, ?_, ?_, fun q h => written_present h⟩, fun v => written_cfg (s := seeReset u) v⟩
  · intro q ne
    have e : p = q := Classical.byContradiction fun h => ne (written_get (s := seeReset u) (b := b) h)
    subst e
    have can' : Leak.el0WritePA? (seeReset u) v = some p := (fr.write v).trans can
    unfold Leak.el0WritePA? el0Write? at can'
    cases hc : cfgAt (seeReset u) v with
    | none => rw [hc] at can'; cases can'
    | some c =>
      rw [hc] at can'
      simp only [Option.bind_eq_bind, Option.bind_some] at can'
      obtain ⟨⟨r, f⟩, ok, eq⟩ := Option.map_eq_some_iff.mp can'
      change r = p at eq
      subst eq
      obtain ⟨attrs, n, g, one⟩ := S3RebuildR.okResult_alts ok
      exact .inl ⟨v, c, _, hc, rfl, _, by rw [one]; exact List.mem_singleton_self _, r, attrs, n, g, rfl, rfl⟩
  · intro y c a hc d hd
    have g : ∀ i < 8, memOf (seeReset (written u p b)) (d + i) = memOf (seeReset u) (d + i) := by
      intro i hi
      have e := written_get (s := seeReset u) (b := b) (free' y c hc a d hd i hi)
      change (written (seeReset u) p b).mem.getD (d + i) 0 = (seeReset u).mem.getD (d + i) 0
      simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, e]
    have e : readDesc (memOf (seeReset (written u p b))) c.ee d = readDesc (memOf (seeReset u)) c.ee d := by
      have r : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
      unfold readDesc
      simp only [r, List.foldl, g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide),
        g 4 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide)]
    rw [e]
    exact (IsaWitness.Release.Export.S3RebuildMem.takenInv_refl (seeReset u)).2.2.1 y c a hc d hd

theorem frameUntagged : ∀ i : Fin 32, IsaWitness.Release.Export.KitMem.Untagged (low + BitVec.ofNat 64 i.val) := by
  unfold IsaWitness.Release.Export.KitMem.Untagged; decide +kernel

/-- What the rest of the call needs, after the write by others. -/
structure Still (x u : State) : Prop where
  config : entryConfig record Declared (MachineProfile sC) kernel u
  same : CertiFFI.Card.Interrupt.Entry.Same Declared kernel x kernel u
  el : u.regs.PSTATE.EL = 0#2
  at_ : Region.At env placePC u
  snap : ∃ z, Known z ∧ atSnap sC z u

theorem Here.others {p : Nat} (h : Here x u) (can : Leak.el0WritePA? u below = some p) (b : BitVec 8) :
    Still x (written u p b) := by
  have c := h.config
  unfold entryConfig EntryY.Config at c
  rw [ite_eq_left h.el] at c
  obtain ⟨⟨zero, profile⟩, access⟩ := c
  have free : NoTable u p := fun y c hc a d hd i hi =>
    access.tables below p belowLow (.inr (.inl can)) y c hc a d hd i hi
  have apart : ∀ v, TagClosed Declared v → ¬ EntryY.translated u v p := by
    intro v hv got
    have lo : v.getLsbD 55 = false := profile.replay.2.2.1.low got
    exact belowOut (closedAlias hv (access.aliases below v p (.inr hv) can lo got).symm)
  obtain ⟨_, bytes⟩ := written_access (b := b) free (fun _ _ => profile.replay.2.2.1.low) apart access
  have hop := writeHop (b := b) free can
  obtain ⟨_, word, mem, cur⟩ := h.at_
  have done : PageOne.At Declared sC (written u p b) kernel placePC word :=
    atWritten ⟨cur.ready, cur.small, cur.sep, h.btype, zero, profile, access⟩ (cur.image _ _ mem).static
      (codeDeclared _ _ mem) free apart
  have kept : ∀ v, Declared v → el0ReadByte? (seeReset (written u p b)) v = el0ReadByte? (seeReset u) v := by
    intro v hv
    rw [PageOne.byteReset, PageOne.byteReset]
    exact bytes v (KitMem.le_tagClosed hv)
  refine ⟨?_, ⟨h.same.regs, fun v hv => (h.same.bytes v hv).trans ?_⟩, h.el, ⟨done.ready.atPC, word, mem, done.ready, done.small, .inl done.bt, done.sep, ?_⟩, ?_⟩
  · unfold entryConfig EntryY.Config
    rw [ite_eq_left (show (written u p b).regs.PSTATE.EL = 0#2 from h.el)]
    exact ⟨⟨done.el0, done.profile⟩, done.access⟩
  · change (userMem u v <|> OSWitness.Linux.space.stored kernel v) =
      (userMem (written u p b) v <|> OSWitness.Linux.space.stored kernel v)
    rw [bytes v hv]
  · intro q w hq
    have old := cur.image q w hq
    obtain ⟨img, hi, e⟩ := old.image
    exact ⟨old.aligned, old.static, img, Step.CodeImg.keepK (Step.Keeps.of_hop hop)
      (fun i hi => kept _ (codeDeclared _ _ hq i hi)) hi, e⟩
  · obtain ⟨z, k, walks, g, sp, fl, view⟩ := h.snap
    have spill : ∀ (off n : Nat) (a : BitVec (n * 8)), off + n ≤ 32 →
        Saved.Spill z.V (CertiFFI.Programs.CallerDemo.Function.Demo.pick.bottom sC + BitVec.ofNat 64 off) n a →
        Saved.Spill (fun q => el0ReadByte? (seeReset (written u p b)) q)
          (CertiFFI.Programs.CallerDemo.Function.Demo.pick.bottom sC + BitVec.ofNat 64 off) n a := by
      intro off n a fit old i hi
      have o := old i hi
      have e : CertiFFI.Programs.CallerDemo.Function.Demo.pick.bottom sC + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
          low + BitVec.ofNat 64 (off + i) := by
        rw [show CertiFFI.Programs.CallerDemo.Function.Demo.pick.bottom sC = low from sC_bottom, BitVec.add_assoc,
          ← BitVec.ofNat_add]
      rw [e] at o ⊢
      change el0ReadByte? (seeReset (written u p b)) (low + BitVec.ofNat 64 (off + i)) = _
      rw [kept _ (.inr ⟨off + i, by omega, rfl⟩), view _ (frameUntagged ⟨off + i, by omega⟩)]
      exact o
    exact ⟨{ z with V := fun q => el0ReadByte? (seeReset (written u p b)) q },
      ⟨k.sp, k.lr, spill 0 8 _ (by decide) k.x29, spill 8 8 _ (by decide) k.x30, spill 16 8 _ (by decide) k.x19⟩,
      .snoc walks hop, g, sp, fl, fun _ _ => rfl⟩

/-- `supplied` for any declared memory. -/
theorem suppliedFor {P : VA → Prop} (code : ∀ p w, env.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i))
    (data : ∀ v, CertiFFI.Programs.CallerDemo.Function.Demo.pick.stackScope sC v → P v)
    (log : Recorded plan env (CertiFFI.Programs.CallerDemo.Function.Demo.pick.stackScope sC) n s u)
    (zero : s.regs.PSTATE.BTYPE = 0#2) :
    ∃ xs ks os, PathOf (cycleEdge record.main) kernel s xs ks os kernel u ∧
      Supported P (entryConfig record P (MachineProfile sC)) kernel xs := by
  obtain ⟨xs, ks, os, path, len, each⟩ := (log.widen data).visits record.main kernel
  have inn : ∀ p ∈ xs, Within env p := fun p hp => (each p hp).1
  refine ⟨xs, ks, os, path, fun p hp => ?_⟩
  have edge := edgeOfMem path p hp
  obtain ⟨_, _, op, d, row, seen⟩ := each p hp
  have low := safe.low _ _ seen.code
  have ref : Reference P p op.encode := Reference.ofReady seen.cursor.ready edge low (code _ _ seen.code)
  have clean : CleanSpan p p.pre.regs._PC 4 := fun i hi =>
    ((inn p hp).2.2.1 _ (ref.byteLow hi) (safe.clear _ _ seen.code i hi)).symm
  obtain ⟨plain, nr, site⟩ :=
    (RetryPlan.both CertiFFI.Programs.CallerDemo.Function.Demo.pick.retries CertiFFI.Programs.CallerDemo.Function.Demo.scale.retries) _ _ _ row seen
  have ev : OpenEvidence P p op.encode := .ofReady ref seen.cursor.ready clean seen.cursor.bt nr plain
  have res : FullResidue sC P p op.encode := by
    refine .inl (.inl ?_)
    rcases site with branch | other
    · exact branch.residue
    · exact SiteProof.residue other
  have bt := clearBefore path trivial zero inn p hp
  exact supplyOfForm (liveForm (tid := record.tidOf record.main) ⟨ev, bt⟩ res entryC.core.facts)

/-- **A function with data, interrupted, while others write next to its data.** `pick 7 100` has saved three registers to its
stack frame and waits inside `scale`. There it is interrupted `n` times (up to here the run is one of the machine without
others). Then others write any byte `v` at the address directly below the frame, on the same page. The call goes on with the
changed memory and returns 126; the 7 instructions after the write include the loads of the saved registers. The data here is
the frame of `pick` itself, not data that its caller gives. For every `n` and every `v` this is a run of one machine that meets
`Physical`, all conditions of `Going` hold for it, and so what `Going` says holds.

Artificial, as `pickInterrupted`: the code is added to another program's memory, the kernel does nothing during an interrupt,
the moment and the place of the write are chosen, and it is one step that changes one byte. `Physical.single` holds because the
recorded machine says of itself that it has one thread; nothing is said about whether real executions meet it. -/
theorem pickWritten (D : DeploymentConstraints record.os) (C : ChipMemConfig) :
    CertiFFI.Card.Entry.Interrupted.Entry Declared kernel sC ∧ ¬ TagClosed Declared below ∧
    ∃ M : RealSys, CertiFFI.Card.Entry.Interrupted.Physical record Declared D M C sC ∧
    ∃ (m : Nat) (dst : State), Run env m sC dst ∧ dst.regs._PC = entry ∧ dst.regs.gpr[0] = 126#64 ∧
      Going record Declared kernel entry env.writes m sC dst ∧ ∀ (n : Nat) (v : BitVec 8),
      ∃ front st rest ks ls u,
        RealPath (WithOthers M Declared (entryConfig record Declared (MachineProfile sC))) kernel sC
          (front ++ st :: rest) ks ls kernel u ∧
        Fetches (front ++ st :: rest) ls ∧
        (∃ qs os more, RealPath M kernel sC front qs os kernel st.pre ∧ arrivals front (os.map Prod.snd) = n ∧
          ls = os ++ more) ∧
        st.pre.regs._PC = placePC ∧
        Others Declared (entryConfig record Declared (MachineProfile sC)) kernel st .environment kernel ∧
        userMem st.post below = some v ∧ rest.length = 7 ∧
        CardReturned entry u ∧ (∀ a ∈ front ++ st :: rest, ¬ CardReturned entry a.pre) ∧
        u.regs.gpr[0] = 126#64 ∧ CertiFFI.Card.Interrupt.Entry.Same Declared kernel dst kernel u ∧
        attempts (fun _ => env.writes) (front ++ st :: rest) (ls.map Prod.snd) := by
  obtain ⟨x, z, front, log, place', snap, known⟩ := inside
  have bt0 := sC_bt
  obtain ⟨xs, ks, os, p, len, each, all1⟩ := supplied log bt0
  have init : entryConfig record Declared (MachineProfile sC) kernel sC := entryC.config atStart
  have el0 : sC.regs.PSTATE.EL = 0#2 := sC_run.el0
  have cx := CtSign.Inside.carried p all1 init
  have elx := CtSign.Inside.lastLevel p el0
  have btx : x.regs.PSTATE.BTYPE = 0#2 := zeroEnd p each bt0
  have entryW : CertiFFI.Card.Entry.Interrupted.Entry Wider kernel sC := entryHolds _
  have wideX : entryConfig record Wider (MachineProfile sC) kernel x := by
    obtain ⟨_, _, _, path, all⟩ := suppliedFor (P := Wider) (fun p w h i hi => .inl (codeDeclared p w h i hi))
      (fun v h => .inl (dataDeclared v h)) log bt0
    exact CtSign.Inside.carried path all (entryW.config atStart)
  obtain ⟨z', back, log2, stop⟩ := home place' ⟨z, known, snap⟩
  obtain ⟨ys, qs, ns, q, _, each', all2⟩ := supplied log2 btx
  have done : CardReturned env.ret z' := ⟨CtSign.Inside.lastLevel q elx, stop⟩
  have h0 : Here x x := ⟨cx, ⟨rfl, fun _ _ => rfl⟩, elx, btx, place', ⟨z, known, snap⟩, open_ front⟩
  obtain ⟨f, flags⟩ := CtSign.Inside.someFlags x
  obtain ⟨t, b⟩ := goesBack (HandlerRun.afterCall f) front (reached front h0.profile place'.1 btx flags)
  have h1 := h0.again b
  have wideT : entryConfig record Wider (MachineProfile sC) kernel t := b.back.config elx wideX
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
  obtain ⟨dst, ran, whole, ret, value⟩ := CertiFFI.Programs.CallerDemo.Function.Demo.pick.certified.2 plan env sC linked safe det
    startPick grant spRange retLow link
  have dv : dst.regs.gpr[0] = 126#64 := by
    obtain ⟨g, V, st, _, _, ans⟩ := value
    have e : dst.regs.gpr = g := st.2.1
    simp only [e, ans, x0, x1]; decide +kernel
  have all := going (r := record) safe trivial atStart codeDeclared dataDeclared
    (RetryPlan.both CertiFFI.Programs.CallerDemo.Function.Demo.pick.retries CertiFFI.Programs.CallerDemo.Function.Demo.scale.retries)
    entryC whole ret
  refine ⟨entryC, belowOut, _, phys, _, dst, ran, ret, dv, all, fun n v => ?_⟩
  obtain ⟨steps, w, turns, which, kernelEdges, _⟩ := rounds n
  have hw := turns.ready h0
  have wide : entryConfig record Wider (MachineProfile sC) kernel w := by rw [which]; split <;> assumption
  obtain ⟨pa, can, rd, ram⟩ := belowHere wide hw.el hw.open.map
  have still := hw.others can v
  obtain ⟨_, on', _, stop'⟩ := home still.at_ still.snap
  obtain ⟨us, _, _, own, seven, eachU⟩ := on'.path record.main kernel
  obtain ⟨_, ms, path, users, cleans, back', firsts⟩ := CtSign.Inside.follow (E := env) (atomic := atomic) core.facts q done
    (fun st h e => (each' st h).1 e.2) all2 cx still.config still.same still.el own eachU stop'
  obtain ⟨zs, ts, _, _, ⟨_, lead⟩, fetch, count, _, _, never⟩ :=
    RoundMachine.assembly before turns kernelEdges h0 (fun _ h => h.el)
      (fun v h eq => absurd (h.at_.1.symm.trans eq) (by decide +kernel)) RoundMachine.Part.nil
  let st : RunStep := ⟨record.main, true, .cycle, w, written w pa v⟩
  obtain ⟨other, reads⟩ := others_write (r := record) (P := Declared) (entry := sC) (k := kernel) (st := st) (x := below)
    (b := v) hw.el hw.config belowOut belowLow can rfl
  have tail : RealPath (WithOthers (recordedSys record.main atomic) Declared (entryConfig record Declared (MachineProfile sC)))
      kernel w (st :: us) _ ((none, .environment) :: ms) kernel _ :=
    .cons rfl (.inr ⟨rfl, other⟩) (alone path)
  obtain ⟨_, full⟩ := RoundMachine.append (alone (P := Declared)
    (Config := entryConfig record Declared (MachineProfile sC)) lead) tail
  have size := RoundMachine.lengths lead
  have fetches : Fetches (zs ++ st :: us) (ts ++ (none, .environment) :: ms) := by
    refine RoundMachine.fetches size fetch ?_
    intro i a label pos obs
    cases i with
    | zero =>
      cases pos; cases obs
      rintro (h | ⟨_, h⟩) <;> cases h
    | succ i => exact fun _ => cleans a (List.mem_of_getElem? pos)
  have never' : ∀ a ∈ zs ++ st :: us, ¬ CardReturned entry a.pre := by
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact never a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact fun e => absurd (hw.at_.1.symm.trans e.2) (by decide +kernel)
    · exact firsts a mem
  obtain ⟨_, wrote, _, same⟩ := all D _ C phys _ _ _ _ _ full fetches never'
  refine ⟨zs, st, us, _, _, _, full, fetches, ⟨_, ts, _, lead, count, rfl⟩, hw.at_.1, other, reads rd ram, seven, back', never', ?_,
    same back', wrote⟩
  exact (congrFun (congrArg (fun q : OSWitness.Machine.UserRegs => q.gpr) (same back').regs) ⟨0, by decide⟩).symm.trans dv
end Others
/--
info: 'CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.pickWritten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pickWritten
/--
info: 'CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Written.interruptedWritten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Written.interruptedWritten
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
