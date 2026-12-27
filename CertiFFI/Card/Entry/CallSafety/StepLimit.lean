/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Claim
public import CertiFFI.Card.Entry.CallSafety.LoopExit
public import CertiFFI.Card.Entry.CallSafety.LoopFold
public import CertiFFI.Card.Entry.CallSafety.LoopJoin
public import IsaWitness.Std.MemModel.Bridge.Export.Core
public import IsaWitness.Release.Export.RecordedCycle
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.TablesPres

/-! The claims in Claim.lean say that there is a run that returns. `Always` says it of every run without interruption,
and with a limit on the number of instructions. Acceptance computes the limit and proves `Always` from the claim, under
the same conditions. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-- Take ANY run without interruption from `s`, of any thread, that has not left the return address again. It has at
most `steps` instructions. If it is at the return address, its state is `t`. In any case it can go on to `t`, and then
it has `steps` instructions in all and is at the return address only at the end. -/
def Only (E : Env) (steps : Nat) (s t : State) : Prop :=
  ∀ (main : Nat) (k l : LinuxK) (xs : List _root_.OSWitness.Machine.RunStep) (ks : List LinuxK)
    (os : List OSWitness.Standard.V1ProcessFrame.Source) (v : State),
    PathOf (cycleEdge main) k s xs ks os l v → (∀ x ∈ xs, x.pre.regs._PC ≠ E.ret) →
      xs.length ≤ steps ∧ (v.regs._PC = E.ret → v = t) ∧
      ∃ ys ls ps, PathOf (cycleEdge main) l v ys ls ps l t ∧ xs.length + ys.length = steps ∧
        ∀ y ∈ ys, y.pre.regs._PC ≠ E.ret

/-- The access reads or writes the physical byte `a`. -/
def Touches (e : Sail.ConcurrencyInterfaceV1.Event) (a : Nat) : Prop :=
  match e with
  | .memRead pa n .. => ∃ i < n, a = pa + i
  | .memWrite pa n .. => ∃ i < n, a = pa + i
  | _ => False

/-- The memory accesses that one step has logged. It is `RunStep.events` of OSWitness, which is no part of the interface. -/
def logged (x : _root_.OSWitness.Machine.RunStep) : List Sail.ConcurrencyInterfaceV1.Event := x.post.events.toList.drop x.pre.events.size

/-- The physical bytes that a run without interruption of at most `steps` instructions from `s` reads or writes: its
code, the entries of the page tables that it needs, and its data. -/
def UsedBy (steps : Nat) (s : State) (a : Nat) : Prop :=
  ∃ (main : Nat) (k l : LinuxK) (xs : List _root_.OSWitness.Machine.RunStep) (ks : List LinuxK) (os : List OSWitness.Standard.V1ProcessFrame.Source) (v : State),
    PathOf (cycleEdge main) k s xs ks os l v ∧ xs.length ≤ steps ∧ ∃ x ∈ xs, ∃ e ∈ logged x, Touches e a

/-- The physical bytes on which it depends what the program reads at the address `q` in the state `s`: the entries of
the page tables for `q`, and the byte itself. -/
def SeenAt (s : State) (q : BitVec 64) (a : Nat) : Prop :=
  ∃ c, Translate.cfgAt s q = some c ∧
    let r := Translate.translate c (Translate.memOf s) { fetch := false, read := true, write := false, aligned := true } q
    (∃ d ∈ r.reads, ∃ i < 8, a = d + i) ∨ ∃ u, Translate.okResult r = some (a, u)

/-- The bytes that a call uses, and those through which the program sees the addresses in `view` at the end `t`. The run
itself changes at most flags in the page table entries, so these are the same entries as at the start. -/
def UsedFor (view : BitVec 64 → Prop) (steps : Nat) (s t : State) (a : Nat) : Prop :=
  UsedBy steps s a ∨ ∃ q, view q ∧ SeenAt (seeReset t) q a

/-- Somebody else writes to memory: another core, another program, the kernel on another core or a device. The bytes
in `used` stay as they are, and so do the registers. -/
def Outside (used : Nat → Prop) (k : LinuxK) (st : _root_.OSWitness.Machine.RunStep) (src : OSWitness.Standard.V1ProcessFrame.Source) (l : LinuxK) : Prop :=
  src = .environment ∧ st.env = true ∧ k = l ∧
    ∃ m, st.post = { st.pre with mem := m } ∧ ∀ a, used a → m.get? a = st.pre.mem.get? a

/-- An instruction of this thread, or a write from outside. -/
def Shared (used : Nat → Prop) (main : Nat) (k : LinuxK) (st : _root_.OSWitness.Machine.RunStep) (src : OSWitness.Standard.V1ProcessFrame.Source) (l : LinuxK) : Prop :=
  cycleEdge main k st src l ∨ Outside used k st src l

/-- The instructions of this thread in a run. -/
def own (xs : List _root_.OSWitness.Machine.RunStep) : Nat := (xs.filter fun x => !x.env).length

/-- The same registers, and the same bytes in `used`. -/
def Agrees (used : Nat → Prop) (s t : State) : Prop :=
  ∃ m, t = { s with mem := m } ∧ ∀ a, used a → m.get? a = s.mem.get? a

/-- Take ANY run from `s` in which others may write between two instructions, but not to bytes that this call uses,
and that has not left the return address again. It has at most `steps` instructions of its own. If it is at the return
address, its registers are those of `t`, and so are the bytes that it uses. In any case it can go on to such an end.
`view` is any set of addresses, for example those of an array that the call writes. If others also leave alone the
bytes through which the program sees these addresses, the program reads the same there as in `t`. -/
def Every (E : Env) (steps : Nat) (s t : State) : Prop :=
  ∀ (view : BitVec 64 → Prop) (main : Nat) (k l : LinuxK) (xs : List _root_.OSWitness.Machine.RunStep) (ks : List LinuxK)
    (os : List OSWitness.Standard.V1ProcessFrame.Source) (v : State),
    PathOf (Shared (UsedFor view steps s t) main) k s xs ks os l v → (∀ x ∈ xs, x.pre.regs._PC ≠ E.ret) →
      own xs ≤ steps ∧
      (v.regs._PC = E.ret → Agrees (UsedFor view steps s t) t v ∧ ∀ q, view q → memory v q = memory t q) ∧
      ∃ ys ls ps w, PathOf (cycleEdge main) l v ys ls ps l w ∧ own xs + ys.length = steps ∧
        (∀ y ∈ ys, y.pre.regs._PC ≠ E.ret) ∧ Agrees (UsedFor view steps s t) t w ∧ ∀ q, view q → memory w q = memory t q

/-- Like `Returns`, for every run without interruption, also if others write to memory that the call does not use.
`fits` limits the number of instructions. -/
def Always (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop) (fits : Nat → Prop)
    (Done : State → Prop) : Prop :=
  E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ steps t, fits steps ∧ Run E steps s t ∧ Recorded plan E scope steps s t ∧ t.regs._PC = E.ret ∧ Done t ∧
      Only E steps s t ∧ Every E steps s t

private abbrev Bytewise (used : Nat → Prop) (m m' : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ a, used a → m'.get? a = m.get? a

private theorem inserts (l : List (Nat × BitVec 8)) {m m' : Std.ExtHashMap Nat (BitVec 8)} {a : Nat}
    (h : m'.get? a = m.get? a) :
    (l.foldl (fun m p => m.insert p.1 p.2) m').get? a = (l.foldl (fun m p => m.insert p.1 p.2) m).get? a := by
  induction l generalizing m m' with
  | nil => exact h
  | cons p l ih =>
    refine ih ?_
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at h ⊢
    split <;> simp_all

private theorem event {used : Nat → Prop} (e : Sail.ConcurrencyInterfaceV1.Event)
    {m m' : Std.ExtHashMap Nat (BitVec 8)} (h : Bytewise used m m') :
    Bytewise used (applyEvent m e) (applyEvent m' e) := by
  intro a ha
  cases e with
  | memWrite _ _ _ _ v _ =>
    cases v with
    | none => exact h a ha
    | some _ => exact inserts _ (h a ha)
  | _ => exact h a ha

private theorem replay {used : Nat → Prop} (es : List Sail.ConcurrencyInterfaceV1.Event)
    (sub : ∀ e ∈ es, ∀ a, Touches e a → used a) {m m' : Std.ExtHashMap Nat (BitVec 8)} (h : Bytewise used m m') :
    ReadsAgree m m' es ∧ Bytewise used (replayWrites es m) (replayWrites es m') := by
  induction es generalizing m m' with
  | nil => exact ⟨trivial, h⟩
  | cons e es ih =>
    obtain ⟨r, w⟩ := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx)) (event e h)
    refine ⟨?_, w⟩
    cases e with
    | memRead pa n _ _ _ =>
      exact And.intro (a := ∀ i, i < n → m.get? (pa + i) = m'.get? (pa + i))
        (fun i hi => (h _ (sub _ List.mem_cons_self _ ⟨i, hi, rfl⟩)).symm) r
    | _ => exact And.intro (a := True) trivial r

/-- One instruction on another memory with the same bytes where it reads and writes. -/
private theorem cycle {used : Nat → Prop} {p : _root_.OSWitness.Machine.RunStep} {q : State} (run : SailCycleV42 Rat p.pre p.post)
    (sub : ∀ e ∈ logged p, ∀ a, Touches e a → used a) (h : Agrees used p.pre q) :
    ∃ r, SailCycleV42 Rat q r ∧ Agrees used p.post r := by
  obtain ⟨m, rfl, same⟩ := h
  have run' := run
  unfold SailCycleV42 at run
  have mem : p.post.mem = replayWrites (logged p) p.pre.mem :=
    IsaWitness.Release.Export.RecordedCycle.mem_of_machineTop (s := resetSeeV42 p.pre) run
  have both := replay (logged p) sub (m := p.pre.mem) (m' := m) same
  have log : newEvents (resetSeeV42 p.pre) (machineTop Rat (resetSeeV42 p.pre)) = logged p := by rw [run]; rfl
  have go := (topLevel_readLogged (real := Rat) ()).2 (resetSeeV42 p.pre) m
  change ReadsAgree p.pre.mem m (newEvents (resetSeeV42 p.pre) (machineTop Rat (resetSeeV42 p.pre))) →
    machineTop Rat { resetSeeV42 p.pre with mem := m } =
      withMem (replayWrites (newEvents (resetSeeV42 p.pre) (machineTop Rat (resetSeeV42 p.pre))) m)
        (machineTop Rat (resetSeeV42 p.pre)) at go
  rw [log, run] at go
  refine ⟨{ p.post with mem := replayWrites (logged p) m }, ?_, _, rfl, ?_⟩
  · unfold SailCycleV42
    exact go both.1
  · rw [mem]
    exact both.2

section Others
variable {main : Nat} {used : Nat → Prop} {a b c : LinuxK} {s t u v q : State} {xs ys : List _root_.OSWitness.Machine.RunStep}
  {ks ls : List LinuxK} {os ps : List OSWitness.Standard.V1ProcessFrame.Source} {ret : BitVec 64}

private theorem only {x y z : State} (f : SailCycleV42 Rat x y) (g : SailCycleV42 Rat x z) : y = z := by
  unfold SailCycleV42 at f g
  injection f.symm.trans g

/-- Public, like `follow` and `along`: the constant-time contract builds on them. -/
theorem Agrees.regs (h : Agrees used s t) : t.regs = s.regs := by
  obtain ⟨m, rfl, _⟩ := h
  rfl

/-- The rest of the certified run, on the memory as others have left it. -/
theorem follow (x : PathOf (cycleEdge main) a s xs ks os b t)
    (sub : ∀ x ∈ xs, ∀ e ∈ logged x, ∀ a, Touches e a → used a) (first : ∀ x ∈ xs, x.pre.regs._PC ≠ ret)
    (h : Agrees used s q) : ∃ ys ls ps w, PathOf (cycleEdge main) a q ys ls ps a w ∧ ys.length = xs.length ∧
      (∀ y ∈ ys, y.pre.regs._PC ≠ ret) ∧ Agrees used t w := by
  induction x generalizing q with
  | nil => exact ⟨[], _, _, q, .nil _ _, rfl, by simp, h⟩
  | @cons k k' kf s sf st o rest ks os pre edge _ ih =>
    subst pre
    obtain ⟨h1, h2, h3, h4, h5, run, el, el'⟩ := edge
    subst h5
    obtain ⟨r, go, next⟩ := cycle run (sub st List.mem_cons_self) h
    obtain ⟨ys, ls, ps, w, path, len, away, fin⟩ := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))
      (fun x hx => first x (List.mem_cons_of_mem _ hx)) next
    refine ⟨{ st with pre := q, post := r } :: ys, _, _, w,
      .cons rfl ⟨h1, h2, h3, h4, rfl, go, ?_, ?_⟩ path, by simp [len], ?_, fin⟩
    · change q.regs.PSTATE.EL = _
      rw [h.regs]; exact el
    · change r.regs.PSTATE.EL = _
      rw [next.regs]; exact el'
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · change q.regs._PC ≠ ret
        rw [h.regs]; exact first st List.mem_cons_self
      · exact away y hy

/-- A run with writes from outside goes along the certified run. -/
theorem along (y : PathOf (Shared used main) a q ys ls ps c v) (x : PathOf (cycleEdge main) a s xs ks os b t)
    (sub : ∀ x ∈ xs, ∀ e ∈ logged x, ∀ a, Touches e a → used a) (back : t.regs._PC = ret)
    (first : ∀ y ∈ ys, y.pre.regs._PC ≠ ret) (h : Agrees used s q) :
    c = a ∧ ∃ zs ms qs p, PathOf (cycleEdge main) a p zs ms qs b t ∧ own ys + zs.length = xs.length ∧
      (∀ z ∈ zs, z ∈ xs) ∧ Agrees used p v := by
  induction y generalizing s xs ks os with
  | nil => exact ⟨rfl, xs, ks, os, s, x, by simp [own], fun _ h => h, h⟩
  | @cons k k' kf q sf st o rest ls ps pre edge _ ih =>
    subst pre
    have later := fun y hy => first y (List.mem_cons_of_mem st hy)
    rcases edge with ⟨_, _, _, env, same, run, _, _⟩ | ⟨_, env, same, m, post, kept⟩
    · subst same
      cases x with
      | nil => exact absurd (by rw [h.regs]; exact back) (first st List.mem_cons_self)
      | @cons _ _ _ _ _ p _ xs _ _ eq step tail =>
        subst eq
        obtain ⟨_, _, _, _, same, ref, _, _⟩ := step
        subst same
        obtain ⟨r, go, next⟩ := cycle ref (sub p List.mem_cons_self) h
        cases only run go
        obtain ⟨e, zs, ms, qs, w, path, len, mem, fin⟩ :=
          ih tail (fun x hx => sub x (List.mem_cons_of_mem _ hx)) later next
        refine ⟨e, zs, ms, qs, w, path, ?_, fun z hz => List.mem_cons_of_mem _ (mem z hz), fin⟩
        simp only [own, List.filter_cons, env, Bool.not_false, ↓reduceIte, List.length_cons] at len ⊢
        omega
    · subst same
      have next : Agrees used s st.post := by
        obtain ⟨n, eq, old⟩ := h
        refine ⟨m, by rw [post, eq], fun a ha => (kept a ha).trans ?_⟩
        rw [eq]
        exact old a ha
      obtain ⟨e, zs, ms, qs, w, path, len, mem, fin⟩ := ih x sub later next
      refine ⟨e, zs, ms, qs, w, path, ?_, mem, fin⟩
      simpa only [own, List.filter_cons, env, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using len

private theorem updates {m m' : Std.ExtHashMap Nat (BitVec 8)} {a : Nat} (ee : Bool) (u : Option Translate.LeafUpdate)
    (h : m'.get? a = m.get? a) : (Translate.applyUpdate ee m' u).get? a = (Translate.applyUpdate ee m u).get? a := by
  cases u with
  | none => exact h
  | some u =>
    unfold Translate.applyUpdate
    dsimp only
    generalize List.range 8 = l
    induction l generalizing m m' with
    | nil => exact h
    | cons i l ih =>
      refine ih ?_
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at h ⊢
      split <;> simp_all

private def load : Translate.Access := { fetch := false, read := true, write := false, aligned := true }

/-- `el0ReadByte?` for one configuration. -/
private def byte (m : Std.ExtHashMap Nat (BitVec 8)) (q : BitVec 64) (c : Translate.Cfg) : Option (BitVec 8) :=
  (Translate.okResult (Translate.translate c (fun a => m.getD a 0) load q)).bind fun p =>
    (Translate.need (!Translate.isMMIO p.1)).bind fun _ => (Translate.applyUpdate c.ee m p.2).get? p.1

private theorem bound {α β : Type} {o : Option α} {f g : α → Option β} (h : ∀ x, o = some x → f x = g x) :
    o.bind f = o.bind g := by
  cases o with
  | none => rfl
  | some x => exact h x rfl

private theorem sameByte {m m' : Std.ExtHashMap Nat (BitVec 8)} {q : BitVec 64} (c : Translate.Cfg)
    (walk : ∀ d ∈ (Translate.translate c (fun a => m.getD a 0) load q).reads, ∀ i < 8, m'.get? (d + i) = m.get? (d + i))
    (last : ∀ pa u, Translate.okResult (Translate.translate c (fun a => m.getD a 0) load q) = some (pa, u) →
      m'.get? pa = m.get? pa) : byte m' q c = byte m q c := by
  have eq : Translate.translate c (fun a => m'.getD a 0) load q = Translate.translate c (fun a => m.getD a 0) load q := by
    refine IsaWitness.Std.Translate.readSetLocal _ _ _ _ _ ?_
    intro d hd i hi
    have eq := walk d hd i hi
    simp only [Std.ExtHashMap.get?_eq_getElem?] at eq
    simp only [Std.ExtHashMap.getD_eq_getD_getElem?, eq]
  unfold byte
  rw [eq]
  exact bound fun p ok => congrArg (Option.bind _) (funext fun _ => updates c.ee p.2 (last p.1 p.2 ok))

/-- What the program reads at `q` depends only on the bytes `SeenAt`. -/
private theorem sameView {q : BitVec 64} (h : Agrees used s t) (sub : ∀ a, SeenAt s q a → used a) :
    Translate.el0ReadByte? t q = Translate.el0ReadByte? s q := by
  obtain ⟨m, rfl, same⟩ := h
  have cfg : Translate.cfgAt { s with mem := m } q = Translate.cfgAt s q :=
    IsaWitness.Release.TwoRun.cfgAt_with_mem s m q
  refine Eq.trans (b := (Translate.cfgAt s q).bind (byte m q)) (congrArg (Option.bind · (byte m q)) cfg) ?_
  change _ = (Translate.cfgAt s q).bind (byte s.mem q)
  exact bound fun c found => sameByte c (fun d hd i hi => same _ (sub _ ⟨c, found, .inl ⟨d, hd, i, hi, rfl⟩⟩))
    fun pa u ok => same pa (sub _ ⟨c, found, .inr ⟨u, ok⟩⟩)

private theorem Agrees.reset (h : Agrees used s t) : Agrees used (seeReset s) (seeReset t) := by
  obtain ⟨m, rfl, same⟩ := h
  exact ⟨m, rfl, same⟩

/-- `Run.every` from the path alone. A run that changes vector registers has such a path, too. -/
theorem every_of_path {E : Env} {steps : Nat} (path : ∀ (main : Nat) (k : LinuxK), ∃ xs ks os,
    PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = steps ∧ ∀ st ∈ xs, Region.Within E st)
    (ret : t.regs._PC = E.ret) : Every E steps s t := by
  intro view main k l ys ls ps v other first
  obtain ⟨xs, ks, os, path, len, each⟩ := path main k
  have sub : ∀ x ∈ xs, ∀ e ∈ logged x, ∀ a, Touches e a → UsedFor view steps s t a :=
    fun x hx e he a ha => .inl ⟨main, k, k, xs, ks, os, t, path, by omega, x, hx, e, he, ha⟩
  have shows {w : State} (h : Agrees (UsedFor view steps s t) t w) (q : BitVec 64) (hq : view q) :
      memory w q = memory t q := sameView h.reset fun _ ha => .inr ⟨q, hq, ha⟩
  obtain ⟨rfl, zs, ms, qs, p, tail, sum, mem, now⟩ := along other path sub ret first ⟨_, rfl, fun _ _ => rfl⟩
  have away : ∀ z ∈ zs, z.pre.regs._PC ≠ E.ret := fun z h => (each z (mem z h)).1
  refine ⟨by omega, fun back => ?_, ?_⟩
  · have here : p.regs._PC = E.ret := by rw [← now.regs]; exact back
    cases tail with
    | nil => exact ⟨now, shows now⟩
    | cons pre _ _ => exact absurd (by rw [pre]; exact here) (away _ List.mem_cons_self)
  · obtain ⟨ys, ls, ps, w, path, same, free, fin⟩ := follow tail (fun z hz => sub z (mem z hz)) away now
    exact ⟨ys, ls, ps, w, path, by omega, free, fin, shows fin⟩

theorem Run.every {E : Env} {steps : Nat} (run : Run E steps s t) (ret : t.regs._PC = E.ret) : Every E steps s t :=
  every_of_path run.path ret
end Others

section Paths
variable {main : Nat} {a b c : LinuxK} {s u v : State} {xs ys : List _root_.OSWitness.Machine.RunStep} {ks ls : List LinuxK}
  {os ps : List OSWitness.Standard.V1ProcessFrame.Source}

private theorem samePost {p q : _root_.OSWitness.Machine.RunStep} {o r} {i j : LinuxK}
    (x : cycleEdge main a p o i) (y : cycleEdge main b q r j) (eq : p.pre = q.pre) : p.post = q.post := by
  have first := x.2.2.2.2.2.1
  have second := y.2.2.2.2.2.1
  rw [eq] at first
  unfold SailCycleV42 at first second
  injection first.symm.trans second

/-- Of two runs from one state, the longer one is the shorter one and a rest. -/
private theorem rest (y : PathOf (cycleEdge main) a s ys ls ps c v) (x : PathOf (cycleEdge main) a s xs ks os b u)
    (le : ys.length ≤ xs.length) : ∃ zs ms qs, PathOf (cycleEdge main) c v zs ms qs b u ∧
      ys.length + zs.length = xs.length ∧ ∀ z ∈ zs, z ∈ xs := by
  induction y generalizing xs ks os with
  | nil => exact ⟨xs, ks, os, x, by simp, fun _ h => h⟩
  | cons pre edge _ ih =>
    cases x with
    | nil => simp at le
    | cons eq next tail =>
      cases edge.2.2.2.2.1
      cases next.2.2.2.2.1
      rw [← samePost edge next (pre.trans eq.symm)] at tail
      obtain ⟨zs, ms, qs, path, len, mem⟩ := ih tail (Nat.le_of_succ_le_succ le)
      exact ⟨zs, ms, qs, path, by simp only [List.length_cons]; omega, fun z h => List.mem_cons_of_mem _ (mem z h)⟩

private theorem still (y : PathOf (cycleEdge main) a s ys ls ps c v) : c = a := by
  induction y with
  | nil => rfl
  | cons _ edge _ ih => exact ih.trans edge.2.2.2.2.1.symm

/-- A run that is at the return address at its start only if it is empty. -/
private theorem ended {r : BitVec 64} (x : PathOf (cycleEdge main) a s xs ks os b u)
    (first : ∀ z ∈ xs, z.pre.regs._PC ≠ r) (ret : s.regs._PC = r) : xs = [] ∧ s = u := by
  cases x with
  | nil => exact ⟨rfl, rfl⟩
  | cons pre _ _ => exact absurd (by rw [pre]; exact ret) (first _ List.mem_cons_self)

/-- `Run.only` from the path alone. -/
theorem only_of_path {E : Env} {steps : Nat} {s t : State} (path : ∀ (main : Nat) (k : LinuxK), ∃ xs ks os,
    PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = steps ∧ ∀ st ∈ xs, Region.Within E st)
    (ret : t.regs._PC = E.ret) : Only E steps s t := by
  intro main k l ys ls ps v other first
  obtain ⟨xs, ks, os, path, len, each⟩ := path main k
  have le : ys.length ≤ steps := by
    apply Nat.le_of_not_lt
    intro more
    obtain ⟨zs, ms, qs, tail, sum, mem⟩ := rest path other (by omega)
    obtain ⟨none, _⟩ := ended tail (fun z h => first z (mem z h)) ret
    rw [none] at sum
    simp at sum
    omega
  obtain ⟨zs, ms, qs, tail, sum, mem⟩ := rest other path (by omega)
  have away : ∀ z ∈ zs, z.pre.regs._PC ≠ E.ret := fun z h => (each z (mem z h)).1
  cases still other
  exact ⟨le, fun back => (ended tail away back).2, zs, ms, qs, tail, by omega, away⟩

theorem Run.only {E : Env} {steps : Nat} {s t : State} (run : Run E steps s t) (ret : t.regs._PC = E.ret) :
    Only E steps s t :=
  only_of_path run.path ret

theorem Returns.always {plan : AccessPlan} {E : Env} {s : State} {scope : BitVec 64 → Prop} {steps : Nat}
    {fits : Nat → Prop} {Done : State → Prop} (h : Returns plan E s scope steps Done) (le : fits steps) :
    Always plan E s scope fits Done := by
  intro low lr
  obtain ⟨t, run, log, ret, done⟩ := h low lr
  exact ⟨steps, t, le, run, log, ret, done, Run.only run ret, Run.every run ret⟩

theorem Stops.always {plan : AccessPlan} {E : Env} {s : State} {scope : BitVec 64 → Prop}
    {Done : State → Prop} (h : Stops plan E s scope Done) : Always plan E s scope (fun _ => True) Done := by
  intro low lr
  obtain ⟨steps, t, run, log, ret, done⟩ := h low lr
  exact ⟨steps, t, trivial, run, log, ret, done, Run.only run ret, Run.every run ret⟩
end Paths

/-! ## The limits of the step counts

Acceptance puts these together. Each limit has the form `a + b * n`. -/
namespace Limit

theorem number (k n : Nat) : k ≤ k + 0 * n := by omega

theorem flat {x a n : Nat} (h : x ≤ a + 0 * n) : x ≤ a := by omega

theorem more {x a b a' b' n : Nat} (h : x ≤ a + b * n) (p : a ≤ a') (q : b ≤ b') : x ≤ a' + b' * n :=
  Nat.le_trans h (Nat.add_le_add p (Nat.mul_le_mul_right n q))

theorem add {x y a b a' b' n : Nat} (h : x ≤ a + b * n) (k : y ≤ a' + b' * n) :
    x + y ≤ (a + a') + (b + b') * n := by
  rw [Nat.add_mul]; omega

theorem branch {c : Prop} {_ : Decidable c} {x y m : Nat} (h : x ≤ m) (k : y ≤ m) : (if c then x else y) ≤ m := by
  split <;> assumption

theorem option {α : Type} {none : Nat} {some : α → Nat} {m : Nat} (h : none ≤ m) (k : ∀ x, some x ≤ m) (x : Option α) :
    @Option.rec α (fun _ => Nat) none some x ≤ m := by
  cases x
  · exact h
  · exact k _

theorem total (d : Nat → Nat) (b n : Nat) (h : ∀ i, d i ≤ b) : Loop.total d n ≤ b * n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Loop.total, Nat.mul_succ]; exact Nat.add_le_add ih (h n)

/-- A loop with at most `n` visits. `a` also covers the call without any. -/
theorem loop {skip enter last a b m n : Nat} {d final : Nat → Nat} (visits : m ≤ n) (back : ∀ i, d i ≤ b)
    (exit : ∀ i, final i ≤ last) (none : skip ≤ a) (some : enter + last ≤ a + b) :
    Loop.returnCost skip enter d final m ≤ a + b * n := by
  apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left b visits) a)
  cases m with
  | zero => simpa [Loop.returnCost] using none
  | succ m =>
    have := total d b m back
    have := exit m
    simp only [Loop.returnCost, Nat.mul_succ]; omega

/-- A search that tests the number of elements after each of them. -/
theorem search {skip enter back hit last a m n j : Nat} (length : m ≤ n) (none : skip ≤ a)
    (stop : enter + hit ≤ a + back) (exhausted : enter + last ≤ a + back) :
    Exit.steps skip enter back hit last m j ≤ a + back * n := by
  apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left back length) a)
  unfold Exit.steps
  split
  · omega
  · have : min j (m - 1) * back ≤ back * (m - 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.min_le_right ..)
    have : back * m = back * (m - 1) + back := by
      rw [← Nat.mul_succ]; congr 1; omega
    split <;> omega

/-- A search that tests the number of elements before each of them. -/
theorem headed {enter back hit last a m n j : Nat} (length : m ≤ n) (place : j ≤ m) (stop : enter + hit ≤ a + back)
    (exhausted : enter + last ≤ a) : Exit.headSteps enter back hit last m j ≤ a + back * n := by
  apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left back length) a)
  unfold Exit.headSteps
  split
  · have : j * back + back ≤ back * m := by
      rw [Nat.mul_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have : j * back ≤ back * m := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ place
    omega

theorem visits {α : Type} (hit : α → Bool) (xs : List α) : Loop.visits hit xs ≤ xs.length := Nat.min_le_left ..
theorem atLeft (m k : Nat) : min m k ≤ m := Nat.min_le_left ..
theorem zipped {α β : Type} (xs : List α) (ys : List β) : (xs.zip ys).length ≤ xs.length := by
  rw [List.length_zip]; exact Nat.min_le_left ..
theorem found {α : Type} (p : α → Bool) (xs : List α) : xs.findIdx p ≤ xs.length := List.findIdx_le_length
theorem foundZipped {α β : Type} (p : α × β → Bool) (xs : List α) (ys : List β) :
    (xs.zip ys).findIdx p ≤ xs.length := Nat.le_trans (found p _) (zipped xs ys)

end Limit
end CertiFFI.Card.Entry.CallSafety.Claim
end
