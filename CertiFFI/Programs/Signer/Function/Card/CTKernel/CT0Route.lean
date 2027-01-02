/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv

/-! Checked local routes. A branch selects a common successor, justified by the
single-cycle invariant update on *all* source states. A BL uses the linked word
and pays for the callee separately. The sentinel index count denotes return. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Route
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Std.Cycle CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export.CT0AluCard
open CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.TwoRunTable
open CertiFFI.Card.Walk.RegionRelLoop CertiFFI.Card.Walk.CT0Step
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (WordCore ObsKeep)
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (ct0V_of_words)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame (walkBaseM_obs)
open CT0KernelEnv
set_option autoImplicit false

structure Context where
  base : Text → BitVec 64
  ret : BitVec 64
  sec : Nat → Prop
  r0 : Regs

structure Point where
  secret : Nat → Bool
  holds : State → Prop

def Point.lab (p : Point) (c : Context) := kernelLLab p.secret c.sec p.holds

def Context.pc (c : Context) (t : Text) (i : Nat) : BitVec 64 :=
  if i = t.count then c.ret else c.base t + t.entry + BitVec.ofNat 64 (4 * i)

/-- The return sentinel belongs to a dynamic invocation. BL writes the
address of the following instruction to X30, independently of the address
to which the caller itself must eventually return. -/
def Context.child (c : Context) (caller : Text) (site : Nat) : Context :=
  { c with ret := c.base caller + caller.entry + BitVec.ofNat 64 (4 * (site + 1)) }

theorem Context.child_return (c : Context) (caller : Text) (site : Nat) (callee : Text)
    (within : site + 1 < caller.count) :
    (c.child caller site).pc callee callee.count = c.pc caller (site + 1) := by
  rw [Context.pc, ite_eq_left rfl, Context.pc, ite_eq_right (Nat.ne_of_lt within)]
  rfl

theorem Point.child_lab (p : Point) (c : Context) (caller : Text) (site : Nat) :
    p.lab (c.child caller site) = p.lab c := rfl

def At (p : Point) (pc : BitVec 64) : Prop := ∀ s, p.holds s → s.regs._PC = pc

/-- Decode invariants can rely on memory and encoding facts that are not
part of ObsKeep alone. Separate the register-only and translation updates. -/
structure Frames (D : State → Prop) (w : BitVec 32) : Prop where
  reg : ∀ s t, D s → ObsKeep s t → t.mem = s.mem →
    (t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∨ t.regs.«__ThisInstrEnc» = .__A64) →
    WordCore w t → D t
  fetch : ∀ s t (cfg : Cfg) pa upd, D s → ObsKeep s t →
    cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some cfg →
    okResult (translate cfg (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
    t.regs = fetchInstrRegs s.regs (fetchInstrGp (translate cfg (memOf s) fetchAccess s.regs._PC)) →
    t.mem = applyUpdate cfg.ee s.mem upd → WordCore w t → D t

/-- The shared instruction interface, without any region or CT0 certificate premise. -/
structure Word (c : Context) (w : BitVec 32) (p q : Point) where
  D : State → Prop
  E : State → Prop
  mid : Nat → Bool
  mono : ∀ i, p.secret i = true → mid i = true
  dec : SPairM eraseValue
    (kernelDLab p.secret c.sec w c.r0 D) (kernelDLab p.secret c.sec w c.r0 D)
    (kernelELab mid c.sec E) Eq
    (__DecodeExecute (real := Rat) .__A64 w : SailM Unit)
    (__DecodeExecute (real := Rat) .__A64 w)
  ok : ∀ s, (kernelDLab p.secret c.sec w c.r0 D).sinv s →
    ∃ u, (__DecodeExecute (real := Rat) .__A64 w : SailM Unit) s = .ok () u
  see : ∀ s u, SLow (p.lab c) s u →
    SLow (kernelDLab p.secret c.sec w c.r0 D) (seeReset s) (seeReset u) ∧
      FetchReady (fun a => ¬ c.sec a) (seeReset s) ∧ FetchReady (fun a => ¬ c.sec a) (seeReset u)
  up : ∀ s u, p.holds s → UserCycle Rat fullInventory s u → q.holds u
  prog : ∀ s, p.holds s → ∃ u, UserCycle Rat fullInventory s u
  frame : (∀ s u, D s → ObsKeep s u → WordCore w u → D u) ∨ Frames D w
  recover : ∀ (i : Fin 31), mid i.val = true → q.secret i.val = false →
    ∀ s u, q.holds s → q.holds u → Low (kernelLab mid c.sec) s u →
      s.regs.gpr[i] = u.regs.gpr[i]

abbrev Schedule (A B : SLab) := LockstepCert Rat fullInventory eraseValue A B

def Visible {A B : SLab} (K : Schedule A B) : Prop :=
  ∀ i, i ≤ K.steps → Loc.field ._PC ∈ (K.sched i).lab.pub

/-- Local instructions plus the exact dynamic cost of all nested calls. -/
structure Counted (c : Context) (n : Nat) (p q : Point) where
  lock : LockstepCert Rat fullInventory eraseValue (p.lab c) (q.lab c)
  calls : Nat
  exactSteps : lock.steps = n + calls
  /-- Only BL introduces a PC visibility obligation for a supplied schedule. -/
  calleePC : Prop
  visible : calleePC → Visible lock

variable {c : Context} {t : Text} {p q r : Point} {n m i j k : Nat}

theorem Visible.join {A B C : SLab} {a : Schedule A B} {b : Schedule B C}
    (x : Visible a) (y : Visible b) : Visible (a.seq b) := by
  intro i hi
  change i ≤ a.steps + b.steps at hi
  change Loc.field ._PC ∈ (if i ≤ a.steps then a.sched i else b.sched (i-a.steps)).lab.pub
  split
  · exact x _ (by omega)
  · exact y _ (by omega)

theorem Visible.short (a : Schedule (p.lab c) (q.lab c)) (le : a.steps ≤ 1) : Visible a := by
  intro i hi
  by_cases z : i = 0
  · rw [z, a.headEq]; exact kernelPub_pc _
  · have eq : i = a.steps := by omega
    rw [eq, a.tailEq]; exact kernelPub_pc _

theorem Word.weak {w : BitVec 32} (h : Word c w p q) :
    CT0ClaimV Rat fullInventory eraseValue
      (fun i => if i = 0 then p.lab c else kernelLLab h.mid c.sec q.holds) 1 := by
  rcases h.frame with simple | frames
  · let K := lockstepCert_of_kernelStep w p.secret h.mid c.sec c.r0 p.holds q.holds
      h.D h.E h.mono h.dec h.ok h.see h.up h.prog simple
    exact K.toCT0ClaimV
  · refine ct0ClaimV_iff.mpr ?_
    let L := fun i : Nat => if i = 0 then p.lab c else kernelLLab h.mid c.sec q.holds
    have hh := ct0V_of_words (real := Rat) (inv := fullInventory)
      (L := L) (D := fun _ => kernelDLab p.secret c.sec w c.r0 h.D)
      (E := fun _ => kernelELab h.mid c.sec h.E) (w := fun _ => w) (N := 1)
      (fun _ _ => h.dec) (fun _ _ => h.ok)
      (by intro i hi; have : i = 0 := by omega
          subst i; exact h.see)
      (by intro i hi; have : i = 0 := by omega
          subst i; exact h.up)
      (by intro i hi; have : i = 0 := by omega
          subst i; exact h.prog)
      (fun _ _ => rfl)
      (fun _ _ _ _ l => ⟨fun x hx => l.regs x (kernelPub_mono h.mono x hx),
        l.choice, l.occ, l.mem, trivial, trivial⟩)
      (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ l => l.1) (fun _ _ _ l => l.1)
      (fun _ _ s t l o m e v => ⟨v, walkBaseM_obs o l.2.1, frames.reg s t l.2.2 o m e v⟩)
      (fun _ _ s t cfg pa upd l o a b d m v =>
        ⟨v, walkBaseM_obs o l.2.1, frames.fetch s t cfg pa upd l.2.2 o a b d m v⟩)
      (fun _ _ _ _ l => kernelD_walk l)
      (fun _ _ => kernelPub_pc _) (fun _ _ => kernelPub_ok _) (fun _ _ => kernelPub_ok _)
      (fun _ _ => kernelPub_ctl _) (fun _ _ => kernelPub_bound _)
      (by intro i hi; unfold L; split <;> exact kernelPub_bound _)
    exact hh.2

/-- Restore only registers with a post-state proof of public equality. -/
theorem Word.restore {w : BitVec 32} (h : Word c w p q) {s u : State}
    (l : SLow (kernelLLab h.mid c.sec q.holds) s u) : SLow (q.lab c) s u := by
  refine ⟨⟨?_, l.1.choice, l.1.occ, l.1.mem, trivial, trivial⟩, l.2⟩
  intro x hx
  obtain ⟨bound, hk⟩ := List.mem_filter.mp hx
  by_cases k : kernelKeep h.mid x = true
  · exact l.1.regs x (List.mem_filter.mpr ⟨bound, k⟩)
  cases x <;> try exact absurd rfl k
  case gpr i =>
    simp only [kernelKeep, Bool.not_eq_true', Bool.not_eq_false] at k hk
    have eq := h.recover i k hk s u l.2.1 l.2.2 l.1
    simp only [Loc.copy, eq]
    have g : u.regs.gpr.set i.val u.regs.gpr[i] i.isLt = u.regs.gpr := by
      ext j hj
      by_cases e : i.val = j
      · subst j; simp
      · simp
    rw [g]

def Word.one {w : BitVec 32} (h : Word c w p q) : Counted c 1 p q := by
  let L := fun i : Nat => if i = 0 then p.lab c else q.lab c
  have hh : CT0ClaimV Rat fullInventory eraseValue L 1 := by
    intro s u t low a
    obtain ⟨v, b, obs, l⟩ := h.weak s u t low a
    exact ⟨v, b, obs, h.restore l⟩
  exact ⟨lockstepCert_of_ct0ClaimV_one hh, 0, rfl, True, fun _ => Visible.short _ (Nat.le_refl 1)⟩

def Counted.seq (a : Counted c n p q) (b : Counted c m q r) : Counted c (n+m) p r :=
  ⟨a.lock.seq b.lock, a.calls + b.calls, by
    change a.lock.steps + b.lock.steps = _
    rw [a.exactSteps, b.exactSteps]
    omega,
    a.calleePC ∧ b.calleePC, fun h => (a.visible h.1).join (b.visible h.2)⟩

def Counted.chain (S : Nat → Point) : ∀ l : Nat,
    (∀ a, a < l → Counted c 1 (S a) (S (a+1))) → Counted c l (S 0) (S l)
  | 0, _ => ⟨.refl _, 0, rfl, True, fun _ => Visible.short _ (Nat.zero_le 1)⟩
  | l+1, h => (chain S l (fun a ha => h a (Nat.lt_succ_of_lt ha))).seq (h l (by omega))

def Counted.loop (S : Nat → Point) (l : Nat)
    (h : ∀ a, a < l → Counted c n (S (a+1)) (S a)) : Counted c (n*l) (S l) (S 0) :=
  ⟨LockstepCert.loop (fun a => (S a).lab c) l (fun a ha => (h a ha).lock),
    ((List.finRange l).map fun a => (h a.val a.isLt).calls).sum, by
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [LockstepCert.loop, List.finRange_succ_last, List.map_append, List.map_map,
          List.sum_append, List.map_singleton, List.sum_singleton, Nat.mul_succ]
        change (h l _).lock.steps +
          (LockstepCert.loop (fun a => (S a).lab c) l
            (fun a ha => (h a (Nat.lt_succ_of_lt ha)).lock)).steps = _
        rw [(h l _).exactSteps, ih (fun a ha => h a (Nat.lt_succ_of_lt ha))]
        simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
        omega,
    ∀ a ha, (h a ha).calleePC, by
      intro vis
      induction l with
      | zero => rw [LockstepCert.loop]; exact Visible.short _ (Nat.zero_le 1)
      | succ l ih =>
        rw [LockstepCert.loop]
        exact ((h l _).visible (vis l _)).join
          (ih _ (fun a ha => vis a (Nat.lt_succ_of_lt ha)))⟩

/-- Relocation is resolved before executing the BL. Both endpoints are tied to PCs. -/
structure Call (c : Context) (t : Text) (i : Nat) (callee : Text) (p u : Point) where
  imm : BitVec 26
  target : Card.Walk.Table.destination (c.pc t i) imm = c.pc callee 0
  source : At p (c.pc t i)
  entry : At u (c.pc callee 0)
  step : Word c (Op.bl imm).encode p u

def Call.invoke {callee : Text} (h : Call c t i callee p q)
    (fn : CT0FnCert [callee] (q.lab c) (r.lab c)) : Counted c 1 p r :=
  ⟨h.step.one.lock.seq fn.lock, fn.lock.steps, rfl, Visible fn.lock,
    fun vis => (Visible.short h.step.one.lock (Nat.le_refl 1)).join vis⟩

def follows (t : Text) (i j : Nat) : Bool :=
  match t.flow i with
  | .next a | .jump a | .call _ a => a == (j : Int)
  | .branch a b => a == (j : Int) || b == (j : Int)
  | .indirect _ => j == t.count
  | .jumpReg _ | .callReg _ _ => false
  | .trap => false

def check (t : Text) (i last j : Nat) : Bool :=
  i ≤ last && last < t.count &&
    (List.range (last - i)).all (fun a => follows t (i+a) (i+a+1)) && follows t last j

def InstructionAt (c : Context) (t : Text) (i : Nat) (p q : Point) (f : Flow Int) : Type :=
  match f with
  | .call _ _ => Σ callee u, Call c t i callee p u × CT0FnCert [callee] (u.lab c) (q.lab c)
  | _ => Word c (t.words i) p q

def instructionAt {f : Flow Int} (h : InstructionAt c t i p q f) : Counted c 1 p q := by
  cases f with
  | call _ _ => exact h.2.2.1.invoke h.2.2.2
  | _ => exact h.one

def Instruction (c : Context) (t : Text) (i : Nat) (p q : Point) : Type :=
  InstructionAt c t i p q (t.flow i)

def instruction (h : Instruction c t i p q) : Counted c 1 p q :=
  instructionAt (f := t.flow i) (p := p) (q := q) (c := c) h

structure Span (c : Context) (t : Text) (i last j : Nat) (p q : Point) where
  S : Nat → Point
  start : S 0 = p
  finish : S (last - i+1) = q
  pc : ∀ a, a ≤ last - i → At (S a) (c.pc t (i+a))
  dest : At q (c.pc t j)
  word : ∀ a, a ≤ last - i → Instruction c t (i+a) (S a) (S (a+1))

/-- Indexed by entry and continuation indices. Inputs reduce to per-word
obligations and certificates of actual callees, including in loop bodies. -/
structure Route (c : Context) (t : Text) (i j : Nat) where
  localSteps : Nat
  Input : Point → Point → Type
  build : ∀ {p q}, Input p q → Counted c localSteps p q

def span (c : Context) (t : Text) (i last j : Nat) (_ok : check t i last j = true := by decide +kernel) :
    Route c t i j where
  localSteps := last - i+1
  Input := Span c t i last j
  build := by
    intro p q h
    have z := Counted.chain (c := c) h.S (last - i + 1)
      (fun a ha => instruction (h.word a (by omega)))
    rw [h.start, h.finish] at z
    exact z

def Route.seq (a : Route c t i j) (b : Route c t j k) : Route c t i k where
  localSteps := a.localSteps + b.localSteps
  Input p r := Σ q, a.Input p q × b.Input q r
  build h := (a.build h.2.1).seq (b.build h.2.2)

structure Iterations (a : Route c t i i) (l : Nat) (p q : Point) where
  S : Nat → Point
  start : S l = p
  finish : S 0 = q
  body : ∀ k, k < l → a.Input (S (k+1)) (S k)

def Route.loop (a : Route c t i i) (l : Nat) : Route c t i i where
  localSteps := a.localSteps * l
  Input := Iterations a l
  build := by
    intro p q h
    have z := Counted.loop h.S l (fun k hk => a.build (h.body k hk))
    rw [h.start, h.finish] at z
    exact z

def Route.cert (a : Route c t 0 t.count) (ct : CT1ListingSpec t) (h : a.Input p q) :
    CT0FnCert [t] (p.lab c) (q.lab c) :=
  ⟨⟨fun _ e => by cases List.mem_singleton.mp e; exact ct⟩, (a.build h).lock⟩

theorem Route.cert_visible (a : Route c t 0 t.count) (ct : CT1ListingSpec t) (h : a.Input p q)
    (calls : (a.build h).calleePC) : Visible (a.cert ct h).lock :=
  (a.build h).visible calls

/-- Feed a nested route to BL with the callee sentinel set to this site's
continuation. Point labels depend on the security context alone. -/
def Call.invokeRoute {callee : Text} (h : Call c t i callee p q)
    (a : Route (c.child t i) callee 0 callee.count) (ct : CT1ListingSpec callee)
    (input : a.Input q r) : Counted c 1 p r :=
  h.invoke (a.cert ct input)

theorem Call.invokeRoute_visible {callee : Text} (h : Call c t i callee p q)
    (a : Route (c.child t i) callee 0 callee.count) (ct : CT1ListingSpec callee)
    (input : a.Input q r) (calls : (a.build input).calleePC) :
    Visible (h.invokeRoute a ct input).lock :=
  (h.invokeRoute a ct input).visible (a.cert_visible ct input calls)

theorem Route.cert_steps (a : Route c t 0 t.count) (ct : CT1ListingSpec t) (h : a.Input p q) :
    (a.cert ct h).lock.steps = a.localSteps + (a.build h).calls :=
  (a.build h).exactSteps

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Route
end
