/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryInterrupted
public import CertiFFI.Card.Interrupt.Counted

/-! Interrupt rounds on one recorded machine, for any function: one round `s → t` and one round
`t → t` give a machine on which every number of rounds can happen. User steps before and after the
rounds join to one run. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.RoundMachine
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealHardware IsaWitness.Std.MemModel
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Runtime.EntryCard
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {P : VA → Prop}
  {controls Ready : State → Prop} {k : LinuxK} {n : Nat} {s₀ s t u : State}
  {steps : List (RunStep × Source)} {ret : VA}

/-- One round `s → t` and one round `t → t` are enough: on one machine every number of rounds from
`s` can happen. Every entry step ends in `t`. The user cycles of the machine are recorded ones, and
its kernel edges are `atomic`. -/
theorem machine {a₁ b₁ a₂ b₂ : RunStep} {x y : State}
    (first : Round r D P controls Ready k s t a₁ b₁ x)
    (more : Round r D P controls Ready k t t a₂ b₂ y) :
    ∃ atomic : Edge, (∀ C : ChipMemConfig, Machine r D P controls (recordedSys r.main atomic) C) ∧
      ∀ n, ∃ steps w, Rounds r D P controls Ready k n s steps w ∧ w = (if n = 0 then s else t) ∧
        (∀ a ∈ steps, (recordedSys r.main atomic).step k a.1 (none,a.2) k) ∧
        (∀ a ∈ steps, ∀ e, a.2 = .entry e → a.1.post = t) := by
  let edges : List (RunStep × Source) :=
    [(a₁,.environment),(b₁,.entry x),(a₂,.environment),(b₂,.entry y)]
  have stay : ∀ n, ∃ steps, (∀ a ∈ steps, a ∈ edges) ∧
      Rounds r D P controls Ready k n t steps t := by
    intro n
    induction n with
    | zero => exact ⟨[],by simp,.done t⟩
    | succ n ih =>
      obtain ⟨steps,sub,rs⟩ := ih
      refine ⟨_,?_,.round more rs⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      · exact sub a mem
  have ends : ∀ a ∈ edges, ∀ e, a.2 = .entry e → a.1.post = t := by
    intro a mem e eq
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · cases eq
    · exact first.stop
    · cases eq
    · exact more.stop
  refine ⟨edgesOf k edges,fun C => recordedMachine C ?_,fun n => ?_⟩
  · rintro a st src c ⟨rfl,rfl,mem⟩
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact first.arrived
    · exact first.handled
    · exact more.arrived
    · exact more.handled
  · cases n with
    | zero => exact ⟨[],s,.done s,rfl,by simp,by simp⟩
    | succ n =>
      obtain ⟨steps,sub,rs⟩ := stay n
      have sub' : ∀ a ∈ (a₁,Source.environment) :: (b₁,Source.entry x) :: steps, a ∈ edges := by
        intro a mem
        rcases List.mem_cons.mp mem with rfl | mem
        · simp [edges]
        rcases List.mem_cons.mp mem with rfl | mem
        · simp [edges]
        · exact sub a mem
      exact ⟨_,t,.round first rs,by simp,fun a mem => .inr ⟨rfl,rfl,rfl,sub' a mem⟩,
        fun a mem => ends a (sub' a mem)⟩

/-- The kernel steps of `n` rounds: `n` times an interrupt arrives, and the processor takes it to
`e` and the kernel returns. -/
theorem sources (h : Rounds r D P controls Ready k n s steps t) :
    ∃ es : List State, es.length = n ∧
      steps.map (·.2) = es.flatMap fun e => [.environment,.entry e] := by
  induction h with
  | done => exact ⟨[],rfl,rfl⟩
  | @round _ _ _ _ _ _ e _ _ _ ih =>
    obtain ⟨es,len,eq⟩ := ih
    exact ⟨e :: es,by simp [len],by simp [eq]⟩

/-- After each entry step the processor is back at EL0. -/
theorem levels (el : ∀ v, Ready v → v.regs.PSTATE.EL = 0#2)
    (h : Rounds r D P controls Ready k n s steps t) :
    ∀ a ∈ steps, ∀ e, a.2 = .entry e → a.1.post.regs.PSTATE.EL = 0#2 := by
  induction h with
  | done => simp
  | round one _ ih =>
    intro a mem e eq
    rcases List.mem_cons.mp mem with rfl | mem
    · cases eq
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (congrArg (fun z : State => z.regs.PSTATE.EL) one.stop).trans (el _ one.again)
    · exact ih a mem e eq

/-- Steps of the function itself from `s` to `u`: each fetch is clean, and before each step the
function has not returned to `ret`. -/
structure Part (M : RealSys) (k : LinuxK) (ret : VA) (s : State) (xs : List RunStep)
    (ls : List (Option CycleObs × Source)) (u : State) : Prop where
  path : ∃ ks, RealPath M k s xs ks ls k u
  users : ∀ o ∈ ls, o.2 = .user
  clean : ∀ st ∈ xs, NoResidual.AtFetch st.pre
  early : ∀ st ∈ xs, ¬ CardReturned ret st.pre

variable {M : RealSys} {xs ys : List RunStep} {ls ms : List (Option CycleObs × Source)}

/-- No step at all: the interrupts come at the entry. -/
theorem Part.nil : Part M k ret s [] [] s :=
  ⟨⟨_,.nil _ _⟩,by simp,by simp,by simp⟩

theorem append {l m : LinuxK} {ks qs : List LinuxK} (a : RealPath M k s xs ks ls l t)
    (b : RealPath M l t ys qs ms m u) : ∃ ps, RealPath M k s (xs ++ ys) ps (ls ++ ms) m u := by
  induction a with
  | nil => exact ⟨_,b⟩
  | cons eq step _ ih =>
    obtain ⟨ps,rest⟩ := ih b
    exact ⟨_,.cons eq step rest⟩

theorem lengths {l : LinuxK} {ks : List LinuxK} (a : RealPath M k s xs ks ls l t) :
    xs.length = ls.length := by
  induction a with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem fetches (len : xs.length = ls.length) (a : Fetches xs ls) (b : Fetches ys ms) :
    Fetches (xs ++ ys) (ls ++ ms) := by
  intro i st label pos obs
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt] at pos
    rw [List.getElem?_append_left (len ▸ lt)] at obs
    exact a i st label pos obs
  · have le := Nat.le_of_not_lt lt
    rw [List.getElem?_append_right le] at pos
    rw [List.getElem?_append_right (len ▸ le), ← len] at obs
    exact b _ st label pos obs

theorem Part.fetches (a : Part M k ret s xs ls t) : Fetches xs ls :=
  fun _ st _ pos _ _ => a.clean st (List.mem_of_getElem? pos)

/-- User steps, `n` rounds and user steps again are one run of the machine. Its interrupts are
exactly those of the rounds. -/
theorem assembly (before : Part M k ret s₀ xs ls s)
    (rounds : Rounds r D P controls Ready k n s steps t)
    (edges : ∀ a ∈ steps, M.step k a.1 (none,a.2) k) (init : Ready s)
    (el : ∀ v, Ready v → v.regs.PSTATE.EL = 0#2) (out : ∀ v, Ready v → v.regs._PC ≠ ret)
    (after : Part M k ret t ys ms u) :
    ∃ zs os, zs = xs ++ (steps.map (·.1) ++ ys) ∧
      os = ls ++ (steps.map (fun a => (none,a.2)) ++ ms) ∧
      (∃ ks, RealPath M k s₀ zs ks os k u) ∧ Fetches zs os ∧
      arrivals zs (os.map Prod.snd) = n ∧
      Interrupts n (ls.map Prod.snd) (ms.map Prod.snd) zs (os.map Prod.snd) ∧
      (∀ a ∈ zs.zip (os.map Prod.snd), ∀ e, a.2 = .entry e → a ∈ steps) ∧
      (∀ st ∈ zs, ¬ CardReturned ret st.pre) := by
  obtain ⟨_,front⟩ := before.path
  obtain ⟨_,back⟩ := after.path
  obtain ⟨_,middle⟩ := rounds.before edges back
  have len := lengths front
  have plain : ∀ {os : List (Option CycleObs × Source)}, (∀ o ∈ os, o.2 = .user) →
      ∀ o ∈ os.map Prod.snd, o = .user := by
    intro os all o mem
    obtain ⟨a,at_,rfl⟩ := List.mem_map.mp mem
    exact all a at_
  have labels : (ls ++ (steps.map (fun a => ((none : Option CycleObs),a.2)) ++ ms)).map Prod.snd =
      ls.map Prod.snd ++ (steps.map (·.2) ++ ms.map Prod.snd) := by simp
  have only : ∀ a ∈ (xs ++ (steps.map (·.1) ++ ys)).zip
      (ls.map Prod.snd ++ (steps.map (·.2) ++ ms.map Prod.snd)), ∀ e, a.2 = .entry e →
      a ∈ steps := by
    intro a mem e eq
    rw [List.zip_append (by simp [len]), List.zip_append (by simp), List.zip_map',
      List.map_id'] at mem
    rcases List.mem_append.mp mem with mem | mem
    · rw [plain before.users _ (List.of_mem_zip mem).2] at eq; cases eq
    rcases List.mem_append.mp mem with mem | mem
    · exact mem
    · rw [plain after.users _ (List.of_mem_zip mem).2] at eq; cases eq
  refine ⟨_,_,rfl,rfl,append front middle,?_,?_,⟨?_,?_⟩,?_,?_⟩
  · refine fetches len before.fetches (fetches (by simp) ?_ after.fetches)
    intro i st label pos obs
    simp only [List.getElem?_map, Option.map_eq_some_iff] at pos obs
    obtain ⟨a,at_,rfl⟩ := pos
    obtain ⟨b,same,rfl⟩ := obs
    cases at_.symm.trans same
    exact rounds.fetches a (List.mem_of_getElem? at_)
  · rw [labels]
    have count := rounds.count ys _ (plain after.users)
    have zero : arrivals xs (ls.map Prod.snd) = 0 := by
      unfold arrivals
      rw [List.countP_eq_zero]
      intro a mem
      rw [plain before.users _ (List.of_mem_zip mem).2]
      simp
    unfold arrivals at count zero ⊢
    rw [List.zip_append (by simp [len]), List.countP_append, zero, Nat.zero_add]
    exact count
  · obtain ⟨es,size,eq⟩ := sources rounds
    exact ⟨es,size,by rw [labels,eq,List.append_assoc]⟩
  · intro a mem e eq
    rw [labels] at mem
    exact levels el rounds a (only a mem e eq) e eq
  · rw [labels]; exact only
  · intro st mem
    rcases List.mem_append.mp mem with mem | mem
    · exact before.early st mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨a,at_,rfl⟩ := List.mem_map.mp mem
      exact rounds.waiting out init a at_
    · exact after.early st mem

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.RoundMachine
end
