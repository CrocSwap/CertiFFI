/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.Simulation

/-! Interrupted runs that may still be going on, while others write to memory. `simulate` speaks of an interrupted run that
returns. `prefixes` speaks of every interrupted run that has not returned before. It stands at some point of the certified
run, and each instruction that it has completed is one of the certified run. -/
public section
namespace CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source Label)
open OSWitness.Standard.SealStep (PathOf)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
set_option autoImplicit false

variable {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k l q : LinuxK} {s t : State} {ps xs : List RunStep} {ks : List LinuxK} {os : List Source}
variable {p st : RunStep} {o : Source} {ret : VA} {r : Launch} {D : DeploymentConstraints r.os}

theorem samePC (regs : userRegs s = userRegs t)
    (a : s.regs.PSTATE.EL = 0#2) (b : t.regs.PSTATE.EL = 0#2) : s.regs._PC = t.regs._PC := by
  have eq := congrArg (fun u => u.pc) regs
  simpa only [userRegs,IsaWitness.Std.UserView.projRegs,a,b,beq_self_eq_true,ite_true] using eq

private theorem advance (h : candidate r D P Config l st o q) (attempt : FetchAttempt st o)
    (base : Config k s) (valid : Config l st.pre) (sync : Near P k s ps l st.pre)
    (supply : Supported P Config k ps)
    (head : st.pre.regs.PSTATE.EL = 0#2 → ∃ p rest, ps = p :: rest ∧ p.pre = s) :
    Config q st.post ∧
    ((o ≠ .user ∧ reflects ps st o ∧ Near P k s ps q st.post) ∨
      ∃ p rest, ps = p :: rest ∧ (o = .user ∨ ∃ t, o = .entry t) ∧
        st.pre.regs.PSTATE.EL = 0#2 ∧ subchange p st o ∧ Same P k p.post q st.post) := by
  rcases h with ⟨rfl,_,_,_,rfl,cyc,el,last⟩ | ⟨ne,_,_,laws,restore⟩
  · obtain ⟨p,rest,rfl,rfl⟩ := head el
    obtain ⟨post,change,cfg⟩ :=
      (supply p (by simp)).cycle base l st valid (.inr (attempt (.inl rfl))) sync.head cyc el last
    exact ⟨cfg,.inr ⟨p,rest,rfl,.inl rfl,el,change,post⟩⟩
  refine ⟨restore.config,?_⟩
  cases o with
  | user => exact (ne rfl).elim
  | entry t =>
    have ent : EntryStep Rat st.pre t := laws.2.1
    obtain ⟨p,rest,rfl,rfl⟩ := head ent.2.1
    obtain ⟨effect,change⟩ := (supply p (by simp)).entry base l st t valid (.inr (attempt (.inr ⟨t,rfl⟩))) sync.head ent
    have kept : Same P l t q st.post := restore.kept
    rcases effect with ok|retry
    · exact .inr ⟨p,rest,rfl,.inr ⟨t,rfl⟩,ent.2.1,change,ok.trans kept⟩
    · exact .inl ⟨ne,fun v hv => ⟨p,rest,rfl,change v hv⟩,retry.head.move kept⟩
  | wake | repark | environment =>
    exact .inl ⟨ne,fun _ hv => False.elim hv.2,sync.move restore.kept⟩

/-- Somebody else writes to memory between two steps of this thread: another thread, another program or a device. The
registers and the declared memory `P` stay as they are, and the conditions on the machine (`Config`: settings, page
tables, access to `P`) still hold. Any other byte may change, and so may the kernel's record, for example because another
thread maps other memory. -/
structure Others (P : VA → Prop) (Config : LinuxK → State → Prop) (k : LinuxK) (st : RunStep) (o : Source)
    (l : LinuxK) : Prop where
  source : o = .environment
  regs : st.post.regs = st.pre.regs
  bytes : ∀ v, TagClosed P v → content k st.pre v = content l st.post v
  config : Config k st.pre → Config l st.post

theorem Others.same (h : Others P Config k st o l) : Same P k st.pre l st.post := by
  obtain ⟨_, regs, bytes, _⟩ := h
  exact ⟨by unfold userRegs IsaWitness.Std.UserView.projRegs; rw [regs], bytes⟩

/-- A step of the thread or of Linux, or a write by others. -/
@[expose] def Shared (r : Launch) (D : DeploymentConstraints r.os) (P : VA → Prop) (Config : LinuxK → State → Prop) : Edge :=
  fun k st o l => atConfig r D P Config k st o l ∨ Others P Config k st o l

/-- Like `Matches`, for a run that may still be going on: the last list is what the certified run has left. An instruction
that was interrupted in its middle may have written a part of its bytes. -/
inductive Along (P : VA → Prop) (k : LinuxK) :
    List RunStep → List RunStep → List LinuxK → List Source → List RunStep → Prop
  | stop (ps : List RunStep) (l : LinuxK) : Along P k ps [] [l] [] ps
  | pause {ps xs ks os l q st o todo} :
      o ≠ .user → reflects ps st o → Along P k ps xs (q :: ks) os todo →
      Along P k ps (st :: xs) (l :: q :: ks) (o :: os) todo
  | commit {ps xs ks os l q todo} {p st : RunStep} {o} :
      (o = .user ∨ ∃ t, o = .entry t) → st.pre.regs.PSTATE.EL = 0#2 → p.pre.regs._PC = st.pre.regs._PC →
      subchange p st o → Same P k p.post q st.post → Along P k ps xs (q :: ks) os todo →
      Along P k (p :: ps) (st :: xs) (l :: q :: ks) (o :: os) todo

/-- The instructions that this thread has completed in user mode, without those that ended in an exception. `Along.commit`
counts both kinds. -/
@[expose] def completed : List Source → Nat
  | [] => 0
  | .user :: os => completed os + 1
  | _ :: os => completed os

/-- However often the run is interrupted: it completes no more instructions than the certified run has. -/
theorem Along.limit {todo : List RunStep} (h : Along P k ps xs ks os todo) : completed os + todo.length ≤ ps.length := by
  induction h with
  | stop => simp [completed]
  | @pause _ _ _ _ _ _ _ o _ ne _ _ ih => cases o <;> simp_all [completed]
  | @commit _ _ _ _ _ _ _ _ _ o _ _ _ _ _ _ ih => cases o <;> simp only [completed, List.length_cons] <;> omega

/-- Where an interrupted run stands. `done` is what it has completed of the certified run, `todo` is what is left. -/
theorem prefixes {z u : State} {refK : List LinuxK} {refO : List Source} {m : LinuxK}
    (actual : PathOf (Shared r D P Config) l t xs ks os m u)
    (before : ∀ a ∈ xs, ¬ CardReturned ret a.pre)
    (ref : PathOf (user r.main) k s ps refK refO k z)
    (last : CardReturned ret z)
    (supply : Supported P Config k ps) (base : Config k s) (cfg : Config l t)
    (sync : Near P k s ps l t) :
    ∃ done todo mid ka oa kb ob, ps = done ++ todo ∧ Along P k ps xs ks os todo ∧
      PathOf (user r.main) k s done ka oa k mid ∧ PathOf (user r.main) k mid todo kb ob k z ∧
      Near P k mid todo m u ∧ Config m u ∧ Configured Config xs ks ∧ FetchesOK xs os := by
  induction actual generalizing s ps refK refO with
  | nil =>
    exact ⟨[], ps, s, _, _, _, _, rfl, .stop _ _, .nil _ _, ref, sync, cfg, by simp [Configured], by simp [FetchesOK]⟩
  | @cons l q m t u st o tail kern labels eq action next ih =>
    subst t
    have notYet := before st (by simp)
    have later : ∀ a ∈ tail, ¬ CardReturned ret a.pre :=
      fun a ha => before a (List.mem_cons_of_mem st ha)
    have head : st.pre.regs.PSTATE.EL = 0#2 → ∃ p rest, ps = p :: rest ∧ p.pre = s := by
      intro el
      cases ref with
      | nil => exact (notYet ⟨el,(samePC sync.regs last.1 el).symm.trans last.2⟩).elim
      | cons eq _ _ => exact ⟨_,_,rfl,eq⟩
    have ksHead : ∃ rest, kern = q :: rest := by cases next <;> exact ⟨_,rfl⟩
    obtain ⟨_,rfl⟩ := ksHead
    rcases action with action | other
    · obtain ⟨attempt,cand⟩ := action cfg
      have need : FetchNeed st o := by
        intro hu el
        obtain ⟨p,rest,rfl,rfl⟩ := head el
        exact (supply p (by simp)).fetch base l st cfg (.inr (attempt (.inl hu))) sync.head el
      obtain ⟨valid,move⟩ := advance (cand need) attempt base cfg sync supply head
      rcases move with ⟨pause,change,aligned⟩|⟨p,rest,rfl,kind,el,change,aligned⟩
      · obtain ⟨done, todo, mid, ka, oa, kb, ob, eq, matched, first, second, near, fin, validTail, okTail⟩ :=
          ih later ref supply base valid aligned
        refine ⟨done, todo, mid, ka, oa, kb, ob, eq, .pause pause change matched, first, second, near, fin,
          validTail.cons cfg, okTail.cons need⟩
      · cases ref with
        | cons eq step path =>
          have same := step.2.2.2.2.1
          subst_vars
          have nextBase : Config _ p.post :=
            ((supply p (by simp)).cycle base _ p base (.inl rfl) ⟨rfl,fun _ _ => .inl rfl⟩ step.2.2.2.2.2.1
              step.2.2.2.2.2.2.1 step.2.2.2.2.2.2.2).2.2
          obtain ⟨done, todo, mid, ka, oa, kb, ob, eq, matched, first, second, near, fin, validTail, okTail⟩ :=
            ih later path (fun a ha => supply a (List.mem_cons_of_mem p ha)) nextBase valid aligned.near
          exact ⟨p :: done, todo, mid, _, _, kb, ob, by rw [eq]; rfl, .commit kind el (samePC sync.regs step.2.2.2.2.2.2.1 el) change aligned matched,
            .cons rfl step first, second, near, fin, validTail.cons cfg, okTail.cons need⟩
    · obtain ⟨done, todo, mid, ka, oa, kb, ob, eq, matched, first, second, near, fin, validTail, okTail⟩ :=
        ih later ref supply base (other.config cfg) (sync.move other.same)
      obtain ⟨rfl, _, _, _⟩ := other
      exact ⟨done, todo, mid, ka, oa, kb, ob, eq, .pause (by simp) (fun _ hv => False.elim hv.2) matched, first, second,
        near, fin, validTail.cons cfg, okTail.cons (fun h => by simp at h)⟩

end CertiFFI.Card.Interrupt.Entry
end
