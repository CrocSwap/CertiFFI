/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Present.Closure
public noncomputable section
/-! A run reads only present bytes, or it ends in the missing-byte error.
User-exception handlers do not catch that error. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

namespace CertiFFI.Card.Replayed.Present
set_option autoImplicit false

/-- Every byte of every read is in memory at the time of that read. -/
@[expose] def BytesPresent : Mem → List Event → Prop
  | _, [] => True
  | m, e :: es =>
    (match e with
      | .memRead pa n _ _ _ => ∀ i, i < n → (m.get? (pa + i)).isSome
      | _ => True) ∧ BytesPresent (applyEvent m e) es

theorem bytesPresent_append : ∀ (a b : List Event) (m : Mem),
    BytesPresent m (a ++ b) ↔ BytesPresent m a ∧ BytesPresent (replayWrites a m) b
  | [], b, m => by simp [BytesPresent, replayWrites]
  | e :: a, b, m => by
    simp only [List.cons_append, BytesPresent]
    rw [bytesPresent_append a b]
    simp [replayWrites, and_assoc]

@[expose] def Missing {α : Type} (r : EStateM.Result (Sail.Error ArmFull.exception) St α) : Prop :=
  ∃ a t, r = .error (.OutOfMemoryRange a) t

@[expose] def ReadsPresent {α : Type} (p : M α) : Prop :=
  MemReify p ∧ ∀ s : St, BytesPresent s.mem (newEvents s (p s)) ∨ Missing (p s)

theorem ReadsPresent.of_same {α : Type} (p : M α)
    (same : ∀ s : St, (finSt (p s)).events = s.events ∧ (finSt (p s)).mem = s.mem) :
    ReadsPresent p := by
  refine ⟨MemReify.of_same p same, fun s => .inl ?_⟩
  rw [newEvents_of (d := []) (by rw [(same s).1, List.append_nil])]
  exact True.intro

theorem pr_pure {α : Type} (a : α) : ReadsPresent (pure a : M α) :=
  .of_same _ fun _ => ⟨rfl, rfl⟩
theorem pr_throw {α : Type} (e : Sail.Error ArmFull.exception) :
    ReadsPresent (EStateM.throw e : M α) := .of_same _ fun _ => ⟨rfl, rfl⟩
theorem pr_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) :
    ReadsPresent (readReg r : M α) := .of_same _ fun _ => ⟨rfl, rfl⟩
theorem pr_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    ReadsPresent (writeReg r v : M PUnit) := .of_same _ fun _ => ⟨rfl, rfl⟩
theorem pr_occ (n : Nat) : ReadsPresent (occLabel n : M ChoiceLabel) :=
  .of_same _ fun _ => ⟨rfl, rfl⟩
theorem pr_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    ReadsPresent (PreSail.chooseAt q l : M q.reflect) := .of_same _ fun _ => ⟨rfl, rfl⟩
theorem pr_choose (q : Sail.Primitive) : ReadsPresent (PreSail.choose q : M q.reflect) :=
  .of_same _ fun _ => ⟨rfl, rfl⟩

theorem pr_bind {α β : Type} (p : M α) (f : α → M β) (hp : ReadsPresent p)
    (hf : ∀ a, ReadsPresent (f a)) : ReadsPresent (p >>= f) := by
  refine ⟨mr_bind p f hp.1 (fun a => (hf a).1), fun s => ?_⟩
  obtain ⟨d1, e1, m1⟩ := hp.1 s
  have n1 : newEvents s (p s) = d1 := newEvents_of e1
  have h := hp.2 s
  rcases hps : p s with ⟨a, t⟩ | ⟨e, t⟩
  · rw [hps] at e1 m1 n1 h
    change t.events.toList = _ at e1
    change t.mem = _ at m1
    obtain ⟨d2, e2, m2⟩ := (hf a).1 t
    have n2 : newEvents t (f a t) = d2 := newEvents_of e2
    have n12 : newEvents s (f a t) = d1 ++ d2 :=
      newEvents_of (by rw [e2, e1, List.append_assoc])
    rw [bind_ok hps]
    rcases (hf a).2 t with h2 | h2
    · rcases h with h | ⟨_, _, h⟩
      · left
        rw [n12, bytesPresent_append]
        rw [n1] at h
        rw [n2, m1] at h2
        exact ⟨h, h2⟩
      · cases h
    · exact .inr h2
  · rw [hps] at h
    rw [bind_err hps]
    rcases h with h | ⟨a, u, h⟩
    · exact .inl h
    · cases h
      exact .inr ⟨a, t, rfl⟩

/-- The handler sees user exceptions only. -/
theorem pr_tryUser {α : Type} (p : M α) (h : ArmFull.exception → M α) (hp : ReadsPresent p)
    (hh : ∀ u, ReadsPresent (h u)) :
    ReadsPresent (PreSail.sailTryCatch p h : M α) := by
  have reify : MemReify (PreSail.sailTryCatch p h : M α) := by
    unfold PreSail.sailTryCatch
    exact mr_tryCatch _ _ hp.1 (fun e => by
      cases e <;> first | exact (hh _).1 | exact mr_throw _)
  refine ⟨reify, fun s => ?_⟩
  unfold PreSail.sailTryCatch
  obtain ⟨d1, e1, m1⟩ := hp.1 s
  have n1 : newEvents s (p s) = d1 := newEvents_of e1
  have ok := hp.2 s
  rcases hps : p s with ⟨a, t⟩ | ⟨e, t⟩
  · rw [hps] at ok
    change BytesPresent _ (newEvents s (EStateM.tryCatch p _ s)) ∨ Missing (EStateM.tryCatch p _ s)
    rw [try_ok hps]
    exact ok
  · rw [hps] at e1 m1 n1 ok
    change BytesPresent _ (newEvents s (EStateM.tryCatch p _ s)) ∨ Missing (EStateM.tryCatch p _ s)
    rw [try_err hps]
    cases e with
    | User u =>
      change t.events.toList = _ at e1
      change t.mem = _ at m1
      obtain ⟨d2, e2, m2⟩ := (hh u).1 t
      have n2 : newEvents t (h u t) = d2 := newEvents_of e2
      have n12 : newEvents s (h u t) = d1 ++ d2 :=
        newEvents_of (by rw [e2, e1, List.append_assoc])
      change BytesPresent _ (newEvents s (h u t)) ∨ Missing (h u t)
      rcases (hh u).2 t with h2 | h2
      · rcases ok with ok | ⟨_, _, ok⟩
        · left
          rw [n12, bytesPresent_append]
          rw [n1] at ok
          rw [n2, m1] at h2
          exact ⟨ok, h2⟩
        · cases ok
      · exact .inr h2
    | _ => exact ok

theorem pr_log (e : Event) (quiet : quietEvent e = true) :
    ReadsPresent (PreSail.logEvent e : M Unit) := by
  refine ⟨mr_log e (by cases e <;> first | rfl | exact quiet), fun s => .inl ?_⟩
  have n : newEvents s (PreSail.logEvent e s) = [e] :=
    newEvents_of (by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, finSt])
  rw [n]
  cases e <;> first | exact ⟨True.intro, True.intro⟩ | cases quiet

private theorem byteCases (addr : Nat) (s : St) :
    (∃ v, (PreSail.readByte (ue := ArmFull.exception) addr : M _) s = .ok v s) ∨
    (PreSail.readByte (ue := ArmFull.exception) addr : M _) s =
      .error (.OutOfMemoryRange addr) s := by
  have eq : (PreSail.readByte (ue := ArmFull.exception) addr : M _) s =
      match s.mem.get? addr with
      | some b => .ok b s
      | none => .error (.OutOfMemoryRange addr) s := by
    simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
    cases s.mem.get? addr <;> rfl
  rw [eq]
  cases s.mem.get? addr with
  | none => exact .inr rfl
  | some v => exact .inl ⟨v, rfl⟩

theorem readByte_present {addr : Nat} {s t : St} {b : BitVec 8}
    (h : (PreSail.readByte (ue := ArmFull.exception) addr : M _) s = .ok b t) :
    (s.mem.get? addr).isSome := by
  have eq : (PreSail.readByte (ue := ArmFull.exception) addr : M _) s =
      match s.mem.get? addr with
      | some b => .ok b s
      | none => .error (.OutOfMemoryRange addr) s := by
    simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
    cases s.mem.get? addr <;> rfl
  rw [eq] at h
  cases hit : s.mem.get? addr with
  | none => rw [hit] at h; cases h
  | some v => rfl

/-- Reading `n` bytes finds them all, or fails on a missing one. -/
theorem readBytes_present : ∀ (n addr : Nat) (s : St),
    (∀ i, i < n → (s.mem.get? (addr + i)).isSome) ∨
      ∃ a, (PreSail.readBytes (ue := ArmFull.exception) n addr : M _) s =
        .error (.OutOfMemoryRange a) s
  | 0, _, _ => .inl fun _ h => absurd h (Nat.not_lt_zero _)
  | 1, addr, s => by
    rw [PreSail.readBytes.eq_2]
    rcases PreSail.readByte_state (ue := ArmFull.exception) addr s with ⟨b, hb⟩ | ⟨e, he⟩
    · left
      intro i hi
      have : i = 0 := by omega
      subst this
      exact readByte_present hb
    · right
      rcases byteCases addr s with ⟨v, h⟩ | h
      · rw [h] at he; cases he
      · exact ⟨addr, by rw [bind_err h]⟩
  | k + 2, addr, s => by
    rw [PreSail.readBytes.eq_3 addr (k + 1) (by omega)]
    rcases byteCases addr s with ⟨b, hb⟩ | he
    · rcases readBytes_present (k + 1) (addr + 1) s with rest | ⟨a, rest⟩
      · left
        intro i hi
        cases i with
        | zero => exact readByte_present hb
        | succ i =>
          have := rest i (by omega)
          rwa [show addr + 1 + i = addr + (i + 1) by omega] at this
      · right
        exact ⟨a, by rw [bind_ok hb, bind_err rest]⟩
    · right
      exact ⟨addr, by rw [bind_err he]⟩

theorem pr_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    ReadsPresent (PreSail.sail_mem_read req : M _) := by
  refine ⟨mr_memRead req, fun s => ?_⟩
  let ev : Event := .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  let s1 : St := {s with events := s.events.push ev}
  have log : (PreSail.logEvent ev : M Unit) s = .ok () s1 := rfl
  have unf : (PreSail.sail_mem_read req : M _) s =
      ((PreSail.logEvent ev : M Unit) >>= fun _ =>
        (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
          fun v => pure (.Ok v)) s := rfl
  rcases readBytes_present n req.pa.toNat s1 with all | ⟨a, miss⟩
  · left
    have nev : newEvents s ((PreSail.sail_mem_read req : M _) s) = [ev] := by
      obtain ⟨d, e, _⟩ := mr_memRead req s
      rw [newEvents_of e]
      rw [unf, bind_ok log] at e
      rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat s1 with
        ⟨v, hv⟩ | ⟨er, he⟩
      · rw [bind_ok hv] at e
        have : s1.events.toList = s.events.toList ++ d := e
        simpa [s1] using this.symm
      · rw [bind_err he] at e
        have : s1.events.toList = s.events.toList ++ d := e
        simpa [s1] using this.symm
    rw [nev]
    exact ⟨all, True.intro⟩
  · right
    exact ⟨a, s1, by rw [unf, bind_ok log, bind_err miss]⟩

theorem pr_memWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    ReadsPresent (PreSail.sail_mem_write req : M _) := by
  refine ⟨mr_memWrite req, fun s => .inl ?_⟩
  have nev : newEvents s ((PreSail.sail_mem_write req : M _) s) =
      [.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag] := by
    apply newEvents_of
    unfold PreSail.sail_mem_write
    cases hv : req.value with
    | none =>
      simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
        bind, EStateM.bind, pure, EStateM.pure, finSt]
    | some v =>
      simp only [PreSail.logEvent, PreSail.writeBytes, modify, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, bind, EStateM.bind]
      rw [forM_insert]
      simp [pure, EStateM.pure, finSt]
  rw [nev]
  exact ⟨True.intro, True.intro⟩

theorem readsPresentClosed : ClosedUser @ReadsPresent where
  pure := pr_pure
  bind := pr_bind
  throw := pr_throw
  readReg := pr_readReg
  writeReg := pr_writeReg
  logEvent := pr_log
  occLabel := pr_occ
  chooseAt := pr_chooseAt
  choose := pr_choose
  memRead := pr_memRead
  memWrite := pr_memWrite
  tryUser := pr_tryUser

end CertiFFI.Card.Replayed.Present
