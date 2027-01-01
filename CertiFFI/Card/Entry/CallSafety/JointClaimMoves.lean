/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimBothTold
/-! # The example of a function that makes a block larger or smaller
As `Header.ExampleGives`, for `.moves` (`realloc`, or one of the program's own). The certificate would hold, too, if this function always answered NULL, if our function never called it, or if it called it only with NULL as the block. So the author shows ONE call that meets all conditions, in which our function calls it with a REAL block, and in which a block of the new size fits.
Where that block may come from: from the caller, or from a call before in the same run, for example `malloc`. For each call before the author shows the answer in `Header.Answered`, as for `ExampleTold`.
`both_moves` puts it together: that call and ONE memory of the library, all assumptions about functions with system calls hold, our function comes to its call, and both answers can come there: NULL, with the old block still given out, and a new block, with the old one gone.
WHAT IT DOES NOT SAY: that the new block stands at another address than the old one (it may stand at the same); that a real allocator gives a block here; that several assumed functions really belong to one allocator; anything about assumptions on functions without system calls in calls that this example doesn't make. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- See the head of this file. The judge asks for it beside the certificate, for each assumed function number `k` that moves a block. `load`: the word of the certificate, as in `ExampleGives`; the judge always writes it.
ALONE IT SAYS TOO LITTLE: that the header is sound (`Assumption.sound`) is not in it. It could be shown for a header whose assumptions nobody can keep. The certificate holds that part, and `both_moves` asks for it.
`arg 64 v r ≠ 0#64`: the old block is not NULL. `ComesTo` holds what our function owes, so it is a block that is given out at that moment. The new one comes out of the library's memory and the old block together. -/
def Header.ExampleMoves (H : Header) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load := .anywhere) : Prop :=
  H.InOneCall allowed stack handed load fun base E s own a x how h v => ∃ r z al p,
    H.ComesTo models base E s own k a x how h v ∧ H.Answered models base E s own h ∧ a.outside = .system (.moves r z al) ∧ arg 64 v r ≠ 0#64 ∧
      Fitting E (fun q => own.bytes h q ∨ own.Block h (arg 64 v r) q) own.errno v p (z.of v) al
/-- `ExampleMoves` for a header in which a function lends memory: `check` asks for this form there, and refuses the other one. -/
def Header.ExampleMovesLending (H : Header) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load := .anywhere) : Prop :=
  H.InOneCallLending allowed stack handed load id fun base E s own a x how h v => ∃ r z al p,
    H.ComesTo models base E s own k a x how h v ∧ H.Answered models base E s own h ∧ a.outside = .system (.moves r z al) ∧ arg 64 v r ≠ 0#64 ∧
      Fitting E (fun q => own.bytes h q ∨ own.Block h (arg 64 v r) q) own.errno v p (z.of v) al
/-- `both_moves` and its conclusions hold for it through this. -/
theorem Header.ExampleMovesLending.plain {H : Header} {k : Nat} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} {load : Load}
    (ex : H.ExampleMovesLending k models allowed stack handed load) : H.ExampleMoves k models allowed stack handed load := Header.InOneCallLending.plain ex

/-- One call, one memory of the library, both answers; for a function that may not come back only the one with a block, for it never answers NULL. -/
theorem both_moves (H : Header) {load : Load} (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat))
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true) (fair : Each (fun a m => a.says.Fair m) H.assumed models) (ex : H.ExampleMoves k models allowed stack handed load)
    (bound : H.slots = [] := by rfl) :
    ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held),
      H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m load ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      ∃ a x how h v r z al p, H.ComesTo models base E s own k a x how h v ∧ H.Answered models base E s own h ∧ a.outside = .system (.moves r z al) ∧
        arg 64 v r ≠ 0#64 ∧ (∃ n, own.given h (arg 64 v r) n) ∧
        (match a.says.mayEnd with | false => ∃ t d, Returns a.outside E v t d own h ∧ arg 64 t 0 = 0#64 | true => True) ∧
        ∃ t d, Returns a.outside E v t d own h ∧ arg 64 t 0 = p ∧ p ≠ 0#64 ∧ own.GoesOn h ⟨k, v, t, d⟩ a.outside := by
  classical
  obtain ⟨base, plan, E, s, own, hid, m_held, ready, a, x, how, h, v, r, z, al, p,
    ⟨pick, nz, ⟨d_off, md, u_pre, passed, here, go, stays⟩, owed, owes⟩, ans, out_eq, real, fit⟩ := ex
  have mem : a ∈ H.assumed := List.mem_of_getElem? pick.get
  have sys : a.outside ≠ .quiet := by rw [out_eq]; nofun
  have fh_h : FollowsHistory H models base E s own h := ans.followsHistory
  have tidy_h : own.Tidy h := Following.tidy_suffix fh_h ready.heap.tidy (List.suffix_refl h)
  have old_there : ∃ n, own.given h (arg 64 v r) n := by
    have due : own.OwesBlock h v a.outside := owes.2
    rw [out_eq] at due
    rcases due.2 with zero | ⟨n, gn, _⟩
    · exact absurd zero real
    · exact ⟨n, gn⟩
  -- The answer with a block.
  have build : ∃ t₂, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t₂ ∧
      ((Giving.pool own h).Allowed own.errno ⟨k, v, t₂, .none⟩ (Giving.amount v (.system (.moves r z al))) (.system (.moves r z al)) ∧
        a.says.Fits base own h v t₂ .none x ∧ arg 64 t₂ 0 = p) ∧
      ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
        Kept a.outside H.signs how' (a.contract x H.caller base own h) E a.room v t₂ own h := by
    have get := fun how' o => Giving.success (own := own) (h := h) (E := E) (v := v) (s := s) (k := k) (p := p)
      (Giving.plans Giving.calloc Giving.realloc) H a x base how' (sound a mem) ready.safe out_eq
      (fun n g => (tidy_h.pos _ _ g).1 rfl) fit o
    by_cases call : ∃ how', how' ≠ .last ∧ Owed E s a.entry how' (a.entry.start base s) a.room v
    · obtain ⟨how', ne, o⟩ := call
      obtain ⟨t, ret, kept, ok, fits, at_⟩ := get how' o
      exact ⟨t, ret, ⟨ok, fits, at_⟩, fun _ _ => kept.how sys ne⟩
    · have last : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v → how' = .last :=
        fun how' o => Classical.byContradiction fun ne => call ⟨how', ne, o⟩
      obtain ⟨t, ret, kept, ok, fits, at_⟩ := get how owed
      exact ⟨t, ret, ⟨ok, fits, at_⟩, fun how' o => by rw [last how' o, ← last how owed]; exact kept⟩
  obtain ⟨t₂, ret₂, ⟨ok₂, fits₂, at₂⟩, kept₂⟩ := build
  let c₂ : Call := ⟨k, v, t₂, .none⟩
  let n : Nat := max 1 (z.of v)
  -- The library's memory after this answer; on all other histories it is that of the example.
  let own₁ : Own := { own with
    bytes := fun k' q => if k' = c₂ :: h then (own.bytes h q ∨ own.Block h (arg 64 v r) q) ∧ ¬ Claim.bytes p n q else own.bytes k' q
    given := fun k' p' m => if k' = c₂ :: h then (own.given h p' m ∧ p' ≠ arg 64 v r) ∨ (p' = p ∧ m = n) else own.given k' p' m }
  have own₁_suf : ∀ k', k' <:+ h → own₁.bytes k' = own.bytes k' ∧ own₁.given k' = own.given k' := by
    intro k' hk'
    have ne : k' ≠ c₂ :: h := BothToldProof.length_ne_cons_of_suffix hk'
    exact ⟨funext fun q => by simp [own₁, ne], funext fun p => funext fun m => by simp [own₁, ne]⟩
  have hb_h : own₁.bytes h = own.bytes h := (own₁_suf h (List.suffix_refl h)).1
  have hg_h : own₁.given h = own.given h := (own₁_suf h (List.suffix_refl h)).2
  have ans₁ : H.Answered models base E s own₁ h :=
    Header.Answered.congr (own := own) (own' := own₁) rfl rfl (fun k' hk' => ⟨(own₁_suf k' hk').1.symm, (own₁_suf k' hk').2.symm⟩) ans
  have goes₁ : own₁.GoesOn h c₂ a.outside := by
    have hblk_h : own₁.Block h = own.Block h := Following.block_eq hg_h
    have ne : arg 64 t₂ 0 ≠ 0 := by rw [at₂]; exact fit.some
    rw [out_eq]
    simp only [Heap.Allowed, ite_eq_right ne] at ok₂
    obtain ⟨f, copy⟩ := ok₂
    refine .inr ⟨⟨n, ne, f.size, f.aligned, ?_, f.notErrno, ?_, ?_, f.usable⟩, ?_⟩
    · intro q hq
      rw [hb_h, hblk_h]
      exact f.outOf q hq
    · intro q
      change (if c₂ :: h = c₂ :: h then _ else _) ↔ _
      rw [ite_eq_left rfl, hb_h, hblk_h]
      change _ ↔ _ ∧ ¬ Claim.bytes (arg 64 t₂ 0) n q
      rw [at₂]
    · intro p' m
      change (if c₂ :: h = c₂ :: h then _ else _) ↔ _
      rw [ite_eq_left rfl, hg_h]
      change _ ↔ _ ∨ (p' = arg 64 t₂ 0 ∧ m = n)
      rw [at₂]
    · intro m gm i hi
      rw [hg_h] at gm
      exact copy m gm i hi
  have fh₁ : FollowsHistory H models base E s own₁ (c₂ :: h) := by
    have ctr_eq : a.contract x H.caller base own h = a.contract x H.caller base own₁ h :=
      Following.contract_eq a x H.caller base rfl rfl hb_h.symm hg_h.symm
    refine ⟨ans₁.followsHistory, a, x, pick, ⟨how, owed⟩, ?_, goes₁, ?_⟩
    · intro _ how' o'
      rw [← ctr_eq]
      exact Following.kept_congr (own₁ := own) (own₂ := own₁) rfl hb_h.symm hg_h.symm (kept₂ how' o')
    · exact Following.fits_congr (own₁ := own) (own₂ := own₁) rfl hb_h.symm fits₂
  have hb0 : own₁.bytes [] = own.bytes [] := (own₁_suf [] List.nil_suffix).1
  have hg0 : own₁.given [] = own.given [] := (own₁_suf [] List.nil_suffix).2
  have bound_own : Bounded H own := bounded_of_heap ready.heap ready.starts
  have bound₁ : Bounded H own₁ := fun a' ma' t' p m g w => bound_own a' ma' t' p m (hg0 ▸ g) w
  have tidy₁ : own₁.Tidy [] := ready.heap.tidy.congr (fun q => by rw [hb0]) (fun p m => by rw [hg0])
  have err₁ : ∀ i < 4, own₁.bytes [] (own₁.errno + BitVec.ofNat 64 i) := by rw [hb0]; exact ready.errno
  obtain ⟨own', he', hw', hsuf', hcomes', _, _, holds', replies'⟩ :=
    own_follows_replies H models base own₁ E s (c₂ :: h) sound fair ready.safe
      (fun a' ma' _ => ready.there a' ma') bound₁ ready.distinct (fun _ => tidy₁) err₁ fh₁
      (fun c m b hb => by
        rcases List.mem_cons.mp m with rfl | m
        · cases Option.some.inj (pick.get.symm.trans hb)
          exact .of_blocks (.inl (by rw [out_eq]; rfl))
        · exact passed.called c m b hb)
  have he'_own : own'.errno = own.errno := he'
  have hw'_eq : own'.whole = own.whole := funext fun q => propext (hw' q)
  have h_suf : h <:+ c₂ :: h := List.suffix_cons c₂ h
  have same_on_h : ∀ k', k' <:+ h → own'.bytes k' = own.bytes k' ∧ own'.given k' = own.given k' := by
    intro k' hk'
    obtain ⟨hb_k, hg_k⟩ := hsuf' k' (List.IsSuffix.trans hk' h_suf)
    obtain ⟨hb1, hg1⟩ := own₁_suf k' hk'
    exact ⟨(funext fun q => propext (hb_k q)).trans hb1, (funext fun p => funext fun m => propext (hg_k p m)).trans hg1⟩
  obtain ⟨hb'_0, hg'_0⟩ := same_on_h [] List.nil_suffix
  obtain ⟨hb'_h, hg'_h⟩ := same_on_h h (List.suffix_refl h)
  have owes' : (a.contract x H.caller base own' h).Owes a.room E v := by
    rw [Following.contract_eq (own₁ := own') (own₂ := own) a x H.caller base he'_own hw'_eq hb'_h hg'_h]
    exact owes
  have leaves_eq : own'.leaves = own.leaves := by
    unfold Own.leaves
    rw [hw'_eq, he'_own]
  have passed' : Passed (H.fars base own' s) E s h u_pre :=
    passed.follows (List.suffix_refl h) fun c k' hck' b hget sys => hcomes' c k' (List.IsSuffix.trans hck' h_suf) b hget sys
  have ans' : H.Answered models base E s own' h :=
    Header.Answered.congr (own := own) (own' := own') he'_own.symm hw'_eq.symm
      (fun k' hk' => ⟨(same_on_h k' hk').1.symm, (same_on_h k' hk').2.symm⟩) ans
  have none_ (stays : a.says.mayEnd = false) : ∃ t d, Returns a.outside E v t d own' h ∧ arg 64 t 0 = 0#64 := by
    obtain ⟨t₁, d₁, ret₁, zero₁, _⟩ := replies' k a x pick nz how h v owed (.of_blocks (.inl (by rw [out_eq]; rfl))) owes' stays _ out_eq
    exact ⟨t₁, d₁, ret₁, zero₁.1⟩
  have hb₂ : own₁.bytes (c₂ :: h) = own'.bytes (c₂ :: h) := (funext fun q => propext ((hsuf' _ (List.suffix_refl _)).1 q)).symm
  have hg₂ : own₁.given (c₂ :: h) = own'.given (c₂ :: h) := (funext fun p => funext fun m => propext ((hsuf' _ (List.suffix_refl _)).2 p m)).symm
  have goes' : own'.GoesOn h c₂ a.outside :=
    Following.goesOn_congr (own₁ := own₁) (own₂ := own') he'.symm (hb_h.trans hb'_h.symm) (hg_h.trans hg'_h.symm) hb₂ hg₂ goes₁
  have ret₂' : Returns a.outside E v t₂ .none own' h := by
    have comes := hcomes' c₂ h (List.suffix_refl _) a pick.get sys
    rw [out_eq]
    exact ⟨ret₂, comes, rfl⟩
  exact ⟨base, plan, E, s, own', hid, m_held, ready.move he'_own hw'_eq hb'_0 hg'_0 (by unfold Header.fills; rw [bound]; trivial), holds', a, x, how, h, v, r, z, al, p,
    ⟨pick, nz, ⟨d_off, md, u_pre, passed', here, go, by rw [leaves_eq]; exact stays⟩, owed, owes'⟩, ans', out_eq, real,
    by rw [hg'_h]; exact old_there, by split <;> first | trivial | exact none_ ‹_›, t₂, .none, ret₂', at₂, fit.some, goes'⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
