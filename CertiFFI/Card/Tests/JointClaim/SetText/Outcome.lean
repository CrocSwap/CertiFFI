import CertiFFI.Card.Tests.JointClaim.SetText.Return
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Tests.SetText
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Way Home)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open Steps.set_text
set_option maxHeartbeats 1500000
open IsaWitness.Release.Export.Entry.CallSafety
variable {E : Env} {plan : AccessPlan} {base : BitVec 64} {s t u v : State} {m : header.Held} {own : Own} {img : Image} {w z : StateSnap} {h : History} {p : BitVec 64}

abbrev bothH (v t u y : State) : History := ⟨1,u,y,.none⟩ :: getH v t
abbrev Done (base : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) (h : History) (t : State) :=
  (true = true → header.Follows base own E (exactly value) s m h) ∧
    ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧
      (true = true → header.Arrives base E s t e) ∧
      header.Holds base s own m 112 (regions s) (block m) h t e
abbrev RestAt (plan : AccessPlan) (base : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) :=
  HeapRest plan E (touch s m) (calls base s own) own (Done base E s own m) s

theorem finds (base : BitVec 64) (own : Own) (h : History) (E : Env) (v : State) :
    takesOne.Finds base own h E v ⟨(), (), (), (), (), (), ()⟩ := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem followsGet (args : arg 64 v 0 = pool.base s ∧ arg 64 v 1 = size s) :
    header.Follows base own E (exactly value) s m (getH v t) := by
  refine ⟨trivial, fun _ => ⟨⟨0, by decide⟩, [some (pool.base s), some (size s)], rfl, rfl, rfl, ?_⟩⟩
  intro i x hi
  change [some (pool.base s), some (size s)][i]? = some (some x) at hi
  match i with
  | 0 => cases hi; exact args.1
  | 1 => cases hi; exact args.2
  | _+2 => cases hi

variable {y d : State} {k : Nat}
theorem followsBoth (g : Got img s m own v t k w) (arg1 : arg 64 u 1 = old m) :
    header.Follows base own E (exactly value) s m (bothH v t u y) := by
  refine ⟨followsGet ⟨g.first,g.count⟩, fun _ => ⟨⟨1, by decide⟩,
    ([(old m).toNat], (), ⟨(), (), (), (), (), (), ()⟩), ?_, rfl, ?_, rfl,
    _, finds base own (getH v t) E u, trivial, trivial, rfl, rfl, rfl⟩⟩
  · change askPut m = if resultPtr t = 0#64 then failEnd m else askPut m
    rw [ite_eq_right g.new.some]
  · change [(old m).toNat] = [((Claim.reg 64 u.regs.gpr 1).extractLsb' 0 64).toNat]
    rw [word _ 1 (by decide), ← arg_of u 1 (by decide), arg1]

theorem failedValue (zero : resultPtr t = 0#64) :
    exactly value (header.seen s (header.replies own (getH v t))) m (failEnd m) := by
  change failEnd m = if resultPtr t = 0#64 then failEnd m else askPut m
  rw [ite_eq_left zero]
theorem successValue (nz : resultPtr t ≠ 0#64) :
    exactly value (header.seen s (header.replies own (bothH v t u y))) m (okEnd m (resultPtr t) (size s)) := by
  change okEnd m (resultPtr t) (size s) = if resultPtr t = 0#64 then failEnd m else okEnd m (resultPtr t) (size s)
  rw [ite_eq_right nz]

theorem stillEmpty (m : header.Held) (h : History) (q : BitVec 64) :
    ¬ InBlocks (header.still (block m) h) q := by
  rintro ⟨b, mem, hit⟩
  exact block_empty m q ⟨b, (List.mem_filter.mp mem).1, hit⟩

theorem failedTells (zero : resultPtr t = 0#64) (V : Bytes) :
    header.Tells (block m) (getH v t) d V [] [] := by
  have news : header.news (getH v t) = [] := by
    change (if resultPtr t = 0#64 then [] else [(resultPtr t, (arg 64 v 1).toNat)]) ++ [] = _
    rw [ite_eq_left zero]; rfl
  have removed : header.gone (block m) (getH v t) = [] :=
    List.filter_eq_nil_iff.mpr fun _ _ => nofun
  exact ⟨by rw [news]; exact .refl _, by rw [removed]; exact .refl _, nofun⟩

theorem successTells (a : Facts E s own m) (g : Got img s m own v t k w)
    (arg1 : arg 64 u 1 = old m) {V : Bytes} (use : Usable d (resultPtr t) (size s).toNat)
    (zero : V (resultPtr t) = some 0) :
    header.Tells (block m) (bothH v t u y) d V [fresh (resultPtr t) (size s)] (gone m) := by
  have len : (fresh (resultPtr t) (size s)).bytes.length = (size s).toNat := by
    have := a.pos
    simp [fresh]; omega
  have took : header.took (bothH v t u y) = gone m := by
    change (if arg 64 u 1 = 0#64 then [] else [arg 64 u 1]) ++ [] = _
    rw [arg1,List.append_nil]; rfl
  have removed : (header.gone (block m) (bothH v t u y)).map Prod.fst = gone m := by
    rw [Header.gone,took]
    unfold block gone
    split <;> simp
  have news : header.news (bothH v t u y) = [(resultPtr t, (size s).toNat)] := by
    change [] ++ (header.news (getH v t)).filter (fun b => !(if arg 64 u 1 = 0#64 then [] else [arg 64 u 1]).contains b.1) = _
    rw [newsGet g.count g.new.some, arg1]
    split <;> simp [a.diff g.new]
  refine ⟨?_, by rw [removed], ?_⟩
  · rw [news,List.map_singleton,len]; exact .refl _
  · intro f hf
    cases List.mem_singleton.mp hf
    refine ⟨by rw [len]; exact use, ?_⟩
    intro i b hb
    cases i with
    | zero => cases hb; rw [BitVec.add_zero]; exact zero
    | succ i =>
      change (List.replicate ((size s).toNat - 1) (none : Option (BitVec 8)))[i]? = some (some b) at hb
      rw [List.getElem?_replicate] at hb
      split at hb <;> cases hb

theorem wordsHeld {x n : BitVec 64}
    (a : Facts E s own m)
    (lo : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 0) 8 x)
    (hi : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 8) 8 n) :
    WrittenBlock s holder (finalMem s w) (pairData x n) := by
  have copied {i : Nat} (fit : i + 8 ≤ 16) {z : BitVec 64}
      (spill : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 i) 8 z) :
      Versions.wordView (finalMem s w) (holder.base s + BitVec.ofNat 64 i) 8 z := by
    intro j hj
    obtain ⟨k,hk,e⟩ := subHit (holder.base s) fit hj
    refine (finalMem_untagged ?_).trans (spill j hj)
    rw [e]; exact heap_low a.box.low hk
  refine ⟨Memory.Holds.field (copied (by decide) lo) (Memory.Holds.field (copied (by decide) hi) trivial),
    ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩, ?_⟩
  intro _ j hj no
  change j < 16 at hj
  exfalso
  apply no
  by_cases h : j < 8
  · exact ⟨⟨0,8,1,[]⟩, List.mem_cons_self, Nat.zero_le _, h⟩
  · exact ⟨⟨8,8,1,[]⟩, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_of_not_lt h, hj⟩

theorem done {x n r : BitVec 64} {fs : List Fresh} {lost : List (BitVec 64)}
    (a : Facts E s own m) (b : Back s w r)
    (listed : header.Follows base own E (exactly value) s m h)
    (val : exactly value (header.seen s (header.replies own h)) m
      (.returns ⟨r.extractLsb' 0 32, (), left x n, fs⟩ [] lost))
    (tells : header.Tells (block m) h d (finalMem s w) fs lost)
    (lo : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 0) 8 x)
    (hi : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 8) 8 n)
    (far : ∀ q, Untagged q → (memory s q).isSome = true → ¬ own.whole q →
      ¬ Library.Stack 112 s q → ¬ bytes (holder.base s) 16 q → w.V q = memory s q)
    (stop : d.regs._PC = E.ret) (floats : LowFloats s d)
    (st : StaysFor own.leaves s t) (snap : atSnap t w d) : Done base E s own m h d := by
  have st' : StaysFor (own.leavesWith (header.still (block m) h)) s d := by
    apply (st.trans (.ofWalks snap.1)).weaken
    intro q
    have no := stillEmpty m h q
    cases e : header.still (block m) h with
    | nil => exact id
    | cons b bs =>
      intro hit
      rcases hit with l | mem
      · exact l
      · exact ((by rw [e] at no; exact no mem) : False).elim
  refine ⟨fun _ => listed, _, val, fun _ => ⟨stop, floats⟩, w.g, finalMem s w, tells,
    ⟨st', snap.2.1, snap.2.2.1.trans b.sp, trivial, fun q low => (snap.2.2.2.2 q low).trans (finalMem_untagged low).symm⟩,
    fun j hj ge ne => b.saved j hj (by have : 18 ≤ j := ge; omega), by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ?_⟩
  · change w.g[0].extractLsb' 0 32 = _
    rw [b.result]
  · intro q has outside no
    by_cases low : Untagged q
    · rw [finalMem_untagged low]
      exact far q low has (fun lib => stillEmpty m h q (no rfl lib))
        (outside _ List.mem_cons_self rfl) (outside _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    · exact finalMem_tagged low
  · have post : (left x n).Holds base own.errno s (finalMem s w) m :=
      ⟨⟨wordsHeld a lo hi, .inl rfl, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
    cases header.gone (block m) h with
    | nil => exact post
    | cons => exact ⟨_, fun _ _ => rfl, post⟩
end CertiFFI.Card.Tests.SetText
end
