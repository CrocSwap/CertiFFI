/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryCall
public import CertiFFI.Card.Entry.CallSafety.CallAssumed

/-! The call of an ASSUMED function in the words of MemoryCall.lean: `Now.assumed` is `Now.call` without a proof about the callee.
The run is `Library.Reached`, for of the callee's steps nothing is known. The proof follows `callBlocksAt` and `Now.call`. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open PathCall Joint
variable {E : Env} {s v : State} {T : List Area} {N : Nat} {os : List Obj}

/-- `only` changes the code and the return address, not the memory that may be written. So what a callee with a proof gets, an assumed one gets, too. -/
theorem All.whole {fs : List Code} {next : BitVec 64} : {bs : List Block} → {x : Ins bs} → All (only E fs next) v bs x → All E v bs x
  | [], _, _ => trivial
  | b :: _, x, h => by
    refine ⟨?_, h.2.whole⟩
    have one := h.1
    revert one
    cases OrNull.option b.null x.1 with
    | none => exact id
    | some y => exact fun g => ⟨g.some, g.low, g.aligned, g.read, fun w => ⟨(g.write w).toNormal, (g.write w).byte, (g.write w).inW⟩⟩

/-- Who lends `N` bytes also lends the upper `m` of them. -/
theorem StackGiven.less {m : Nat} (room : StackGiven N E s) (fit : m ≤ N) (part : m % 16 = 0) (whole : N % 16 = 0) : StackGiven m E s := by
  have h1 := room.room
  have h2 := room.low
  have g := room.bytes.slice ((N - m) / 16) m (by omega)
  have e : below s N + BitVec.ofNat 64 (16 * ((N - m) / 16)) = below s m := by
    unfold below
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e] at g
  exact ⟨g, by omega, h2, room.aligned⟩

/-- What stands behind the call, beside `LeftAssumed`: as `Returned`, without the run. -/
structure Behind (s : State) (T : List Area) (N : Nat) (fr : Slots) (os : List Obj) (ms : List Nat) (blocks : List Block) (w : StateSnap) : Prop where
  slots : Saves s N fr w.V
  same : ∀ m o, os[m]? = some o → ((blocks.zip ms).all fun p => p.2 != m || !p.1.use.writes) = true → o.holds w.V
  whole : ∀ os' : List Obj, os'.map Obj.area = os.map Obj.area → (∀ o ∈ os', o.holds w.V) → Now s T (stackObj s N :: os') w.V

variable {plan : AccessPlan} {base load : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i K : Nat} {out : StateSnap} {fr : Slots}
  {scope : BitVec 64 → Prop} {library : List (BitVec 64)}

/-- BL to an assumed function that gets structs and numbers. `load` is the load address of the claim, `base` the place of the caller's code. -/
theorem Now.assumed {a : Assumed} (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (sound : a.sound = true) (assume : a.Holds load E s) (named : a.start load ∈ library)
    (listed : Layout.pc base t i ∈ a.sites.map fun d => load + BitVec.ofNat 64 d)
    (ok : Layout.callOK base t i (a.start load) = true)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : a.room ≤ K ∧ K < N ∧ K % 16 = 0 ∧ N % 16 = 0 ∧ a.room % 16 = 0) (xs : Ins a.blocks) (ys : Rows a.arrays)
    (numbers : ∀ v, Entry E (a.start load) (Layout.pc base t i) s out v → (∀ w ∈ a.inputs, w.ok v.regs.gpr) ∧ a.allowed v xs ys ∧
      Supply E v a.arrays ys ∧ arrayAreas v a.arrays ys = [])
    (ms : List Nat) (once : ms.Nodup)
    (given : ∀ v, Entry E (a.start load) (Layout.pc base t i) s out v → Passed (only E [] 0) v os a.blocks xs ms)
    (here : Library.Reached plan E scope library s (Layout.pc base t i) out) :
    ∃ v w, Entry E (a.start load) (Layout.pc base t i) s out v ∧ LeftAssumed a v out w xs ys ∧
      Library.Reached plan E scope library s (Layout.pc base t i + 4#64) w ∧ Behind s T N fr os ms a.blocks w := by
  have areas_ := now.areas
  subst areas_
  have h1 := room.room
  have h2 := room.low
  obtain ⟨z1, z2, z3, z4, z5⟩ := sizes
  have spF : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) := by
    rw [sp, below]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have spv (v : State) (enter : Entry E (a.start load) (Layout.pc base t i) s out v) : v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) :=
    enter.regs.sp.trans spF
  have only_blocks (v : State) (enter : Entry E (a.start load) (Layout.pc base t i) s out v) :
      calleeAreas a.blocks a.arrays a.room v xs ys = ⟨true, below v a.room, a.room⟩ :: Memory.areas v a.blocks xs := by
    rw [calleeAreas, (numbers v enter).2.2.2, List.append_nil]
  -- The owner of every area of the callee: its stack lies in the caller's, each struct in an object.
  have all (v : State) (enter : Entry E (a.start load) (Layout.pc base t i) s out v) :
      ∀ j (hj : j < ((⟨true, below v a.room, a.room⟩ : Area) :: Memory.areas v a.blocks xs).length),
        ∃ ho : ownerAll (fun j => ms.getD j 0) j < ((⟨true, below s N, N⟩ : Area) :: os.map Obj.area).length,
          Within ((⟨true, below v a.room, a.room⟩ : Area) :: Memory.areas v a.blocks xs)[j]
            ((⟨true, below s N, N⟩ : Area) :: os.map Obj.area)[ownerAll (fun j => ms.getD j 0) j] := by
    intro j hj
    cases j with
    | zero => exact ⟨Nat.succ_pos _, fun _ => rfl, fun q h => lent_inside room (by omega) (spv v enter) h⟩
    | succ j =>
      obtain ⟨ho, within⟩ := (given v enter).owned j (Nat.lt_of_succ_lt_succ hj)
      exact ⟨Nat.succ_lt_succ ho, within⟩
  have supplied (v : State) (enter : Entry E (a.start load) (Layout.pc base t i) s out v) :
      Supplied a.blocks a.arrays a.inputs [] a.allowed (fun _ _ _ => a.room) E v xs ys := by
    obtain ⟨regs, may, rows, _⟩ := numbers v enter
    have lent := lend (fs := []) (next := 0) enter room (m := a.room) (F := N - K) (by omega) (by omega) z5 z4 spF
    refine ⟨regs, (given v enter).all.whole, rows, may, fun _ => ⟨⟨⟨lent.bytes.alignBot, lent.bytes.alignBits, lent.bytes.normal, lent.bytes.w16, lent.bytes.low, lent.bytes.inW⟩, lent.bytes.byte⟩, lent.room, lent.low, lent.aligned⟩, ?_⟩
    rw [only_blocks v enter]
    refine calleeApart (ownerAll fun j => ms.getD j 0) now.apart (all v enter) fun x y hx hy lt same => ?_
    cases y with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ y =>
      cases x with
      | zero => exact absurd same (Nat.succ_ne_zero _).symm
      | succ x =>
        have hx := Nat.lt_of_succ_lt_succ hx
        have hy := Nat.lt_of_succ_lt_succ hy
        have same := Nat.succ.inj same
        rw [(given v enter).length] at hx hy
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, Option.getD_some] at same
        exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ lt))
  have site : Library.Site plan E library s (Layout.pc base t i) (a.start load) a.room out :=
    Library.Site.of (F := N - K) caller good ok assume.1 named (room.less (by omega) (by omega) z4) spF (by omega) (by omega) z5
  obtain ⟨v, w, enter, left, there⟩ := Reached.assumed sound good det assume listed site xs ys supplied here
  have others := left.others
  rw [only_blocks v enter] at others
  refine ⟨v, w, enter, left, there, fun p hp => ?_, fun m o found quiet => ?_, fun os' same holds => ?_⟩
  · obtain ⟨fit, slot⟩ := slots p hp
    have far := of_decide_eq_true (List.all_eq_true.mp high p hp)
    refine ⟨fit, slot.carry fun j hj => others _ fun c mem wr near => ?_⟩
    have inside : p.1 + j < N := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) fit
    have above : K ≤ p.1 + j := Nat.le_trans far (Nat.le_add_right _ _)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at near
    clear hj fit slot far
    generalize p.1 + j = q at near inside above      -- one number between K and N: with two, `omega` does not end
    have mine : bytes (below s N) N (below s N + BitVec.ofNat 64 q) := ⟨q, inside, rfl⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨k, hk, e⟩ := near
      have hk : k < a.room := hk
      rw [below, below, spv v enter] at e
      have n := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at n
      omega
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨ho, within⟩ := (given v enter).owned m hm
      exact apart_bytes now.apart (i := 0) (j := ms.getD m 0 + 1) (Nat.succ_pos _) (Nat.succ_lt_succ ho) (Nat.succ_ne_zero _).symm (Or.inl rfl) mine
        (within.2 _ near)
  · obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp found
    subst e
    refine (os[m]).carry (V := out.V) (fun j hj => others _ fun c mem wr near => ?_) (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
    have mine : bytes ((os.map Obj.area)[m]'(by simpa using hm)).start ((os.map Obj.area)[m]'(by simpa using hm)).size ((os[m]).area.start + BitVec.ofNat 64 j) := ⟨j, by simpa using hj, by simp⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact apart_bytes now.apart (i := 0) (j := m + 1) (Nat.succ_pos _) (Nat.succ_lt_succ (by simpa using hm)) (Nat.succ_ne_zero _).symm (Or.inl rfl)
        (lent_inside room (by omega) (spv v enter) near) mine
    · obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem mem
      obtain ⟨ho, within⟩ := (given v enter).owned j' hj'
      by_cases own : ms.getD j' 0 = m
      · obtain ⟨b, mem, e⟩ := areas_written (ms := ms) hj' (by rw [← (given v enter).length]; exact hj')
        have h := List.all_eq_true.mp quiet _ mem
        rw [e] at wr
        simp only [own, wr, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
        exact absurd h (by decide)
      · exact apart_bytes now.apart (i := ms.getD j' 0 + 1) (j := m + 1) (Nat.succ_lt_succ ho) (Nat.succ_lt_succ (by simpa using hm))
          (fun e => own (Nat.succ.inj e)) (Or.inl (within.1 wr)) (within.2 _ near) mine
  · refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, ?_⟩
    · rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      · exact holds o ho
    · refine outside now.rest others fun c mem wr q h => ?_
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨ho, within⟩ := all v enter m hm
      exact ⟨_, List.getElem_mem ho, within.1 wr, within.2 q h⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
