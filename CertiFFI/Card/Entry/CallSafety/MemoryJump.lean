/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryCallRows
public import CertiFFI.Card.Entry.CallSafety.JointJumpArrays

/-! A jump into a certified function after restoring the caller's stack pointer.
The callee can use all N bytes. No saved slot remains live across the jump. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open PathCall
variable {E : Env} {s : State} {out : StateSnap} {T : List Area} {N : Nat} {os : List Obj}
variable {plan : AccessPlan} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i most kept : Nat} {f : Code} {reaches : List Code} {u : State}
  {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
  {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
  {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}

theorem Now.jumpRows (now : Now s T (stackObj s N :: os) out.V) (room : N ≠ 0 → StackGiven N E s)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : KnownCall.tailOK base t i (Layout.pc f.pc f.text 0) = true)
    (cert : Works f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u)
    (sp : out.sp = s.regs.SP_EL0) (link : out.g[30] = E.ret) (low : E.ret.toNat < 2^55)
    (sizes : most ≤ N ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ms ks : List Nat) (once : (ms ++ ks).Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v →
      Passed (only E (f :: reaches) E.ret) v os blocks xs ms ∧
      PassedRows (only E (f :: reaches) E.ret) v os arrays ys ks) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ d.regs._PC = E.ret ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (E.ret - 4#64 + 4#64) v (noFlags out) w xs ys (value v xs ys) ∧
      ReturnedRows plan E s T N [] os ms ks blocks arrays d w := by
  obtain ⟨k, path⟩ := path
  have areas_ := now.areas
  subst areas_
  have count (v) (enter : Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v) :
      (calleeData blocks arrays v xs ys).length = (ms ++ ks).length := by
    rw [List.length_append, List.length_append, ← (given v enter).1.length, ← (given v enter).2.length]
  -- The owner of an area: that of a struct, or behind them that of an array.
  have owner (v) (enter : Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v) (j : Nat) (hj : j < (calleeData blocks arrays v xs ys).length) :
      ∃ ho : (ms ++ ks).getD j 0 < (os.map Obj.area).length, Within (calleeData blocks arrays v xs ys)[j] (os.map Obj.area)[(ms ++ ks).getD j 0] := by
    have lenB := (given v enter).1.length
    by_cases first : j < (Memory.areas v blocks xs).length
    · have e : (ms ++ ks).getD j 0 = ms.getD j 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (lenB ▸ first)]
      have a : (calleeData blocks arrays v xs ys)[j] = (Memory.areas v blocks xs)[j] := List.getElem_append_left first
      simp only [e, a]
      exact (given v enter).1.owned j first
    · have ge : (Memory.areas v blocks xs).length ≤ j := Nat.le_of_not_lt first
      have hj' : j - (Memory.areas v blocks xs).length < (arrayAreas v arrays ys).length := by
        have := hj
        rw [show (calleeData blocks arrays v xs ys).length = (Memory.areas v blocks xs).length + (arrayAreas v arrays ys).length from List.length_append] at this
        omega
      have e : (ms ++ ks).getD j 0 = ks.getD (j - (Memory.areas v blocks xs).length) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (lenB ▸ ge), lenB]
      have a : (calleeData blocks arrays v xs ys)[j] = (arrayAreas v arrays ys)[j - (Memory.areas v blocks xs).length] := List.getElem_append_right ge
      simp only [e, a]
      exact (given v enter).2.owned _ hj'

  obtain ⟨v, d, w, n, enter, ⟨run, log, stop⟩, seen, left, others, _, rest⟩ :=
    blocksFrom (E := E) (out := noFlags out) (target := Layout.pc f.pc f.text 0) (pc := E.ret - 4#64)
      (N := N) (F := 0) (most := most) (more := []) (rest := os.map Obj.area) (fs := f :: reaches) (next := E.ret)
      (blocks := blocks) (arrays := arrays) (inputs := inputs) (free18 := free18) (kept := kept)
      (answer := answer) (results := results) (allowed := allowed) (stack := stack) (value := value)
      (Went := fun n d => Run E n u d ∧ Recorded plan E (InAreas (⟨true, below s N, N⟩ :: os.map Obj.area)) n u d ∧ d.regs._PC = E.ret)
      (fun _ h => nomatch h) now.rest now.apart room (by omega) (by decide) sizes.2 (sp.trans (BitVec.sub_zero _).symm)
      xs ys numbers (fun v enter => ⟨(given v enter).1.all, (given v enter).2.all⟩)
      (fun j => (ms ++ ks).getD j 0) owner
      (fun v enter a b ha hb lt same => by
        rw [count v enter] at ha hb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at same
        exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt lt))
      (fun supplied inside => by
        simp only [List.append_nil] at inside
        exact jumpWorksAll caller good det loaded live ok cert saves cursor snap link low xs ys
          (fs := f :: reaches) (next := E.ret) (fun v enter => (supplied v enter).1) inside)
  refine ⟨v, d, w, n, enter, run, log, stop, seen, left, ⟨_, path.append run⟩, Saves.none _ _ _,
    fun m o there quiet quiet' => ?_, fun os' same holds => ?_⟩
  · obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp there
    subst e
    refine (os[m]).carry (V := out.V) (fun j hj => ?_) (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
    refine rest m (by simpa using hm) _ ⟨j, by simpa using hj, by simp⟩ fun j' hj' own written => ?_
    have lenB := (given v enter).1.length
    have lenA := (given v enter).2.length
    by_cases first : j' < (Memory.areas v blocks xs).length
    · have a : (calleeData blocks arrays v xs ys)[j'] = (Memory.areas v blocks xs)[j'] := List.getElem_append_left first
      have own : ms.getD j' 0 = m := by
        rw [← own]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (lenB ▸ first)]
      obtain ⟨b, mem, e⟩ := areas_written (ms := ms) first (lenB ▸ first)
      have h := List.all_eq_true.mp quiet _ mem
      rw [a, e] at written
      simp only [own, written, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
      exact absurd h (by decide)
    · have ge : (Memory.areas v blocks xs).length ≤ j' := Nat.le_of_not_lt first
      have hr : j' - (Memory.areas v blocks xs).length < (arrayAreas v arrays ys).length := by
        have := hj'
        rw [show (calleeData blocks arrays v xs ys).length = (Memory.areas v blocks xs).length + (arrayAreas v arrays ys).length from List.length_append] at this
        omega
      have a : (calleeData blocks arrays v xs ys)[j'] = (arrayAreas v arrays ys)[j' - (Memory.areas v blocks xs).length] := List.getElem_append_right ge
      have own : ks.getD (j' - (Memory.areas v blocks xs).length) 0 = m := by
        rw [← own]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (lenB ▸ ge), lenB]
      obtain ⟨b, mem, e⟩ := rows_written (ks := ks) hr (lenA ▸ hr)
      have h := List.all_eq_true.mp quiet' _ mem
      rw [a, e] at written
      simp only [own, written, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
      exact absurd h (by decide)
  · refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, others⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact holds o ho

/-- A path can stop just before a local RET or after a tail callee has returned. -/
theorem ofExit {scope : BitVec 64 → Prop} {Done : State → Prop} {k : Nat}
    (l : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (run : Run E k s u)
    (where_ : (∃ i, At E (Layout.pc base t i) u ∧ Layout.retOK t i = true) ∨ u.regs._PC = E.ret)
    (snap : atSnap s out u) (log : Recorded plan E scope k s u) (kept : Kept 18 s out.g)
    (done : ∀ d, atSnap s out d → Done d) : Stops plan E s scope Done := by
  rcases where_ with ⟨i, here, ret⟩ | stop
  · exact ofRun l good det run here ret snap log kept done
  · exact fun _ _ => ⟨k, u, run, log, stop, done u snap⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
