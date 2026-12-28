/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryCallRows
public import CertiFFI.Card.Entry.CallSafety.MemorySignedCall

/-! Calling a `WorksSigned` or `Works` function that receives arrays (and optionally
structs) from a signed `Memory.lean` proof while carrying `Pac.SameKey`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.MemorySignedCall
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Card.Entry.CallSafety.Claim (Code Loaded only)
open CertiFFI.Card.Entry.CallSafety.SignedCall
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Ownership witness for combined struct + array callee areas, shared by `Arrays` and `Jump`. -/
theorem rows_owner {E : Env} {v : State} {os : List Obj} {blocks : List Block} {arrays : List ArrayArg}
    {xs : Ins blocks} {ys : Rows arrays} {ms ks : List Nat}
    (hb : Passed E v os blocks xs ms) (ha : PassedRows E v os arrays ys ks)
    (j : Nat) (hj : j < (calleeData blocks arrays v xs ys).length) :
    ∃ ho : (ms ++ ks).getD j 0 < (os.map Obj.area).length,
      Within (calleeData blocks arrays v xs ys)[j] (os.map Obj.area)[(ms ++ ks).getD j 0] := by
  have lenB := hb.length
  by_cases first : j < (Claim.Memory.areas v blocks xs).length
  · have e : (ms ++ ks).getD j 0 = ms.getD j 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (lenB ▸ first)]
    have a : (calleeData blocks arrays v xs ys)[j] = (Claim.Memory.areas v blocks xs)[j] := List.getElem_append_left first
    simp only [e, a]
    exact hb.owned j first
  · have ge : (Claim.Memory.areas v blocks xs).length ≤ j := Nat.le_of_not_lt first
    have hj' : j - (Claim.Memory.areas v blocks xs).length < (arrayAreas v arrays ys).length := by
      have := hj
      rw [show (calleeData blocks arrays v xs ys).length = (Claim.Memory.areas v blocks xs).length + (arrayAreas v arrays ys).length from List.length_append] at this
      omega
    have e : (ms ++ ks).getD j 0 = ks.getD (j - (Claim.Memory.areas v blocks xs).length) 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (lenB ▸ ge), lenB]
    have a : (calleeData blocks arrays v xs ys)[j] = (arrayAreas v arrays ys)[j - (Claim.Memory.areas v blocks xs).length] := List.getElem_append_right ge
    simp only [e, a]
    exact ha.owned _ hj'

/-- Carry untouched caller objects across a struct + array callee, shared by `Arrays` and `Jump`. -/
theorem rows_quiet {E : Env} {s v : State} {T : List Area} {N : Nat} {os : List Obj}
    {blocks : List Block} {arrays : List ArrayArg} {xs : Ins blocks} {ys : Rows arrays} {ms ks : List Nat}
    {V V' : Bytes}
    (now : Now s T (stackObj s N :: os) V)
    (hb : Passed E v os blocks xs ms) (ha : PassedRows E v os arrays ys ks)
    (rest : ∀ m (hm : m < (os.map Obj.area).length) q, Claim.bytes (os.map Obj.area)[m].start (os.map Obj.area)[m].size q →
      (∀ j (hj : j < (calleeData blocks arrays v xs ys).length), (ms ++ ks).getD j 0 = m →
        (calleeData blocks arrays v xs ys)[j].written = true →
        ¬ Claim.bytes (calleeData blocks arrays v xs ys)[j].start (calleeData blocks arrays v xs ys)[j].size q) →
      V' q = V q)
    {m : Nat} {o : Obj} (there : os[m]? = some o)
    (quiet : ((blocks.zip ms).all fun p => p.2 != m || !p.1.use.writes) = true)
    (quiet' : ((arrays.zip ks).all fun p => p.2 != m || !p.1.use.writes) = true) :
    o.holds V' := by
  obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp there
  subst e
  refine (os[m]).carry (V := V) (fun j hj => ?_) (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
  refine rest m (by simpa using hm) _ ⟨j, by simpa using hj, by simp⟩ fun j' hj' own written => ?_
  have lenB := hb.length
  have lenA := ha.length
  by_cases first : j' < (Claim.Memory.areas v blocks xs).length
  · have a : (calleeData blocks arrays v xs ys)[j'] = (Claim.Memory.areas v blocks xs)[j'] := List.getElem_append_left first
    have own : ms.getD j' 0 = m := by
      rw [← own]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (lenB ▸ first)]
    obtain ⟨b, mem, e⟩ := areas_written (ms := ms) first (lenB ▸ first)
    have h := List.all_eq_true.mp quiet _ mem
    rw [a, e] at written
    simp only [own, written, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
    exact absurd h (by decide)
  · have ge : (Claim.Memory.areas v blocks xs).length ≤ j' := Nat.le_of_not_lt first
    have hr : j' - (Claim.Memory.areas v blocks xs).length < (arrayAreas v arrays ys).length := by
      have := hj'
      rw [show (calleeData blocks arrays v xs ys).length = (Claim.Memory.areas v blocks xs).length + (arrayAreas v arrays ys).length from List.length_append] at this
      omega
    have a : (calleeData blocks arrays v xs ys)[j'] = (arrayAreas v arrays ys)[j' - (Claim.Memory.areas v blocks xs).length] := List.getElem_append_right ge
    have own : ks.getD (j' - (Claim.Memory.areas v blocks xs).length) 0 = m := by
      rw [← own]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (lenB ▸ ge), lenB]
    obtain ⟨b, mem, e⟩ := rows_written (ks := ks) hr (lenA ▸ hr)
    have h := List.all_eq_true.mp quiet' _ mem
    rw [a, e] at written
    simp only [own, written, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
    exact absurd h (by decide)

private theorem nowCallRowsKeepKey {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cert : ∀ (plan' : AccessPlan) (v : State),
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Pac.SameKey s v →
      WorksAt [] f reaches blocks arrays inputs [] free18 kept
        answer results allowed stack none value plan' (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ms ks : List Nat) (once : (ms ++ ks).Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms ∧
      PassedRows (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os arrays ys ks) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      ReturnedRows plan E s T N fr os ms ks blocks arrays d w := by
  obtain ⟨k, path⟩ := path
  have areas_ := now.areas
  subst areas_
  have h1 := room.room
  have h2 := room.low
  have spF : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) := by
    rw [sp, below]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have count (v) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      (calleeData blocks arrays v xs ys).length = (ms ++ ks).length := by
    rw [List.length_append, List.length_append, ← (given v enter).1.length, ← (given v enter).2.length]
  obtain ⟨v, d, w, n, enter, ⟨run1, log, next, keyD⟩, seen, left, others, frame_, rest⟩ :=
    blocksFrom (E := E) (out := out) (target := Layout.pc f.pc f.text 0) (pc := Layout.pc base t i)
      (N := N) (F := N - K) (most := most) (more := []) (rest := os.map Obj.area) (fs := f :: reaches)
      (next := Layout.pc base t i + 4#64) (blocks := blocks) (arrays := arrays) (inputs := inputs)
      (free18 := free18) (kept := kept) (answer := answer) (results := results)
      (allowed := allowed) (stack := stack) (value := value)
      (Went := fun n d => Run E n u d ∧ Recorded plan E (InAreas (⟨true, below s N, N⟩ :: os.map Obj.area)) n u d ∧
        At E (Layout.pc base t i + 4#64) d ∧ Pac.SameKey s d)
      (fun _ h => nomatch h) now.rest now.apart (fun _ => room) (by omega) (by omega) sizes.2.2.2 spF xs ys numbers
      (fun v enter => ⟨(given v enter).1.all, (given v enter).2.all⟩) (fun j => (ms ++ ks).getD j 0)
      (fun v enter => rows_owner (given v enter).1 (given v enter).2)
      (fun v enter a b ha hb lt same => by
        rw [count v enter] at ha hb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at same
        exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt lt))
      (fun supplied inside => by
        obtain ⟨v, d, w, m, enter, _, _, run1, log, next, seen, keyD, left⟩ :=
          callWorksAtKeepKey (scope := InAreas (⟨true, below s N, N⟩ :: os.map Obj.area)) (more := [])
            caller good det loaded live ok back fits keys blKey sign cursor snap key cert saves
            (fun _ h => nomatch h) xs ys supplied inside
        exact ⟨v, d, w, m + 1, enter, ⟨run1, log, next, keyD⟩, seen, left⟩)
  refine ⟨v, d, w, n, enter, run1, log, next, seen, keyD, left, ⟨_, path.append run1⟩,
    frameSlots_carry room slots high sizes.2.1 frame_,
    fun m o there quiet quiet' => rows_quiet now (given v enter).1 (given v enter).2 rest there quiet quiet',
    fun os' same holds => ?_⟩
  refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, others⟩
  rcases List.mem_cons.mp ho with rfl | ho
  · trivial
  · exact holds o ho

/-- Call a `WorksSigned` callee that gets arrays (and optionally structs) while carrying `Pac.SameKey`. -/
theorem callSignedRows {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cert : WorksSigned f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ms ks : List Nat) (once : (ms ++ ks).Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms ∧
      PassedRows (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os arrays ys ks) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      ReturnedRows plan E s T N fr os ms ks blocks arrays d w :=
  nowCallRowsKeepKey now room slots caller good det loaded live ok back fits keys blKey sign
    (worksSignedAt_call caller good ok sign cursor key cert)
    saves cursor path snap key sp high sizes xs ys numbers ms ks once given

/-- Call an unsigned `Works` callee that gets arrays (and optionally structs) while carrying `Pac.SameKey`. -/
theorem callKeepKeyRows {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cert : Works f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ms ks : List Nat) (once : (ms ++ ks).Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms ∧
      PassedRows (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os arrays ys ks) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      ReturnedRows plan E s T N fr os ms ks blocks arrays d w :=
  nowCallRowsKeepKey now room slots caller good det loaded live ok back fits keys blKey sign
    (fun _ _ _ _ => PathCall.worksAt cert) saves cursor path snap key sp high sizes xs ys numbers ms ks once given

end CertiFFI.Card.Entry.CallSafety.MemorySignedCall
end
