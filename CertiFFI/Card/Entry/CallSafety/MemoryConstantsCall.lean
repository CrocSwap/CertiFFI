/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryConstants
public import CertiFFI.Card.Entry.CallSafety.MemoryCallRows

/-! A function that calls another one which reads constants of the program file. The caller's `FileData` and `Now` give `FileData`
at the callee's entry, also for a sublist of the caller's constants; `WorksWith` with no assumed functions then gives `WorksAt`;
and `Now.callWith` / `Now.callRowsWith` step across the call just like `Now.call` / `Now.callRows`. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open PathCall

/-! ## 1. `FileData` at the callee's entry -/

/-- `FileData` holds for any sublist (or subset) of the constants. -/
theorem FileData.subset {s : State} {dataBase : BitVec 64} {data dataC : List Constant}
    (h : FileData s dataBase data) (sub : ∀ c ∈ dataC, c ∈ data) :
    FileData s dataBase dataC :=
  fun c hc => h c (sub c hc)

/-- `FileData` at the callee's entry `v`, when the snapshot `out.V` still holds the bytes of each constant in `dataC`. -/
theorem FileData.atEntry_of_holds {E : Env} {target pc : BitVec 64} {s v : State} {out : StateSnap}
    {dataBase : BitVec 64} {data dataC : List Constant}
    (enter : Entry E target pc s out v) (file : FileData s dataBase data)
    (sub : ∀ c ∈ dataC, c ∈ data)
    (holds : ∀ c ∈ dataC, StoreLoop.Words out.V (c.start dataBase) 1 c.bytes) :
    FileData v dataBase dataC := by
  intro c hc
  obtain ⟨nz, bound, grant, _⟩ := file c (sub c hc)
  have words := holds c hc
  have low := grant.low
  refine ⟨nz, bound, ?_, ?_⟩
  · refine grantAt enter grant.toNormal fun j hj => ?_
    have byte := words j hj 0 (by decide)
    rw [Nat.one_mul, BitVec.add_zero] at byte
    rw [byte]
    rfl
  · refine Joint.wordsCarry words fun j hj => enter.memoryAt (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)
    rw [Nat.one_mul] at hj
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- `FileData` at the callee's entry `v`, from `OthersUnchanged` and `ApartAll`: `constantAreas` are read-only and apart from every written area. -/
theorem FileData.atEntry_of_unchanged {E : Env} {target pc : BitVec 64} {s v : State} {out : StateSnap}
    {T : List Area} {dataBase : BitVec 64} {data dataC : List Constant}
    (enter : Entry E target pc s out v) (file : FileData s dataBase data)
    (sub : ∀ c ∈ dataC, c ∈ data)
    (rest : OthersUnchanged s T out.V) (apart : ApartAll [] T)
    (inT : ∀ a ∈ constantAreas dataBase dataC, a ∈ T) :
    FileData v dataBase dataC := by
  refine file.atEntry_of_holds enter sub fun c hc => ?_
  have words := (file c (sub c hc)).2.2.2
  have memC : (⟨false, c.start dataBase, c.bytes.length⟩ : Area) ∈ T :=
    inT _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  obtain ⟨ic, hic, eic⟩ := List.getElem_of_mem memC
  refine Joint.wordsCarry words fun j hj => ?_
  rw [Nat.one_mul] at hj
  refine rest _ fun a ha wr near => ?_
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  have ne : ia ≠ ic := by
    intro eq
    subst eq
    rw [eic] at wr
    exact Bool.false_ne_true wr
  exact apart_bytes apart hia hic ne (Or.inl wr) near (by rw [eic]; exact ⟨j, hj, rfl⟩)

/-- `FileData` at the callee's entry `v`, from `Now` when the constants are among the caller's objects. -/
theorem FileData.atEntry {E : Env} {target pc : BitVec 64} {s v : State} {out : StateSnap}
    {T : List Area} {os : List Obj} {dataBase : BitVec 64} {data dataC : List Constant}
    (enter : Entry E target pc s out v) (now : Now s T os out.V) (file : FileData s dataBase data)
    (sub : ∀ c ∈ dataC, c ∈ data) (there : ∀ c ∈ dataC, constantObj dataBase c ∈ os) :
    FileData v dataBase dataC :=
  file.atEntry_of_holds enter sub fun c hc => now.holds _ (there c hc)

/-! ## 2. `WorksWith` to `WorksAt` -/

/-- `WorksWith` with no assumed functions, and `FileData` at state `v`, give `WorksAt` with `constantAreas`. -/
theorem worksAtWith {plan : AccessPlan} {E : Env} {v : State} {dataBase : BitVec 64} {dataC : List Constant}
    {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits}
    {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (h : WorksWith [] dataBase dataC f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (file : FileData v dataBase dataC) :
    WorksAt (constantAreas dataBase dataC) f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value plan E v := by
  intro a b c d
  have h := h plan E v a b c d nofun file
  simpa only [List.map_nil, EndedLibrary] using h

/-! ## 3. Calling a function with constants -/

section Calls
variable {plan : AccessPlan} {E : Env} {base dataBase : BitVec 64} {t : Listing.Text} {width : Nat → Nat}
  {i K N most kept : Nat} {f : Code} {reaches : List Code} {s u : State} {out : StateSnap}
  {T : List Area} {fr : Slots} {os : List Obj} {data dataC : List Constant}
  {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
  {allowed : State → Ins blocks → Rows [] → Prop} {stack : State → Ins blocks → Rows [] → Nat}
  {value : State → Ins blocks → Rows [] → answer.Value × Outs blocks × Results []}

/-- Like `Now.call`, for a called function that reads constants `dataC` of the program file. -/
theorem Now.callWith (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (file : FileData s dataBase data)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : WorksWith [] dataBase dataC f reaches blocks [] inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (sub : ∀ c ∈ dataC, c ∈ data) (there : ∀ c ∈ dataC, constantObj dataBase c ∈ os)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs () ∧ stack v xs () ≤ most ∧ stack v xs () % 16 = 0)
    (ms : List Nat) (once : ms.Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (Layout.pc base t i + 4#64) v out w xs () (value v xs ()) ∧
      Returned plan E s T N fr os ms blocks xs out d v w := by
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
  have still : ∀ a ∈ constantAreas dataBase dataC, a.written = false ∧ a ∈ os.map Obj.area := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact ⟨rfl, List.mem_map_of_mem (f := Obj.area) (there c hc)⟩
  have only_blocks (v : State) : calleeData blocks [] v xs () = Memory.areas v blocks xs := List.append_nil _
  obtain ⟨v, d, w, n, enter, run, log, next, whole, seen, left, others, frame_, rest⟩ :=
    callBlocksAt (more := constantAreas dataBase dataC) (N := N) (F := N - K) (most := most) (rest := os.map Obj.area) (arrays := [])
      caller good det loaded live ok back
      (fun v enter => worksAtWith cert (file.atEntry enter now sub fun c hc => List.mem_cons_of_mem _ (there c hc)))
      still saves cursor path snap now.rest now.apart room (by omega) (by omega) sizes.2.2.2 spF xs () numbers
      (fun v enter => ⟨(given v enter).all, trivial⟩)
      (fun j => ms.getD j 0) (fun v enter j hj => by
        simp only [only_blocks v] at hj ⊢
        exact (given v enter).owned j hj)
      (fun v enter a b ha hb lt same => by
        simp only [only_blocks v] at ha hb
        rw [(given v enter).length] at ha hb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at same
        exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt lt))
  refine ⟨v, d, w, n, enter, run, log, next, seen, left, ⟨_, whole⟩, fun p hp => ?_, fun m o there_ quiet => ?_, fun os' same holds => ?_⟩
  · obtain ⟨fit, slot⟩ := slots p hp
    have far := of_decide_eq_true (List.all_eq_true.mp high p hp)
    have place : below s N + BitVec.ofNat 64 p.1 = (Joint.frame (N - K) []).base s + BitVec.ofNat 64 (p.1 - K) := by
      show s.regs.SP_EL0 - BitVec.ofNat 64 N + _ = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) + _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [place] at slot ⊢
    refine ⟨fit, ?_⟩
    have old : BlockHolds s (Joint.frame (N - K) [⟨p.1 - K, p.2.bytes, 1, []⟩]) out.V ((#v[p.2.value], ()) : Contents [⟨p.1 - K, p.2.bytes, 1, []⟩]) :=
      ⟨⟨fun i hi => by obtain rfl : i = 0 := by simpa using hi
                       exact slot, trivial⟩, fun no => nomatch no⟩
    have new := frame_ [⟨p.1 - K, p.2.bytes, 1, []⟩] _ (fun q hq => by cases List.mem_singleton.mp hq; show p.1 - K + p.2.bytes * 1 ≤ N - K; omega) old
    exact new.parts.1 0 Nat.one_pos
  · obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp there_
    subst e
    refine (os[m]).carry (V := out.V) (fun j hj => ?_) (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
    refine rest m (by simpa using hm) _ ⟨j, by simpa using hj, by simp⟩ fun j' hj' own written => ?_
    simp only [only_blocks v] at hj' written
    obtain ⟨b, mem, e⟩ := areas_written (ms := ms) hj' (by rw [← (given v enter).length]; exact hj')
    have h := List.all_eq_true.mp quiet _ mem
    rw [e] at written
    simp only [own, written, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
    exact absurd h (by decide)
  · refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, others⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact holds o ho

/-- Like `Now.callRows`, for a called function that gets arrays too and reads constants `dataC` of the program file. -/
theorem Now.callRowsWith {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (file : FileData s dataBase data)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : WorksWith [] dataBase dataC f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (sub : ∀ c ∈ dataC, c ∈ data) (there : ∀ c ∈ dataC, constantObj dataBase c ∈ os)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ms ks : List Nat) (once : (ms ++ ks).Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms ∧
      PassedRows (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os arrays ys ks) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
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
  have still : ∀ a ∈ constantAreas dataBase dataC, a.written = false ∧ a ∈ os.map Obj.area := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact ⟨rfl, List.mem_map_of_mem (f := Obj.area) (there c hc)⟩
  have count (v) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      (calleeData blocks arrays v xs ys).length = (ms ++ ks).length := by
    rw [List.length_append, List.length_append, ← (given v enter).1.length, ← (given v enter).2.length]
  have owner (v) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) (j : Nat) (hj : j < (calleeData blocks arrays v xs ys).length) :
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
  obtain ⟨v, d, w, n, enter, run, log, next, whole, seen, left, others, frame_, rest⟩ :=
    callBlocksAt (more := constantAreas dataBase dataC) (N := N) (F := N - K) (most := most) (rest := os.map Obj.area)
      caller good det loaded live ok back
      (fun v enter => worksAtWith cert (file.atEntry enter now sub fun c hc => List.mem_cons_of_mem _ (there c hc)))
      still saves cursor path snap now.rest now.apart room (by omega) (by omega) sizes.2.2.2 spF xs ys numbers
      (fun v enter => ⟨(given v enter).1.all, (given v enter).2.all⟩)
      (fun j => (ms ++ ks).getD j 0) owner
      (fun v enter a b ha hb lt same => by
        rw [count v enter] at ha hb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at same
        exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt lt))
  refine ⟨v, d, w, n, enter, run, log, next, seen, left, ⟨_, whole⟩, fun p hp => ?_, fun m o there_ quiet quiet' => ?_, fun os' same holds => ?_⟩
  · obtain ⟨fit, slot⟩ := slots p hp
    have far := of_decide_eq_true (List.all_eq_true.mp high p hp)
    have place : below s N + BitVec.ofNat 64 p.1 = (Joint.frame (N - K) []).base s + BitVec.ofNat 64 (p.1 - K) := by
      show s.regs.SP_EL0 - BitVec.ofNat 64 N + _ = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) + _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [place] at slot ⊢
    refine ⟨fit, ?_⟩
    have old : BlockHolds s (Joint.frame (N - K) [⟨p.1 - K, p.2.bytes, 1, []⟩]) out.V ((#v[p.2.value], ()) : Contents [⟨p.1 - K, p.2.bytes, 1, []⟩]) :=
      ⟨⟨fun i hi => by obtain rfl : i = 0 := by simpa using hi
                       exact slot, trivial⟩, fun no => nomatch no⟩
    have new := frame_ [⟨p.1 - K, p.2.bytes, 1, []⟩] _ (fun q hq => by cases List.mem_singleton.mp hq; show p.1 - K + p.2.bytes * 1 ≤ N - K; omega) old
    exact new.parts.1 0 Nat.one_pos
  · obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp there_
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
end Calls

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
