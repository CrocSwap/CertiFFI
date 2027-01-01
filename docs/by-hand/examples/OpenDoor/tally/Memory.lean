/- Written by tools/open_door/memory.py from this description. Do not edit.
memory (d : roArray U64 @ x0 endAt x1) returns U64 @ x0
`Mem` is this memory in values. `Claim` is the statement for a model: the library's `Works`. The rest are theorems for its proof.
They say nothing about the program. -/
module
public import OpenDoor.tally
public import CertiFFI.Card.Entry.CallSafety.MemoryValues
public import OpenDoor.tally.Paths
public import CertiFFI.Card.Entry.CallSafety.TransferOps

@[expose] public noncomputable section
namespace OpenDoor.tally
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg arg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false
set_option linter.unusedVariables false

/-! ## 1. The memory in values -/
/-- What the function can reach. -/
structure Mem where
  d : List (BitVec 64)

/-! ## 2. The claim -/
abbrev dArray : ArrayArg := ⟨8, .reg 0, .endAt 1, .read⟩
abbrev blocks : List Block := []
abbrev arrays : List ArrayArg := [dArray]
/-- The values of what the caller gives. -/
def view (s : State) (x : Ins blocks) (ys : Rows arrays) : Mem :=
  { d := ys.1 }
/-- What the model gives, as it stands in memory. -/
def back (s : State) (x : Ins blocks) (_r : Unit) : Outs blocks × Results arrays :=
  ((()), ((), ()))
/-- The conditions on the call beside those of `Works`. -/
def allowed (_ : State) (_ : Ins blocks) (_ : Rows arrays) : Prop := True
/-- Result and memory afterwards, in the words of `Works`. -/
def value (model : Mem → BitVec 64) (s : State) (x : Ins blocks) (ys : Rows arrays) : BitVec 64 × Outs blocks × Results arrays :=
  (model (view s x ys), back s x ())
/-- **The statement.** `model` gets the memory and the numbers and gives the result. -/
def Claim (model : Mem → BitVec 64) : Prop :=
  Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model)

/-! ## 3. The memory at one moment of the run -/
def objects (s : State) (m0 m : Mem) : List Obj :=
  [stackObj s 0,
    arrayObj s dArray m0.d.length m.d]
/-- The areas that the function may touch, for a call with the memory `m0`. -/
def touched (s : State) (m0 : Mem) : List Area := (objects s m0 m0).map Obj.area
/-- `Here s m0 m V`: the call began with the values `m0`, the memory `V` of this moment holds the values `m`, and nothing else has changed. -/
abbrev Here (s : State) (m0 m : Mem) (V : Bytes) : Prop := Now s (touched s m0) (objects s m0 m) V

/-! ## 4. What a proof may use about the call -/
structure Call (E : Env) (s : State) (m0 : Mem) : Prop where
  d_given : ArrayGiven dArray E s m0.d
  apart : ApartAll [] (touched s m0)
variable {E : Env} {s : State} {m0 m : Mem} {V : Bytes}
theorem d_at (s : State) : s.regs.gpr[0] = itemAt s dArray 0 := itemAt_zero s dArray
/-- x1 holds the address right behind the last element of `d`. -/
theorem Call.d_end (call : Call E s m0) : s.regs.gpr[1] = itemAt s dArray m0.d.length := call.d_given.count
/-- Two positions have the same address only if they are the same. -/
theorem Call.d_same (call : Call E s m0) {i j : Nat} (hi : i ≤ m0.d.length) (hj : j ≤ m0.d.length) :
    itemAt s dArray i = itemAt s dArray j ↔ i = j := itemAt_inj call.d_given.low (by decide) hi hj
theorem Call.d_less (call : Call E s m0) {i j : Nat} (hi : i ≤ m0.d.length) (hj : j ≤ m0.d.length) :
    itemAt s dArray i < itemAt s dArray j ↔ i < j := itemAt_lt call.d_given.low (by decide) hi hj
theorem Call.d_le (call : Call E s m0) {i j : Nat} (hi : i ≤ m0.d.length) (hj : j ≤ m0.d.length) :
    itemAt s dArray i ≤ itemAt s dArray j ↔ i ≤ j := itemAt_le call.d_given.low (by decide) hi hj
/-- An array never changes its length. -/
theorem d_length (now : Here s m0 m V) : m.d.length = m0.d.length :=
  ArrayHolds.length (now.holds _ (List.mem_of_getElem? (i := 1) rfl))
/-- `Works` speaks of blocks and rows; this is the same in values. -/
theorem begin_ {x : Ins blocks} {ys : Rows arrays} (given : All E s blocks x) (supply : Supply E s arrays ys) (ok : allowed s x ys)
    (apart : ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s blocks x ++ arrayAreas s arrays ys))) :
    touched s (view s x ys) = ⟨true, below s 0, 0⟩ :: (areas s blocks x ++ arrayAreas s arrays ys) ∧ Call E s (view s x ys) := by
  obtain ⟨⟩ := x
  obtain ⟨y0, ⟨⟩⟩ := ys
  have same : touched s (view s () ⟨y0, ()⟩) = ⟨true, below s 0, 0⟩ :: (areas s blocks () ++ arrayAreas s arrays ⟨y0, ()⟩) := by
    rfl
  refine ⟨same, ?_⟩
  constructor
  · exact supply.1
  · rw [same]; exact apart
/-- At the first instruction. -/
theorem Call.start (call : Call E s m0) : Here s m0 m0 (memory s) := by
  refine ⟨rfl, call.apart, ?_, ?_, OthersUnchanged.start s _⟩
  · intro a h
    simp only [touched, objects, List.map, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact .inl rfl
    · exact .inr call.d_given.low
    · exact nomatch h
  · intro o h
    simp only [objects, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · trivial
    · exact ArrayHolds.start call.d_given (.inl rfl)
    · exact nomatch h

/-! ### `d`: loads. The question about the program is `i < m.d.length`. -/
theorem load_d (call : Call E s m0) (now : Here s m0 m V) {p : BitVec 64} {i : Nat} (at_ : p = itemAt s dArray i) (hi : i < m.d.length) :
    SpanAt (InAreas (touched s m0)) p 8 8 ∧ ReadOK s V p 8 m.d[i] :=
  now.loadItem (a := dArray) call.d_given (.inl rfl) (List.mem_of_getElem? (i := 1) rfl) at_ hi
/-- `ldp`: two elements at once. -/
theorem load_d_two (call : Call E s m0) (now : Here s m0 m V) {p : BitVec 64} {i : Nat} (at_ : p = itemAt s dArray i) (hi : i + 1 < m.d.length) :
    SpanAt (InAreas (touched s m0)) p 16 8 ∧ ReadOK s V p 16 (IsaWitness.Release.Export.SvebM1b.pair16 m.d[i] m.d[i + 1]) := by
  have one := load_d call now at_ (Nat.lt_of_succ_lt hi)
  have two := load_d call now (i := i + 1) (p := p + BitVec.ofNat 64 8) (by rw [at_]; exact itemAt_add s dArray i 1) hi
  have len := d_length now
  have span := item_span call.d_given (now.mem (List.mem_of_getElem? (i := 1) rfl)) (i := i) (k := 2) (by omega)
  have grant := (call.d_given.read (.inl rfl)).1.sub _ _ (items_fit (size := 8) (i := i) (k := 2) (n := m0.d.length) (by omega))
  have view := WriteGen.two_longs (Versions.wordView.ofReadOK one.2) (Versions.wordView.ofReadOK two.2)
  subst at_
  exact ⟨span, grant.readOK view⟩

/-! ## 5. The end -/
/-- What a proof has to show for each call: a run to a return, with the result and the memory that the model gives. -/
def Ends (model : Mem → BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop :=
  ∃ (i k : Nat) (u : State) (out : StateSnap), Run E k s u ∧ At E (Layout.pc code.pc listing i) u ∧ Layout.retOK listing i = true ∧ atSnap s out u ∧
    Recorded plan E (InAreas (touched s m0)) k s u ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ reg 64 out.g 0 = model m0 ∧ Here s m0 m0 out.V
theorem claim {model : Mem → BitVec 64} (h : ∀ {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem}, Layout.Placed plan E code.pc listing code.width → E.Safe →
    CodeDet E.code → At E (Layout.pc code.pc listing 0) s → Call E s m0 → Ends model plan E s m0) : Claim model := by
  intro plan E s l good det start _ x given ys supply ok _ _ _ apart
  obtain ⟨same, call⟩ := begin_ given supply ok apart
  obtain ⟨i, k, u, out, run1, here, ret, snap, log, sp, kept, value, now⟩ := h l good det start call
  rw [same] at log
  refine ofRun l good det run1 here ret snap log kept fun t end_ => ⟨out.g, out.V, ⟨end_.1, end_.2.1, end_.2.2.1.trans sp, trivial, end_.2.2.2.2⟩, kept, ?_, (fun _ no => nomatch no), by have r := now.rest; rw [same] at r; exact r, ?_, ?_⟩
  · exact (slice_reg _ 0 _ (by decide)).trans value
  · obtain ⟨⟩ := x
    refine trivial
  · obtain ⟨y0, ⟨⟩⟩ := ys
    exact ⟨trivial, trivial⟩
/-- The statement looks at the argument registers and at what the caller gives, not at other registers or at memory. -/
theorem named (model : Mem → BitVec 64) {s t : State} (h : ∀ r (_ : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) :
    value model s = value model t ∧ allowed s = allowed t := by
  constructor <;> funext x ys <;> simp only [value, allowed, view, back]
/-! ## 6. The ways through the function, in values

Prove `From0` for the model, and use `prove`. A way goes backwards: `apply way3 c` leaves what is in front of it. For a loop prove its
`FromN` for every round, by induction. -/
/-- The call, its code and its memory. Hand it on. -/
structure Ctx (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop where
  l : Layout.Placed plan E code.pc listing code.width
  good : E.Safe
  det : CodeDet E.code
  call : Call E s m0
/-- From `u` on there is a run to a return with the result and the memory `r`. -/
def Ended (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : BitVec 64) (u : State) : Prop :=
  ∃ (i k : Nat) (w : State) (out : StateSnap), Run E k u w ∧ At E (Layout.pc code.pc listing i) w ∧ Layout.retOK listing i = true ∧ atSnap s out w ∧
    Recorded plan E (InAreas (touched s m0)) k u w ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ reg 64 out.g 0 = r ∧ Here s m0 m0 out.V
open Steps.tally
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1250000
abbrev img := image
variable {plan : AccessPlan}
/-- A call that stands at instruction 0 with the memory `m` and these registers ends as `r` says. Register x0 is the address of `d`; x1 is the address behind the last element of `d`. -/
def From0 (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : BitVec 64) (m : Mem) : Prop :=
  ∀ (u : State) (t : StateSnap), At E (site image 0) u → atSnap s t u → t.sp = s.regs.SP_EL0 → Kept 18 s t.g → Here s m0 m t.V → t.g[0] = (itemAt s dArray 0) → t.g[1] = (itemAt s dArray m0.d.length) →
    Ended plan E s m0 r u

/-- A call that stands at instruction 4 with the memory `m` and these registers ends as `r` says. Register x2 is the address of element x2 of `d`; x1 is the address behind the last element of `d`. -/
def From4 (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : BitVec 64) (m : Mem) (x0 : BitVec 64) (x2 : Nat) : Prop :=
  ∀ (u : State) (t : StateSnap), At E (site image 4) u → atSnap s t u → t.sp = s.regs.SP_EL0 → Kept 18 s t.g → Here s m0 m t.V → t.g[0] = x0 → t.g[1] = (itemAt s dArray m0.d.length) → t.g[2] = (itemAt s dArray x2) →
    Ended plan E s m0 r u

/-- From instruction 0 to the return, through 4 instructions. -/
theorem way0 (c : Ctx plan E s m0) {r : BitVec 64} {m : Mem}
    (when3 : m.d.length ≤ 0)
    (result : r = 0#64)
    (same : m = m0 := by rfl) :
    From0 plan E s m0 r m := by
  intro u t here snap sp kept now h0 h1
  have arg0_0 : t.g[0]'(by decide) = (itemAt s dArray 0) := h0
  have write0 : (path0.after0 img t).g = t.g.setIfInBounds 2 (itemAt s dArray 0) := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = (baseRegs[0]'(by decide)) from Transfer.copyX baseRegs 0 2 (by decide))
      have h := stepEq t.g
      rw [arg0_0] at h
      exact congrArg (fun z => t.g.setIfInBounds 2 z) h
  have write1 : (path0.after1 img t).g = (path0.after0 img t).g.setIfInBounds 0 0#64 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = 0#64 from Transfer.zeroX baseRegs 0)
      have h := stepEq (path0.after0 img t).g
      exact congrArg (fun z => (path0.after0 img t).g.setIfInBounds 0 z) h
  let f2 : BitVec 4 := FlagValue.arithmetic true (itemAt s dArray 0) (itemAt s dArray m0.d.length)
  have arg2_1 : (path0.after1 img t).g[1]'(by decide) = (itemAt s dArray m0.d.length) := by simp only [write1, write0, Vector.getElem_setIfInBounds_ne, h1, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have arg2_2 : (path0.after1 img t).g[2]'(by decide) = (itemAt s dArray 0) := by simp only [write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have flags2 : ((path0.after2 img t).fl.getD 0#4) = f2 := by
    change _ = FlagValue.arithmetic true (itemAt s dArray 0) (itemAt s dArray m0.d.length)
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = FlagValue.arithmetic true (baseRegs[2]'(by decide)) (baseRegs[1]'(by decide)) from (show (AddSubShift.result true true ⟨1,0,1,0,2,31⟩ (IsaWitness.Release.Export.KitL1.onGpr baseRegs)).2 = FlagValue.arithmetic true (baseRegs[2]'(by decide)) (baseRegs[1]'(by decide)) by change FlagValue.arithmetic true (baseRegs[2]'(by decide)) ((baseRegs[1]'(by decide)) <<< (0 : Nat)) = _; rw [BitVec.shiftLeft_zero]))
      have h := stepEq (path0.after1 img t).g
      rw [arg2_1] at h
      rw [arg2_2] at h
      exact h
  have write2 : (path0.after2 img t).g = (path0.after1 img t).g := Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)
  have guard3 : ∃ fl, (path0.after2 img t).fl = some fl ∧ condHolds 2 fl = true := by
    have ready : condHolds 2#4 f2 = decide ((itemAt s dArray m0.d.length) ≤ (itemAt s dArray 0)) := CompareValue.sub_hs (.inr rfl) (itemAt s dArray 0) (itemAt s dArray m0.d.length)
    refine ⟨((path0.after2 img t).fl.getD 0#4), rfl, ?_⟩
    have incoming : ((path0.after2 img t).fl.getD 0#4) = f2 := flags2
    rw [incoming]
    exact ready.trans ((decide_eq_decide.mpr ((c.call.d_le (Nat.le_refl _) (Nat.zero_le _)).trans (iff_of_eq (by rw [(d_length now)])))).trans (decide_eq_true when3))
  have write3 : (path0.after3 img t).g = (path0.after2 img t).g := by rw [path0.after3]
  have same0 : (path0.after0 img t).V = t.V := by rw [path0.after0]
  have same1 : (path0.after1 img t).V = (path0.after0 img t).V := by rw [path0.after1]
  have same2 : (path0.after2 img t).V = (path0.after1 img t).V := by rw [path0.after2]
  have same3 : (path0.after3 img t).V = (path0.after2 img t).V := by rw [path0.after3]
  have at4 : Here s m0 m (path0.after3 img t).V := by rw [same3, same2, same1, same0]; exact now
  have kept' : Kept 18 s (path0.out img t).g := fun j hj hi =>
    (by simp (disch := omega) only [write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne] : (path0.after3 img t).g[j] = t.g[j]).trans (kept j hj hi)
  obtain ⟨u', run1, here', snap', log⟩ := path0.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) t guard3 u here snap
  have sp' : (path0.out img t).sp = s.regs.SP_EL0 := by dsimp only [path0.out, path0.after3, path0.after2, path0.after1, path0.after0]; exact sp
  have now' : Here s m0 m (path0.out img t).V := at4
  have value : reg 64 (path0.out img t).g 0 = 0#64 := (show ((path0.after3 img t).g[0]'(by decide)) = 0#64 from by simp (disch := decide +kernel) only [write3, write2, write1, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self])
  generalize (path0.out img t) = last at snap' sp' now' kept' value
  subst result
  exact ⟨8, _, u', last, run1, here', by decide +kernel, snap', log, sp', kept', value, (same ▸ now')⟩

/-- From instruction 0 on to instruction 4, through 4 instructions. -/
theorem way1 (c : Ctx plan E s m0) {r : BitVec 64} {m : Mem}
    (when3 : ¬(m.d.length ≤ 0))
    (next : From4 plan E s m0 r m (0#64) 0) :
    From0 plan E s m0 r m := by
  intro u t here snap sp kept now h0 h1
  have arg0_0 : t.g[0]'(by decide) = (itemAt s dArray 0) := h0
  have write0 : (path1.after0 img t).g = t.g.setIfInBounds 2 (itemAt s dArray 0) := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = (baseRegs[0]'(by decide)) from Transfer.copyX baseRegs 0 2 (by decide))
      have h := stepEq t.g
      rw [arg0_0] at h
      exact congrArg (fun z => t.g.setIfInBounds 2 z) h
  have write1 : (path1.after1 img t).g = (path1.after0 img t).g.setIfInBounds 0 0#64 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = 0#64 from Transfer.zeroX baseRegs 0)
      have h := stepEq (path1.after0 img t).g
      exact congrArg (fun z => (path1.after0 img t).g.setIfInBounds 0 z) h
  let f2 : BitVec 4 := FlagValue.arithmetic true (itemAt s dArray 0) (itemAt s dArray m0.d.length)
  have arg2_1 : (path1.after1 img t).g[1]'(by decide) = (itemAt s dArray m0.d.length) := by simp only [write1, write0, Vector.getElem_setIfInBounds_ne, h1, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have arg2_2 : (path1.after1 img t).g[2]'(by decide) = (itemAt s dArray 0) := by simp only [write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have flags2 : ((path1.after2 img t).fl.getD 0#4) = f2 := by
    change _ = FlagValue.arithmetic true (itemAt s dArray 0) (itemAt s dArray m0.d.length)
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = FlagValue.arithmetic true (baseRegs[2]'(by decide)) (baseRegs[1]'(by decide)) from (show (AddSubShift.result true true ⟨1,0,1,0,2,31⟩ (IsaWitness.Release.Export.KitL1.onGpr baseRegs)).2 = FlagValue.arithmetic true (baseRegs[2]'(by decide)) (baseRegs[1]'(by decide)) by change FlagValue.arithmetic true (baseRegs[2]'(by decide)) ((baseRegs[1]'(by decide)) <<< (0 : Nat)) = _; rw [BitVec.shiftLeft_zero]))
      have h := stepEq (path1.after1 img t).g
      rw [arg2_1] at h
      rw [arg2_2] at h
      exact h
  have write2 : (path1.after2 img t).g = (path1.after1 img t).g := Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)
  have guard3 : ∃ fl, (path1.after2 img t).fl = some fl ∧ condHolds 2 fl = false := by
    have ready : condHolds 2#4 f2 = decide ((itemAt s dArray m0.d.length) ≤ (itemAt s dArray 0)) := CompareValue.sub_hs (.inr rfl) (itemAt s dArray 0) (itemAt s dArray m0.d.length)
    refine ⟨((path1.after2 img t).fl.getD 0#4), rfl, ?_⟩
    have incoming : ((path1.after2 img t).fl.getD 0#4) = f2 := flags2
    rw [incoming]
    exact ready.trans ((decide_eq_decide.mpr ((c.call.d_le (Nat.le_refl _) (Nat.zero_le _)).trans (iff_of_eq (by rw [(d_length now)])))).trans (decide_eq_false when3))
  have write3 : (path1.after3 img t).g = (path1.after2 img t).g := by rw [path1.after3]
  have same0 : (path1.after0 img t).V = t.V := by rw [path1.after0]
  have same1 : (path1.after1 img t).V = (path1.after0 img t).V := by rw [path1.after1]
  have same2 : (path1.after2 img t).V = (path1.after1 img t).V := by rw [path1.after2]
  have same3 : (path1.after3 img t).V = (path1.after2 img t).V := by rw [path1.after3]
  have at4 : Here s m0 m (path1.after3 img t).V := by rw [same3, same2, same1, same0]; exact now
  have kept' : Kept 18 s (path1.out img t).g := fun j hj hi =>
    (by simp (disch := omega) only [write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne] : (path1.after3 img t).g[j] = t.g[j]).trans (kept j hj hi)
  obtain ⟨u', run1, here', snap', log⟩ := path1.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) t guard3 u here snap
  have sp' : (path1.out img t).sp = s.regs.SP_EL0 := by dsimp only [path1.out, path1.after3, path1.after2, path1.after1, path1.after0]; exact sp
  have now' : Here s m0 m (path1.out img t).V := at4
  have left0 : (path1.out img t).g[0]'(by decide) = 0#64 := (show ((path1.after3 img t).g[0]'(by decide)) = 0#64 from by simp (disch := decide +kernel) only [write3, write2, write1, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self])
  have left1 : (path1.out img t).g[1]'(by decide) = (itemAt s dArray m0.d.length) := (show ((path1.after3 img t).g[1]'(by decide)) = (itemAt s dArray m0.d.length) from by simp (disch := decide +kernel) only [write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne, h1])
  have left2 : (path1.out img t).g[2]'(by decide) = (itemAt s dArray 0) := (show ((path1.after3 img t).g[2]'(by decide)) = (itemAt s dArray 0) from by simp (disch := decide +kernel) only [write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self])
  generalize (path1.out img t) = last at snap' sp' now' kept' left0 left1 left2
  obtain ⟨i, k, w, o, run2, at2, ret, snap2, log2, rest⟩ := next u' last here' snap' sp' kept' now' left0 left1 left2
  exact ⟨i, _, w, o, run1.append run2, at2, ret, snap2, log.append log2, rest⟩

/-- From instruction 4 on to instruction 4, through 4 instructions. -/
theorem way2 (c : Ctx plan E s m0) {r : BitVec 64} {m : Mem} {x0 : BitVec 64} {x2 : Nat}
    (in4 : x2 < m.d.length)
    (when7 : x2 + 1 < m.d.length)
    (next : From4 plan E s m0 r m (x0 + (m.d[x2])) (x2 + 1)) :
    From4 plan E s m0 r m x0 x2 := by
  intro u t here snap sp kept now h0 h1 h2
  have base4 : t.g[2]'(by decide) = (itemAt s dArray x2) := h2
  have addr4 : ((baseOf (t).g (t).sp 2)) = itemAt s dArray x2 := base4
  have acc4 := load_d c.call now (p := ((baseOf (t).g (t).sp 2))) addr4 in4
  have span4 := acc4.1
  have perm4 : ReadOK s t.V ((baseOf (t).g (t).sp 2)) 8 (m.d[x2]) := acc4.2
  have write0 : (path2.after4 img t (m.d[x2])).g = ((t.g.setIfInBounds 3 (m.d[x2])).setIfInBounds 2 (itemAt s dArray (x2 + 1))) := congr_two (fun x y => (t.g.setIfInBounds 3 x).setIfInBounds 2 y) (Transfer.loadX _) ((congrArg (fun z => z + BitVec.ofInt 64 (8)) base4).trans (itemAt_add s dArray x2 1))
  let v5 : BitVec 64 := x0 + (m.d[x2])
  have arg1_0 : (path2.after4 img t (m.d[x2])).g[0]'(by decide) = x0 := by simp only [write0, Vector.getElem_setIfInBounds_ne, h0, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have arg1_3 : (path2.after4 img t (m.d[x2])).g[3]'(by decide) = (m.d[x2]) := by simp only [write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have write1 : (path2.after5 img t (m.d[x2])).g = (path2.after4 img t (m.d[x2])).g.setIfInBounds 0 v5 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = (baseRegs[0]'(by decide)) + (baseRegs[3]'(by decide)) from (show (AddSubShift.result false false ⟨1,0,3,0,0,0⟩ (IsaWitness.Release.Export.KitL1.onGpr baseRegs)).1 = (baseRegs[0]'(by decide)) + (baseRegs[3]'(by decide)) by change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G 0 baseRegs) (AddSubImm.opnd2 false ((IsaWitness.Release.Export.KitL1.rd64G 3 baseRegs) <<< (0 : Nat))) (AddSubImm.cin false)).1 = _; rw [IsaWitness.Release.Export.KitL1.awc_add64, BitVec.shiftLeft_zero] <;> rfl))
      have h := stepEq (path2.after4 img t (m.d[x2])).g
      rw [arg1_0] at h
      rw [arg1_3] at h
      exact congrArg (fun z => (path2.after4 img t (m.d[x2])).g.setIfInBounds 0 z) h
  let f6 : BitVec 4 := FlagValue.arithmetic true (itemAt s dArray m0.d.length) (itemAt s dArray (x2 + 1))
  have arg2_1 : (path2.after5 img t (m.d[x2])).g[1]'(by decide) = (itemAt s dArray m0.d.length) := by simp only [write1, write0, Vector.getElem_setIfInBounds_ne, h1, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have arg2_2 : (path2.after5 img t (m.d[x2])).g[2]'(by decide) = (itemAt s dArray (x2 + 1)) := by simp only [write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have flags6 : ((path2.after6 img t (m.d[x2])).fl.getD 0#4) = f6 := by
    change _ = FlagValue.arithmetic true (itemAt s dArray m0.d.length) (itemAt s dArray (x2 + 1))
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = FlagValue.arithmetic true (baseRegs[1]'(by decide)) (baseRegs[2]'(by decide)) from (show (AddSubShift.result true true ⟨1,0,2,0,1,31⟩ (IsaWitness.Release.Export.KitL1.onGpr baseRegs)).2 = FlagValue.arithmetic true (baseRegs[1]'(by decide)) (baseRegs[2]'(by decide)) by change FlagValue.arithmetic true (baseRegs[1]'(by decide)) ((baseRegs[2]'(by decide)) <<< (0 : Nat)) = _; rw [BitVec.shiftLeft_zero]))
      have h := stepEq (path2.after5 img t (m.d[x2])).g
      rw [arg2_1] at h
      rw [arg2_2] at h
      exact h
  have write2 : (path2.after6 img t (m.d[x2])).g = (path2.after5 img t (m.d[x2])).g := Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)
  have guard7 : ∃ fl, (path2.after6 img t (m.d[x2])).fl = some fl ∧ condHolds 8 fl = true := by
    have ready : condHolds 8#4 f6 = decide ((itemAt s dArray (x2 + 1)) < (itemAt s dArray m0.d.length)) := CompareValue.sub_hi (.inr rfl) (itemAt s dArray m0.d.length) (itemAt s dArray (x2 + 1))
    refine ⟨((path2.after6 img t (m.d[x2])).fl.getD 0#4), rfl, ?_⟩
    have incoming : ((path2.after6 img t (m.d[x2])).fl.getD 0#4) = f6 := flags6
    rw [incoming]
    exact ready.trans ((decide_eq_decide.mpr ((c.call.d_less (le_length in4 (d_length now)) (Nat.le_refl _)).trans (iff_of_eq (by rw [(d_length now)])))).trans (decide_eq_true when7))
  have write3 : (path2.after7 img t (m.d[x2])).g = (path2.after6 img t (m.d[x2])).g := by rw [path2.after7]
  have same0 : (path2.after4 img t (m.d[x2])).V = t.V := by rw [path2.after4]
  have same1 : (path2.after5 img t (m.d[x2])).V = (path2.after4 img t (m.d[x2])).V := by rw [path2.after5]
  have same2 : (path2.after6 img t (m.d[x2])).V = (path2.after5 img t (m.d[x2])).V := by rw [path2.after6]
  have same3 : (path2.after7 img t (m.d[x2])).V = (path2.after6 img t (m.d[x2])).V := by rw [path2.after7]
  have at4 : Here s m0 m (path2.after7 img t (m.d[x2])).V := by rw [same3, same2, same1, same0]; exact now
  have kept' : Kept 18 s (path2.out img t (m.d[x2])).g := fun j hj hi =>
    (by simp (disch := omega) only [write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne] : (path2.after7 img t (m.d[x2])).g[j] = t.g[j]).trans (kept j hj hi)
  obtain ⟨u', run1, here', snap', log⟩ := path2.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) t (m.d[x2]) span4 perm4 guard7 u here snap
  have sp' : (path2.out img t (m.d[x2])).sp = s.regs.SP_EL0 := by dsimp only [path2.out, path2.after7, path2.after6, path2.after5, path2.after4]; exact sp
  have now' : Here s m0 m (path2.out img t (m.d[x2])).V := at4
  have left0 : (path2.out img t (m.d[x2])).g[0]'(by decide) = v5 := (show ((path2.after7 img t (m.d[x2])).g[0]'(by decide)) = v5 from by simp (disch := decide +kernel) only [write3, write2, write1, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self])
  have left1 : (path2.out img t (m.d[x2])).g[1]'(by decide) = (itemAt s dArray m0.d.length) := (show ((path2.after7 img t (m.d[x2])).g[1]'(by decide)) = (itemAt s dArray m0.d.length) from by simp (disch := decide +kernel) only [write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne, h1])
  have left2 : (path2.out img t (m.d[x2])).g[2]'(by decide) = (itemAt s dArray (x2 + 1)) := (show ((path2.after7 img t (m.d[x2])).g[2]'(by decide)) = (itemAt s dArray (x2 + 1)) from by simp (disch := decide +kernel) only [write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self])
  generalize (path2.out img t (m.d[x2])) = last at snap' sp' now' kept' left0 left1 left2
  obtain ⟨i, k, w, o, run2, at2, ret, snap2, log2, rest⟩ := next u' last here' snap' sp' kept' now' left0 left1 left2
  exact ⟨i, _, w, o, run1.append run2, at2, ret, snap2, log.append log2, rest⟩

/-- From instruction 4 to the return, through 4 instructions. -/
theorem way3 (c : Ctx plan E s m0) {r : BitVec 64} {m : Mem} {x0 : BitVec 64} {x2 : Nat}
    (in4 : x2 < m.d.length)
    (when7 : ¬(x2 + 1 < m.d.length))
    (result : r = x0 + (m.d[x2]))
    (same : m = m0 := by rfl) :
    From4 plan E s m0 r m x0 x2 := by
  intro u t here snap sp kept now h0 h1 h2
  have base4 : t.g[2]'(by decide) = (itemAt s dArray x2) := h2
  have addr4 : ((baseOf (t).g (t).sp 2)) = itemAt s dArray x2 := base4
  have acc4 := load_d c.call now (p := ((baseOf (t).g (t).sp 2))) addr4 in4
  have span4 := acc4.1
  have perm4 : ReadOK s t.V ((baseOf (t).g (t).sp 2)) 8 (m.d[x2]) := acc4.2
  have write0 : (path3.after4 img t (m.d[x2])).g = ((t.g.setIfInBounds 3 (m.d[x2])).setIfInBounds 2 (itemAt s dArray (x2 + 1))) := congr_two (fun x y => (t.g.setIfInBounds 3 x).setIfInBounds 2 y) (Transfer.loadX _) ((congrArg (fun z => z + BitVec.ofInt 64 (8)) base4).trans (itemAt_add s dArray x2 1))
  let v5 : BitVec 64 := x0 + (m.d[x2])
  have arg1_0 : (path3.after4 img t (m.d[x2])).g[0]'(by decide) = x0 := by simp only [write0, Vector.getElem_setIfInBounds_ne, h0, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have arg1_3 : (path3.after4 img t (m.d[x2])).g[3]'(by decide) = (m.d[x2]) := by simp only [write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have write1 : (path3.after5 img t (m.d[x2])).g = (path3.after4 img t (m.d[x2])).g.setIfInBounds 0 v5 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = (baseRegs[0]'(by decide)) + (baseRegs[3]'(by decide)) from (show (AddSubShift.result false false ⟨1,0,3,0,0,0⟩ (IsaWitness.Release.Export.KitL1.onGpr baseRegs)).1 = (baseRegs[0]'(by decide)) + (baseRegs[3]'(by decide)) by change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G 0 baseRegs) (AddSubImm.opnd2 false ((IsaWitness.Release.Export.KitL1.rd64G 3 baseRegs) <<< (0 : Nat))) (AddSubImm.cin false)).1 = _; rw [IsaWitness.Release.Export.KitL1.awc_add64, BitVec.shiftLeft_zero] <;> rfl))
      have h := stepEq (path3.after4 img t (m.d[x2])).g
      rw [arg1_0] at h
      rw [arg1_3] at h
      exact congrArg (fun z => (path3.after4 img t (m.d[x2])).g.setIfInBounds 0 z) h
  let f6 : BitVec 4 := FlagValue.arithmetic true (itemAt s dArray m0.d.length) (itemAt s dArray (x2 + 1))
  have arg2_1 : (path3.after5 img t (m.d[x2])).g[1]'(by decide) = (itemAt s dArray m0.d.length) := by simp only [write1, write0, Vector.getElem_setIfInBounds_ne, h1, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have arg2_2 : (path3.after5 img t (m.d[x2])).g[2]'(by decide) = (itemAt s dArray (x2 + 1)) := by simp only [write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have flags6 : ((path3.after6 img t (m.d[x2])).fl.getD 0#4) = f6 := by
    change _ = FlagValue.arithmetic true (itemAt s dArray m0.d.length) (itemAt s dArray (x2 + 1))
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = FlagValue.arithmetic true (baseRegs[1]'(by decide)) (baseRegs[2]'(by decide)) from (show (AddSubShift.result true true ⟨1,0,2,0,1,31⟩ (IsaWitness.Release.Export.KitL1.onGpr baseRegs)).2 = FlagValue.arithmetic true (baseRegs[1]'(by decide)) (baseRegs[2]'(by decide)) by change FlagValue.arithmetic true (baseRegs[1]'(by decide)) ((baseRegs[2]'(by decide)) <<< (0 : Nat)) = _; rw [BitVec.shiftLeft_zero]))
      have h := stepEq (path3.after5 img t (m.d[x2])).g
      rw [arg2_1] at h
      rw [arg2_2] at h
      exact h
  have write2 : (path3.after6 img t (m.d[x2])).g = (path3.after5 img t (m.d[x2])).g := Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)
  have guard7 : ∃ fl, (path3.after6 img t (m.d[x2])).fl = some fl ∧ condHolds 8 fl = false := by
    have ready : condHolds 8#4 f6 = decide ((itemAt s dArray (x2 + 1)) < (itemAt s dArray m0.d.length)) := CompareValue.sub_hi (.inr rfl) (itemAt s dArray m0.d.length) (itemAt s dArray (x2 + 1))
    refine ⟨((path3.after6 img t (m.d[x2])).fl.getD 0#4), rfl, ?_⟩
    have incoming : ((path3.after6 img t (m.d[x2])).fl.getD 0#4) = f6 := flags6
    rw [incoming]
    exact ready.trans ((decide_eq_decide.mpr ((c.call.d_less (le_length in4 (d_length now)) (Nat.le_refl _)).trans (iff_of_eq (by rw [(d_length now)])))).trans (decide_eq_false when7))
  have write3 : (path3.after7 img t (m.d[x2])).g = (path3.after6 img t (m.d[x2])).g := by rw [path3.after7]
  have same0 : (path3.after4 img t (m.d[x2])).V = t.V := by rw [path3.after4]
  have same1 : (path3.after5 img t (m.d[x2])).V = (path3.after4 img t (m.d[x2])).V := by rw [path3.after5]
  have same2 : (path3.after6 img t (m.d[x2])).V = (path3.after5 img t (m.d[x2])).V := by rw [path3.after6]
  have same3 : (path3.after7 img t (m.d[x2])).V = (path3.after6 img t (m.d[x2])).V := by rw [path3.after7]
  have at4 : Here s m0 m (path3.after7 img t (m.d[x2])).V := by rw [same3, same2, same1, same0]; exact now
  have kept' : Kept 18 s (path3.out img t (m.d[x2])).g := fun j hj hi =>
    (by simp (disch := omega) only [write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne] : (path3.after7 img t (m.d[x2])).g[j] = t.g[j]).trans (kept j hj hi)
  obtain ⟨u', run1, here', snap', log⟩ := path3.body (img := img) c.l c.good c.det s (InAreas (touched s m0)) t (m.d[x2]) span4 perm4 guard7 u here snap
  have sp' : (path3.out img t (m.d[x2])).sp = s.regs.SP_EL0 := by dsimp only [path3.out, path3.after7, path3.after6, path3.after5, path3.after4]; exact sp
  have now' : Here s m0 m (path3.out img t (m.d[x2])).V := at4
  have value : reg 64 (path3.out img t (m.d[x2])).g 0 = v5 := (show ((path3.after7 img t (m.d[x2])).g[0]'(by decide)) = v5 from by simp (disch := decide +kernel) only [write3, write2, write1, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self])
  generalize (path3.out img t (m.d[x2])) = last at snap' sp' now' kept' value
  subst result
  exact ⟨8, _, u', last, run1, here', by decide +kernel, snap', log, sp', kept', value, (same ▸ now')⟩

/-- The claim follows from `From0` for the model. -/
theorem prove {model : Mem → BitVec 64} (h : ∀ {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (_ : Ctx plan E s m0), From0 plan E s m0 (model m0) m0) : Claim model := by
  refine claim fun {plan E s m0} l good det start call => ?_
  show Ended plan E s m0 (model m0) s
  exact h ⟨l, good, det, call⟩ s (initial s) start (startSnap s) rfl (fun _ _ _ => rfl) call.start (d_at s) call.d_end

end OpenDoor.tally
end
