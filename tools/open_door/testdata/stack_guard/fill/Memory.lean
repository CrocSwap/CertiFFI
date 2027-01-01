/- Written by tools/open_door/memory.py from this description for a build with fixed addresses. A script then gave `code` and `image` the load address `base`.
memory (b : outArray U8 @ x0 length 8) (x : U64 @ x1) returns void
`Mem` is this memory in values. `Claim` is the statement for a model: the library's `Works`. The rest are theorems for its proof.
They say nothing about the program. -/
import OpenDoor.fill
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import OpenDoor.fill.Paths
import CertiFFI.Card.Entry.CallSafety.TransferOps

noncomputable section
namespace OpenDoor.fill
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg arg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false
set_option linter.unusedVariables false
variable {base : BitVec 64}

/-! ## 1. The memory in values -/
/-- What the function can reach. -/
structure Mem where
  b : List (BitVec 8)

/-! ## 2. The claim -/
abbrev bArray : ArrayArg := ⟨1, .reg 0, .fixed 8, .fill⟩
abbrev blocks : List Block := []
abbrev arrays : List ArrayArg := [bArray]
/-- The values of what the caller gives. -/
def view (s : State) (x : Ins blocks) (ys : Rows arrays) : Mem :=
  { b := ys.1 }
/-- What the model gives, as it stands in memory. -/
def back (s : State) (x : Ins blocks) (r : Mem) : Outs blocks × Results arrays :=
  ((()), (r.b, ()))
/-- The conditions on the call beside those of `Works`. -/
def allowed (_ : State) (_ : Ins blocks) (_ : Rows arrays) : Prop := True
/-- Result and memory afterwards, in the words of `Works`. -/
def value (model : Mem → BitVec 64 → Mem) (s : State) (x : Ins blocks) (ys : Rows arrays) : Unit × Outs blocks × Results arrays :=
  ((), back s x (model (view s x ys) (arg 64 s 1)))
/-- **The statement.** `model` gets the memory and the numbers x and gives the memory afterwards. -/
def Claim {base : BitVec 64} (model : Mem → BitVec 64 → Mem) : Prop :=
  Works (code base) [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model)

/-! ## 3. The memory at one moment of the run -/
def objects (s : State) (m0 m : Mem) : List Obj :=
  [stackObj s 0,
    arrayObj s bArray m0.b.length m.b]
/-- The areas that the function may touch, for a call with the memory `m0`. -/
def touched (s : State) (m0 : Mem) : List Area := (objects s m0 m0).map Obj.area
/-- `Here s m0 m V`: the call began with the values `m0`, the memory `V` of this moment holds the values `m`, and nothing else has changed. -/
abbrev Here (s : State) (m0 m : Mem) (V : Bytes) : Prop := Now s (touched s m0) (objects s m0 m) V
def fillObjects (s : State) (m0 m : Mem) (ys_b : List (BitVec 8)) : List Obj :=
  [stackObj s 0,
    prefixObj s bArray m0.b.length ys_b]
/-- `FillHere`: during the run, `outStruct`s and `outArray`s hold only what was written so far. -/
abbrev FillHere (s : State) (m0 m : Mem) (ys_b : List (BitVec 8)) (V : Bytes) : Prop :=
  Now s (touched s m0) (fillObjects s m0 m ys_b) V

/-! ## 4. What a proof may use about the call -/
structure Call (E : Env) (s : State) (m0 : Mem) : Prop where
  b_given : ArrayGiven bArray E s m0.b
  apart : ApartAll [] (touched s m0)
variable {E : Env} {s : State} {m0 m : Mem} {V : Bytes}
theorem b_at (s : State) : s.regs.gpr[0] = itemAt s bArray 0 := itemAt_zero s bArray
theorem Call.b_count (call : Call E s m0) : m0.b.length = 8 := call.b_given.count
/-- Two positions have the same address only if they are the same. -/
theorem Call.b_same (call : Call E s m0) {i j : Nat} (hi : i ≤ m0.b.length) (hj : j ≤ m0.b.length) :
    itemAt s bArray i = itemAt s bArray j ↔ i = j := itemAt_inj call.b_given.low (by decide) hi hj
theorem Call.b_less (call : Call E s m0) {i j : Nat} (hi : i ≤ m0.b.length) (hj : j ≤ m0.b.length) :
    itemAt s bArray i < itemAt s bArray j ↔ i < j := itemAt_lt call.b_given.low (by decide) hi hj
theorem Call.b_le (call : Call E s m0) {i j : Nat} (hi : i ≤ m0.b.length) (hj : j ≤ m0.b.length) :
    itemAt s bArray i ≤ itemAt s bArray j ↔ i ≤ j := itemAt_le call.b_given.low (by decide) hi hj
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
theorem Call.start (call : Call E s m0) : FillHere s m0 m0 [] (memory s) := by
  refine ⟨rfl, call.apart, ?_, ?_, OthersUnchanged.start s _⟩
  · intro a h
    simp only [touched, objects, List.map, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact .inl rfl
    · exact .inr call.b_given.low
    · exact nomatch h
  · intro o h
    simp only [fillObjects, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · trivial
    · exact PrefixHolds.empty s bArray m0.b.length
    · exact nomatch h

/-! ### `b`: sequential stores (from 0). -/
theorem store_b (call : Call E s m0) {ys_b : List (BitVec 8)} (now : FillHere s m0 m ys_b V) {p : BitVec 64} {i : Nat}
    (at_ : p = itemAt s bArray i) (atEnd : i = ys_b.length) (hi : i < m0.b.length)
    {d : BitVec (1 * 8)} {v : BitVec 8} (data : d = v) : SpanAt (InAreas (touched s m0)) p 1 1 ∧ WriteNormalOK E s p 1 ∧
      FillHere s m0 m (ys_b ++ [v]) (patch V p 1 (fun j => d.extractLsb' (8 * j) 8)) :=
  now.storePrefix (a := bArray) call.b_given rfl (k := 1) rfl at_ atEnd hi data (by decide)

/-- Once every field/element of each `outStruct`/`outArray` has been written, turn `FillHere` into `Here`. -/
theorem finish_fill {ys_b : List (BitVec 8)} (now : FillHere s m0 m ys_b V) (full_b : ys_b.length = m0.b.length) :
    Here s m0 { m with b := ys_b } V := by
  have now := now.finishPrefix (a := bArray) (k := 1) rfl full_b
  exact now

/-! ## 5. The end -/
/-- What a proof has to show for each call: a run to a return, with the result and the memory that the model gives. -/
def Ends {base : BitVec 64} (model : Mem → BitVec 64 → Mem) (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop :=
  ∃ (i k : Nat) (u : State) (out : StateSnap), Run E k s u ∧ At E (Layout.pc (code base).pc listing i) u ∧ Layout.retOK listing i = true ∧ atSnap s out u ∧
    Recorded plan E (InAreas (touched s m0)) k s u ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ Here s m0 (model m0 (arg 64 s 1)) out.V
theorem claim {model : Mem → BitVec 64 → Mem} (h : ∀ {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem}, Layout.Placed plan E (code base).pc listing (code base).width → E.Safe →
    CodeDet E.code → At E (Layout.pc (code base).pc listing 0) s → Call E s m0 → Ends (base := base) model plan E s m0) : Claim (base := base) model := by
  intro plan E s l good det start _ x given ys supply ok _ _ _ apart
  obtain ⟨same, call⟩ := begin_ given supply ok apart
  obtain ⟨i, k, u, out, run1, here, ret, snap, log, sp, kept, now⟩ := h l good det start call
  rw [same] at log
  refine ofRun l good det run1 here ret snap log kept fun t end_ => ⟨out.g, out.V, ⟨end_.1, end_.2.1, end_.2.2.1.trans sp, trivial, end_.2.2.2.2⟩, kept, trivial, (fun _ no => nomatch no), by have r := now.rest; rw [same] at r; exact r, ?_, ?_⟩
  · obtain ⟨⟩ := x
    refine trivial
  · obtain ⟨y0, ⟨⟩⟩ := ys
    exact ⟨⟨(now.holds _ (List.mem_of_getElem? (i := 1) rfl)).length, (now.holds _ (List.mem_of_getElem? (i := 1) rfl)).words⟩, trivial⟩
/-- The statement looks at the argument registers and at what the caller gives, not at other registers or at memory. -/
theorem named (model : Mem → BitVec 64 → Mem) {s t : State} (h : ∀ r (_ : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) :
    value model s = value model t ∧ allowed s = allowed t := by
  have a1_64 : arg 64 s 1 = arg 64 t 1 := by rw [arg_low s 1 (by decide) (by decide), arg_low t 1 (by decide) (by decide), h 1 (by decide)]
  constructor <;> funext x ys <;> simp only [value, allowed, view, back, a1_64]
/-- For each struct that the function writes: the value that the model gives, written to memory and
read back (`Of` of `Cells`), is the same value again, so no field is lost. For an array this only repeats the length, which is a premise here (`after`). It
says nothing about what the program does. It is there to find a mistake in the command that wrote this file. -/
theorem read_back {model : Mem → BitVec 64 → Mem} {E : Env} {s : State} {x : Ins blocks} {ys : Rows arrays} {V : CertiFFI.Card.Walk.Bytes} 
    (given : All E s blocks x) (supply : Supply E s arrays ys) (ok : allowed s x ys)
    (apart : ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s blocks x ++ arrayAreas s arrays ys))) (after : ArraysAfter s V arrays ys (value model s x ys).2.2) :
    let r := model (view s x ys) (arg 64 s 1)
    r.b.length = ys.1.length := by
  intro r
  have call := (begin_ given supply ok apart).2
  have len_b : r.b.length = ys.1.length := after.1.1
  exact len_b
/-! ## 6. The ways through the function, in values

Prove `From0` for the model, and use `prove`. A way goes backwards: `apply way3 c` leaves what is in front of it. For a loop prove its
`FromN` for every round, by induction. -/
/-- The call, its code and its memory. Hand it on. -/
structure Ctx {base : BitVec 64} (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop where
  l : Layout.Placed plan E (code base).pc listing (code base).width
  good : E.Safe
  det : CodeDet E.code
  call : Call E s m0
/-- From `u` on there is a run to a return with the result and the memory `r`. -/
def Ended {base : BitVec 64} (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : Mem) (u : State) : Prop :=
  ∃ (i k : Nat) (w : State) (out : StateSnap), Run E k u w ∧ At E (Layout.pc (code base).pc listing i) w ∧ Layout.retOK listing i = true ∧ atSnap s out w ∧
    Recorded plan E (InAreas (touched s m0)) k u w ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ Here s m0 r out.V
open Steps.fill
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1750000
abbrev img (base : BitVec 64) := image base
variable {plan : AccessPlan}
/-- A call that stands at instruction 0 with the memory `m` and these registers ends as `r` says. Register x0 is the address of `b`. -/
def From0 {base : BitVec 64} (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : Mem) (m : Mem) (x1 : BitVec 64) : Prop :=
  ∀ (u : State) (t : StateSnap), At E (site (image base) 0) u → atSnap s t u → t.sp = s.regs.SP_EL0 → Kept 18 s t.g → FillHere s m0 m [] t.V → t.g[0] = (itemAt s bArray 0) → t.g[1] = x1 →
    Ended (base := base) plan E s m0 r u

/-- A call that stands at instruction 2 with the memory `m` and these registers ends as `r` says. Register x0 is the address of `b`. -/
def From2 {base : BitVec 64} (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) (r : Mem) (m : Mem) (x1 : BitVec 64) (x2 : BitVec 64) (ys_b : List (BitVec 8)) : Prop :=
  ∀ (u : State) (t : StateSnap), At E (site (image base) 2) u → atSnap s t u → t.sp = s.regs.SP_EL0 → Kept 18 s t.g → FillHere s m0 m ys_b t.V → t.g[0] = (itemAt s bArray 0) → t.g[1] = x1 → t.g[2] = x2 →
    Ended (base := base) plan E s m0 r u

/-- From instruction 0 on to instruction 2, through 2 instructions. -/
theorem way0 (c : Ctx (base := base) plan E s m0) {r : Mem} {m : Mem} {x1 : BitVec 64}
    (next : From2 (base := base) plan E s m0 r m x1 (0#64) []) :
    From0 (base := base) plan E s m0 r m x1 := by
  intro u t here snap sp kept now h0 h1
  have write0 : (path0.after0 (image base) t).g = t.g.setIfInBounds 2 0#64 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = 0#64 from Transfer.zeroX baseRegs 2)
      have h := stepEq t.g
      exact congrArg (fun z => t.g.setIfInBounds 2 z) h
  have write1 : (path0.after1 (image base) t).g = (path0.after0 (image base) t).g := by rw [path0.after1]
  have same0 : (path0.after0 (image base) t).V = t.V := by rw [path0.after0]
  have same1 : (path0.after1 (image base) t).V = (path0.after0 (image base) t).V := by rw [path0.after1]
  have at2 : FillHere s m0 m [] (path0.after1 (image base) t).V := by rw [same1, same0]; exact now
  have kept' : Kept 18 s (path0.out (image base) t).g := fun j hj hi =>
    (by simp (disch := omega) only [write1, write0, Vector.getElem_setIfInBounds_ne] : (path0.after1 (image base) t).g[j] = t.g[j]).trans (kept j hj hi)
  obtain ⟨u', run1, here', snap', log⟩ := path0.body (img := image base) c.l c.good c.det s (InAreas (touched s m0)) t  u here snap
  have sp' : (path0.out (image base) t).sp = s.regs.SP_EL0 := by dsimp only [path0.out, path0.after1, path0.after0]; exact sp
  have now' : FillHere s m0 m [] (path0.out (image base) t).V := at2
  have left0 : (path0.out (image base) t).g[0]'(by decide) = (itemAt s bArray 0) := (show ((path0.after1 (image base) t).g[0]'(by decide)) = (itemAt s bArray 0) from by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne, h0])
  have left1 : (path0.out (image base) t).g[1]'(by decide) = x1 := (show ((path0.after1 (image base) t).g[1]'(by decide)) = x1 from by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne, h1])
  have left2 : (path0.out (image base) t).g[2]'(by decide) = 0#64 := (show ((path0.after1 (image base) t).g[2]'(by decide)) = 0#64 from by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self])
  generalize (path0.out (image base) t) = last at snap' sp' now' kept' left0 left1 left2
  obtain ⟨i, k, w, o, run2, at2, ret, snap2, log2, rest⟩ := next u' last here' snap' sp' kept' now' left0 left1 left2
  exact ⟨i, _, w, o, run1.append run2, at2, ret, snap2, log.append log2, rest⟩

/-- From instruction 2 on to instruction 2, through 6 instructions. -/
theorem way1 (c : Ctx (base := base) plan E s m0) {r : Mem} {m : Mem} {x1 : BitVec 64} {x2 : BitVec 64} {ys_b : List (BitVec 8)}
    (atEnd4 : x2.toNat = ys_b.length)
    (in4 : x2.toNat < m0.b.length)
    (when7 : (x2 + 1#64) ≠ 8#64)
    (next : From2 (base := base) plan E s m0 r m x1 (x2 + 1#64) (ys_b ++ [(BitVec.setWidth 8 (x1 >>> (BitVec.toNat (BitVec.setWidth 64 ((BitVec.setWidth 32 x2) <<< (3 : Nat))) % 64)))])) :
    From2 (base := base) plan E s m0 r m x1 x2 ys_b := by
  intro u t here snap sp kept now h0 h1 h2
  let v2 : BitVec 64 := BitVec.setWidth 64 ((BitVec.setWidth 32 x2) <<< (3 : Nat))
  have arg0_2 : t.g[2]'(by decide) = x2 := h2
  have write0 : (path1.after2 (image base) t).g = t.g.setIfInBounds 3 v2 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = BitVec.setWidth 64 ((BitVec.setWidth 32 (baseRegs[2]'(by decide))) <<< (3 : Nat)) from (congrArg (BitVec.setWidth 64) (Scalar.shiftAlias (IsaWitness.Release.Export.KitL1.operandG 32 2 baseRegs) (IsaWitness.Release.Export.KitL1.operandG 32 3 baseRegs) ((Bitfield.masks (⟨0,0,29,28,2,3⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 ((Bitfield.masks (⟨0,0,29,28,2,3⟩ : MaskImmediate.Fields)).get (by decide +kernel)).2 29 28 true (by decide) rfl (by apply BitVec.eq_of_toNat_eq; decide +kernel)) :))
      have h := stepEq t.g
      rw [arg0_2] at h
      exact congrArg (fun z => t.g.setIfInBounds 3 z) h
  let v3 : BitVec 64 := x1 >>> (BitVec.toNat v2 % 64)
  have arg1_1 : (path1.after2 (image base) t).g[1]'(by decide) = x1 := by simp only [write0, Vector.getElem_setIfInBounds_ne, h1, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have arg1_3 : (path1.after2 (image base) t).g[3]'(by decide) = v2 := by simp only [write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have write1 : (path1.after3 (image base) t).g = (path1.after2 (image base) t).g.setIfInBounds 3 v3 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = (baseRegs[1]'(by decide)) >>> (BitVec.toNat (baseRegs[3]'(by decide)) % 64) from (Scalar.variableStep baseRegs .ShiftType_LSR (VariableShift.Lsrv.operands ⟨1,3,1,3⟩)).trans (Scalar.lsrValue (IsaWitness.Release.Export.KitL1.rd64G 1 baseRegs) ((IsaWitness.Release.Export.KitL1.rd64G 3 baseRegs).toNat % 64)))
      have h := stepEq (path1.after2 (image base) t).g
      rw [arg1_1] at h
      rw [arg1_3] at h
      exact congrArg (fun z => (path1.after2 (image base) t).g.setIfInBounds 3 z) h
  have same0 : (path1.after2 (image base) t).V = t.V := by rw [path1.after2]
  have same1 : (path1.after3 (image base) t).V = (path1.after2 (image base) t).V := by rw [path1.after3]
  have at2 : FillHere s m0 m ys_b (path1.after3 (image base) t).V := by rw [same1, same0]; exact now
  have base4 : (path1.after3 (image base) t).g[0]'(by decide) = (itemAt s bArray 0) := by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne, h0]
  have index4 : (path1.after3 (image base) t).g[2]'(by decide) = x2 := by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, h2]
  have off4 : IsaWitness.Release.Export.KitL1.rd64G 2 (path1.after3 (image base) t).g = x2 := (WordResult.read64 (g := (path1.after3 (image base) t).g) 2 (by decide)).trans index4
  have addr4 : ((baseOf ((path1.after3 (image base) t)).g ((path1.after3 (image base) t)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((path1.after3 (image base) t)).g)) = itemAt s bArray x2.toNat := (congr_two (fun x y => x + y) base4 off4).trans (((congrArg (fun z => _ + z) (BitVec.shiftLeft_zero _).symm).trans (itemAt_shift64 s bArray 0 x2 0 rfl)).trans (congrArg (itemAt s bArray) (Nat.zero_add _)))
  have src4_0 : (path1.after3 (image base) t).g[3]'(by decide) = v3 := by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  have acc4 := store_b c.call at2 (p := ((baseOf ((path1.after3 (image base) t)).g ((path1.after3 (image base) t)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((path1.after3 (image base) t)).g))) addr4 atEnd4 in4 (v := (BitVec.setWidth 8 v3)) (d := Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData 8 3 (IsaWitness.Release.Export.KitL1.onGpr (path1.after3 (image base) t).g))) ((IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen.data_b _ 3 (by decide) src4_0).trans (CompareValue.lowPart 8 (by decide) _))
  have span4 := acc4.1
  have perm4 := acc4.2.1
  have now4 : FillHere s m0 m (ys_b ++ [(BitVec.setWidth 8 v3)]) (path1.after4 (image base) t).V := acc4.2.2
  have write2 : (path1.after4 (image base) t).g = (path1.after3 (image base) t).g := by rw [path1.after4]
  let v5 : BitVec 64 := x2 + 1#64
  have arg3_2 : (path1.after4 (image base) t).g[2]'(by decide) = x2 := by simp only [write2, write1, write0, Vector.getElem_setIfInBounds_ne, h2, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have write3 : (path1.after5 (image base) t).g = (path1.after4 (image base) t).g.setIfInBounds 2 v5 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = (baseRegs[2]'(by decide)) + 1#64 from Transfer.addImm baseRegs (site (image base) 5) (path1.after4 (image base) t).sp 2 2 1 (by decide))
      have h := stepEq (path1.after4 (image base) t).g
      rw [arg3_2] at h
      exact congrArg (fun z => (path1.after4 (image base) t).g.setIfInBounds 2 z) h
  let f6 : BitVec 4 := FlagValue.arithmetic true v5 8#64
  have arg4_2 : (path1.after5 (image base) t).g[2]'(by decide) = v5 := by simp only [write3, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have flags6 : ((path1.after6 (image base) t).fl.getD 0#4) = f6 := by
    change _ = FlagValue.arithmetic true v5 8#64
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = FlagValue.arithmetic true (baseRegs[2]'(by decide)) 8#64 from (show (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1,31,2,8,0⟩ (snapRegs (site (image base) 6) baseRegs (path1.after5 (image base) t).sp 0#4)).2 = FlagValue.arithmetic true (baseRegs[2]'(by decide)) 8#64 by rfl))
      have h := stepEq (path1.after5 (image base) t).g
      rw [arg4_2] at h
      exact h
  have write4 : (path1.after6 (image base) t).g = (path1.after5 (image base) t).g := Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)
  have guard7 : ∃ fl, (path1.after6 (image base) t).fl = some fl ∧ condHolds 1 fl = true := by
    have ready : condHolds 1#4 f6 = decide (v5 ≠ 8#64) := CompareValue.sub_ne (.inr rfl) v5 8#64
    refine ⟨((path1.after6 (image base) t).fl.getD 0#4), rfl, ?_⟩
    have incoming : ((path1.after6 (image base) t).fl.getD 0#4) = f6 := flags6
    rw [incoming]
    exact ready.trans ((decide_eq_true when7))
  have write5 : (path1.after7 (image base) t).g = (path1.after6 (image base) t).g := by rw [path1.after7]
  have same3 : (path1.after5 (image base) t).V = (path1.after4 (image base) t).V := by rw [path1.after5]
  have same4 : (path1.after6 (image base) t).V = (path1.after5 (image base) t).V := by rw [path1.after6]
  have same5 : (path1.after7 (image base) t).V = (path1.after6 (image base) t).V := by rw [path1.after7]
  have at6 : FillHere s m0 m (ys_b ++ [(BitVec.setWidth 8 v3)]) (path1.after7 (image base) t).V := by rw [same5, same4, same3]; exact now4
  have kept' : Kept 18 s (path1.out (image base) t).g := fun j hj hi =>
    (by simp (disch := omega) only [write5, write4, write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne] : (path1.after7 (image base) t).g[j] = t.g[j]).trans (kept j hj hi)
  obtain ⟨u', run1, here', snap', log⟩ := path1.body (img := image base) c.l c.good c.det s (InAreas (touched s m0)) t span4 perm4 guard7 u here snap
  have sp' : (path1.out (image base) t).sp = s.regs.SP_EL0 := by dsimp only [path1.out, path1.after7, path1.after6, path1.after5, path1.after4, path1.after3, path1.after2]; exact sp
  have now' : FillHere s m0 m (ys_b ++ [(BitVec.setWidth 8 v3)]) (path1.out (image base) t).V := at6
  have left0 : (path1.out (image base) t).g[0]'(by decide) = (itemAt s bArray 0) := (show ((path1.after7 (image base) t).g[0]'(by decide)) = (itemAt s bArray 0) from by simp (disch := decide +kernel) only [write5, write4, write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne, h0])
  have left1 : (path1.out (image base) t).g[1]'(by decide) = x1 := (show ((path1.after7 (image base) t).g[1]'(by decide)) = x1 from by simp (disch := decide +kernel) only [write5, write4, write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne, h1])
  have left2 : (path1.out (image base) t).g[2]'(by decide) = v5 := (show ((path1.after7 (image base) t).g[2]'(by decide)) = v5 from by simp (disch := decide +kernel) only [write5, write4, write3, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self])
  generalize (path1.out (image base) t) = last at snap' sp' now' kept' left0 left1 left2
  obtain ⟨i, k, w, o, run2, at2, ret, snap2, log2, rest⟩ := next u' last here' snap' sp' kept' now' left0 left1 left2
  exact ⟨i, _, w, o, run1.append run2, at2, ret, snap2, log.append log2, rest⟩

/-- From instruction 2 to the return, through 6 instructions. -/
theorem way2 (c : Ctx (base := base) plan E s m0) {r : Mem} {m : Mem} {x1 : BitVec 64} {x2 : BitVec 64} {ys_b : List (BitVec 8)}
    (atEnd4 : x2.toNat = ys_b.length)
    (in4 : x2.toNat < m0.b.length)
    (when7 : (x2 + 1#64) = 8#64)
    (full_b : (ys_b ++ [(BitVec.setWidth 8 (x1 >>> (BitVec.toNat (BitVec.setWidth 64 ((BitVec.setWidth 32 x2) <<< (3 : Nat))) % 64)))]).length = m0.b.length)
    (result : r = { m with b := (ys_b ++ [(BitVec.setWidth 8 (x1 >>> (BitVec.toNat (BitVec.setWidth 64 ((BitVec.setWidth 32 x2) <<< (3 : Nat))) % 64)))]) }) :
    From2 (base := base) plan E s m0 r m x1 x2 ys_b := by
  intro u t here snap sp kept now h0 h1 h2
  let v2 : BitVec 64 := BitVec.setWidth 64 ((BitVec.setWidth 32 x2) <<< (3 : Nat))
  have arg0_2 : t.g[2]'(by decide) = x2 := h2
  have write0 : (path2.after2 (image base) t).g = t.g.setIfInBounds 3 v2 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = BitVec.setWidth 64 ((BitVec.setWidth 32 (baseRegs[2]'(by decide))) <<< (3 : Nat)) from (congrArg (BitVec.setWidth 64) (Scalar.shiftAlias (IsaWitness.Release.Export.KitL1.operandG 32 2 baseRegs) (IsaWitness.Release.Export.KitL1.operandG 32 3 baseRegs) ((Bitfield.masks (⟨0,0,29,28,2,3⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 ((Bitfield.masks (⟨0,0,29,28,2,3⟩ : MaskImmediate.Fields)).get (by decide +kernel)).2 29 28 true (by decide) rfl (by apply BitVec.eq_of_toNat_eq; decide +kernel)) :))
      have h := stepEq t.g
      rw [arg0_2] at h
      exact congrArg (fun z => t.g.setIfInBounds 3 z) h
  let v3 : BitVec 64 := x1 >>> (BitVec.toNat v2 % 64)
  have arg1_1 : (path2.after2 (image base) t).g[1]'(by decide) = x1 := by simp only [write0, Vector.getElem_setIfInBounds_ne, h1, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have arg1_3 : (path2.after2 (image base) t).g[3]'(by decide) = v2 := by simp only [write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have write1 : (path2.after3 (image base) t).g = (path2.after2 (image base) t).g.setIfInBounds 3 v3 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = (baseRegs[1]'(by decide)) >>> (BitVec.toNat (baseRegs[3]'(by decide)) % 64) from (Scalar.variableStep baseRegs .ShiftType_LSR (VariableShift.Lsrv.operands ⟨1,3,1,3⟩)).trans (Scalar.lsrValue (IsaWitness.Release.Export.KitL1.rd64G 1 baseRegs) ((IsaWitness.Release.Export.KitL1.rd64G 3 baseRegs).toNat % 64)))
      have h := stepEq (path2.after2 (image base) t).g
      rw [arg1_1] at h
      rw [arg1_3] at h
      exact congrArg (fun z => (path2.after2 (image base) t).g.setIfInBounds 3 z) h
  have same0 : (path2.after2 (image base) t).V = t.V := by rw [path2.after2]
  have same1 : (path2.after3 (image base) t).V = (path2.after2 (image base) t).V := by rw [path2.after3]
  have at2 : FillHere s m0 m ys_b (path2.after3 (image base) t).V := by rw [same1, same0]; exact now
  have base4 : (path2.after3 (image base) t).g[0]'(by decide) = (itemAt s bArray 0) := by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne, h0]
  have index4 : (path2.after3 (image base) t).g[2]'(by decide) = x2 := by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, h2]
  have off4 : IsaWitness.Release.Export.KitL1.rd64G 2 (path2.after3 (image base) t).g = x2 := (WordResult.read64 (g := (path2.after3 (image base) t).g) 2 (by decide)).trans index4
  have addr4 : ((baseOf ((path2.after3 (image base) t)).g ((path2.after3 (image base) t)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((path2.after3 (image base) t)).g)) = itemAt s bArray x2.toNat := (congr_two (fun x y => x + y) base4 off4).trans (((congrArg (fun z => _ + z) (BitVec.shiftLeft_zero _).symm).trans (itemAt_shift64 s bArray 0 x2 0 rfl)).trans (congrArg (itemAt s bArray) (Nat.zero_add _)))
  have src4_0 : (path2.after3 (image base) t).g[3]'(by decide) = v3 := by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  have acc4 := store_b c.call at2 (p := ((baseOf ((path2.after3 (image base) t)).g ((path2.after3 (image base) t)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((path2.after3 (image base) t)).g))) addr4 atEnd4 in4 (v := (BitVec.setWidth 8 v3)) (d := Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData 8 3 (IsaWitness.Release.Export.KitL1.onGpr (path2.after3 (image base) t).g))) ((IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen.data_b _ 3 (by decide) src4_0).trans (CompareValue.lowPart 8 (by decide) _))
  have span4 := acc4.1
  have perm4 := acc4.2.1
  have now4 : FillHere s m0 m (ys_b ++ [(BitVec.setWidth 8 v3)]) (path2.after4 (image base) t).V := acc4.2.2
  have write2 : (path2.after4 (image base) t).g = (path2.after3 (image base) t).g := by rw [path2.after4]
  let v5 : BitVec 64 := x2 + 1#64
  have arg3_2 : (path2.after4 (image base) t).g[2]'(by decide) = x2 := by simp only [write2, write1, write0, Vector.getElem_setIfInBounds_ne, h2, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have write3 : (path2.after5 (image base) t).g = (path2.after4 (image base) t).g.setIfInBounds 2 v5 := by
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = (baseRegs[2]'(by decide)) + 1#64 from Transfer.addImm baseRegs (site (image base) 5) (path2.after4 (image base) t).sp 2 2 1 (by decide))
      have h := stepEq (path2.after4 (image base) t).g
      rw [arg3_2] at h
      exact congrArg (fun z => (path2.after4 (image base) t).g.setIfInBounds 2 z) h
  let f6 : BitVec 4 := FlagValue.arithmetic true v5 8#64
  have arg4_2 : (path2.after5 (image base) t).g[2]'(by decide) = v5 := by simp only [write3, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have flags6 : ((path2.after6 (image base) t).fl.getD 0#4) = f6 := by
    change _ = FlagValue.arithmetic true v5 8#64
    as_aux_lemma =>
      have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
        (show _ = FlagValue.arithmetic true (baseRegs[2]'(by decide)) 8#64 from (show (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1,31,2,8,0⟩ (snapRegs (site (image base) 6) baseRegs (path2.after5 (image base) t).sp 0#4)).2 = FlagValue.arithmetic true (baseRegs[2]'(by decide)) 8#64 by rfl))
      have h := stepEq (path2.after5 (image base) t).g
      rw [arg4_2] at h
      exact h
  have write4 : (path2.after6 (image base) t).g = (path2.after5 (image base) t).g := Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)
  have guard7 : ∃ fl, (path2.after6 (image base) t).fl = some fl ∧ condHolds 1 fl = false := by
    have ready : condHolds 1#4 f6 = decide (v5 ≠ 8#64) := CompareValue.sub_ne (.inr rfl) v5 8#64
    refine ⟨((path2.after6 (image base) t).fl.getD 0#4), rfl, ?_⟩
    have incoming : ((path2.after6 (image base) t).fl.getD 0#4) = f6 := flags6
    rw [incoming]
    exact ready.trans ((decide_eq_false (not_not_intro when7)))
  have write5 : (path2.after7 (image base) t).g = (path2.after6 (image base) t).g := by rw [path2.after7]
  have same3 : (path2.after5 (image base) t).V = (path2.after4 (image base) t).V := by rw [path2.after5]
  have same4 : (path2.after6 (image base) t).V = (path2.after5 (image base) t).V := by rw [path2.after6]
  have same5 : (path2.after7 (image base) t).V = (path2.after6 (image base) t).V := by rw [path2.after7]
  have at6 : FillHere s m0 m (ys_b ++ [(BitVec.setWidth 8 v3)]) (path2.after7 (image base) t).V := by rw [same5, same4, same3]; exact now4
  have kept' : Kept 18 s (path2.out (image base) t).g := fun j hj hi =>
    (by simp (disch := omega) only [write5, write4, write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne] : (path2.after7 (image base) t).g[j] = t.g[j]).trans (kept j hj hi)
  obtain ⟨u', run1, here', snap', log⟩ := path2.body (img := image base) c.l c.good c.det s (InAreas (touched s m0)) t span4 perm4 guard7 u here snap
  have sp' : (path2.out (image base) t).sp = s.regs.SP_EL0 := by dsimp only [path2.out, path2.after7, path2.after6, path2.after5, path2.after4, path2.after3, path2.after2]; exact sp
  have now' : Here s m0 { m with b := (ys_b ++ [(BitVec.setWidth 8 v3)]) } (path2.out (image base) t).V := finish_fill at6 full_b
  generalize (path2.out (image base) t) = last at snap' sp' now' kept' 
  subst result
  exact ⟨8, _, u', last, run1, here', by decide +kernel, snap', log, sp', kept', now'⟩

/-- The claim follows from `From0` for the model. -/
theorem prove {model : Mem → BitVec 64 → Mem} (h : ∀ {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (_ : Ctx (base := base) plan E s m0) (x1 : BitVec 64), From0 (base := base) plan E s m0 (model m0 x1) m0 x1) : Claim (base := base) model := by
  refine claim fun {plan E s m0} l good det start call => ?_
  show Ended (base := base) plan E s m0 (model m0 (arg 64 s 1)) s
  rw [arg_64 s 1 (by decide)]
  exact h ⟨l, good, det, call⟩ (s.regs.gpr[1]) s (initial s) start (startSnap s) rfl (fun _ _ _ => rfl) call.start (b_at s) rfl

end OpenDoor.fill
end
