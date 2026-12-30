/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SecondPiece.Statement
import CertiFFI.Card.Tests.JointClaim.SecondPiece.Paths
import CertiFFI.Card.Entry.CallSafety.BufferRules
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.CompareValue
import CertiFFI.Card.Entry.CallSafety.TransferOps
/-! second_piece.c. The function stores a 0 at `out` BEFORE it reads the struct and the buffer. So the proof needs that `out` lies apart from both: `after_store`. -/
noncomputable section
namespace CertiFFI.Card.Tests.SecondPiece
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Tests.SecondPiece.Steps.second_piece
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 200000

theorem add_zero_ (b : BitVec 64) : b + BitVec.ofInt 64 0 = b := BitVec.add_zero b
/-- A byte written elsewhere changes nothing here. -/
theorem after_store {V : Bytes} {p q : BitVec 64} {n : Nat} {f : Nat → BitVec 8} (h : Versions.Apart q 1 p n) : Versions.SameOn V (patch V q 1 f) p n :=
  (Versions.Effect.ofPatch V q 1 f).keep h
theorem low_byte (d : BitVec 8) : (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth d)) = d.setWidth 64 := by
  rw [IsaWitness.Release.Export.KitLoad.castWidth_same]
  refine BitVec.eq_of_toNat_eq ((IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by decide) d).trans ?_)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := d.isLt; omega)]
theorem stored_low (g : Vector (BitVec 64) 31) (d : BitVec 8) (h : g[0] = d.setWidth 64) :
    (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 0 (IsaWitness.Release.Export.KitL1.onGpr g))) = d := by
  have e : (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 0 (IsaWitness.Release.Export.KitL1.onGpr g)) : BitVec 8) = g[0].setWidth 8 := by
    simp [IsaWitness.Forms.Impl.LdstKit.storeData, IsaWitness.Release.Export.KitL1.onGpr, Sail.BitVec.castWidth, BitVec.extractLsb]
    try rfl
  rw [e, h]; simp

/-- The bytes that `strb` stores from x`r`. -/
abbrev storedOf (g : Vector (BitVec 64) 31) (r : BitVec 5) : Nat → BitVec 8 :=
  fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 r (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8
/-- What the claim gives, in the words of the two paths. `b`, `q`: x0 and x1. `xs`: the bytes of the second piece. -/
structure Given (P : BitVec 64 → Prop) (E : Env) (s : State) (ptr len : BitVec 64) (xs : List (BitVec 8)) : Prop where
  put : SpanAt P s.regs.gpr[1] 1 1 ∧ WriteNormalOK E s s.regs.gpr[1] 1
  lenAt : SpanAt P (s.regs.gpr[0] + 24#64) 8 8 ∧ ReadOK s (memory s) (s.regs.gpr[0] + 24#64) 8 len ∧ Versions.Apart s.regs.gpr[1] 1 (s.regs.gpr[0] + 24#64) 8
  ptrAt : SpanAt P (s.regs.gpr[0] + 16#64) 8 8 ∧ ReadOK s (memory s) (s.regs.gpr[0] + 16#64) 8 ptr ∧ Versions.Apart s.regs.gpr[1] 1 (s.regs.gpr[0] + 16#64) 8
  empty : len = 0#64 → xs = []
  full : len ≠ 0#64 → ∃ y ys, xs = y :: ys ∧ SpanAt P ptr 1 1 ∧ ReadOK s (memory s) ptr 1 y ∧ Versions.Apart s.regs.gpr[1] 1 ptr 1

def Done (P : BitVec 64 → Prop) (plan : AccessPlan) (E : Env) (s : State) (d : BitVec 8) : Prop :=
  ∃ (k : Nat) (u : State) (z : StateSnap), Run E k s u ∧ At E (site image 6) u ∧ atSnap s z u ∧ Recorded plan E P k s u ∧ z.fl = none ∧ z.sp = s.regs.SP_EL0 ∧
    (∀ j (hj : j < 31), 3 ≤ j → z.g[j] = s.regs.gpr[j]) ∧ Versions.wordView z.V s.regs.gpr[1] 1 d ∧ ∀ q, 1 ≤ (q - s.regs.gpr[1]).toNat → z.V q = memory s q

theorem runs {plan : AccessPlan} {E : Env} {P : BitVec 64 → Prop} {s : State} {ptr len : BitVec 64} {xs : List (BitVec 8)} (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (site image 0) s) (g : Given P E s ptr len xs) : Done P plan E s (xs.headD 0) := by
  have p1 : baseOf (initial s).g (initial s).sp 1 + BitVec.ofInt 64 0 = s.regs.gpr[1] := add_zero_ _
  have span0 := g.put.1
  have perm0 := g.put.2
  rw [← p1] at span0 perm0
  have V0 : (path0.after0 image (initial s)).V = patch (memory s) s.regs.gpr[1] 1 (storedOf s.regs.gpr 31) :=
    congrArg (fun a => patch (memory s) a 1 (storedOf s.regs.gpr 31)) p1
  have zero : Versions.wordView (path0.after0 image (initial s)).V s.regs.gpr[1] 1 (0 : BitVec 8) := by
    rw [V0]; exact stored_view (memory s) s.regs.gpr[1] 1 (v := 0) rfl (by decide)
  have rest : ∀ q, 1 ≤ (q - s.regs.gpr[1]).toNat → (path0.after0 image (initial s)).V q = memory s q := by
    intro q far; rw [V0]; exact Versions.Effect.ofPatch (memory s) s.regs.gpr[1] 1 _ q far
  have at24 : ReadOK s (path0.after0 image (initial s)).V (s.regs.gpr[0] + 24#64) 8 len := by
    rw [V0]; exact Versions.SameOn.readOK (after_store g.lenAt.2.2) g.lenAt.2.1
  have at16 : ReadOK s (path0.after0 image (initial s)).V (s.regs.gpr[0] + 16#64) 8 ptr := by
    rw [V0]; exact Versions.SameOn.readOK (after_store g.ptrAt.2.2) g.ptrAt.2.1
  have g1 : (path0.after1 image (initial s) len).g = s.regs.gpr.setIfInBounds 2 len := by
    change s.regs.gpr.setIfInBounds 2 _ = _
    rw [Transfer.loadX]
  have test : cbzIsZero 1 2 (path0.after1 image (initial s) len).g = decide (len = 0#64) := CompareValue.cbzX _ 2 (by decide) (by rw [g1]; simp)
  by_cases empty : len = 0#64
  · have way := path0.body l good det s P (initial s) len span0 perm0 g.lenAt.1 at24 (test.trans (decide_eq_true empty))
    obtain ⟨u, moved, there, snap, log⟩ := way s start (startSnap s)
    refine ⟨_, u, _, moved, there, snap, log, rfl, rfl, fun j hj ge => ?_, ?_, rest⟩
    · change (path0.after1 image (initial s) len).g[j] = _
      rw [g1]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    · rw [g.empty empty]; exact zero
  · obtain ⟨y, ys, rfl, spanY, permY, apartY⟩ := g.full empty
    have b3 : baseOf (path1.after2 image (initial s) len).g (path1.after2 image (initial s) len).sp 0 + BitVec.ofInt 64 16 = s.regs.gpr[0] + 16#64 := by
      change (path0.after1 image (initial s) len).g[0] + _ = _
      rw [g1]; simp
    have g3 : (path1.after3 image (initial s) len ptr).g = (s.regs.gpr.setIfInBounds 2 len).setIfInBounds 0 ptr := by
      change (path0.after1 image (initial s) len).g.setIfInBounds 0 _ = _
      rw [g1, Transfer.loadX]
    have b4 : baseOf (path1.after3 image (initial s) len ptr).g (path1.after3 image (initial s) len ptr).sp 0 + BitVec.ofInt 64 0 = ptr := by
      change (path1.after3 image (initial s) len ptr).g[0] + _ = _
      rw [g3, add_zero_]; simp
    have g4 : (path1.after4 image (initial s) len ptr y).g = ((s.regs.gpr.setIfInBounds 2 len).setIfInBounds 0 ptr).setIfInBounds 0 (y.setWidth 64) := by
      change (path1.after3 image (initial s) len ptr).g.setIfInBounds 0 _ = _
      rw [g3, low_byte]
    have b5 : baseOf (path1.after4 image (initial s) len ptr y).g (path1.after4 image (initial s) len ptr y).sp 1 + BitVec.ofInt 64 0 = s.regs.gpr[1] := by
      change (path1.after4 image (initial s) len ptr y).g[1] + _ = _
      rw [g4, add_zero_]; simp
    have atY : ReadOK s (path0.after0 image (initial s)).V ptr 1 y := by
      rw [V0]; exact Versions.SameOn.readOK (after_store apartY) permY
    have way := path1.body l good det s P (initial s) len ptr y span0 perm0 g.lenAt.1 at24 (test.trans (decide_eq_false empty)) (by rw [b3]; exact g.ptrAt.1) (by rw [b3]; exact at16)
      (by rw [b4]; exact spanY) (by rw [b4]; exact atY) (by rw [b5]; exact g.put.1) (by rw [b5]; exact g.put.2)
    obtain ⟨u, moved, there, snap, log⟩ := way s start (startSnap s)
    have V5 : (path1.after5 image (initial s) len ptr y).V = patch (path0.after0 image (initial s)).V s.regs.gpr[1] 1 (storedOf (path1.after4 image (initial s) len ptr y).g 0) :=
      congrArg (fun a => patch (path0.after0 image (initial s)).V a 1 (storedOf (path1.after4 image (initial s) len ptr y).g 0)) b5
    refine ⟨_, u, _, moved, there, snap, log, rfl, rfl, fun j hj ge => ?_, ?_, fun q far => ?_⟩
    · change (path1.after4 image (initial s) len ptr y).g[j] = _
      rw [g4]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    · change Versions.wordView (path1.after5 image (initial s) len ptr y).V _ 1 y
      rw [V5]; exact stored_view _ s.regs.gpr[1] 1 (stored_low _ y (by rw [g4]; simp)) (by decide)
    · change (path1.after5 image (initial s) len ptr y).V q = _
      rw [V5]; exact (Versions.Effect.ofPatch _ s.regs.gpr[1] 1 _ q far).trans (rest q far)

/-! ## From the claim -/
def ptrOf (p : StructRow pieces) : BitVec 64 := (show Vector (BitVec 64) 1 from p.fields.1)[0]
def lenOf (p : StructRow pieces) : BitVec 64 := (show Vector (BitVec 64) 1 from p.fields.2.1)[0]
abbrev second : Block := pieces.at 1
abbrev behind : Buffered := { pointer := 0, count := (8, 8) }
theorem x0_eq (s : State) : pieces.first.base s = s.regs.gpr[0] := arg_64 s 0 (by decide)
theorem x1_eq (s : State) : (Place.reg 1).address s = s.regs.gpr[1] := arg_64 s 1 (by decide)
theorem first_eq (ps : List (StructRow pieces)) (h : 1 < ps.length) {xs : List (BitVec 8)} (e : ps[1].buffers = [some xs]) : firstOf ps 1 = xs.headD 0 := by
  unfold firstOf
  rw [List.getElem?_eq_getElem h]
  simp only [e]
  cases xs <;> rfl

variable {E : Env} {s : State} {rows : List (StructRow pieces)}
/-- `scope`: the areas of the claim, `apart`: they lie apart from the byte at x1. -/
theorem given_of {P : BitVec 64 → Prop} (g : StructsGiven pieces E s rows) (h : 1 < rows.length) (put : SpanAt P s.regs.gpr[1] 1 1 ∧ WriteNormalOK E s s.regs.gpr[1] 1)
    (scope : ∀ a ∈ Memory.structAreas s [pieces] (rows, ()) ++ Memory.bufferAreas s [pieces] (rows, ()), (∀ q, bytes a.start a.size q → P q) ∧ Versions.Apart s.regs.gpr[1] 1 a.start a.size) :
    ∃ xs, rows[1].buffers = [some xs] ∧ Given P E s (ptrOf rows[1]) (lenOf rows[1]) xs := by
  have there : (pieces.at 1).base s ≠ 0 := (g.each 1 h).some
  have at0 : s.regs.gpr[0] ≠ 0#64 := by
    intro z
    apply there
    show (if pieces.first.place.address s = 0 then 0 else _) = _
    exact ite_eq_left ((x0_eq s).trans z)
  have at1 : (pieces.at 1).base s = s.regs.gpr[0] + 16#64 := by
    rw [pieces.at_base s 1 (by rw [x0_eq]; exact at0), x0_eq]; rfl
  obtain ⟨grant, holds, _⟩ := (g.each 1 h).read (Or.inl rfl)
  have low := (g.each 1 h).low
  have al := (g.each 1 h).aligned
  rw [at1] at grant holds low al
  have low : (s.regs.gpr[0] + 16#64).toNat + 16 ≤ 2^55 := low
  have al : (s.regs.gpr[0] + 16#64).toNat % 8 = 0 := al
  have w1 := holds.1 0 (by decide)
  have w2 := holds.2.1 0 (by decide)
  have r1 : ReadOK s (memory s) (s.regs.gpr[0] + 16#64) 8 (ptrOf rows[1]) := by
    have := (grant.sub 0 8 (show 0 + 8 ≤ 16 by decide)).readOK (V := memory s) (d := ptrOf rows[1]) w1
    rwa [show s.regs.gpr[0] + 16#64 + BitVec.ofNat 64 0 = s.regs.gpr[0] + 16#64 from BitVec.add_zero _] at this
  have r2 : ReadOK s (memory s) (s.regs.gpr[0] + 24#64) 8 (lenOf rows[1]) := by
    have := (grant.sub 8 8 (show 8 + 8 ≤ 16 by decide)).readOK (V := memory s) (d := lenOf rows[1]) w2
    rwa [BitVec.add_assoc] at this
  obtain ⟨cover, apart⟩ := scope ⟨false, pieces.first.base s, 16 * rows.length⟩ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))
  rw [x0_eq] at cover apart
  have part : ∀ o, o + 8 ≤ 32 → ∀ i < 8, s.regs.gpr[0] + BitVec.ofNat 64 o + BitVec.ofNat 64 i = s.regs.gpr[0] + BitVec.ofNat 64 (o + i) := fun o _ i _ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have span : ∀ o, (o = 16 ∨ o = 24) → SpanAt P (s.regs.gpr[0] + BitVec.ofNat 64 o) 8 8 ∧ Versions.Apart s.regs.gpr[1] 1 (s.regs.gpr[0] + BitVec.ofNat 64 o) 8 := by
    intro o ho
    have e : (s.regs.gpr[0] + BitVec.ofNat 64 o).toNat = (s.regs.gpr[0] + 16#64).toNat + (o - 16) := by
      rcases ho with rfl | rfl
      · rfl
      · rw [show s.regs.gpr[0] + BitVec.ofNat 64 24 = s.regs.gpr[0] + 16#64 + 8#64 by rw [BitVec.add_assoc]; rfl, BitVec.toNat_add, show (8#64).toNat = 8 from rfl]; omega
    refine ⟨⟨by omega, by omega, fun i hi => cover _ ⟨o + i, ?_, part o (by omega) i hi⟩⟩, fun i hi => ?_⟩
    · show o + i < 16 * rows.length; omega
    · rw [part o (by omega) i hi]; exact apart (o + i) (by show o + i < 16 * rows.length; omega)
  have n1 : pieces.ptr s 1 behind = ptrOf rows[1] := by
    unfold StructArray.ptr
    rw [at1, show s.regs.gpr[0] + 16#64 + BitVec.ofNat 64 0 = s.regs.gpr[0] + 16#64 from BitVec.add_zero _]; exact number_of_view r1.bytes
  have n2 : pieces.len s 1 behind = (lenOf rows[1]).toNat := by
    unfold StructArray.len
    rw [at1, BitVec.add_assoc]; exact congrArg BitVec.toNat (number_of_view r2.bytes)
  -- The buffer, by the general rules.
  obtain ⟨xs, there_, e⟩ := g.buffer_there h (k := 0) (by decide) (pieces.has_always s 1 rfl)
  have hx : rows[1].buffers = [some xs] := by
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (g.buffers 1 h).1
    rw [hx] at there_ ⊢; exact congrArg (fun x => [x]) (Option.some.inj there_)
  have length : xs.length = (lenOf rows[1]).toNat := e.length.trans n2
  refine ⟨xs, hx, put, ⟨(span 24 (.inr rfl)).1, r2, (span 24 (.inr rfl)).2⟩, ⟨(span 16 (.inl rfl)).1, r1, (span 16 (.inl rfl)).2⟩, fun zero => ?_, fun more => ?_⟩
  · rw [zero] at length; exact List.length_eq_zero_iff.mp length
  · cases xs with
    | nil => exact absurd (BitVec.eq_of_toNat_eq length.symm) more
    | cons y ys =>
      have area := g.buffer_area h (k := 0) (by decide) there_ (by simp)
      have sp := g.buffer_span h (k := 0) (by decide) there_ e (P := P) (fun a mem => (scope a (List.mem_append_right _ (List.mem_append_left _ mem))).1) (j := 0) (n := 1) (al := 1) Nat.one_pos (Nat.succ_pos _) (Nat.mod_one _)
      have rd := e.byte 0 (Nat.succ_pos _)
      have ap := (scope _ (List.mem_append_right _ (List.mem_append_left _ area))).2
      change SpanAt P (pieces.ptr s 1 behind + BitVec.ofNat 64 0) 1 1 at sp
      change ReadOK s (memory s) (pieces.ptr s 1 behind + BitVec.ofNat 64 0) 1 y at rd
      change Versions.Apart s.regs.gpr[1] 1 (pieces.ptr s 1 behind) (ys.length + 1) at ap
      rw [n1, show ptrOf rows[1] + BitVec.ofNat 64 0 = ptrOf rows[1] from BitVec.add_zero _] at sp rd
      rw [n1] at ap
      exact ⟨y, ys, rfl, sp, rd, fun i hi => ap i (by omega)⟩

open CertiFFI.Card.Entry.CallSafety.Claim.Joint (WorksJoint exactly Header)
theorem works : WorksJoint header () 0 allowed (fun _ _ => 0) none (exactly value) := by
  refine ⟨by intro e he; simp at he, ?_⟩
  intro plan E s l good det start own h m hs pre
  obtain ⟨_, _, _, given, _, _, apart, _⟩ := pre
  obtain ⟨_, _, _, _, _, _, ⟨byte, _⟩, _, _, _, ⟨structs, _⟩, _⟩ := given
  have two : m.structs.1.length = 2 := (Option.some.inj structs.count).symm
  have one : m.arrays.1.length = 1 := byte.count
  have second_ : 1 < m.structs.1.length := by omega
  let P : BitVec 64 → Prop := InAreas (header.allAreas 0 s h 0 m ++ header.errnoArea own)
  have a1 : out.place.address s = s.regs.gpr[1] := x1_eq s
  -- The list of areas: the stack, `out`, the structs with their buffers.
  have shape : header.allAreas 0 s h 0 m ++ header.errnoArea own =
      ⟨true, below s 0, 0⟩ :: ⟨true, s.regs.gpr[1], 1⟩ :: (Memory.structAreas s [pieces] (m.structs.1, ()) ++ Memory.bufferAreas s [pieces] (m.structs.1, ())) := by
    have none_ : Memory.textAreas s [pieces] (m.structs.1, ()) = [] := by
      show (List.range m.structs.1.length).flatMap (fun _ => ([] : List Area)) ++ [] = []
      simp
    show (⟨true, below s 0, 0⟩ : Area) :: ⟨true, out.place.address s, 1 * m.arrays.1.length⟩ :: (((Memory.structAreas s [pieces] (m.structs.1, ()) ++
      (Memory.bufferAreas s [pieces] (m.structs.1, ()) ++ Memory.textAreas s [pieces] (m.structs.1, ()))) ++ []) ++ []) = _
    rw [none_, a1, one, List.append_nil, List.append_nil, List.append_nil]
  have put : SpanAt P s.regs.gpr[1] 1 1 ∧ WriteNormalOK E s s.regs.gpr[1] 1 := by
    have low := byte.low
    have grant := byte.write (by decide)
    rw [a1, one] at low grant
    refine ⟨⟨low, Nat.mod_one _, fun i hi => ?_⟩, grant.writeNormalOK⟩
    show InAreas (header.allAreas 0 s h 0 m ++ header.errnoArea own) _
    rw [shape]
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), i, hi, rfl⟩
  have scope : ∀ a ∈ Memory.structAreas s [pieces] (m.structs.1, ()) ++ Memory.bufferAreas s [pieces] (m.structs.1, ()), (∀ q, bytes a.start a.size q → P q) ∧ Versions.Apart s.regs.gpr[1] 1 a.start a.size := by
    intro a mem
    refine ⟨fun q in_ => ?_, ?_⟩
    · show InAreas (header.allAreas 0 s h 0 m ++ header.errnoArea own) q
      rw [shape]; exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem), in_⟩
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem mem
      have all : ApartAll header.meet (header.allAreas 0 s h 0 m ++ header.errnoArea own) := apart
      rw [shape] at all
      have := all 1 (j + 2) (by simp) (by simpa using hj) (by omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, e] at this
      rcases this with ⟨no, _⟩ | yes | ⟨no, _⟩ | no
      · cases no
      · exact yes
      · cases no
      · cases no
  obtain ⟨_, buffer, facts⟩ := given_of structs second_ put scope
  obtain ⟨k, u, z, moved, here, snap, log, fl, sp, kept, word, rest⟩ := runs (P := P) l good det start facts
  refine Memory.ofRun l good det moved here (by decide +kernel) snap log (fun j hj ge => kept j hj (by omega)) fun t end_ => ?_
  refine ⟨nofun, _, rfl, nofun, z.g, z.V, rfl, ⟨end_.1, end_.2.1, end_.2.2.1.trans sp, trivial, end_.2.2.2.2⟩, fun j hj ge ne => kept j hj (by have : 18 ≤ j := ge; omega), rfl, trivial, by simp, trivial, trivial, ?_, ?_⟩
  · intro q far
    refine rest q (Nat.pos_of_ne_zero fun e => ?_)
    refine far ⟨true, s.regs.gpr[1], 1⟩ (by rw [shape]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl ⟨0, Nat.one_pos, ?_⟩
    have e : q - s.regs.gpr[1] = 0#64 := BitVec.eq_of_toNat_eq e
    show q = s.regs.gpr[1] + BitVec.ofNat 64 0
    rw [show s.regs.gpr[1] + BitVec.ofNat 64 0 = s.regs.gpr[1] from BitVec.add_zero _]
    exact BitVec.sub_eq_iff_eq_add.mp e |>.trans (BitVec.zero_add _)
  · refine ⟨trivial, ⟨⟨one.symm ▸ rfl, ?_⟩, trivial⟩, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
    intro i hi
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    show Versions.wordView z.V (out.place.address s + BitVec.ofNat 64 0) 1 (firstOf m.structs.1 1)
    rw [a1, show s.regs.gpr[1] + BitVec.ofNat 64 0 = s.regs.gpr[1] from BitVec.add_zero _, first_eq m.structs.1 second_ buffer]
    exact word
#print axioms works
end CertiFFI.Card.Tests.SecondPiece
end
