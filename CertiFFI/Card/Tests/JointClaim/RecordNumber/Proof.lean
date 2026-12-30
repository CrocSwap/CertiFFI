/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.JointClaimVector
import IsaWitness.Release.Export.TwoRunFpValueRegisterBits
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Tests.JointClaim.RecordNumber.Goal
import CertiFFI.Card.Tests.JointClaim.RecordNumber.Paths
import CertiFFI.Card.Tests.JointClaim.RecordNumber.SizePaths

noncomputable section
namespace CertiFFI.Card.Tests.RecordNumber
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def number16 (xs : Bytes8) (i : Nat) := byte xs i + 256 * byte xs (i+1)
theorem complete_length {xs : Bytes8} (h : long xs = some xs.length) :
    2 ≤ xs.length ∧ number16 xs 0 = xs.length := by
  unfold long at h
  split at h
  · contradiction
  · exact ⟨by omega, Option.some.inj h⟩

theorem settled : record.Settled := by
  intro xs ys h pre
  obtain ⟨n, eq⟩ := complete_length h
  obtain ⟨zs, rfl⟩ := pre
  change long (xs ++ zs) = _
  unfold long
  rw [ite_eq_right (by simp only [List.length_append]; omega), ← eq]
  simp only [number16, byte, List.getElem?_append_left (show 0 < xs.length by omega),
    List.getElem?_append_left (show 0+1 < xs.length by omega)]

theorem number_lt (xs : Bytes8) (i : Nat) : number16 xs i < 65536 := by
  have bound (k : Nat) : byte xs k < 256 := by
    unfold byte
    cases xs[k]? with
    | none => decide
    | some b => exact b.isLt
  unfold number16
  have := bound i
  have := bound (i+1)
  omega

#print axioms settled
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)

open Steps.record_number
open CertiFFI.Card.Interrupt (SpanAt)

theorem pairBytes (xs : Bytes8) (i : Nat) (fit : i + 2 ≤ xs.length)
    (j : Nat) (hj : j < 2) :
    xs[i+j]'(by omega) = (BitVec.ofNat 16 (number16 xs i)).extractLsb' (8*j) 8 := by
  have h0 : i < xs.length := by omega
  have h1 : i+1 < xs.length := by omega
  simp only [number16, byte, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    Option.map_some, Option.getD_some]
  have a : xs[i].toNat < 256 := xs[i].isLt
  have b : xs[i+1].toNat < 256 := xs[i+1].isLt
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    <;> omega
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    <;> omega

theorem unpack (n : Nat) (h : n < 65536) :
    IsaWitness.Forms.Impl.LdstKit.loadVal 16 32 false
      (Sail.BitVec.castWidth (BitVec.ofNat 16 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (((BitVec.ofNat 16 n).setWidth 32).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem readPair {s : State} {xs : Bytes8} {V : Bytes} {P : BitVec 64 → Prop}
    (given : CodedGiven record s xs)
    (incl : ∀ q, Claim.bytes (record.place.address s) xs.length q → P q)
    (same : ∀ q, Claim.bytes (record.place.address s) xs.length q → V q = memory s q)
    (i : Nat) (fit : i + 2 ≤ xs.length) :
    SpanAt P (record.place.address s + BitVec.ofNat 64 i) 2 1 ∧
    ReadOK s V (record.place.address s + BitVec.ofNat 64 i) 2 (BitVec.ofNat 16 (number16 xs i)) := by
  have low := given.low
  have bound : (record.place.address s + BitVec.ofNat 64 i).toNat + 2 ≤ 2^55 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨bound, Nat.mod_one _, ?_⟩, ?_, ?_, bound⟩
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact incl _ ⟨i+j, by omega, rfl⟩
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, same _ ⟨i+j, by omega, rfl⟩,
      given.bytes (i+j) (by omega), pairBytes xs i fit j hj]
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact given.read.normal (i+j) (by omega)

theorem guard (img : Image) (t : StateSnap) (n : Nat) (h : t.g[0] = BitVec.ofNat 64 n)
    (bound : n < 65536) :
    ∃ fl, (path2.after5 img t).fl = some fl ∧ condHolds 9 fl = decide (n < 3) := by
  refine ⟨_, rfl, ?_⟩
  change condHolds 9#4 (FlagValue.arithmetic true t.g[0] (2#64)) = _
  rw [FlagValue.ls, FlagValue.hi64, h]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def,
    BitVec.toNat_ofNat]
  omega
#print axioms guard
#print axioms readPair

theorem noWrite31 (g : Vector (BitVec 64) 31) (x : BitVec 64) :
    g.setIfInBounds 31 x = g := by
  apply Vector.ext
  intro i hi
  exact Vector.getElem_setIfInBounds_ne _ (by omega)

theorem plusFour (base : BitVec 64) :
    site (image base) 4 + 4#64 = site (image base) 5 := by
  simp [Layout.pc, BitVec.add_assoc]

theorem dest (base : BitVec 64) :
    Table.destination (site (image base) 4) (67108856#26) =
      Size.Steps.record_size.site (Size.image base) 0 := by
  simp only [Table.destination, site, Size.Steps.record_size.site,
    image, Size.image, Layout.pc, BitVec.add_assoc]
  exact congrArg (base + ·) (by decide +kernel)

theorem pointer (s : State) : s.regs.gpr[0] = record.place.address s := by
  change _ = arg 64 s 0
  simp [arg, reg]

open OSWitness.Machine

def input (ys : Bytes8) : Held [] Library.C.strtodSays.arrays [] false [] := ⟨(), (ys, ()), (), (), (), (), ()⟩

theorem found {v : State} {ys : Bytes8} {room : Nat} {zs : Bytes8}
    (area : Library.Area room v (arg 64 v 0) ys)
    (endZ : ys = zs ++ [0]) (clean : 0#8 ∉ zs) (null : v.regs.gpr[1] = 0#64)
    (base : BitVec 64) (own : Own) (E : Env) :
    Library.C.strtodSays.Finds base own [] E v (input ys) := by
  have given : ArrayGiven ⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩ E v ys := by
    refine ⟨⟨zs, some 0#8, endZ, ?_, .inr ⟨(0, 0), List.mem_singleton.mpr rfl, Nat.le_refl _, Nat.le_refl _⟩⟩, ?_, Nat.mod_one _, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fun h => absurd rfl h⟩
    · intro x m h
      rcases h with h | ⟨r, a, _, c⟩
      · cases h
      · cases List.mem_singleton.mp a
        have e : x = 0#8 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero c)
        exact clean (e ▸ m)
    · show (arg 64 v 0).toNat + 1 * ys.length ≤ 2^55
      rw [Nat.one_mul]; exact area.low
    · show (arg 64 v 0).toNat + 1 * ys.length ≤ 2^55
      rw [Nat.one_mul]; exact area.low
    · intro j hj
      change j < 1 * ys.length at hj
      rw [Nat.one_mul] at hj
      have n := (area.read j hj).normal 0 (by decide)
      rw [BitVec.add_zero] at n
      exact n
    · intro j hj
      change j < 1 * ys.length at hj
      rw [Nat.one_mul] at hj
      show (memory v (arg 64 v 0 + BitVec.ofNat 64 j)).isSome
      rw [Library.Area.byte area hj]; rfl
    · intro i hi j hj
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      show memory v (arg 64 v 0 + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 0) = _
      rw [Nat.one_mul, BitVec.add_zero, Library.Area.byte area hi, List.getElem?_eq_getElem hi]
      exact congrArg some (BitVec.eq_of_toNat_eq (by simp))
  exact ⟨trivial, ⟨given, trivial⟩,
    trivial, trivial, trivial, null⟩

theorem owes (f : Bytes8 → BitVec 64) {v : State} {ys : Bytes8} {base : BitVec 64} {own : Own} {E : Env}
    (area : Library.Area 16384 v (arg 64 v 0) ys)
    (finds : Library.C.strtodSays.Finds base own [] E v (input ys))
    (fp : v.regs.FPCR = 0#64)
    (clear : ∀ q, Library.Stack 16384 v q ∨ Claim.bytes (arg 64 v 0) ys.length q → ¬ own.bytes [] q) :
    (Library.C.strtodSays.contract (Library.C.strtodModel f) header.library base own []).Owes 16384 E v := by
  refine ⟨?_, fun _ => fp, input ys, finds, ?_, ?_⟩
  · intro w m
    cases List.mem_singleton.mp m
    simp [RegBits.ok, Ranges.has]
  · intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    refine .inr (.inl ?_)
    show Versions.Apart (below v 16384) 16384 (arg 64 v 0) (1 * ys.length)
    rw [Nat.one_mul]
    intro i hi
    apply Nat.le_of_not_lt
    intro bad
    exact area.clear i hi ⟨_, bad, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, below, BitVec.add_comm (v.regs.SP_EL0 - 16384#64), BitVec.sub_add_cancel]⟩
  · intro _ a ha q h
    change a ∈ [(⟨true, below v 16384, 16384⟩ : Area), ⟨false, arg 64 v 0, 1 * ys.length⟩] at ha
    rw [Nat.one_mul] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact clear q (.inl h)
    · exact clear q (.inr h)

theorem fair (f : Bytes8 → BitVec 64) : Each (fun a m => a.says.Fair m ∧ a.says.Possible a.room header.library m) header.assumed (models f) := by
  refine ⟨⟨⟨nofun, ?_, ?_⟩, ?_⟩, trivial⟩
  · intro c m _
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ rfl
    exact ⟨trivial, trivial, trivial, trivial⟩
  · intro c c' m m' args _ _ arr _ _ _
    have same : m.arrays.1 = m'.arrays.1 := arr.1
    have eq := args.1 _ (List.mem_cons_self ..)
    change (c.x 1).extractLsb' 0 64 = (c'.x 1).extractLsb' 0 64 at eq
    have x : c.x 1 = c'.x 1 := by simpa using eq
    constructor
    · change (fun o => o = Library.C.strtodAnswer f c m) = (fun o => o = Library.C.strtodAnswer f c' m')
      unfold Library.C.strtodAnswer
      rw [same]
    · change (c.x 1 = 0#64) = (c'.x 1 = 0#64)
      rw [x]
  · let page := fun (_ : Nat) => 0#8
    let args : SynCore.Input := ⟨page, (Vector.replicate 31 0).setIfInBounds 0 0x100000000, 0x8000, false, 0#2⟩
    let mapping := Platform.Linked.mappingFor [0x80000600] 0x100000000 [1]
    let v := @Platform.Linked.state args mapping 0x80000600#64
    let own : Own := { bytes := fun _ _ => False, errno := 0, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := fun _ => False }
    let E := Platform.Linked.outputEnv page [0x80000600] 0x5000 0 0
    have addr : arg 64 v 0 = 0x100000000#64 := by decide +kernel
    have area : Library.Area 16384 v (arg 64 v 0) [0#8] := by
      rw [addr]
      refine ⟨by decide, ?_, ?_⟩
      · intro i hi
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        exact Platform.Linked.readElement (d := args) mapping 0x80000600#64 0x100000000 1 0 rfl (by decide +kernel) (by decide +kernel)
      · intro i hi
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        rintro ⟨j, hj, e⟩
        have e := congrArg BitVec.toNat e
        rw [show v.regs.SP_EL0 = 0x8000#64 by decide +kernel] at e
        change (4294967296#64 + 0#64).toNat = (16384#64 + BitVec.ofNat 64 j).toNat at e
        simp [BitVec.toNat_add] at e; omega
    exact ⟨0, own, [], E, v, ⟨rfl, by decide⟩, owes f area (found (zs := []) area rfl (by simp) (by decide +kernel) 0 own E) rfl (fun _ _ => id)⟩

#print axioms fair

theorem firstZero (zs : Bytes8) (hz : 0#8 ∈ zs) :
    ((zs.takeWhile (· != 0)) ++ [0]) <+: zs ∧ 0#8 ∉ zs.takeWhile (· != 0) := by
  induction zs with
  | nil => simp at hz
  | cons b bs ih =>
    by_cases hb : b = 0#8
    · subst b; simp
    · obtain ⟨p, n⟩ := ih (by simpa [hb, Ne.symm hb] using hz)
      simpa [List.takeWhile_cons, show (b != 0#8) = true by simpa using hb, Ne.symm hb] using And.intro p n

theorem source {s : State} {xs : Bytes8} {w : StateSnap}
    (data : CodedGiven record s xs) (has : 0#8 ∈ xs.drop 2)
    (same : ∀ q, Claim.bytes (record.place.address s) xs.length q → w.V q = memory s q)
    (sep : ∀ q, Claim.bytes (record.place.address s) xs.length q → ¬ Library.Stack 16400 s q)
    (sp : w.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16) :
    Library.Source s 16384 w (record.place.address s + 2#64) (text xs) ∧
    ∀ q, Claim.bytes (record.place.address s + 2#64) (text xs).length q →
      Claim.bytes (record.place.address s) xs.length q := by
  have pre : text xs <+: xs.drop 2 := (firstZero _ has).1
  have le := pre.length_le
  rw [List.length_drop] at le
  have low := data.low
  have inc : ∀ q, Claim.bytes (record.place.address s + 2#64) (text xs).length q →
      Claim.bytes (record.place.address s) xs.length q := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨2 + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have bound : (record.place.address s + 2#64).toNat + (text xs).length ≤ 2^55 := by
    have min := (complete_length (xs := xs) data.complete).1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨⟨bound, ?_, fun i hi bad => sep _ (inc _ ⟨i, hi, rfl⟩) (Library.lent_in sp bad)⟩, inc⟩
  intro i hi
  have fit : 2 + i < xs.length := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero, same _ (inc _ ⟨i, hi, rfl⟩), BitVec.add_assoc, ← BitVec.ofNat_add,
      data.bytes (2 + i) fit, pre.getElem hi, List.getElem_drop]
    exact congrArg some (BitVec.eq_of_toNat_eq (by simp))
  · intro j hj
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact data.read.normal (2 + i) fit
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem atCall (base : BitVec 64) : site (image base) 9 = base + BitVec.ofNat 64 0x7d4 := by
  simp [Layout.pc, Steps.record_number.listing, image, BitVec.add_assoc]
theorem resume (base : BitVec 64) : base + BitVec.ofNat 64 0x7d4 + 4#64 = site (image base) 10 := by
  simp [Layout.pc, Steps.record_number.listing, image, BitVec.add_assoc]
theorem callOK (base : BitVec 64) :
    Layout.callOK (image base).record_numberPC Steps.record_number.listing 9 (base + BitVec.ofNat 64 0x600) = true := by
  have eq : Table.destination (site (image base) 9) 67108747#26 = base + BitVec.ofNat 64 0x600 := by
    rw [atCall]
    simp only [Table.destination, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  change (true && decide (Table.destination (site (image base) 9) 67108747#26 = _)) = true
  simp [eq]

theorem onlyOwn {f : Bytes8 → BitVec 64} {base : BitVec 64} {own : Own} {v : State}
    (starts : own.Starts []) (q : BitVec 64)
    (ch : (strtod.contract (Library.C.strtodModel f) header.caller base own []).Changes v q) :
    own.whole q := by
  rcases ch with (⟨_, h⟩ | ⟨E, m, _, a, mem, wr, _⟩) | h
  · exact (starts q).mpr h
  · cases List.mem_singleton.mp mem
    cases wr
  · cases h

def done (base : BitVec 64) (f : Bytes8 → BitVec 64) (E : Env) (s : State)
    (own : Own) (m : header.Held) (all : List Area) (h : History) (t : State) : Prop :=
  Simd.Enabled t ∧ (true = true → header.Follows base own E (exactly (value f)) s m h) ∧
    ∃ e, exactly (value f) (header.seen s (header.replies own h)) m e ∧
      (true = true → header.Arrives base E s t e) ∧ header.Holds base s own m 16400 all [] h t e

theorem finish {base : BitVec 64} {f : Bytes8 → BitVec 64} {E : Env} {s : State}
    {own : Own} {m : header.Held} {all : List Area} {h : History} {plan : AccessPlan}
    (l : Steps.record_number.Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code)
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (stack : StackGiven (16 + 16384) E s)
    (stackArea : (⟨true, below s 16400, 16400⟩ : Area) ∈ all)
    (w : StateSnap) (v : IsaWitness.Std.Simd.Bank)
    (sp : w.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16)
    (slot29 : Saved.Spill w.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29])
    (slot30 : Saved.Spill w.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30])
    (kept : ∀ j (hj : j < 31), 19 ≤ j → j ≠ 29 → j ≠ 30 → w.g[j] = s.regs.gpr[j])
    (other : ∀ q, ¬ own.whole q → ¬ Library.Stack 16400 s q → w.V q = memory s q)
    (frame : Simd.Frame (IsaWitness.Std.Simd.bank s) v)
    (ans : (v 0).extractLsb' 0 64 = number f m.coded.1) :
    RestFp plan E (InAreas all) [Assumption.far base own s strtod] (done base f E s own m all)
      s h (site (image base) 10) ⟨w, v⟩ := by
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have sp4 := sp.trans (BitVec.add_zero _).symm
  have acc := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp4
  have wide : SpanAt (InAreas all) w.sp 16 8 :=
    ⟨acc.1.low, acc.1.aligned, fun i hi => ⟨_, stackArea, Library.frame_stack (room := 16384) (F := 16) (acc.1.covers i hi)⟩⟩
  let fp := s.regs.gpr[29]
  let ra := s.regs.gpr[30]
  let out := path4.out (image base) w fp ra
  have spEnd : out.sp = s.regs.SP_EL0 :=
    (FrameSlots.move sp4 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine RestFp.scalar l keeps (fun _ l' => path4.body (img := image base) l' good det s _ w fp ra
    wide (FrameSlots.aligned grant 0 (by decide) sp4) (FrameSlots.readPair grant (by decide) sp4 slot29 slot30)) ?_
  have lr : out.g[30] = E.ret := (Vector.getElem_setIfInBounds_self ..).trans link
  refine RestFp.finish (i := 11) l good det (by decide +kernel) low lr frame ?_
  intro t stop floats snap
  have snap' := snap.1.1
  refine ⟨snap.1.2.2, fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, out.g, w.V, rfl,
    ⟨snap'.1, snap'.2.1, snap'.2.2.1.trans spEnd, trivial, snap'.2.2.2.2⟩, ?_,
    by simp [AllPoint], trivial, nofun, snap.2, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro j hj ge ne
    have g : 19 ≤ j := by have : 18 ≤ j := ge; omega
    change ((w.g.setIfInBounds 29 fp).setIfInBounds 30 ra)[j] = _
    by_cases e30 : j = 30
    · subst j; simp [ra]
    by_cases e29 : j = 29
    · subst j; simp [fp]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact kept j hj g e29 e30
  · show (t.regs._Z[(0 : Fin 32)]).extractLsb' 0 64 = number f m.coded.1
    rw [← IsaWitness.Release.Export.FpValue.bank_low, snap.1.2.1]
    exact ans
  · exact fun q none notOwn => other q notOwn fun b => none _ stackArea rfl b

#print axioms finish

theorem works (f : Bytes8 → BitVec 64) (base : BitVec 64) (baseLow : base.toNat < 2^54) :
    WorksJoint header (models f) base (fun _ m => isRecord m.coded.1) (fun _ _ => 16400) none (exactly (value f)) := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  have cut := loaded_onlyIn loaded
  obtain ⟨l', known'⟩ := cut
  have ⟨l, known⟩ := loaded
  obtain ⟨_, ⟨assume, _⟩, _, giv, allowed, lent, sep, library, away, _⟩ := prem
  obtain ⟨_, starts⟩ := library rfl
  have fpcr : s.regs.FPCR = 0#64 := giv.2.2.2.1
  have data : CodedGiven record s m.coded.1 := giv.2.2.2.2.2.2.2.1.1
  let xs := m.coded.1
  obtain ⟨minLen, len⟩ := complete_length (xs := xs) data.complete
  have bound : xs.length < 65536 := len ▸ number_lt xs 0
  let img := image base
  let child := Size.image base
  let P := InAreas (header.allAreas base s hid 16400 m ++ header.errnoArea own)
  have incl : ∀ q, Claim.bytes (record.place.address s) xs.length q → P q :=
    fun _ h => ⟨⟨false, record.place.address s, xs.length⟩, List.Mem.tail _ (List.Mem.head _), h⟩
  have stack : StackGiven (16 + 16384) E s := lent (show (16400 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have stackArea : (⟨true, below s 16400, 16400⟩ : Area) ∈ header.allAreas base s hid 16400 m := List.mem_cons_self ..
  have wide : ∀ {p : BitVec 64} {n a : Nat}, SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      SpanAt P p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.mem_append_left _ stackArea, Library.frame_stack (room := 16384) (F := 16) (h.covers i hi)⟩⟩
  let fs := header.code base :: header.reaches base
  have safeVec : vectorsKept fs = true := (by decide +kernel : vectorsKept [code 0, Size.code 0] = true)
  change Steps.record_number.Loaded img plan E at l
  change Size.Steps.record_size.Loaded child plan E at known
  change Steps.record_number.Loaded img (onlyIn fs plan) E at l'
  change Size.Steps.record_size.Loaded child (onlyIn fs plan) E at known'
  have apart : Versions.Apart (below s 16400) 16400 (record.place.address s) xs.length := by
    change ApartAll [] [⟨true, below s 16400, 16400⟩, ⟨false, record.place.address s, xs.length⟩] at sep
    rcases sep 0 1 (by simp) (by simp) (by decide) with h | h | h
    · cases h.1
    · exact h
    · simp at h
  have clear : ∀ q, Claim.bytes (record.place.address s) xs.length q → ¬ Library.Stack 16400 s q := by
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, eq⟩
    have bad := apart i hi
    rw [eq, below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at bad
    omega
  refine RestFp.ends (far := Assumption.far base own s strtod) (more := []) start (startSnap s) fpcr fun low link => ?_
  -- Save the frame and copy the record pointer to x1.
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc0 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc0
  let firstOut := path0.out img (initial s)
  let x : Simd.Snap := ⟨firstOut, IsaWitness.Std.Simd.bank s⟩
  let y := Simd.withLoad x 0 0#128
  have frame : Simd.Frame (IsaWitness.Std.Simd.bank s) y.v := by
    intro i lo _
    have ne : i ≠ (0 : BitVec 5).toFin := by intro e; subst i; contradiction
    simp only [y, x, Simd.withLoad, IsaWitness.Std.Simd.put, ite_eq_right ne]
  refine RestFp.scalar l keeps (fun _ layout => path0.body (img := img) layout good det s P (initial s)
    (wide acc0.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc0.2) ?_
  refine RestFp.own (SimdRecord.withFp (vector2.step (img := img) l good det s P x)) ?_
  refine RestFp.scalar l keeps (fun _ layout => path1.body (img := img) layout good det s P firstOut) ?_
  let a := path1.out img firstOut
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 1 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne ne1
    change ((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 29 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega)]
  have x1 : a.g[1] = record.place.address s := by
    change ((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 29 _)[1] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    exact (Transfer.copyX s.regs.gpr 0 1 (by decide)).trans (pointer s)
  have spA : a.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := Eq.trans (show _ = _ from loc0) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) loc0
  have slot29 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
  have slot30 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
  have view : a.V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have mem : Versions.Effect (memory s) a.V (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 := by
    rw [view]; exact FrameSlots.effect (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc0 _
  have far := Library.outside_frame (room := 16384) mem
  have same : ∀ q, Claim.bytes (record.place.address s) xs.length q → a.V q = memory s q :=
    fun q h => far q (clear q h)
  have row : Return.CallRow (onlyIn fs plan) E (site img 4) (Size.Steps.record_size.site child 0) :=
    Return.CallRow.ofListing good (l'.valid 4 (by decide)) (imm := 67108856#26) rfl
      (l'.code 4 (by decide)) (l'.planAt 4 (by decide)) (by decide +kernel) (dest base)
      ⟨_, known.code 0 (by decide)⟩
  refine RestFp.into loaded safeVec good det row ?_
  let b := Return.link (site img 4) a
  have regsB : ∀ j (hj : j < 31), j ≠ 30 → b.g[j] = a.g[j] :=
    fun j hj ne => Return.link_arg _ _ ⟨j,hj⟩ ne
  have ptr : baseOf b.g b.sp 0 = record.place.address s :=
    (regsB 0 (by decide) (by decide)).trans ((regsA 0 (by decide) (by decide) (by decide)).trans (pointer s))
  have first := readPair data incl same 0 minLen
  rw [← ptr] at first
  let d := BitVec.ofNat 16 (number16 xs 0)
  refine RestFp.scalar known (by decide +kernel) (fun _ layout =>
    Size.Steps.record_size.path0.body (img := child) layout good det s P b d first.1 first.2) ?_
  let c := Size.Steps.record_size.path0.out child b d
  have regsC : ∀ j (hj : j < 31), j ≠ 0 → c.g[j] = b.g[j] := by
    intro j hj ne
    change (b.g.setIfInBounds 0 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have x0 : c.g[0] = BitVec.ofNat 64 xs.length := by
    change (b.g.setIfInBounds 0 _)[0] = _
    rw [Vector.getElem_setIfInBounds_self, ← len]
    exact unpack _ (number_lt xs 0)
  have lr : c.g[30] = site img 5 := (regsC 30 (by decide) (by decide)).trans
    ((Return.link_lr _ _).trans (plusFour base))
  refine RestFp.back loaded safeVec good det (Layout.checkedRet known' (i := 1) (by decide +kernel))
    ⟨_, l.code 5 (by decide)⟩ lr ?_
  have cmp := guard img c xs.length x0 bound
  have keepC (j : Nat) (hj : j < 31) (ge : 18 ≤ j) (e29 : j ≠ 29) (e30 : j ≠ 30) :
      c.g[j] = s.regs.gpr[j] :=
    (regsC j hj (by omega)).trans ((regsB j hj e30).trans (regsA j hj e29 (by omega)))
  by_cases short : xs.length < 3
  · rw [decide_eq_true short] at cmp
    refine RestFp.scalar l keeps (fun _ layout => path2.body (img := img) layout good det s P c cmp) ?_
    refine finish (base := base) (f := f) (m := m) l good det low link stack (List.mem_append_left _ stackArea)
      (path2.out img c) y.v spA slot29 slot30 ?_ (fun q _ no => far q no) frame ?_
    · intro j hj ge e29 e30
      change (c.g.setIfInBounds 31 _)[j] = _
      rw [noWrite31]
      exact keepC j hj (by omega) e29 e30
    · rw [number, ite_eq_left short]
      rfl
  · rw [decide_eq_false short] at cmp
    refine RestFp.scalar l keeps (fun _ layout => path3.body (img := img) layout good det s P c cmp) ?_
    let w := path3.out img c
    have has : 0#8 ∈ xs.drop 2 := Or.resolve_left allowed short
    have p1 : c.g[1] = record.place.address s :=
      (regsC 1 (by decide) (by decide)).trans ((regsB 1 (by decide) (by decide)).trans x1)
    have regs6 : (path3.after6 img c).g = c.g := noWrite31 _ _
    have addr : w.g[0] = record.place.address s + 2#64 := by
      simp only [w, path3.out, path3.after8, path3.after7, regs6,
        Vector.getElem_setIfInBounds_ne _ (show 1 ≠ 0 by decide), Vector.getElem_setIfInBounds_self]
      exact (Transfer.addImm c.g (site img 7) c.sp 0 1 2 (by decide)).trans (congrArg (· + 2#64) p1)
    have null : w.g[1] = 0#64 := by
      simp only [w, path3.out, path3.after8, Vector.getElem_setIfInBounds_self, Transfer.zeroX]
    have keepW (j : Nat) (hj : j < 31) (ge : 19 ≤ j) (e29 : j ≠ 29) (e30 : j ≠ 30) :
        w.g[j] = s.regs.gpr[j] := by
      simp (disch := omega) only [w, path3.out, path3.after8, path3.after7, regs6, Vector.getElem_setIfInBounds_ne]
      exact keepC j hj (by omega) e29 e30
    have spW : w.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := spA
    obtain ⟨src, inc⟩ := source (w := w) data has same clear spW
    have nz : base + BitVec.ofNat 64 0x600 ≠ 0#64 := by
      intro e
      have eq := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
      omega
    obtain ⟨there, _, assumed⟩ := assume nz
    have old := Library.Site.of (library := [base + BitVec.ofNat 64 0x600]) (i := 9) l' good (callOK base)
      there (List.mem_cons_self ..) stack spW (by decide) (by decide) (by decide)
    have site9 : Layout.pc img.record_numberPC Steps.record_number.listing 9 = base + BitVec.ofNat 64 0x7d4 := atCall base
    rw [site9] at old
    rw [show site img 9 = _ from atCall base]
    let contract := strtod.contract (Library.C.strtodModel f) header.caller base own []
    have argFacts (v : State) (ent : PathCall.Entry E (base + BitVec.ofNat 64 0x600)
        (base + BitVec.ofNat 64 0x7d4) s w v) :
        Library.C.strtodSays.Finds base own [] E v (input (text xs)) ∧
        (v.regs.FPCR = 0#64 → contract.Owes 16384 E v) := by
      have pos : arg 64 v 0 = record.place.address s + 2#64 :=
        (ent.regs.regs 0 (by decide) (by decide)).trans addr
      have area : Library.Area 16384 v (arg 64 v 0) (text xs) := by
        rw [pos]
        exact src.area ent
      have finds := found area rfl (firstZero _ has).2
        ((ent.regs.regs 1 (by decide) (by decide)).trans null) base own E
      refine ⟨finds, fun fp => ⟨owes f area finds fp ?_, trivial⟩⟩
      intro q ha memQ
      have whole := (starts q).mpr memQ
      rcases ha with onStack | onText
      · exact away rfl _ stackArea q (Library.lent_in spW ((Library.lent_stack ent q).mp onStack)) whole
      · rw [pos] at onText
        have recArea : (⟨false, record.place.address s, xs.length⟩ : Area) ∈ header.allAreas base s hid 16400 m :=
          List.Mem.tail _ (List.Mem.head _)
        exact away rfl _ recArea q (inc q onText) whole
    refine RestFp.call (k := 0) (distance := 0x600) (target := base + BitVec.ofNat 64 0x600)
      (c := contract) (signs := false) (own := own) (room := 16384) loaded safeVec good det
      (fun v came due pay => (assumed .call 0x7d4 (List.mem_singleton.mpr rfl) [] v came due pay nofun).1)
      ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old.row, old.resume, old.stack, old.below, old.level⟩
      (fun v ent _ fp => (argFacts v ent).2 fp)
      (Assumption.still (a := strtod) (value := exactly (Library.C.strtodAnswer f)) (args := []) (result := some 64)
        (signs := false) (library := true) (outside := .quiet) (allocates := false) (base := base) (own := own) (h := [])) ?_
    intro v t after ent _ gives _ _ behind saved
    rw [resume base]
    obtain ⟨out, eq, _, result, _⟩ := gives.1.2 E (input (text xs)) (argFacts v ent).1
    change out = Library.C.strtodAnswer f _ (input (text xs)) at eq
    subst out
    have changes : ∀ q, contract.Changes v q → own.whole q :=
      onlyOwn (f := f) (base := base) (v := v) starts
    have outside : ∀ q, contract.Changes v q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q :=
      fun q ch onFrame => away rfl _ stackArea q (Library.frame_stack (room := 16384) onFrame) (changes q ch)
    have smallStack := Library.StackGiven.small stack
    have back29 := behind.slot spW smallStack outside (by decide) slot29
    have back30 := behind.slot spW smallStack outside (by decide) slot30
    refine finish (base := base) (f := f) (m := m) l good det low link stack (List.mem_append_left _ stackArea)
      after (IsaWitness.Std.Simd.bank t) (behind.sp.trans spW) back29 back30 ?_ ?_ (frame.trans saved) ?_
    · exact fun j hj ge e29 e30 => (behind.saved j hj ge e30).trans (keepW j hj ge e29 e30)
    · intro q no noS
      exact (behind.same q (fun ch => no (changes q ch)) fun h => noS (Library.lent_in spW h)).trans (far q noS)
    · rw [IsaWitness.Release.Export.FpValue.bank_low, number, ite_eq_right short]
      exact result

#print axioms works
end CertiFFI.Card.Tests.RecordNumber
end
