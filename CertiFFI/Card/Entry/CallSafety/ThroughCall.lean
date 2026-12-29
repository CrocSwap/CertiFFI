/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ThroughRules
public import CertiFFI.Card.Entry.CallSafety.NowAssumed
public import CertiFFI.Card.Entry.CallSafety.MemoryCallRows

/-! The call through a pointer in the words of `Now` and `Saves`, for a caller that knows what each of its structs and arrays holds: the counterpart of NowAssumed.lean. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Through
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {E : Env} {target pc : BitVec 64} {s v : State} {out : StateSnap}
theorem pc_succ (base : BitVec 64) (t : Listing.Text) (i : Nat) : Layout.pc base t i + 4#64 = Layout.pc base t (i + 1) := by
  unfold Layout.pc
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

/-! ## What the called function gets -/
theorem Came.argAt (e : Came E target pc s out v) {r : Nat} (ne : r ≠ 30) (bits : Nat) : Claim.arg bits v r = Claim.reg bits out.g r := by
  by_cases h : r < 31
  · have same := e.reg r h ne
    unfold Claim.arg Claim.reg
    rw [dif_pos h, dif_pos h, same]
  · simp only [Claim.arg, Claim.reg, dif_neg h]
theorem Came.handed (e : Came E target pc s out v) {r : Nat} (small : r < 31) (ne : r ≠ 30) {p : BitVec 64} (reg_ : out.g[r] = p) :
    (Place.reg r).address v = p := by
  refine (e.argAt ne 64).trans (Eq.trans ?_ reg_)
  simp [Claim.reg, small]
/-- The bytes that the caller lends below its own frame. -/
theorem Came.lend {N F m : Nat} {fs : List Code} {next : BitVec 64} (e : Came E target pc s out v) (given : StackGiven N E s)
    (fit : F + m ≤ N) (whole : F % 16 = 0) (part : m % 16 = 0) (all : N % 16 = 0) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) :
    StackGiven m (only E fs next) v := by
  have at_v : v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 F := e.sp.trans sp
  have room := given.room
  have low := given.low
  have aligned := given.aligned
  have start : below v m = below s N + BitVec.ofNat 64 (16 * ((N - F - m) / 16)) := by
    rw [below, below, at_v]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have sum : v.regs.SP_EL0.toNat = s.regs.SP_EL0.toNat - F := by
    rw [at_v, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [start]
  exact Claim.only_budget ((given.bytes.slice _ m (by omega)).carry e.walk)

/-- A struct that the called function only reads. It may lie anywhere inside an object of the caller, an element of an array too. -/
theorem Came.reads {fs : List Code} {next : BitVec 64} (e : Came E target pc s out v) {r size align : Nat} {parts : List Part} {x : Contents parts} {p : BitVec 64} {o : Obj}
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = p) (some : p ≠ 0) (low : p.toNat + size ≤ 2^55) (aligned : p.toNat % align = 0)
    (normal : Access.Normal s p size) (there : ∀ j < size, (out.V (p + BitVec.ofNat 64 j)).isSome)
    (fit : ∀ q ∈ parts, q.offset + q.size * q.count ≤ size) (holds : Claim.Memory.Holds out.V p parts x) (valid : Valid parts x)
    (inside : ∀ q, bytes p size q → bytes o.area.start o.area.size q) :
    Hand (only E fs next) v ⟨.reg r, size, align, parts, .read, false, false⟩ x o := by
  have at_ : (Place.reg r).address v = p := e.handed small ne reg_
  have same (j : Nat) (hj : j < size) : Claim.memory v (p + BitVec.ofNat 64 j) = out.V (p + BitVec.ofNat 64 j) := e.mem _ (Joint.plain low hj)
  constructor
  · show BlockGiven _ _ _ _
    refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_, valid⟩, fun w => absurd rfl w⟩
    · show (Place.reg r).address v ≠ 0; rw [at_]; exact some
    · show ((Place.reg r).address v).toNat + size ≤ 2^55; rw [at_]; exact low
    · show ((Place.reg r).address v).toNat % align = 0; rw [at_]; exact aligned
    · show Access.ReadGrant v ((Place.reg r).address v) size; rw [at_]
      exact ⟨⟨normal.low, fun j hj => e.walk.normal (normal.normal j hj)⟩, fun j hj => by
        have h := there j hj
        rw [← same j hj] at h
        exact h⟩
    · show Claim.Memory.Holds (Claim.memory v) ((Place.reg r).address v) parts x; rw [at_]
      exact Claim.Memory.Holds.carry (size := size) same parts x fit holds
  · refine ⟨fun wr => absurd (show Use.read.writes = true from wr) (by decide), fun q h => inside q ?_⟩
    have h : bytes ((Place.reg r).address v) size q := h
    rwa [at_] at h

/-! ## The call -/
/-- `Now.assumed` for a call through a pointer. Several structs of the called function may lie in one object of the caller if it only reads them all. -/
theorem Now.through {callerBlocks : List Block} {callerArrays : List ArrayArg}
    {b : Target} {m : b.Model} {E : Env} {s : State} {T : List Area} {N : Nat} {os : List Obj}
    {plan : AccessPlan} {base load : BitVec 64} {t : Listing.Text} {width : Nat → Nat}
    {i K : Nat} {rn : BitVec 5} {out : StateSnap} {fr : Slots}
    {scope : BitVec 64 → Prop} {targets : List (BitVec 64)} {fs : List Code}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (sound : b.sound callerBlocks callerArrays = true) (assume : b.Holds m load E s fs) (some : b.pointer.address s ≠ 0#64)
    (named : b.pointer.address s ∈ targets)
    (listed : Layout.pc base t i ∈ b.sites.map fun d => load + BitVec.ofNat 64 d)
    (hcode : E.code (Layout.pc base t i) (Branch.BLR.encode ⟨rn⟩))
    (hi : i + 1 < t.count) (hrn : rn.toNat < 31)
    (hreg : out.g[rn.toNat] = b.pointer.address s)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : b.room ≤ K ∧ K < N ∧ K % 16 = 0 ∧ N % 16 = 0 ∧ b.room % 16 = 0)
    (xs : Ins b.blocks) (ys : Rows b.arrays)
    (numbers : ∀ v, Came E (b.pointer.address s) (Layout.pc base t i) s out v →
      (∀ w ∈ b.inputs, w.ok v.regs.gpr) ∧ b.allowed v xs ys ∧
      Supply E v b.arrays ys ∧ arrayAreas v b.arrays ys = [])
    (ms : List Nat) (once : ms.Nodup ∨ (b.blocks.all fun c => !c.use.writes) = true)
    (given : ∀ v, Came E (b.pointer.address s) (Layout.pc base t i) s out v →
      Passed (only E [] 0) v os b.blocks xs ms)
    (here : Reached plan E scope targets s (Layout.pc base t i) out) :
    ∃ v w, Came E (b.pointer.address s) (Layout.pc base t i) s out v ∧
      Left b m v out w xs ys ∧
      Reached plan E scope targets s (Layout.pc base t i + 4#64) w ∧
      Behind s T N fr os ms b.blocks w ∧ b.Used m load E s := by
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
  have spv (v : State) (enter : Came E (b.pointer.address s) (Layout.pc base t i) s out v) :
      v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) :=
    enter.sp.trans spF
  have only_blocks (v : State) (enter : Came E (b.pointer.address s) (Layout.pc base t i) s out v) :
      PathCall.calleeAreas b.blocks b.arrays b.room v xs ys =
        ⟨true, below v b.room, b.room⟩ :: Memory.areas v b.blocks xs := by
    rw [PathCall.calleeAreas, (numbers v enter).2.2.2, List.append_nil]
  have all (v : State) (enter : Came E (b.pointer.address s) (Layout.pc base t i) s out v) :
      ∀ j (hj : j < ((⟨true, below v b.room, b.room⟩ : Area) :: Memory.areas v b.blocks xs).length),
        ∃ ho : PathCall.ownerAll (fun j => ms.getD j 0) j < ((⟨true, below s N, N⟩ : Area) :: os.map Obj.area).length,
          PathCall.Within ((⟨true, below v b.room, b.room⟩ : Area) :: Memory.areas v b.blocks xs)[j]
            ((⟨true, below s N, N⟩ : Area) :: os.map Obj.area)[PathCall.ownerAll (fun j => ms.getD j 0) j] := by
    intro j hj
    cases j with
    | zero => exact ⟨Nat.succ_pos _, fun _ => rfl, fun q h => Joint.lent_inside room (by omega) (spv v enter) h⟩
    | succ j =>
      obtain ⟨ho, within⟩ := (given v enter).owned j (Nat.lt_of_succ_lt_succ hj)
      exact ⟨Nat.succ_lt_succ ho, within⟩
  have supplied (v : State) (benter : Came E (b.pointer.address s) (Layout.pc base t i) s out v) :
      PathCall.Supplied b.blocks b.arrays b.inputs [] b.allowed (fun _ _ _ => b.room) E v xs ys := by
    have enter := benter
    obtain ⟨regs, may, rows, _⟩ := numbers v enter
    have lent := enter.lend (fs := []) (next := 0) room (m := b.room) (F := N - K) (by omega) (by omega) z5 z4 spF
    refine ⟨regs, (given v enter).all.whole, rows, may,
      fun _ => ⟨⟨⟨lent.bytes.alignBot, lent.bytes.alignBits, lent.bytes.normal, lent.bytes.w16, lent.bytes.low, lent.bytes.inW⟩,
        lent.bytes.byte⟩, lent.room, lent.low, lent.aligned⟩, ?_⟩
    rw [only_blocks v enter]
    refine PathCall.calleeApart (PathCall.ownerAll fun j => ms.getD j 0) now.apart (all v enter) fun x y hx hy lt same => ?_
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
        rcases once with once | once
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, Option.getD_some] at same
          exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ lt))
        · have quiet (z : Nat) (hz : z < (Memory.areas v b.blocks xs).length) : (Memory.areas v b.blocks xs)[z].written = false := by
            obtain ⟨blk, mem, e⟩ := areas_written (ms := ms) hz (by rw [← (given v enter).length]; exact hz)
            rw [e]
            exact Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp once _ (List.of_mem_zip mem).1)
          exact Or.inl ⟨quiet x (by rw [(given v enter).length]; exact hx), quiet y (by rw [(given v enter).length]; exact hy)⟩
  have hbudget : ByteBudget E s (out.sp - BitVec.ofNat 64 b.room) b.room := by
    have hslice := room.bytes.slice ((K - b.room) / 16) b.room (by omega)
    have heq : below s N + BitVec.ofNat 64 (16 * ((K - b.room) / 16)) = out.sp - BitVec.ofNat 64 b.room := by
      rw [sp, below]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rwa [heq] at hslice
  have hbelow : out.sp.toNat < s.regs.SP_EL0.toNat := by
    rw [spF]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hlevel : out.sp.toNat % 16 = 0 := by
    rw [spF]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hal := room.aligned
    omega
  have site : Site E targets s (Layout.pc base t i) (b.pointer.address s) rn b.room out :=
    ⟨hcode, hrn, hreg, named, ⟨t.words (i + 1), pc_succ base t i ▸ caller.code (i + 1) hi⟩,
      hbudget, hbelow, hlevel⟩
  obtain ⟨v, w, benter, left, there, used⟩ :=
    Reached.through sound good det assume some listed site xs ys supplied here
  have enter := benter
  have others := left.others
  rw [only_blocks v enter] at others
  refine ⟨v, w, enter, left, there, ⟨fun p hp => ?_, fun m o found quiet => ?_, fun os' same holds => ?_⟩, used⟩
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
      have hk : k < b.room := hk
      rw [below, below, spv v enter] at e
      have n := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at n
      omega
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨ho, within⟩ := (given v enter).owned m hm
      exact PathCall.apart_bytes now.apart (i := 0) (j := ms.getD m 0 + 1) (Nat.succ_pos _) (Nat.succ_lt_succ ho)
        (Nat.succ_ne_zero _).symm (Or.inl rfl) mine (within.2 _ near)
  · obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp found
    subst e
    refine (os[m]).carry (V := out.V) (fun j hj => others _ fun c mem wr near => ?_)
      (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
    have mine : bytes ((os.map Obj.area)[m]'(by simpa using hm)).start
        ((os.map Obj.area)[m]'(by simpa using hm)).size ((os[m]).area.start + BitVec.ofNat 64 j) :=
      ⟨j, by simpa using hj, by simp⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact PathCall.apart_bytes now.apart (i := 0) (j := m + 1) (Nat.succ_pos _) (Nat.succ_lt_succ (by simpa using hm))
        (Nat.succ_ne_zero _).symm (Or.inl rfl) (Joint.lent_inside room (by omega) (spv v enter) near) mine
    · obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem mem
      obtain ⟨ho, within⟩ := (given v enter).owned j' hj'
      by_cases own : ms.getD j' 0 = m
      · obtain ⟨blk, mem, e⟩ := areas_written (ms := ms) hj' (by rw [← (given v enter).length]; exact hj')
        have h := List.all_eq_true.mp quiet _ mem
        rw [e] at wr
        simp only [own, wr, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
        exact absurd h (by decide)
      · exact PathCall.apart_bytes now.apart (i := ms.getD j' 0 + 1) (j := m + 1) (Nat.succ_lt_succ ho)
          (Nat.succ_lt_succ (by simpa using hm)) (fun e => own (Nat.succ.inj e))
          (Or.inl (within.1 wr)) (within.2 _ near) mine
  · refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, ?_⟩
    · rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      · exact holds o ho
    · refine Joint.outside now.rest others fun c mem wr q h => ?_
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨ho, within⟩ := all v enter m hm
      exact ⟨_, List.getElem_mem ho, within.1 wr, within.2 q h⟩


end CertiFFI.Card.Entry.CallSafety.Claim.Through
end
