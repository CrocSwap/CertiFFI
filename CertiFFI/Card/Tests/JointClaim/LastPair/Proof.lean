/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Tests.JointClaim.LastPair.Goal
import CertiFFI.Card.Tests.JointClaim.LastPair.Paths
import CertiFFI.Card.Tests.JointClaim.LastPair.SizePaths

noncomputable section
namespace CertiFFI.Card.Tests.LastPair
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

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

open Steps.last_pair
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
    ∃ fl, (path1.after4 img t).fl = some fl ∧ condHolds 9 fl = decide (n < 4) := by
  refine ⟨_, rfl, ?_⟩
  change condHolds 9#4 (FlagValue.arithmetic true t.g[0] (3#64)) = _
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
    site (image base) 3 + 4#64 = site (image base) 4 := by
  simp [Layout.pc, BitVec.add_assoc]

theorem dest (base : BitVec 64) :
    Table.destination (site (image base) 3) (67108857#26) =
      Size.Steps.record_size.site (Size.image base) 0 := by
  simp only [Table.destination, site, Size.Steps.record_size.site,
    image, Size.image, Layout.pc, BitVec.add_assoc]
  exact congrArg (base + ·) (by decide +kernel)

theorem endAddress (p : BitVec 64) {n : Nat} (h : 2 ≤ n) :
    p + BitVec.ofNat 64 n + BitVec.ofInt 64 (-2) = p + BitVec.ofNat 64 (n-2) := by
  rw [BitVec.add_assoc]
  apply congrArg (p + ·)
  conv => lhs; lhs; arg 2; rw [← Nat.sub_add_cancel h]
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 2 + BitVec.ofInt 64 (-2) = 0#64 by decide,
    BitVec.add_zero]

theorem pointer (s : State) : s.regs.gpr[0] = record.place.address s := by
  change _ = arg 64 s 0
  simp [arg, reg]

theorem works (base : BitVec 64) : WorksJoint header () base (fun _ _ => True)
    (fun _ _ => 16) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  obtain ⟨l, known⟩ := loaded
  obtain ⟨_, _, _, giv, _, lent, sep, _⟩ := prem
  have data : CodedGiven record s m.coded.1 := giv.2.2.2.2.2.2.2.1.1
  let xs := m.coded.1
  obtain ⟨minLen, len⟩ := complete_length (xs := xs) data.complete
  have bound : xs.length < 65536 := len ▸ number_lt xs 0
  let img := image base
  let child := Size.image base
  let P := InAreas (header.allAreas base s hid 16 m ++ header.errnoArea own)
  have incl : ∀ q, Claim.bytes (record.place.address s) xs.length q → P q :=
    fun _ h => ⟨⟨false, record.place.address s, xs.length⟩, List.Mem.tail _ (List.Mem.head _), h⟩
  have stack : StackGiven (16 + 0) E s := lent (show (16 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have stackArea : (⟨true, below s 16, 16⟩ : Area) ∈ header.allAreas base s hid 16 m := List.mem_cons_self ..
  have wide : ∀ {p : BitVec 64} {n a : Nat}, SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      SpanAt P p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.mem_append_left _ stackArea, h.covers i hi⟩⟩
  intro n ours all low link
  -- Save the frame and copy the record pointer to x1.
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc0 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc0
  obtain ⟨u, run0, at0, snap0, log0⟩ :=
    path0.body (img := img) l good det s P (initial s) (wide acc0.1)
      (FrameSlots.aligned grant 1 (by decide) sp0) acc0.2 s start (startSnap s)
  let a := path0.out img (initial s)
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
  have far := Library.outside_frame (room := 0) mem
  have apart : Versions.Apart (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 (record.place.address s) xs.length := by
    change ApartAll [] [⟨true, below s 16, 16⟩, ⟨false, record.place.address s, xs.length⟩] at sep
    rcases sep 0 1 (by simp) (by simp) (by decide) with h | h | h
    · cases h.1
    · exact h
    · simp at h
  have same : ∀ q, Claim.bytes (record.place.address s) xs.length q → a.V q = memory s q := by
    rintro _ ⟨i, hi, rfl⟩
    exact mem.keep apart i hi
  -- BL to record_size, including the signed displacement at any base.
  change Steps.last_pair.Loaded img plan E at l
  change Size.Steps.record_size.Loaded child plan E at known
  have row : Return.CallRow plan E (site img 3) (Size.Steps.record_size.site child 0) :=
    Return.CallRow.ofListing good (l.valid 3 (by decide)) (imm := 67108857#26) rfl
      (l.code 3 (by decide)) (l.planAt 3 (by decide)) (by decide +kernel) (dest base)
      ⟨_, known.code 0 (by decide)⟩
  obtain ⟨v, entered⟩ := Return.enter (scope := P) good det row
    (show Return.Prefix E 3 (site img 3) s a u from ⟨run0.toSysRun, at0, snap0⟩)
  let b := Return.link (site img 3) a
  have regsB : ∀ j (hj : j < 31), j ≠ 30 → b.g[j] = a.g[j] :=
    fun j hj ne => Return.link_arg _ _ ⟨j,hj⟩ ne
  have ptr : baseOf b.g b.sp 0 = record.place.address s :=
    (regsB 0 (by decide) (by decide)).trans ((regsA 0 (by decide) (by decide) (by decide)).trans (pointer s))
  have first := readPair data incl same 0 minLen
  rw [← ptr] at first
  let d := BitVec.ofNat 16 (number16 xs 0)
  obtain ⟨w, run1, at1, snap1, log1⟩ :=
    Size.Steps.record_size.path0.body (img := child) known good det s P b d
      first.1 first.2 v entered.cursor entered.snap
  let c := Size.Steps.record_size.path0.out child b d
  have regsC : ∀ j (hj : j < 31), j ≠ 0 → c.g[j] = b.g[j] := by
    intro j hj ne
    change (b.g.setIfInBounds 0 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have x0 : c.g[0] = BitVec.ofNat 64 xs.length := by
    change (b.g.setIfInBounds 0 _)[0] = _
    rw [Vector.getElem_setIfInBounds_self, ← len]
    exact unpack _ (number_lt xs 0)
  have lr : c.g[30] = site img 4 := (regsC 30 (by decide) (by decide)).trans
    ((Return.link_lr _ _).trans (plusFour base))
  obtain ⟨z, run2, at2, snap2, log2⟩ := Return.internal (scope := P) good det
    (Layout.checkedRet known (i := 1) (by decide +kernel)) ⟨_, l.code 4 (by decide)⟩ at1 snap1 lr
  have prefixRun := ((run0.append entered.run).append run1).append run2
  have log := ((log0.append entered.log).append log1).append log2
  have sp4 : c.sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 :=
    spA.trans (BitVec.add_zero _).symm
  have acc := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp4
  have aligned := FrameSlots.aligned grant 0 (by decide) sp4
  have restore := FrameSlots.readPair grant (by decide) sp4 slot29 slot30
  have spEnd : c.sp + BitVec.ofInt 64 16 = s.regs.SP_EL0 :=
    (FrameSlots.move sp4 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  have cmp := guard img c xs.length x0 bound

  have keepC (j : Nat) (hj : j < 31) (ge : 18 ≤ j) (e29 : j ≠ 29) (e30 : j ≠ 30) :
      c.g[j] = s.regs.gpr[j] :=
    (regsC j hj (by omega)).trans ((regsB j hj e30).trans (regsA j hj e29 (by omega)))
  -- Both branches restore the saved registers and leave the same memory.
  suffices paths : ∃ (k : Nat) (pc : BitVec 64) (out : StateSnap),
      RecordedContractN plan E P k (site img 4) pc (atSnap s c) (atSnap s out) ∧
      Return.RetRow plan E pc ∧ out.sp = s.regs.SP_EL0 ∧ out.V = a.V ∧
      (∀ j (hj : j < 31), 18 ≤ j → out.g[j] = s.regs.gpr[j]) ∧ out.g[0] = last xs by
    obtain ⟨k, pc, out, body, ret, sp, viewEnd, preserved, ans⟩ := paths
    obtain ⟨y, moved, here, snap, recBody⟩ := body z at2 snap2
    have back := (preserved 30 (by decide) (by decide)).trans link
    obtain ⟨_, placed⟩ := ret.placed
    obtain ⟨t, step, stop, finalSnap, recRet⟩ := Recorded.stepReturn (P := P) (v := out)
      good det ret.code (by rwa [back]) back here snap placed
    refine ⟨_, t, (prefixRun.append moved).append step, (log.append recBody).append recRet,
      stop, nofun, _, rfl, nofun, out.g, out.V, rfl,
      ⟨finalSnap.1, finalSnap.2.1, finalSnap.2.2.1.trans sp, trivial, finalSnap.2.2.2.2⟩,
      fun j hj ge _ => preserved j hj ge, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_,
      trivial, trivial, trivial, trivial, trivial, trivial⟩
    · show reg 64 out.g 0 = last xs
      simpa [reg] using ans
    · rw [viewEnd]
      exact fun q none => far q fun h => none _ (List.mem_append_left _ stackArea) rfl h
  let fp := s.regs.gpr[29]
  let ra := s.regs.gpr[30]
  by_cases short : xs.length < 4
  · rw [decide_eq_true short] at cmp
    refine ⟨4, site img 12, path1.out img c fp ra,
      path1.body (img := img) l good det s P c fp ra cmp (wide acc.1) aligned restore,
      Layout.checkedRet l (i := 12) (by decide +kernel), spEnd, rfl, ?_, ?_⟩
    · intro j hj ge
      change (((c.g.setIfInBounds 31 _).setIfInBounds 0 _).setIfInBounds 29 fp |>.setIfInBounds 30 ra)[j] = _
      rw [noWrite31]
      by_cases e30 : j = 30
      · subst j; simp [ra]
      by_cases e29 : j = 29
      · subst j; simp [fp]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      exact keepC j hj ge e29 e30
    · simp only [path1.out, path1.after11, path1.after10, Transfer.zeroX, last, ite_eq_left short]
      simp
  · rw [decide_eq_false short] at cmp
    have input : c.g[1] = record.place.address s :=
      (regsC 1 (by decide) (by decide)).trans ((regsB 1 (by decide) (by decide)).trans x1)
    have regs5 : (path2.after5 img c).g = c.g := noWrite31 _ _
    have sum : (path2.after6 img c).g[0] =
        record.place.address s + BitVec.ofNat 64 xs.length := by
      unfold path2.after6
      simp only [regs5, Vector.getElem_setIfInBounds_self]
      refine (Scalar.addLslX c.g 0 1 0 0 (by decide) (by decide)).trans ?_
      change c.g[1] + (c.g[0] <<< (0 : Nat)) = _
      rw [BitVec.shiftLeft_zero, input, x0]
    have addr : baseOf (path2.after7 img c fp ra).g (path2.after7 img c fp ra).sp 0 +
        BitVec.ofInt 64 (-2) = record.place.address s + BitVec.ofNat 64 (xs.length-2) := by
      change (((path2.after6 img c).g.setIfInBounds 29 fp).setIfInBounds 30 ra)[0] + _ = _
      rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide),
        sum, endAddress _ minLen]
    have tail := readPair (xs := xs) data incl same (xs.length-2) (by omega)
    rw [← addr] at tail
    let result16 := BitVec.ofNat 16 (number16 xs (xs.length-2))
    refine ⟨5, site img 9, path2.out img c fp ra result16,
      path2.body (img := img) l good det s P c fp ra result16 cmp (wide acc.1) aligned restore tail.1 tail.2,
      Layout.checkedRet l (i := 9) (by decide +kernel), spEnd, rfl, ?_, ?_⟩
    · intro j hj ge
      simp only [path2.out, path2.after8, path2.after7, path2.after6, regs5]
      by_cases e30 : j = 30
      · subst j; simp [ra]
      by_cases e29 : j = 29
      · subst j; simp [fp]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      exact keepC j hj ge e29 e30
    · simp only [path2.out, path2.after8, Vector.getElem_setIfInBounds_self, last, ite_eq_right short]
      exact unpack _ (number_lt _ _)

#print axioms works
end CertiFFI.Card.Tests.LastPair
end
