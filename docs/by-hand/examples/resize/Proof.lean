/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.resize.End
/-! The four ways: no call, alloc, renew, release; and the function as a whole. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace OpenDoor.resize
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Way Home)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open Steps.resize
open IsaWitness.Release.Export.Entry.CallSafety
set_option maxHeartbeats 1500000
variable {E : Env} {plan : AccessPlan} {base : BitVec 64} {s t u v : State} {m : header.Held} {own : Own} {img : Image} {w z : StateSnap} {h : History} {p : BitVec 64}

variable {k : Nat} {d y : State}
abbrev one (k : Nat) (v t : State) : History := [⟨k, v, t, .none⟩]

/-! ## Registers at the three calls -/
theorem allocRegs (img : Image) (s : State) (m : header.Held) :
    (atAlloc img s m).g[0] = pool.base s ∧ (atAlloc img s m).g[1] = size s ∧ (atAlloc img s m).g[2] = slot m 0 := by
  obtain ⟨x0, _, x2, _⟩ := entry_regs img s m
  have e23 : (path0.after23 img (initial s) (old m)).g = (entry img s m).g.setIfInBounds 1 (size s) :=
    congrArg ((entry img s m).g.setIfInBounds 1 ·) ((Transfer.copyX (entry img s m).g 2 1 (by decide)).trans x2)
  have e24 : (atAlloc img s m).g = (path0.after23 img (initial s) (old m)).g.setIfInBounds 2 (slot m 0) :=
    congrArg ((path0.after23 img (initial s) (old m)).g.setIfInBounds 2 ·) (Transfer.loadX _)
  rw [e24, e23]
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, x0, true_and]
theorem renewRegs (img : Image) (s : State) (m : header.Held) :
    (atRenew img s m).g[0] = pool.base s ∧ (atRenew img s m).g[1] = old m ∧ (atRenew img s m).g[2] = size s ∧ (atRenew img s m).g[3] = slot m 1 := by
  obtain ⟨x0, x1, x2, _⟩ := entry_regs img s m
  have e : (atRenew img s m).g = (entry img s m).g.setIfInBounds 3 (slot m 1) :=
    congrArg ((entry img s m).g.setIfInBounds 3 ·) (Transfer.loadX _)
  rw [e]
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, x0, x1, x2, true_and]
theorem giveRegs (img : Image) (s : State) (m : header.Held) :
    (atGive img s m).g[0] = pool.base s ∧ (atGive img s m).g[1] = old m ∧ (atGive img s m).g[2] = slot m 2 := by
  obtain ⟨x0, x1, _, _⟩ := entry_regs img s m
  have e : (atGive img s m).g = (entry img s m).g.setIfInBounds 2 (slot m 2) :=
    congrArg ((entry img s m).g.setIfInBounds 2 ·) (Transfer.loadX _)
  rw [e]
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, x0, x1, true_and]

theorem blrSite {target : BitVec 64} {i : Nat} {rn : BitVec 5}
    (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (sp : w.sp = frameBase s)
    (op : Steps.resize.listing.words i = Branch.BLR.encode ⟨rn⟩) (hrn : rn.toNat < 31)
    (fit : i + 1 < Steps.resize.listing.count) (reg : w.g[rn.toNat] = target) :
    Through.Site E [target] s (site img i) target rn 64 w := by
  have room : 96 ≤ s.regs.SP_EL0.toNat := a.stack.room
  have aligned := a.stack.aligned
  refine ⟨op ▸ l.code i (by omega), hrn, reg, List.mem_singleton_self _, l.resume fit, ?_, ?_, ?_⟩
  · have g := a.stack.bytes.slice 0 64 (by decide)
    have e : below s (32 + 64) + BitVec.ofNat 64 (16 * 0) = w.sp - BitVec.ofNat 64 64 := by
      rw [sp]
      unfold below frameBase
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rwa [e] at g
  · rw [sp]
    simp only [frameBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [sp]
    simp only [frameBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
theorem siteAlloc (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) :
    Through.Site E [alloc.entry.start base s] s (site img 25) (alloc.entry.start base s) 2 64 (atAlloc img s m) :=
  blrSite a l (laterAlloc own img s m).sp rfl (by decide) (by decide) ((allocRegs img s m).2.2.trans (a.slotEq0 base).symm)
theorem siteRenew (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) :
    Through.Site E [renew.entry.start base s] s (site img 15) (renew.entry.start base s) 3 64 (atRenew img s m) :=
  blrSite a l (laterRenew own img s m).sp rfl (by decide) (by decide) ((renewRegs img s m).2.2.2.trans (a.slotEq1 base).symm)
theorem siteGive (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) :
    Through.Site E [release.entry.start base s] s (site img 10) (release.entry.start base s) 2 64 (atGive img s m) :=
  blrSite a l (laterGive own img s m).sp rfl (by decide) (by decide) ((giveRegs img s m).2.2.trans (a.slotEq2 base).symm)
theorem cameAlloc (e : Through.Came E (alloc.entry.start base s) (site img 25) s (atAlloc img s m) v) : arg 64 v 0 = pool.base s ∧ arg 64 v 1 = size s := by
  rw [arg_of v 0 (by decide), arg_of v 1 (by decide), e.reg 0 (by decide) (by decide), e.reg 1 (by decide) (by decide)]
  exact ⟨(allocRegs img s m).1, (allocRegs img s m).2.1⟩
theorem cameRenew (e : Through.Came E (renew.entry.start base s) (site img 15) s (atRenew img s m) v) : arg 64 v 0 = pool.base s ∧ arg 64 v 1 = old m ∧ arg 64 v 2 = size s := by
  rw [arg_of v 0 (by decide), arg_of v 1 (by decide), arg_of v 2 (by decide), e.reg 0 (by decide) (by decide), e.reg 1 (by decide) (by decide), e.reg 2 (by decide) (by decide)]
  exact ⟨(renewRegs img s m).1, (renewRegs img s m).2.1, (renewRegs img s m).2.2.1⟩
theorem cameGive (e : Through.Came E (release.entry.start base s) (site img 10) s (atGive img s m) v) : arg 64 v 0 = pool.base s ∧ arg 64 v 1 = old m := by
  rw [arg_of v 0 (by decide), arg_of v 1 (by decide), e.reg 0 (by decide) (by decide), e.reg 1 (by decide) (by decide)]
  exact ⟨(giveRegs img s m).1, (giveRegs img s m).2.1⟩
theorem at_give (base : BitVec 64) : site (image base) 10 = base + BitVec.ofNat 64 0x448 := by
  show Layout.pc (base + 0x420#64) _ 10 = _
  rw [SignedCall.pc_shift]; rfl
theorem at_renew (base : BitVec 64) : site (image base) 15 = base + BitVec.ofNat 64 0x45c := by
  show Layout.pc (base + 0x420#64) _ 15 = _
  rw [SignedCall.pc_shift]; rfl
theorem at_alloc (base : BitVec 64) : site (image base) 25 = base + BitVec.ofNat 64 0x484 := by
  show Layout.pc (base + 0x420#64) _ 25 = _
  rw [SignedCall.pc_shift]; rfl
theorem nextPC (img : Image) (i : Nat) : site img i + 4#64 = site img (i+1) := by
  unfold site Layout.pc
  rw [BitVec.add_assoc, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]

/-! ## What the statement asks -/
theorem valAsk {x : header.Seen} (e : x.replies = []) (some : ¬ (x.x 2 = 0#64 ∧ old m = 0#64)) : value x m = request x m := by
  unfold value; rw [ite_eq_right some, e]
theorem valNone {x : header.Seen} (z : x.x 2 = 0#64) (none : old m = 0#64) : value x m = okEnd m 0#64 0#64 [] := by
  unfold value; rw [ite_eq_left ⟨z, none⟩]
theorem valGone {x : header.Seen} {r : Reply} (e : x.replies = [r]) (z : x.x 2 = 0#64) (some : old m ≠ 0#64) : value x m = okEnd m 0#64 0#64 [] := by
  unfold value; rw [ite_eq_right (fun e => some e.2), e]; simp only [z, ite_true]
theorem valFail {x : header.Seen} {r : Reply} (e : x.replies = [r]) (nz : x.x 2 ≠ 0#64) (null : r.x0 = 0#64) : value x m = failEnd m := by
  unfold value; rw [ite_eq_right (fun e => nz e.1), e]; simp only [null, ite_true, ite_eq_right nz]
theorem valNew {x : header.Seen} {r : Reply} (e : x.replies = [r]) (nz : x.x 2 ≠ 0#64) (got : r.x0 ≠ 0#64) :
    value x m = okEnd m r.x0 (x.x 2) [⟨r.x0, kept m (x.x 2)⟩] := by
  unfold value; rw [ite_eq_right (fun e => nz e.1), e]; simp only [ite_eq_right got, ite_eq_right nz]

theorem finds (base : BitVec 64) (own : Own) (h : History) (E : Env) (v : State) :
    takesOne.Finds base own h E v ⟨(), (), (), (), (), (), ()⟩ := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem followsAlloc (nz : size s ≠ 0#64) (none : old m = 0#64) (args : arg 64 v 0 = pool.base s ∧ arg 64 v 1 = size s) :
    header.Follows base own E (exactly value) s m (one 0 v t) := by
  refine ⟨trivial, fun _ => ⟨⟨0, by decide⟩, [some (pool.base s), some (size s)], ?_, rfl, rfl, ?_⟩⟩
  · refine ((valAsk rfl fun e => nz e.1).trans ?_).symm
    exact (ite_eq_right (c := size s = 0#64) nz).trans (ite_eq_left none)
  · intro i x hi
    change [some (pool.base s), some (size s)][i]? = some (some x) at hi
    match i with
    | 0 => cases hi; exact args.1
    | 1 => cases hi; exact args.2
    | _+2 => cases hi
theorem followsRenew (nz : size s ≠ 0#64) (some_ : old m ≠ 0#64) (args : arg 64 v 0 = pool.base s ∧ arg 64 v 1 = old m ∧ arg 64 v 2 = size s) :
    header.Follows base own E (exactly value) s m (one 1 v t) := by
  refine ⟨trivial, fun _ => ⟨⟨1, by decide⟩, [some (pool.base s), some (old m), some (size s)], ?_, rfl, rfl, ?_⟩⟩
  · refine ((valAsk rfl fun e => nz e.1).trans ?_).symm
    exact (ite_eq_right (c := size s = 0#64) nz).trans (ite_eq_right some_)
  · intro i x hi
    change [some (pool.base s), some (old m), some (size s)][i]? = some (some x) at hi
    match i with
    | 0 => cases hi; exact args.1
    | 1 => cases hi; exact args.2.1
    | 2 => cases hi; exact args.2.2
    | _+3 => cases hi
theorem followsGive (z : size s = 0#64) (some_ : old m ≠ 0#64) (arg1 : arg 64 v 1 = old m) :
    header.Follows base own E (exactly value) s m (one 2 v t) := by
  refine ⟨trivial, fun _ => ⟨⟨2, by decide⟩, ([(old m).toNat], (), ⟨(), (), (), (), (), (), ()⟩), ?_, rfl, ?_, rfl,
    _, finds base own [] E v, trivial, trivial, rfl, rfl, rfl⟩⟩
  · refine ((valAsk rfl fun e => some_ e.2).trans ?_).symm
    exact ite_eq_left (c := size s = 0#64) z
  · change [(old m).toNat] = [((Claim.reg 64 v.regs.gpr 1).extractLsb' 0 64).toNat]
    rw [word _ 1 (by decide), ← arg_of v 1 (by decide), arg1]

/-! ## The blocks -/
theorem keptLen (m : header.Held) (n : BitVec 64) : (kept m n).length = n.toNat := by
  simp only [kept, List.length_append, List.length_map, List.length_take, List.length_replicate]; omega
theorem keptAt {n : BitVec 64} {i : Nat} {b : BitVec 8} (e : (kept m n)[i]? = some (some b)) :
    i < n.toNat ∧ ∃ lt : i < (bytes_ m).length, (bytes_ m)[i] = b := by
  unfold kept at e
  rw [List.getElem?_append] at e
  split at e
  · rename_i lt
    simp only [List.length_map, List.length_take] at lt
    refine ⟨by omega, by omega, ?_⟩
    rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at e
    simpa using e
  · rw [List.getElem?_replicate] at e
    split at e <;> cases e
theorem tookAlloc (v t : State) : header.took (one 0 v t) = [] := rfl
theorem tookRenew (t : State) (x1 : arg 64 v 1 = old m) : header.took (one 1 v t) = if arg 64 t 0 = 0#64 then [] else gone m := by
  change (if arg 64 t 0 = 0#64 ∨ arg 64 v 1 = 0#64 then [] else [arg 64 v 1]) ++ [] = _
  rw [x1, List.append_nil]; unfold gone
  by_cases a : arg 64 t 0 = 0#64 <;> by_cases b : old m = 0#64 <;> simp [a, b]
theorem tookGive (t : State) (x1 : arg 64 v 1 = old m) : header.took (one 2 v t) = gone m := by
  change (if arg 64 v 1 = 0#64 then [] else [arg 64 v 1]) ++ [] = _
  rw [x1, List.append_nil]; rfl
theorem stillAll (e : header.took h = []) : header.still (block m) h = block m := by unfold Header.still; rw [e]; simp
theorem goneNone (e : header.took h = []) : header.gone (block m) h = [] := by unfold Header.gone; rw [e]; simp
theorem stillNone (e : header.took h = gone m) : header.still (block m) h = [] := by
  unfold Header.still block; rw [e]; unfold gone; split <;> simp
theorem goneAll (e : header.took h = gone m) : (header.gone (block m) h).map Prod.fst = gone m := by
  unfold Header.gone block; rw [e]; unfold gone; split <;> simp
theorem newsAlloc (x1 : arg 64 v 1 = size s) : header.news (one 0 v t) = if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0, (size s).toNat)] := by
  change (if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0, (arg 64 v 1).toNat)]) ++ [] = _
  rw [x1, List.append_nil]
theorem newsRenew (x2 : arg 64 v 2 = size s) : header.news (one 1 v t) = if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0, (size s).toNat)] := by
  change (if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0, (arg 64 v 2).toNat)]) ++ [] = _
  rw [x2, List.append_nil]
theorem newsGive (v t : State) : header.news (one 2 v t) = [] := rfl
/-- No new block. -/
theorem tellsOld {lost : List (BitVec 64)} (V : Bytes) (news : header.news h = []) (gone_ : (header.gone (block m) h).map Prod.fst = lost) :
    header.Tells (block m) h d V [] lost :=
  ⟨by rw [news]; exact .refl _, by rw [gone_], nofun⟩
/-- One new block, with as much of the old text as fits. -/
theorem tellsNew {n : BitVec 64} {V : Bytes} (news : header.news h = [(p, n.toNat)]) (took : header.took h = gone m) (use : Usable d p n.toNat)
    (same : ∀ i < n.toNat, ∀ lt : i < (bytes_ m).length, V (p + BitVec.ofNat 64 i) = some (bytes_ m)[i]) :
    header.Tells (block m) h d V [⟨p, kept m n⟩] (gone m) := by
  refine ⟨?_, by rw [goneAll took], ?_⟩
  · rw [news, List.map_singleton, keptLen]
  · intro f hf
    cases List.mem_singleton.mp hf
    refine ⟨by rw [keptLen]; exact use, fun i b e => ?_⟩
    obtain ⟨lt, lt', rfl⟩ := keptAt e
    exact same i lt lt'
/-- The new block at the end: usable, and with what stood in it after the call. -/
theorem live {r : BitVec 64} {n : Nat} (a : Facts E s own m) (L : Later own s z) (e : z.V = memory t) (use : Usable t p n)
    (inside : ∀ q, bytes p n q → own.whole q) (snap : atSnap t (pop s (put z)) d) :
    Usable d p n ∧ ∀ i < n, finalMem s (pop s (put z)) (p + BitVec.ofNat 64 i) = memory t (p + BitVec.ofNat 64 i) := by
  have same (i) (hi : i < n) : (pop s (put z)).V (p + BitVec.ofNat 64 i) = memory t (p + BitVec.ofNat 64 i) :=
    (putOff L fun b => a.boxAway _ b (inside _ ⟨i, hi, rfl⟩)).trans (congrFun e _)
  have low (i) (hi : i < n) := heap_low use.read.low hi
  refine ⟨Walks.usable snap.1 use fun i hi => ?_, fun i hi => (finalMem_untagged (low i hi)).trans (same i hi)⟩
  rw [show memory d _ = _ from snap.2.2.2.2 _ (low i hi), same i hi]
  exact use.read.present i hi

/-! ## The four ways -/
abbrev assumesAlloc (base : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) :=
  alloc.Holds () header.caller base own E s [code base] (calls base s own) (touch s m) 0
abbrev assumesRenew (base : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) :=
  renew.Holds () header.caller base own E s [code base] (calls base s own) (touch s m) 1
abbrev assumesGive (base : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) :=
  release.Holds user header.caller base own E s [code base] (calls base s own) (touch s m) 2
theorem Facts.hasAlloc (a : Facts E s own m) (base : BitVec 64) : alloc.entry.start base s ≠ 0#64 := (a.slotEq0 base).symm ▸ a.there 0
theorem Facts.hasRenew (a : Facts E s own m) (base : BitVec 64) : renew.entry.start base s ≠ 0#64 := (a.slotEq1 base).symm ▸ a.there 1
theorem Facts.hasGive (a : Facts E s own m) (base : BitVec 64) : release.entry.start base s ≠ 0#64 := (a.slotEq2 base).symm ▸ a.there 2
theorem pos (nz : size s ≠ 0#64) : (size s).toNat ≠ 0 := fun e => nz (BitVec.eq_of_toNat_eq e)
theorem noBytes (a : Facts E s own m) (none : old m = 0#64) : (bytes_ m).length = 0 := by rw [a.wasEq, a.zero.mp none]; rfl

theorem wayN (a : Facts E s own m) (r : RunFacts plan base E s own) (z : size s = 0#64) (none : old m = 0#64) :
    RestAt plan base E s own m s [] (site (image base) 0) (initial s) := by
  refine HeapRest.stays fun st => HeapRest.path r.apart (wayNone a r.l r.good r.det z none) ?_
  refine HeapRest.path r.apart (out4 a r.l r.good r.det [] (laterNone own _ s m) st) ?_
  refine okEnd_ (fs := []) a r (laterNone own _ s m) (ends4 _ _) st trivial ?_ (by rw [block, ite_eq_left none]; rfl) fun d _ => tellsOld _ rfl ?_
  · rw [z]; exact (valNone (x := header.seen s (header.replies own [])) z none).symm
  · rw [block, ite_eq_left none, gone, ite_eq_left none]; rfl

theorem wayA (a : Facts E s own m) (r : RunFacts plan base E s own) (ag : assumesAlloc base E s own m) (nz : size s ≠ 0#64) (none : old m = 0#64) :
    RestAt plan base E s own m s [] (site (image base) 0) (initial s) := by
  obtain ⟨there, _, assume⟩ := ag (a.hasAlloc base)
  have empty : gone m = [] := by rw [gone, ite_eq_left none]
  have noBlock : block m = [] := by rw [block, ite_eq_left none]
  refine HeapRest.path r.apart (wayAlloc a r.l r.good r.det nz none) ?_
  refine HeapRest.allocator (k := 0) (f := alloc.far base own s) (ptr := .stored (.reg 1) 0)
    (z := .reg 1) (al := .every 1) (zeros := false) (sz := (size s).toNat)
    (c := alloc.contract () header.caller base own []) r.good r.det (siteAlloc (base := base) a r.l) there rfl rfl rfl rfl rfl
    (by rw [at_alloc]; exact List.mem_singleton_self _)
    (fun q l => a.clear q (Library.lent_in (laterAlloc own _ s m).sp l)) a.heap.tidy a.within
    (Says.IsWith.ofAssumption (a := alloc) () header.caller base own []) ?_
    (fun v e => ⟨congrArg BitVec.toNat (cameAlloc e).2, trivial⟩) (pos nz) ?_ ?_
  · intro v came owed due ch
    rw [at_alloc] at came
    have b := assume .call 0x484 (List.mem_singleton_self _) _ v came owed due (fun _ => ch)
    exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩
  · intro v t w e zero null _ after _
    rw [nextPC]
    have L := (laterAlloc own (image base) s m).afterCall a after a.within
    refine HeapRest.stays fun st => HeapRest.path r.apart (out7 a r.l r.good r.det (one 0 v t) L st zero) ?_
    refine failEnd_ a r L (ends7 _ zero) ?_ (followsAlloc nz none (cameAlloc e)) (valFail (x := header.seen s (header.replies own (one 0 v t))) rfl nz null).symm (fun d V => ?_) ?_
    · rw [stillAll (tookAlloc v t), noBlock]; exact st
    · refine tellsOld _ ?_ (by rw [goneNone (tookAlloc v t)]; rfl)
      rw [newsAlloc (cameAlloc e).2, ite_eq_left null]
    · intro q _ _ _ hit
      rw [stillAll (tookAlloc v t), noBlock] at hit
      obtain ⟨_, mem, _⟩ := hit; cases mem
  · intro v t w k e reg new _ mem after _
    rw [nextPC]
    have L := (laterAlloc own (image base) s m).afterCall a after a.within
    have took : header.took (one 0 v t) = gone m := empty.symm
    refine HeapRest.stays fun st => HeapRest.path r.apart (out8 a r.l r.good r.det (one 0 v t) L st reg new.some) ?_
    have E8 := ends8 (image base) reg
    refine okEnd_ a r L E8 st (followsAlloc nz none (cameAlloc e))
      (valNew (x := header.seen s (header.replies own (one 0 v t))) rfl nz new.some).symm (stillNone took) fun d snap => ?_
    obtain ⟨use, _⟩ := live (r := 0) a (E8.later L) (E8.V.trans mem) new.usable (fun q hit => a.within q (new.outOf q (heap_prefix new.size.1 hit))) snap
    refine tellsNew ?_ took use fun i _ lt => ?_
    · exact (newsAlloc (cameAlloc e).2).trans (ite_eq_right new.some)
    · rw [noBytes a none] at lt; exact absurd lt (Nat.not_lt_zero _)

/-- The bytes of the old text, as they stand when `renew` is called. -/
theorem textAt (a : Facts E s own m) (some_ : old m ≠ 0#64) {i : Nat} (lt : i < (bytes_ m).length) :
    Untagged (old m + BitVec.ofNat 64 i) ∧ own.Block [] (old m) (old m + BitVec.ofNat 64 i) ∧ own.whole (old m + BitVec.ofNat 64 i) ∧
      memory s (old m + BitVec.ofNat 64 i) = some (bytes_ m)[i] := by
  obtain ⟨n, le, given⟩ := a.holds some_
  have hit : bytes (old m) n (old m + BitVec.ofNat 64 i) := ⟨i, by rw [a.wasEq] at lt; omega, rfl⟩
  have wh : own.whole (old m + BitVec.ofNat 64 i) := a.heap.tidy.block_whole a.ours ⟨n, given, hit⟩
  have rd := a.txt.read (.inl rfl)
  have low : (old m).toNat + (bytes_ m).length ≤ 2^55 := by
    have h := a.txt.low
    rw [a.oldEq] at h
    have h' : (old m).toNat + 1 * (bytes_ m).length ≤ 2^55 := h
    rwa [Nat.one_mul] at h'
  refine ⟨heap_low low lt, ⟨n, given, hit⟩, wh, ?_⟩
  have b := rd.2 i lt 0 (by decide)
  rw [a.oldEq] at b
  have b' : memory s (old m + BitVec.ofNat 64 (1 * i) + 0#64) = some (BitVec.extractLsb' (8 * 0) 8 ((show List (BitVec 8) from bytes_ m)[i]?.getD 0)) := b
  rw [Nat.one_mul, BitVec.add_zero, List.getElem?_eq_getElem lt] at b'
  exact b'.trans (congrArg some BitVec.extractLsb'_eq_self)

theorem wayR (a : Facts E s own m) (r : RunFacts plan base E s own) (ar : assumesRenew base E s own m) (nz : size s ≠ 0#64) (some_ : old m ≠ 0#64) :
    RestAt plan base E s own m s [] (site (image base) 0) (initial s) := by
  obtain ⟨there, _, assume⟩ := ar (a.hasRenew base)
  have ours := a.ours
  have lib : ∀ q, own.bytes [] q ∨ (old m ≠ 0#64 ∧ own.Block [] (old m) q) → own.whole q :=
    fun q hit => hit.elim (a.within q) fun b => a.heap.tidy.block_whole ours b.2
  have before (q) (low : Untagged q) (wh : own.whole q) : (atRenew (image base) s m).V q = memory s q :=
    entry_same (image base) s m q fun stk => a.clear q stk wh
  refine HeapRest.path r.apart (wayRenew a r.l r.good r.det nz some_) ?_
  refine HeapRest.allocatorMoveView (k := 1) (f := renew.far base own s) (ptr := .stored (.reg 1) 8)
    (p := old m) (r := 1) (z := .reg 2) (al := .every 1) (sz := (size s).toNat)
    (c := renew.contract () header.caller base own []) r.good r.det (siteRenew (base := base) a r.l) there rfl rfl rfl rfl rfl
    (by rw [at_renew]; exact List.mem_singleton_self _)
    (fun q l => a.clear q (Library.lent_in (laterRenew own _ s m).sp l)) a.heap.tidy a.within
    (Says.IsWith.ofAssumption (a := renew) () header.caller base own []) ?_ (fun v e => (cameRenew e).2.1)
    (fun v e => ⟨congrArg BitVec.toNat (cameRenew e).2.2, trivial⟩) (pos nz) ours ?_ ?_
  · intro v came owed due ch
    rw [at_renew] at came
    have b := assume .call 0x45c (List.mem_singleton_self _) _ v came owed due (fun _ => ch)
    exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩
  · intro v t w e zero null _ mem _ whole_ copy after _
    rw [nextPC]
    have L := (laterRenew own (image base) s m).afterCall a after lib
    have took : header.took (one 1 v t) = [] := (tookRenew t (cameRenew e).2.1).trans (ite_eq_left null)
    have blockAt {q : BitVec 64} (hit : InBlocks (block m) q) : own.Block [] (old m) q := by
      obtain ⟨b, mb, inside⟩ := hit
      rw [block, ite_eq_right some_] at mb
      obtain rfl := List.mem_singleton.mp mb
      obtain ⟨n, le, given⟩ := a.holds some_
      exact ⟨n, given, heap_prefix le inside⟩
    refine HeapRest.stays fun st => HeapRest.path r.apart (out5 a r.l r.good r.det (one 1 v t) L st zero) ?_
    refine failEnd_ a r L (ends5 _ zero) ?_ (followsRenew nz some_ (cameRenew e)) (valFail (x := header.seen s (header.replies own (one 1 v t))) rfl nz null).symm (fun d V => ?_) ?_
    · -- the new sentence: the old block and all other memory of ours, in one piece
      rw [stillAll took]
      refine whole_.weaken fun q hit => ?_
      have out : own.leaves q → ¬ own.bytes [] q ∨ bytes own.errno 4 q := fun l => l.imp_left fun no b => no (a.within q b)
      cases eb : block m with
      | nil => rw [eb] at hit; exact out hit
      | cons b bs =>
        rw [eb] at hit
        rcases hit with l | hit
        · exact out l
        · rw [← eb] at hit
          obtain ⟨n, given, inside⟩ := blockAt hit
          exact .inl (a.heap.tidy.out _ n given q inside)
    · refine tellsOld _ ?_ (by rw [goneNone took]; rfl)
      rw [newsRenew (cameRenew e).2.2, ite_eq_left null]
    · intro q low has wh hit
      rw [stillAll took] at hit
      have now : memory v q = memory s q := (e.mem q low).trans (before q low wh)
      exact (congrFun mem q).trans ((copy q (blockAt hit) (by rw [now]; exact has)).trans now)
  · intro v t w k e reg new copied mem after _
    rw [nextPC]
    have L := (laterRenew own (image base) s m).afterCall a after lib
    have took : header.took (one 1 v t) = gone m := (tookRenew t (cameRenew e).2.1).trans (ite_eq_right new.some)
    refine HeapRest.stays fun st => HeapRest.path r.apart (out6 a r.l r.good r.det (one 1 v t) L st reg new.some) ?_
    have E6 := ends6 (image base) reg
    refine okEnd_ a r L E6 st (followsRenew nz some_ (cameRenew e))
      (valNew (x := header.seen s (header.replies own (one 1 v t))) rfl nz new.some).symm (stillNone took) fun d snap => ?_
    have inside : ∀ q, bytes (arg 64 t 0) (size s).toNat q → own.whole q :=
      fun q hit => (new.outOf q (heap_prefix new.size.1 hit)).elim (a.within q) (a.heap.tidy.block_whole ours)
    obtain ⟨use, same⟩ := live (r := 0) a (E6.later L) (E6.V.trans mem) new.usable inside snap
    refine tellsNew ?_ took use fun i hi lt => ?_
    · exact (newsRenew (cameRenew e).2.2).trans (ite_eq_right new.some)
    · obtain ⟨low, _, wh, text_⟩ := textAt a some_ lt
      obtain ⟨n, le, given⟩ := a.holds some_
      have now : memory v (old m + BitVec.ofNat 64 i) = some (bytes_ m)[i] := (e.mem _ low).trans ((before _ low wh).trans text_)
      have both : i < min n (size s).toNat := Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le (a.wasEq ▸ lt) le, hi⟩
      have moved := copied n given i both (by rw [now]; rfl)
      exact (same i hi).trans ((congrFun mem _).symm.trans (moved.trans now))

theorem owesGive (a : Facts E s own m) (e : Through.Came E (release.entry.start base s) (site (image base) 10) s (atGive (image base) s m) u) :
    (release.contract user header.caller base own []).Owes 64 E u := by
  refine ⟨⟨fun w mem => .inl (by rw [List.mem_singleton.mp mem]), nofun, _, finds base own [] E u, ?_, ?_⟩, ?_⟩
  · intro i j hi hj lt
    have : j < 1 := hj
    omega
  · intro _ area mem q inside mine
    cases (List.mem_singleton.mp mem : area = _)
    apply a.clear q _ (a.within q mine)
    apply Library.lent_in (laterGive own (image base) s m).sp
    change bytes (below u 64) 64 q at inside
    rw [below, e.sp] at inside
    exact inside
  · change arg 64 u 1 = 0 ∨ own.Ours [] (arg 64 u 1)
    rw [(cameGive e).2]
    exact a.ours
theorem giveChanges : ∀ v q, (release.contract user header.caller base own h).Changes v q → own.bytes h q ∨ own.Taken h v release.outside q := by
  rintro _ _ ((⟨_, mine⟩ | ⟨_, _, _, b, mem, _⟩) | taken)
  · exact .inl mine
  · exact nomatch (show b ∈ ([] : List Memory.Area) from mem)
  · exact .inr taken
theorem wayG (a : Facts E s own m) (r : RunFacts plan base E s own) (ap : assumesGive base E s own m) (z : size s = 0#64) (some_ : old m ≠ 0#64) :
    RestAt plan base E s own m s [] (site (image base) 0) (initial s) := by
  obtain ⟨there, _, assume⟩ := ap (a.hasGive base)
  have lib : ∀ q, own.bytes [] q ∨ (old m ≠ 0#64 ∧ own.Block [] (old m) q) → own.whole q :=
    fun q hit => hit.elim (a.within q) fun b => a.heap.tidy.block_whole a.ours b.2
  refine HeapRest.path r.apart (wayGive a r.l r.good r.det z some_) ?_
  refine HeapRest.takes (k := 2) (f := release.far base own s) (ptr := .stored (.reg 1) 16)
    (r := 1) (p := old m) (c := release.contract user header.caller base own []) r.good r.det
    (siteGive (base := base) a r.l) there rfl rfl rfl rfl rfl
    (by rw [at_give]; exact List.mem_singleton_self _)
    (fun q l => a.clear q (Library.lent_in (laterGive own _ s m).sp l)) a.heap.tidy a.within
    (fun _ e => owesGive a e) giveChanges ?_ (fun _ e => (cameGive e).2) a.ours ?_
  · intro u came owed due ch
    rw [at_give] at came
    have b := assume .call 0x448 (List.mem_singleton_self _) _ u came owed due (fun _ => ch)
    exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩
  · intro v t w e mem _ after _
    rw [nextPC]
    have L := (laterGive own (image base) s m).afterCall a after lib
    have took := tookGive (m := m) t (cameGive e).2
    refine HeapRest.stays fun st => HeapRest.path r.apart (out4 a r.l r.good r.det (one 2 v t) L st) ?_
    refine okEnd_ (fs := []) a r L (ends4 _ _) st (followsGive z some_ (cameGive e).2) ?_ (stillNone took) fun d _ => tellsOld _ (newsGive v t) (goneAll took)
    rw [z]; exact (valGone (x := header.seen s (header.replies own (one 2 v t))) rfl z some_).symm

/-! ## The function -/
theorem noFar (a : Facts E s own m) (low : base.toNat < 2^54) (only : OnlyThese plan [code base])
    (ag : assumesAlloc base E s own m) (ar : assumesRenew base E s own m) (ap : assumesGive base E s own m) : NoFar plan (calls base s own) := by
  refine .of only (fun f mem => ?_) fun f mem => ?_
  · cases List.mem_singleton.mp mem
    change (Layout.pc (base + 0x420#64) Steps.resize.listing 0).toNat + 4 * 30 ≤ 2^64
    rw [SignedCall.pc_shift, show Layout.pc 0x420#64 Steps.resize.listing 0 = 0x420#64 from by decide +kernel, BitVec.toNat_add]
    change (base.toNat + 0x420) % 2^64 + 4 * 30 ≤ 2^64
    omega
  · rcases List.mem_cons.mp mem with e | e
    · subst f; exact (ag (a.hasAlloc base)).2.1 rfl
    · rcases List.mem_cons.mp e with e | e
      · subst f; exact (ar (a.hasRenew base)).2.1 rfl
      · cases List.mem_singleton.mp e; exact (ap (a.hasGive base)).2.1 rfl
theorem program (a : Facts E s own m) (r : RunFacts plan base E s own) (ag : assumesAlloc base E s own m) (ar : assumesRenew base E s own m) (ap : assumesGive base E s own m) :
    RestAt plan base E s own m s [] (site (image base) 0) (initial s) := by
  by_cases z : size s = 0#64 <;> by_cases o : old m = 0#64
  · exact wayN a r z o
  · exact wayG a r ap z o
  · exact wayA a r ag z o
  · exact wayR a r ar z o
theorem works (base : BitVec 64) (low : base.toNat < 2^54) :
    WorksJoint header models base allowed (fun _ _ => 96) none (exactly value) handed := by
  rw [handed_same]
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det here own hid m hs prem
  obtain ⟨_, each, _, given, permitted, lent, apart, lasting, away, heap, _⟩ := prem
  obtain ⟨_, _, _, _, _, blocks, arrays, _⟩ := given
  obtain ⟨heap, only⟩ := heap rfl
  have a : Facts E s own m := ⟨blocks.1, blocks.2.1, arrays.1, lent (by show 96 ≠ 0; decide), (lasting rfl).2, heap, away rfl, apart, permitted.1,
    fun i => match i with | 0 => permitted.2.1 | 1 => permitted.2.2.1 | 2 => permitted.2.2.2⟩
  have ag : assumesAlloc base E s own m := each.1
  have ar : assumesRenew base E s own m := each.2.1
  have ap : assumesGive base E s own m := each.2.2.1
  refine HeapRest.ends own (out := initial s) here (startSnap s) fun ret link => ?_
  exact program a ⟨loaded, good, det, noFar a low only ag ar ap, ret, link⟩ ag ar ap
end OpenDoor.resize
end
