import CertiFFI.Card.Tests.JointClaim.SetText.Access
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Tests.SetText
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Way Home)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open Steps.set_text
set_option maxHeartbeats 1500000
open IsaWitness.Release.Export.Entry.CallSafety
variable {E : Env} {plan : AccessPlan} {base : BitVec 64} {s t u v : State} {m : header.Held} {own : Own} {img : Image} {w z : StateSnap} {h : History} {p : BitVec 64}

abbrev getH (v t : State) : History := [⟨0,v,t,.none⟩]
abbrev resultPtr (t : State) := arg 64 t 0
abbrev New (own : Own) (s v t : State) (k : Nat) :=
  own.New (getH v t) (own.bytes []) (own.given []) t (resultPtr t) (size s).toNat k (.every 1)
abbrev beforePut (img : Image) (w : StateSnap) (m : header.Held) :=
  path2.out img w (old m) (putPtr m)
abbrev Changed (own : Own) (m : header.Held) (h : History) (q : BitVec 64) :=
  own.bytes h q ∨ (old m ≠ 0#64 ∧ own.Block h (old m) q)
variable {k : Nat}

theorem Facts.pos (a : Facts E s own m) : 0 < (size s).toNat :=
  Nat.pos_of_ne_zero fun eq => a.nz (BitVec.eq_of_toNat_eq eq)
theorem Facts.diff (a : Facts E s own m) (f : New own s v t k) : resultPtr t ≠ old m := by
  intro eq
  rcases a.ours with z | ⟨j,g,_⟩
  · exact f.some (eq.trans z)
  · exact f.unused a.heap.tidy j (eq.symm ▸ g)
theorem Facts.now (a : Facts E s own m) (f : New own s v t k) :
    old m = 0#64 ∨ own.Ours (getH v t) (old m) := by
  rcases a.ours with z | ⟨j,g,w⟩
  · exact .inl z
  · exact .inr ⟨j, (f.given _ _).mpr (.inl g), w⟩
theorem Facts.lib (a : Facts E s own m) (f : New own s v t k) :
    own.Within (getH v t) := fun q b => a.starts.within q ((f.bytes q).mp b).1
theorem Facts.changes (a : Facts E s own m) (f : New own s v t k) :
    ∀ q, Changed own m (getH v t) q → own.whole q :=
  fun q hit => hit.elim (a.lib f q) (fun taken => (f.tidy a.heap.tidy).block_whole (a.now f) taken.2)
theorem Facts.wholeNew (a : Facts E s own m) (f : New own s v t k) :
    ∀ q, bytes (resultPtr t) (size s).toNat q → own.whole q :=
  fun q hit => a.starts.within q (f.outOf q (heap_prefix f.size.1 hit))
theorem Facts.safeNew (a : Facts E s own m) (f : New own s v t k) :
    ∀ q, bytes (resultPtr t) (size s).toNat q → ¬ Changed own m (getH v t) q := by
  intro q hit
  have b := heap_prefix f.size.1 hit
  rintro (lib | ⟨_, j, g, oldHit⟩)
  · exact ((f.bytes q).mp lib).2 b
  · exact (f.tidy a.heap.tidy).apart _ k _ j ((f.given _ _).mpr (.inr ⟨rfl,rfl⟩)) g
      (a.diff f) q b oldHit

structure Got (img : Image) (s : State) (m : header.Held) (own : Own) (v t : State) (k : Nat) (w : StateSnap) : Prop where
  first : arg 64 v 0 = pool.base s
  count : arg 64 v 1 = size s
  new : New own s v t k
  reg : w.g[0] = resultPtr t
  mem : w.V = memory t
  after : AfterHeap 64 (beforeGet img s m) (own.bytes []) w
  stay : StaysFor own.leaves s t

theorem afterGet (a : Facts E s own m) (after : AfterHeap 64 (beforeGet img s m) (own.bytes []) w) :
    SavedFrame own s w := (getFrame a img).afterCall after a.clear a.frame a.starts.within

theorem putRegs (a : Facts E s own m) (g : Got img s m own v t k w) :
    let out := beforePut img w m
    (path2.after14 img w).g[21] = holder.base s ∧
    (path2.after15 img w (old m)).g[19] = pool.base s ∧
    out.g[0] = pool.base s ∧ out.g[1] = old m ∧ out.g[2] = putPtr m ∧
    out.g[20] = resultPtr t ∧ out.g[21] = holder.base s ∧ out.g[22] = size s ∧
    ∀ j (hj : j < 31), 23 ≤ j → j < 29 → out.g[j] = s.regs.gpr[j] := by
  intro out
  obtain ⟨_, _, _, _, x19, x21, x22, _⟩ := entry_regs img s m
  have h19 := (g.after.saved 19 (by decide) (by decide) (by decide)).trans x19
  have h21 := (g.after.saved 21 (by decide) (by decide) (by decide)).trans x21
  have h22 := (g.after.saved 22 (by decide) (by decide) (by decide)).trans x22
  have e13 : (path2.after13 img w).g = w.g.setIfInBounds 20 (resultPtr t) :=
    congrArg (w.g.setIfInBounds 20 ·) ((Transfer.copyX w.g 0 20 (by decide)).trans g.reg)
  have e14 : (path2.after14 img w).g = (path2.after13 img w).g.setIfInBounds 0 (pool.base s) := by
    refine congrArg ((path2.after13 img w).g.setIfInBounds 0 ·)
      ((Transfer.copyX (path2.after13 img w).g 19 0 (by decide)).trans ?_)
    change (path2.after13 img w).g[19] = _
    simp [e13, h19]
  have e15 : (path2.after15 img w (old m)).g = (path2.after14 img w).g.setIfInBounds 1 (old m) :=
    congrArg ((path2.after14 img w).g.setIfInBounds 1 ·) (Transfer.loadX _)
  have e16 : out.g = (path2.after15 img w (old m)).g.setIfInBounds 2 (putPtr m) :=
    congrArg ((path2.after15 img w (old m)).g.setIfInBounds 2 ·) (Transfer.loadX _)
  simp (disch := decide) only [e16, e15, e14, e13, Vector.getElem_setIfInBounds_ne,
    Vector.getElem_setIfInBounds_self, h19, h21, h22, true_and]
  intro j hj lo hi
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact (afterGet a g.after).saved _ _ lo hi

theorem putMemory (g : Got img s m own v t k w) :
    (beforePut img w m).V = patch w.V (resultPtr t) 1 (fun _ => 0) := by
  have e : baseOf w.g w.sp 0 + BitVec.ofInt 64 0 = resultPtr t := (BitVec.add_zero _).trans g.reg
  change patch w.V (baseOf w.g w.sp 0 + BitVec.ofInt 64 0) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (KitL1.onGpr w.g))).extractLsb' (8 * j) 8) = _
  rw [e]
  funext q
  unfold patch
  split
  · rename_i lt
    rw [Nat.lt_one_iff.mp lt]
    rfl
  · rfl

theorem putFrame (a : Facts E s own m) (g : Got img s m own v t k w) :
    SavedFrame own s (beforePut img w m) := by
  have fr := afterGet a g.after
  have lib (q) (hit : bytes (resultPtr t) 1 q) : own.whole q :=
    a.wholeNew g.new q (heap_prefix a.pos hit)
  refine ⟨fr.sp, (putRegs a g).2.2.2.2.2.2.2.2, ?_, ?_⟩
  · rw [putMemory g]
    exact fr.slots.transport fun q stk => offPatch (fun hit => a.clear q stk (lib _ hit))
  · rw [putMemory g]
    exact fun q low has no far => (offPatch (fun hit => no (lib _ hit))).trans (fr.far q low has no far)

theorem newsGet (x1 : arg 64 v 1 = size s) (nz : resultPtr t ≠ 0#64) :
    header.news (getH v t) = [(resultPtr t, (size s).toNat)] := by
  change (if resultPtr t = 0#64 then [] else [(resultPtr t, (arg 64 v 1).toNat)]) ++ [] = _
  rw [ite_eq_right nz, x1]; rfl

theorem pathPut (a : Facts E s own m) (l : Steps.set_text.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (g : Got img s m own v t k w) :
    RecordedContractN plan E (touch s m (getH v t)) 6 (site img 11) (site img 17)
      (atSnap t w) (atSnap t (beforePut img w m)) := by
  obtain ⟨x21,x19,_⟩ := putRegs a g
  have e0 : baseOf (path2.after11 img w).g (path2.after11 img w).sp 0 + BitVec.ofInt 64 0 = resultPtr t :=
    (BitVec.add_zero _).trans g.reg
  have e21 : baseOf (path2.after14 img w).g (path2.after14 img w).sp 21 + BitVec.ofInt 64 0 =
      holder.base s + BitVec.ofNat 64 0 := congrArg (· + BitVec.ofNat 64 0) x21
  have e19 : baseOf (path2.after15 img w (old m)).g (path2.after15 img w (old m)).sp 19 + BitVec.ofInt 64 8 =
      pool.base s + BitVec.ofNat 64 8 := congrArg (· + BitVec.ofNat 64 8) x19
  have use := g.new.usable
  have has := heap_first (resultPtr t) a.pos
  refine path2.body (img := img) l good det t _ w (old m) (putPtr m)
    ((CompareValue.cbzX (g := w.g) (r := 0#5) (by decide) g.reg).trans (decide_eq_false g.new.some)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0]
    refine ⟨Nat.le_trans (Nat.add_le_add_left a.pos _) use.read.low, Nat.mod_one _, ?_⟩
    intro i hi
    refine .inr ⟨(resultPtr t, (size s).toNat), List.mem_append_left _ ?_, i, Nat.lt_of_lt_of_le hi a.pos, rfl⟩
    rw [newsGet g.count g.new.some]; exact List.mem_singleton_self _
  · rw [e0]
    have wr := use.write 0 a.pos
    rw [BitVec.add_zero] at wr
    refine ⟨⟨wr, ?_⟩, fun j hj => use.read.normal _ (Nat.lt_of_lt_of_le hj a.pos)⟩
    rintro q ⟨j, hj, tag⟩
    obtain ⟨y, hy, eq⟩ := a.heap.reach _ (a.wholeNew g.new _ ⟨j, Nat.lt_of_lt_of_le hj a.pos, rfl⟩)
    exact ⟨y,hy,tag.trans eq⟩
  · rw [e21]
    exact fromAreas _ (a.box.span (w := true) (by simp [regions]; exact .inr rfl) (by decide) (by decide) (by decide))
  · rw [e21]
    exact readLater a.boxAway a.boxFar (putFrame a g).far g.stay (by decide)
      (a.box.loadNow (.inr rfl) (by decide) ((a.box.holds (.inr rfl)).1 0 (by decide)))
  · rw [e19]
    exact fromAreas _ (a.ptr.span (w := false) (by simp [regions]; rfl) (by decide) (by decide) (by decide))
  · rw [e19]
    exact readLater a.poolAway a.poolFar (putFrame a g).far g.stay (by decide)
      (a.ptr.loadNow (.inl rfl) (by decide) ((a.ptr.holds (.inl rfl)).2.1 0 (by decide)))

theorem sitePut (a : Facts E s own m) (l : Steps.set_text.Loaded img plan E) (g : Got img s m own v t k w) :
    Through.Site E [release.entry.start base s] s (site img 17) (release.entry.start base s) 2 64 (beforePut img w m) :=
  blrSite a l (putFrame a g).sp rfl (by decide) ((putRegs a g).2.2.2.2.1.trans (a.putEq base).symm)
theorem camePut (a : Facts E s own m) (g : Got img s m own v t k w)
    (e : Through.Came E (release.entry.start base s) (site img 17) t (beforePut img w m) u) :
    arg 64 u 0 = pool.base s ∧ arg 64 u 1 = old m := by
  rw [arg_of u 0 (by decide), arg_of u 1 (by decide), e.reg 0 (by decide) (by decide), e.reg 1 (by decide) (by decide)]
  exact ⟨(putRegs a g).2.2.1, (putRegs a g).2.2.2.1⟩
end CertiFFI.Card.Tests.SetText
end
