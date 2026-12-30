import CertiFFI.Card.Tests.JointClaim.SetText.Frame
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

theorem awayOf (a : AwayOr own 112 s (block m) (regions s)) : AwayFrom own (regions s) := by
  intro area mem q hit
  cases e : block m with
  | nil => rw [e] at a; exact a area mem q hit
  | cons b bs =>
    rw [e] at a
    rcases a.2 area mem with away | ⟨c, mc, incl⟩
    · exact away q hit
    · exact (block_empty m q ⟨c, e.symm ▸ mc, incl q hit⟩).elim

theorem Facts.boxAway (a : Facts E s own m) :
    ∀ q, bytes (holder.base s) 16 q → ¬ own.whole q :=
  a.away ⟨true, holder.base s, 16⟩ (by simp [regions])

theorem Facts.poolAway (a : Facts E s own m) :
    ∀ q, bytes (pool.base s) 16 q → ¬ own.whole q :=
  a.away ⟨false, pool.base s, 16⟩ (by simp [regions])

theorem Facts.boxFar (a : Facts E s own m) :
    ∀ q, bytes (holder.base s) 16 q → ¬ Library.Stack 112 s q := by
  rintro q ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
  have apart : Versions.Apart (below s 112) 112 (holder.base s) 16 :=
    ((a.apart 0 1 (by simp [regions]) (by simp [regions]) (by simp [regions])).resolve_left (fun h => Bool.noConfusion h.1)).resolve_right
      (by simp)
  have n := apart i hi
  rw [e, below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at n
  omega
theorem Facts.poolFar (a : Facts E s own m) :
    ∀ q, bytes (pool.base s) 16 q → ¬ Library.Stack 112 s q := by
  rintro q ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
  have apart : Versions.Apart (below s 112) 112 (pool.base s) 16 :=
    ((a.apart 0 2 (by simp [regions]) (by simp [regions]) (by simp [regions])).resolve_left (fun h => Bool.noConfusion h.1)).resolve_right
      (by simp)
  have n := apart i hi
  rw [e, below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at n
  omega

theorem fromAreas {n al : Nat} (h : History) (a : SpanAt (Memory.InAreas (regions s)) p n al) :
    SpanAt (touch s m h) p n al :=
  ⟨a.low, a.aligned, fun i hi => .inl ⟨a.covers i hi, block_empty m _⟩⟩
theorem subHit {i j : Nat} (b : BitVec 64) (fit : i + 8 ≤ 16) (lt : j < 8) :
    bytes b 16 (b + BitVec.ofNat 64 i + BitVec.ofNat 64 j) :=
  ⟨i+j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩

theorem readLater {V : Bytes} {b x : BitVec 64} {i : Nat}
    (away : ∀ q, bytes b 16 q → ¬ own.whole q)
    (far : ∀ q, bytes b 16 q → ¬ Library.Stack 112 s q)
    (saved : OutsideFrame own s V) (st : StaysFor own.leaves s t)
    (fit : i + 8 ≤ 16) (read : ReadOK s (memory s) (b + BitVec.ofNat 64 i) 8 x) :
    ReadOK t V (b + BitVec.ofNat 64 i) 8 x := by
  refine ⟨fun j hj => ?_, fun j hj => st.normal _ (.inl (away _ (subHit b fit hj))) (read.normal j hj), read.low⟩
  have has := read.bytes j hj
  exact (saved _ (heap_low read.low hj) (by rw [has]; rfl)
    (away _ (subHit b fit hj)) (far _ (subHit b fit hj))).trans has

theorem getFrame (a : Facts E s own m) (img : Image) :
    SavedFrame own s (beforeGet img s m) :=
  ⟨(loc0 s).trans (BitVec.add_zero _), (entry_regs img s m).2.2.2.2.2.2.2, (entry_memory img s m).1,
    fun q _ _ _ => Library.outside_frame (room := 64) (entry_memory img s m).2 q⟩

theorem pathGet (a : Facts E s own m) (l : Steps.set_text.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) :
    RecordedContractN plan E (touch s m []) 10 (site img 0) (site img 10)
      (atSnap s (initial s)) (atSnap s (beforeGet img s m)) := by
  have g := a.frame
  have a0 := FrameSlots.grantAt g 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a2 := FrameSlots.grantAt g 16 16 8 (by decide) (by decide) (by decide) (loc2 (img := img) s)
  have a5 := FrameSlots.grantAt g 32 16 8 (by decide) (by decide) (by decide) (loc5 (img := img) s)
  have addr : baseOf (path0.after7 img (initial s)).g (path0.after7 img (initial s)).sp 19 + BitVec.ofInt 64 0 =
      pool.base s + BitVec.ofNat 64 0 := congrArg (· + BitVec.ofNat 64 0) (entry_regs img s m).1
  refine path0.body (img := img) l good det s _ (initial s) (getPtr m)
    (stack_scope [] a0.1) (FrameSlots.aligned g 3 (by decide) (FrameSlots.top _ 48)) a0.2
    (stack_scope [] a2.1) (FrameSlots.aligned g 0 (by decide) (loc0 s)) a2.2
    (stack_scope [] a5.1) (FrameSlots.aligned g 0 (by decide) (loc0 s)) a5.2 ?_ ?_
  · rw [addr]
    exact fromAreas [] (a.ptr.span (w := false) (by simp [regions]; rfl) (by decide) (by decide) (by decide))
  · rw [addr]
    exact readLater a.poolAway a.poolFar (getFrame a img).far (.ofWalks (.refl _)) (by decide)
      (a.ptr.loadNow (.inl rfl) (by decide) ((a.ptr.holds (.inl rfl)).1 0 (by decide)))

theorem blrSite {target : BitVec 64} {i : Nat}
    (a : Facts E s own m) (l : Steps.set_text.Loaded img plan E) (sp : w.sp = frameBase s)
    (op : Steps.set_text.listing.words i = Branch.BLR.encode ⟨2⟩)
    (fit : i + 1 < Steps.set_text.listing.count) (reg : w.g[2] = target) :
    Through.Site E [target] s (site img i) target 2 64 w := by
  have room : 112 ≤ s.regs.SP_EL0.toNat := a.stack.room
  have aligned := a.stack.aligned
  refine ⟨op ▸ l.code i (by omega), by decide, reg, List.mem_singleton_self _, l.resume fit, ?_, ?_, ?_⟩
  · have g := a.stack.bytes.slice 0 64 (by decide)
    have e : below s (48 + 64) + BitVec.ofNat 64 (16 * 0) = w.sp - BitVec.ofNat 64 64 := by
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

theorem siteGet (a : Facts E s own m) (l : Steps.set_text.Loaded img plan E) :
    Through.Site E [alloc.entry.start base s] s (site img 10) (alloc.entry.start base s) 2 64 (beforeGet img s m) :=
  blrSite a l (getFrame a img).sp rfl (by decide) ((entry_regs img s m).2.2.2.1.trans (a.getEq base).symm)

theorem cameGet (e : Through.Came E (alloc.entry.start base s) (site img 10) s (beforeGet img s m) v) :
    arg 64 v 0 = pool.base s ∧ arg 64 v 1 = size s := by
  rw [arg_of v 0 (by decide), arg_of v 1 (by decide), e.reg 0 (by decide) (by decide), e.reg 1 (by decide) (by decide)]
  exact ⟨(entry_regs img s m).2.1, (entry_regs img s m).2.2.1⟩

theorem offPatch {V : Bytes} {q : BitVec 64} {n : Nat} {f : Nat → BitVec 8} (no : ¬ bytes p n q) :
    patch V p n f q = V q := by
  apply ite_eq_right
  intro lt
  apply no
  exact ⟨_, lt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem Slots.transport {V W : Bytes} (sl : Slots s V)
    (eq : ∀ q, Library.Stack 112 s q → W q = V q) : Slots s W := by
  have carry {k : Nat} {x : BitVec 64} (fit : k + 8 ≤ 48)
      (old : Saved.Spill V (frameBase s + BitVec.ofNat 64 k) 8 x) :
      Saved.Spill W (frameBase s + BitVec.ofNat 64 k) 8 x := by
    intro i hi
    refine (eq _ (Library.frame_stack (F := 48) (room := 64) ?_)).trans (old i hi)
    exact ⟨k + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  exact ⟨carry (by decide) sl.fp, carry (by decide) sl.lr, carry (by decide) sl.x19,
    carry (by decide) sl.x20, carry (by decide) sl.x21, carry (by decide) sl.x22⟩
end CertiFFI.Card.Tests.SetText
end
