import CertiFFI.Card.Tests.JointClaim.SetText.Outcome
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
variable {k : Nat} {d y : State}

structure RunFacts (plan : AccessPlan) (base : BitVec 64) (E : Env) (s : State) (own : Own) : Prop where
  l : Steps.set_text.Loaded (SetText.image base) plan E
  good : E.Safe
  det : CodeDet E.code
  apart : NoFar plan (calls base s own)
  low : E.ret.toNat < 2^55
  link : s.regs.gpr[30] = E.ret

theorem nullBranch (a : Facts E s own m) (r : RunFacts plan base E s own)
    (args : arg 64 v 0 = pool.base s ∧ arg 64 v 1 = size s)
    (zero : w.g[0] = 0#64) (null : resultPtr t = 0#64)
    (after : AfterHeap 64 (beforeGet (SetText.image base) s m) (own.bytes []) w) :
    RestAt plan base E s own m t (getH v t) (site (SetText.image base) 11) w := by
  have fr := afterGet a after
  have b := failBack (img := SetText.image base) fr
  refine HeapRest.stays ?_
  intro st
  refine HeapRest.path r.apart (failPath a r.l r.good r.det fr st zero) ?_
  refine HeapRest.finish r.good r.det (Layout.checkedRet r.l (i := 28) (by decide +kernel))
    r.low ((b.saved 30 (by decide) (by decide)).trans r.link) ?_
  intro d stop floats stays snap
  refine done (x := old m) (n := was m) (fs := []) (lost := []) a b (followsGet args)
    (failedValue null) (failedTells null _) ?_ ?_ (fun q low has no far _ => fr.far q low has no far)
    stop floats stays snap
  · exact (readLater a.boxAway a.boxFar fr.far st (i := 0) (by decide)
      (a.box.loadNow (.inr rfl) (by decide) ((a.box.holds (.inr rfl)).1 0 (by decide)))).bytes
  · exact (readLater a.boxAway a.boxFar fr.far st (i := 8) (by decide)
      (a.box.loadNow (.inr rfl) (by decide) ((a.box.holds (.inr rfl)).2.1 0 (by decide)))).bytes

abbrev StayNew (own : Own) (m : header.Held) (h : History) (t y : State) :=
  StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (old m ≠ 0#64 ∧ own.Block h (old m) q)) ∨ bytes own.errno 4 q) t y

theorem live (a : Facts E s own m) (g : Got img s m own v t k w)
    (mem : z.V = memory y)
    (after : AfterHeap 64 (beforePut img w m) (Changed own m (getH v t)) z)
    (st : StayNew own m (getH v t) t y)
    (x21 : z.g[21] = holder.base s)
    (snap : atSnap y (okSnap img s z) d) :
    Usable d (resultPtr t) (size s).toNat ∧ finalMem s (okSnap img s z) (resultPtr t) = some 0 := by
  have use := g.new.usable
  have written : (beforePut img w m).V (resultPtr t) = some 0 := by
    rw [putMemory g, patch, BitVec.sub_self]; rfl
  have pres (i) (hi : i < (size s).toNat) :
      ((beforePut img w m).V (resultPtr t + BitVec.ofNat 64 i)).isSome = true := by
    rw [putMemory g, patch]
    split
    · rfl
    · rw [g.mem]; exact use.read.present i hi
  have same (i) (hi : i < (size s).toNat) :
      z.V (resultPtr t + BitVec.ofNat 64 i) = (beforePut img w m).V (resultPtr t + BitVec.ofNat 64 i) :=
    after.same _ (heap_low use.read.low hi) (pres i hi) (a.safeNew g.new _ ⟨i,hi,rfl⟩)
      (fun l => a.clear _ (Library.lent_in (putFrame a g).sp l) (a.wholeNew g.new _ ⟨i,hi,rfl⟩))
  have store (i) (hi : i < (size s).toNat) :
      (okSnap img s z).V (resultPtr t + BitVec.ofNat 64 i) = z.V (resultPtr t + BitVec.ofNat 64 i) :=
    okOff x21 fun b => a.boxAway _ b (a.wholeNew g.new _ ⟨i,hi,rfl⟩)
  constructor
  · have stayed : StaysFor (bytes (resultPtr t) (size s).toNat) t y :=
      st.weaken fun q h => .inl ⟨fun b => a.safeNew g.new q h (.inl b), fun b => a.safeNew g.new q h (.inr b)⟩
    have now := stayed.usable use (fun i hi => by rw [← mem, same i hi]; exact pres i hi)
    apply Walks.usable snap.1 now
    intro i hi
    rw [show memory d _ = _ from snap.2.2.2.2 _ (heap_low use.read.low hi), store i hi, same i hi]
    exact pres i hi
  · have low := heap_low use.read.low a.pos
    have b := (store 0 a.pos).trans (same 0 a.pos)
    rw [BitVec.add_zero] at low b
    exact (finalMem_untagged low).trans (b.trans written)

theorem okBranch (a : Facts E s own m) (r : RunFacts plan base E s own)
    (g : Got (SetText.image base) s m own v t k w) (arg1 : arg 64 u 1 = old m)
    (mem : z.V = memory y)
    (after : AfterHeap 64 (beforePut (SetText.image base) w m) (Changed own m (getH v t)) z)
    (st : StayNew own m (getH v t) t y) :
    RestAt plan base E s own m y (bothH v t u y) (site (SetText.image base) 18) z := by
  have fr := (putFrame a g).afterCall after a.clear a.frame (a.changes g.new)
  obtain ⟨_,_,_,_,_,reg20,reg21,reg22,_⟩ := putRegs a g
  have x20 := (after.saved 20 (by decide) (by decide) (by decide)).trans reg20
  have x21 := (after.saved 21 (by decide) (by decide) (by decide)).trans reg21
  have x22 := (after.saved 22 (by decide) (by decide) (by decide)).trans reg22
  have b := okBack (img := SetText.image base) fr
  refine HeapRest.stays ?_
  intro stays
  refine HeapRest.path r.apart (okPath a r.l r.good r.det fr stays x21) ?_
  refine HeapRest.finish r.good r.det (Layout.checkedRet r.l (i := 23) (by decide +kernel))
    r.low ((b.saved 30 (by decide) (by decide)).trans r.link) ?_
  intro d stop floats stay snap
  obtain ⟨use, zero⟩ := live a g mem after st x21 snap
  obtain ⟨lo, hi⟩ := okStore (img := SetText.image base) x21 x20 x22
  exact done a b (followsBoth g arg1) (successValue g.new.some)
    (successTells a g arg1 use zero) lo hi
    (fun q low has no far off => (okOff x21 off).trans (fr.far q low has no far))
    stop floats stay snap
end CertiFFI.Card.Tests.SetText
end
