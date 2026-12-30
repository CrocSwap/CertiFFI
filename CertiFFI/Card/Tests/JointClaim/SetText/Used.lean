import CertiFFI.Card.Tests.JointClaim.SetText.Witness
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

def Used (base : BitVec 64) (E : Env) (s : State) (own : Own) (a : Assumption) (x : a.says.Model) : Prop :=
  ∃ j, ∃ d ∈ a.places j, ∃ h v,
    Comes header.outside (calls base s own) own E s a.entry j (base + BitVec.ofNat 64 d) (a.entry.start base s) h v ∧
    Owed E s a.entry j (a.entry.start base s) a.room v ∧
    (a.contract x header.caller base own h).Owes a.room E v ∧
    ∀ r, a.outside = .system (.takes r) → arg 64 v r ≠ 0#64

theorem fitsAtGet (a : Facts E s own m)
    (fit : Fitting E (own.bytes []) own.errno s p (size s).toNat (.every 1))
    (e : Through.Came E (alloc.entry.start base s) (site img 10) s (beforeGet img s m) v) :
    Fitting E (own.bytes []) own.errno v p (arg 64 v 1).toNat (.every 1) := by
  rw [(cameGet e).2]
  refine ⟨fit.some, fit.low, fit.aligned, fit.outOf, fit.notErrno, Walks.usable e.walk fit.usable ?_, fit.reach⟩
  intro i hi
  have lib := a.starts.within _ (fit.outOf _ ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _), rfl⟩)
  have off := Library.outside_frame (room := 64) (entry_memory img s m).2 _
    (fun stk => a.clear _ stk lib)
  have eq : memory v (p + BitVec.ofNat 64 i) = memory s (p + BitVec.ofNat 64 i) :=
    (e.mem _ (heap_low fit.usable.read.low hi)).trans off
  rw [eq]; exact fit.usable.read.present i hi

theorem usePut (a : Facts E s own m) (r : RunFacts plan base E s own)
    (ap : assumesPut base E s own m) (oldNZ : old m ≠ 0#64)
    {k : Nat} (g : Got (SetText.image base) s m own v t k w)
    (passed : Passed (calls base s own) E s (getH v t) t)
    (here : At E (site (SetText.image base) 11) t) (snap : atSnap t w t) :
    Used base E s own release user := by
  obtain ⟨u, _, cursor, snap', log⟩ := pathPut a r.l r.good r.det g t here snap
  have site' := sitePut (base := base) a r.l g
  obtain ⟨d, jump, walk, regs, height, mem⟩ :=
    Through.stepBlr r.good r.det site'.code (ap (a.hasPut base)).1 site'.hrn site'.reg cursor snap'
  have e : Through.Came E (release.entry.start base s) (site (SetText.image base) 17)
      t (beforePut (SetText.image base) w m) d := ⟨jump.there,walk,regs,height,mem⟩
  have st := g.stay.trans (.ofWalks walk)
  refine ⟨.call, 0x354, List.mem_singleton_self _, getH v t, d,
    ⟨u,r.apart.passed passed log,by rw [← at_put]; exact cursor,jump,st⟩,
    ⟨jump.there, ?_, ?_, ?_⟩, owesPut a g e, ?_⟩
  · change ∃ w, E.code d.regs.gpr[30] w
    rw [e.link]; exact site'.resume
  · rw [height]
    exact st.budget site'.stack fun q b => .inl (a.clear q (Library.lent_in (putFrame a g).sp b))
  · rw [height]; exact site'.level
  · intro i hi
    cases hi
    rw [(camePut a g e).2]; exact oldNZ

theorem usesBoth (a : Facts E s own m) (r : RunFacts plan base E s own)
    (ag : assumesGet base E s own m) (ap : assumesPut base E s own m)
    (here : At E (site (SetText.image base) 0) s) (oldNZ : old m ≠ 0#64)
    (fit : Fitting E (own.bytes []) own.errno s p (size s).toNat (.every 1))
    (can : Example.CanGive base E s own) :
    Used base E s own alloc () ∧ Used base E s own release user := by
  obtain ⟨u, _, cursor, snap, log⟩ := pathGet a r.l r.good r.det s here (startSnap s)
  have site' := siteGet (base := base) a r.l
  obtain ⟨there, _, assume⟩ := ag (a.hasGet base)
  obtain ⟨v, jump, walk, regs, height, mem⟩ :=
    Through.stepBlr r.good r.det site'.code there site'.hrn site'.reg cursor snap
  let out := beforeGet (SetText.image base) s m
  have e : Through.Came E (alloc.entry.start base s) (site (SetText.image base) 10) s out v :=
    ⟨jump.there,walk,regs,height,mem⟩
  have st : StaysFor own.leaves s v := .ofWalks walk
  have passed := r.apart.passed (.start (s := s)) log
  have comes : Comes header.outside (calls base s own) own E s alloc.entry .call
      (base + BitVec.ofNat 64 0x338) (alloc.entry.start base s) [] v :=
    ⟨u,passed,by rw [← at_get]; exact cursor,jump,st⟩
  have owed : Owed E s alloc.entry .call (alloc.entry.start base s) 64 v :=
    ⟨jump.there, by change ∃ w, E.code v.regs.gpr[30] w; rw [e.link]; exact site'.resume,
      by rw [height]; exact st.budget site'.stack fun q b => .inl (a.clear q (Library.lent_in (getFrame a _).sp b)),
      by rw [height]; exact site'.level⟩
  have due := owesGet (base := base) a (cameGet e).2
  refine ⟨⟨.call, 0x338, List.mem_singleton_self _, [], v, comes, owed, due, fun _ => nofun⟩, ?_⟩
  obtain ⟨t, ret, ptr, k, fresh⟩ := can v owed due p (fitsAtGet a fit e)
  have beh := (assume .call 0x338 (List.mem_singleton_self _) [] v comes owed due
    fun _ _ ch => ch.elim Or.inl (fun h => .inr (.inl h))).1
  obtain ⟨ready, b⟩ := kept_system (beh.2 t .none ret)
  have at11 : At E (site (SetText.image base) 11) t := by
    rw [e.link, nextPC] at ready
    exact ready
  have passT : Passed (calls base s own) E s (getH v t) t :=
    passed.back (k := 0) (f := alloc.far base own s) (how := .call) rfl (by decide)
      (by rw [cursor.1,at_get]; exact List.mem_singleton_self _) jump ret
  let w : StateSnap := ⟨t.regs.gpr,out.sp,none,memory t⟩
  have after : AfterHeap 64 out (own.bytes []) w := by
    refine ⟨rfl,fun j hj ge ne => (b.saved j hj ge ne).trans (e.reg j hj ne),?_⟩
    intro q low has no far
    have eq : memory v q = out.V q := mem q low
    refine (b.same q low (by rwa [eq]) ?_ ?_).trans eq
    · exact fun ch => ch.elim no False.elim
    · unfold Library.Stack
      rw [height]; exact far
  have stays : StaysFor own.leaves s t := st.trans (b.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun h => no (a.starts.within _ h), id⟩
    · exact .inr err))
  rw [(cameGet e).2, ← ptr] at fresh
  exact usePut a r ap oldNZ (k := k) (w := w) ⟨(cameGet e).1,(cameGet e).2,fresh,rfl,rfl,after,stays⟩
    passT at11 ⟨.refl _, rfl, b.sp.trans height, trivial, fun _ _ => rfl⟩
end CertiFFI.Card.Tests.SetText
end
