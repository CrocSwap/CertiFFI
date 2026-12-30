/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeapJump
import CertiFFI.Card.Entry.CallSafety.KnownCall
/-! Two more rules for `HeapRest`, for a DIRECT jump (`B`) into an assumed function that may make system calls and may take back a block:
  `HeapRest.inner`  a KNOWN function that we have called ends with the jump, so the assumed function comes back into known code, to the address in x30
  `HeapRest.tail`   our function itself ends with the jump. The partner of `HeapRest.jump`, which is for `BR Xn`
`inner` is only for functions that don't sign their return address: it asks for `Behaves` with `signs := false`. Both are only for functions without vector registers and exits. -/
open IsaWitness.Release.Export.KitMem (Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000

variable {plan : AccessPlan} {E : Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {own : Own} {Done : History → State → Prop} {s origin : State} {h : History} {out : StateSnap}
  {base target : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}

/-- One `B` out of a placed function to a target of which only is known that code stands there. -/
theorem stepB {P : BitVec 64 → Prop} {u : State} (caller : Layout.Placed plan E base t width) (there : ∃ w, E.code target w) (good : E.Safe) (det : CodeDet E.code)
    (ok : KnownCall.tailOK base t i target = true) (cursor : At E (Layout.pc base t i) u) (snap : atSnap origin out u) :
    ∃ v, Run E 1 u v ∧ Recorded plan E P 1 u v ∧ At E target v ∧ atSnap origin { out with fl := none } v := by
  simp only [KnownCall.tailOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨fit, continues⟩, plain⟩, aim⟩ := ok
  have hi := of_decide_eq_true fit
  obtain ⟨w, entry⟩ := there
  split at aim
  · rename_i imm op
    have dest := of_decide_eq_true aim
    have valid := caller.valid i hi
    have cf := valid.classified
    have enc := valid.encoded
    have mem := caller.code i hi
    have placed := caller.planAt i hi
    rw [op] at cf enc placed
    change classifyForm (t.words i) = some Branch.B.form at cf
    change Branch.B.encode imm = t.words i at enc
    rw [← enc] at cf mem continues plain
    have low : (Table.destination (Layout.pc base t i) imm).toNat < 2^55 := by
      rw [dest]
      have := good.low _ _ entry
      omega
    have nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Branch.B.encode imm) = true := by
      unfold IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
      rw [cf]
      decide +kernel
    rw [← dest] at entry
    obtain ⟨v, moved, atV, after, log⟩ := Recorded.jump (P := P) good det imm mem entry placed
      (continues_of_ok continues) (of_decide_eq_true plain) nr cf low rfl cursor snap
    exact ⟨v, moved, log, dest ▸ atV, after⟩
  · contradiction

/-- `HeapRest.inner`, also for a function that may end the program (`mayEnd`): then only what holds at each return is asked of the assumption. After each return all goes on as there. -/
theorem HeapRest.innerMay {k room distance : Nat} {f : Far} {next : BitVec 64} {c : Library.Contract} (good : E.Safe) (det : CodeDet E.code)
    (caller : Layout.Placed plan E base t width) (there : ∃ w, E.code target w) (ok : KnownCall.tailOK base t i target = true)
    (resume : ∃ w, E.code next w) (lr : out.g[30] = next) (below : out.sp.toNat < s.regs.SP_EL0.toNat)
    (stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room) (level : out.sp.toNat % 16 = 0)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target) (same : f.own = own) (place : Layout.pc base t i ∈ f.places .inner)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q) (d : f.outside.allocates = true → own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .inner (Layout.pc base t i) target h v → Owed E s (.at_ distance) .inner target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) → Answers f.mayEnd f.outside false .inner c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, First origin out v → c.Owes room E v ∧ own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, First origin out v → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t → AfterHeap room out (c.Changes v) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) next w) : HeapRest plan E scope fars own Done s origin h (Layout.pc base t i) out := by
  intro u prev here snap
  obtain ⟨v, moved, log, atV, snapV⟩ := stepB (P := scope h) caller there good det ok here snap
  have regs : v.regs.gpr = out.g := snapV.2.1
  have height : v.regs.SP_EL0 = out.sp := snapV.2.2.1
  have mem : ∀ q, Untagged q → memory v q = out.V q := snapV.2.2.2.2
  have first : First origin out v := ⟨snapV.1, regs, height, mem⟩
  have link : v.regs.gpr[30] = next := by rw [regs, lr]
  have goes : Goes E (.at_ distance) true target u v := ⟨moved, atV, regs.trans snap.2.1.symm⟩
  have stays := prev.stays.trans (.ofWalks snapV.1)
  obtain ⟨due, block, changes⟩ := owes v first
  obtain ⟨behaves, update⟩ := assume v ⟨u, prev.passed, here, goes, stays⟩
    ⟨atV, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact resume, by rw [height]; exact stays.budget stack fun q b => .inl (clear q b), by rw [height]; exact level⟩ due changes
  have atPlace : u.regs._PC ∈ f.places .inner := by rw [here.1]; exact place
  have go : Goes E f.entry How.inner.jump f.target u v := by rw [entry, aim]; exact goes
  refine Sure.into (how := .inner) hit (by decide) atPlace go (fun _ => log) (height ▸ below) (by rw [same]; exact behaves.some) ?_
  intro t record ret
  have passed := prev.passed.back (how := .inner) hit (by decide) atPlace go ret
  rw [same] at ret
  have kept : At E v.regs.gpr[30] t ∧ BackSystem c E room v t own h f.outside := by
    have b := behaves.each t record ret
    revert b
    cases f.outside with
    | system => exact fun b => ⟨b.1, b.2.1⟩
    | quiet => exact fun b => kept_system (o := .quiet) b
  obtain ⟨ready, back⟩ := kept
  have go_on : StaysFor own.leaves s t := stays.trans (back.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun b => no (within _ b), fun b => no (taken_whole block d b)⟩
    · exact .inr err))
  refine rest v t record ⟨t.regs.gpr, out.sp, none, memory t⟩ first back.gives (update t record ret) rfl rfl ⟨rfl, ?_, ?_⟩ t
    ⟨passed, low_trans (low_trans prev.floats (low_run moved)) back.float, go_on⟩ (link ▸ ready) ⟨.refl _, rfl, back.sp.trans height, trivial, fun _ _ => rfl⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    simp only [regs]
  · intro q low has no far
    have atV : memory v q = out.V q := mem q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far

/-- A JUMP WITH WHICH A KNOWN FUNCTION ENDS, into an assumed one. `next`: x30, where the assumed function comes back to; there stands known code. The words are those of `HeapRest.call`. -/
theorem HeapRest.inner {k room distance : Nat} {f : Far} {next : BitVec 64} {c : Library.Contract} (good : E.Safe) (det : CodeDet E.code)
    (caller : Layout.Placed plan E base t width) (there : ∃ w, E.code target w) (ok : KnownCall.tailOK base t i target = true)
    (resume : ∃ w, E.code next w) (lr : out.g[30] = next) (below : out.sp.toNat < s.regs.SP_EL0.toNat)
    (stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room) (level : out.sp.toNat % 16 = 0)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target) (same : f.own = own) (place : Layout.pc base t i ∈ f.places .inner)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q) (d : f.outside.allocates = true → own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .inner (Layout.pc base t i) target h v → Owed E s (.at_ distance) .inner target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) → Behaves f.outside false .inner c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, First origin out v → c.Owes room E v ∧ own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, First origin out v → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t → AfterHeap room out (c.Changes v) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) next w) : HeapRest plan E scope fars own Done s origin h (Layout.pc base t i) out :=
  HeapRest.innerMay good det caller there ok resume lr below stack level hit entry aim same place clear d within (fun v came owed due changes => (assume v came owed due changes).imp_left Behaves.answers) owes rest

/-- `HeapRest.tail`, also for a function that may end the program (`mayEnd`): then only what holds at each return is asked of the assumption. After each return all goes on as there. -/
theorem HeapRest.tailMay {k room distance : Nat} {f : Far} {c : Library.Contract} {signs : Bool} (good : E.Safe) (det : CodeDet E.code)
    (caller : Layout.Placed plan E base t width) (there : ∃ w, E.code target w) (ok : KnownCall.tailOK base t i target = true)
    (lr : out.g[30] = E.ret) (sp : out.sp = s.regs.SP_EL0) (stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room) (level : out.sp.toNat % 16 = 0)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target) (same : f.own = own) (place : Layout.pc base t i ∈ f.places .last)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q) (d : f.outside.allocates = true → own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .last (Layout.pc base t i) target h v → Owed E s (.at_ distance) .last target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) → Answers f.mayEnd f.outside signs .last c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, First origin out v → c.Owes room E v ∧ own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (post : ∀ v t record, First origin out v → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → AfterHeap room out (c.Changes v) ⟨t.regs.gpr, out.sp, none, memory t⟩ → t.regs._PC = E.ret → t.regs.SP_EL0 = s.regs.SP_EL0 → LowFloats s t → StaysFor own.leaves s t →
      Done (⟨k, v, t, record⟩ :: h) t) : HeapRest plan E scope fars own Done s origin h (Layout.pc base t i) out := by
  intro u prev here snap
  obtain ⟨v, moved, log, atV, snapV⟩ := stepB (P := scope h) caller there good det ok here snap
  have regs : v.regs.gpr = out.g := snapV.2.1
  have height : v.regs.SP_EL0 = out.sp := snapV.2.2.1
  have mem : ∀ q, Untagged q → memory v q = out.V q := snapV.2.2.2.2
  have first : First origin out v := ⟨snapV.1, regs, height, mem⟩
  have home : v.regs.gpr[30] = E.ret := by rw [regs, lr]
  have top : v.regs.SP_EL0 = s.regs.SP_EL0 := height.trans sp
  have goes : Goes E (.at_ distance) true target u v := ⟨moved, atV, regs.trans snap.2.1.symm⟩
  have stays := prev.stays.trans (.ofWalks snapV.1)
  obtain ⟨due, block, changes⟩ := owes v first
  obtain ⟨behaves, update⟩ := assume v ⟨u, prev.passed, here, goes, stays⟩
    ⟨atV, ⟨home, top⟩, by rw [height]; exact stays.budget stack fun q b => .inl (clear q b), by rw [height]; exact level⟩ due changes
  refine Sure.intoLast hit (by rw [here.1]; exact place) (by rw [entry, aim]; exact goes) (fun _ => log) top home (by rw [same]; exact behaves.some) ?_
  intro t record ret
  rw [same] at ret
  have came : Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t := by
    cases o : f.outside with
    | quiet => rw [o] at ret; exact ret.1.1
    | system => rw [o] at ret; exact ret.1
  have back := kept_last came (behaves.each t record ret)
  refine post v t record first back.gives (update t record ret) ⟨rfl, ?_, ?_⟩ (came.1.trans home) (came.2.trans top) (low_trans (low_trans prev.floats (low_run moved)) back.float) (stays.trans (back.stays.weaken ?_))
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    simp only [regs]
  · intro q low has no far
    have atV : memory v q = out.V q := mem q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far
  · rintro q (no | err)
    · exact .inl ⟨fun b => no (within _ b), fun b => no (taken_whole block d b)⟩
    · exact .inr err

/-- THE END BY A DIRECT JUMP. The words are those of `HeapRest.jump`. -/
theorem HeapRest.tail {k room distance : Nat} {f : Far} {c : Library.Contract} {signs : Bool} (good : E.Safe) (det : CodeDet E.code)
    (caller : Layout.Placed plan E base t width) (there : ∃ w, E.code target w) (ok : KnownCall.tailOK base t i target = true)
    (lr : out.g[30] = E.ret) (sp : out.sp = s.regs.SP_EL0) (stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room) (level : out.sp.toNat % 16 = 0)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target) (same : f.own = own) (place : Layout.pc base t i ∈ f.places .last)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q) (d : f.outside.allocates = true → own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .last (Layout.pc base t i) target h v → Owed E s (.at_ distance) .last target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) → Behaves f.outside signs .last c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, First origin out v → c.Owes room E v ∧ own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (post : ∀ v t record, First origin out v → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → AfterHeap room out (c.Changes v) ⟨t.regs.gpr, out.sp, none, memory t⟩ → t.regs._PC = E.ret → t.regs.SP_EL0 = s.regs.SP_EL0 → LowFloats s t → StaysFor own.leaves s t →
      Done (⟨k, v, t, record⟩ :: h) t) : HeapRest plan E scope fars own Done s origin h (Layout.pc base t i) out :=
  HeapRest.tailMay good det caller there ok lr sp stack level hit entry aim same place clear d within (fun v came owed due changes => (assume v came owed due changes).imp_left Behaves.answers) owes post
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
