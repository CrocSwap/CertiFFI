/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SettingValue.Frame
/-! The loop, with a call of `strcmp` in each round. -/
noncomputable section
namespace CertiFFI.Card.Tests.SettingValue
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Joint (Rest CallSite Far History Comes Owed Behaves Known Own)
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Library
open IsaWitness.Release.Export.Entry.CallSafety.Claim.Library (Frame)
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
open Steps.setting_value


/-- At the BL with entry `k`. -/
structure AtCall (L : BitVec 64 → Prop) (s : State) (es : List Item) (k : Nat) (h : k < es.length) (w : StateSnap) : Prop extends Framed L s w where
  x0 : w.g[0] = es[k].ptr
  x1 : w.g[1] = s.regs.gpr[1]
  x19 : w.g[19] = s.regs.gpr[0] + BitVec.ofNat 64 (16 * k)
  x20 : w.g[20] = s.regs.gpr[1]

/-- What stands behind the epilogue, at the `ret`. -/
structure AtEnd (L : BitVec 64 → Prop) (s : State) (r : BitVec 64) (out : StateSnap) : Prop where
  x0 : out.g[0] = r
  link : out.g[30] = s.regs.gpr[30]
  kept : Kept 19 s out.g
  sp : out.sp = s.regs.SP_EL0
  mem : ∀ q, ¬ Library.Stack 544 s q → ¬ L q → out.V q = memory s q

/-- The text at the entry of the called function: still there, outside of its stack and of the library's memory `M`. -/
theorem Str.lent {L M : BitVec 64 → Prop} {E : Env} {s v : State} {w : StateSnap} (inv : Framed L s w) (same : ∀ q, M q → L q) (e : PathCall.Entry E strcmpPC callPC s w v)
    {p : BitVec 64} {xs : List (BitVec 8)} (c : Str L s p xs) : Library.C.Lent M 512 v p (xs ++ [0#8]) := by
  have low := c.low
  have height : v.regs.SP_EL0 = w.sp := e.snap.2.2.1
  refine ⟨c.some, ⟨low, fun i h => ?_, fun i h st => ?_⟩, fun i h m => (c.clear i h).2 (same _ m)⟩
  · have r := c.read i h
    refine ⟨fun j hj => ?_, fun j hj => e.regs.walks.normal (r.normal j hj), r.low⟩
    obtain rfl : j = 0 := by omega
    have un : Untagged (p + BitVec.ofNat 64 i + BitVec.ofNat 64 0) := by
      unfold Untagged
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine (e.memoryAt un).trans (Eq.trans ?_ (r.bytes 0 (by decide)))
    rw [BitVec.add_zero]
    exact inv.mem _ (c.clear i h).1 (c.clear i h).2
  · unfold Library.Stack at st
    rw [height] at st
    exact (c.clear i h).1 (lent_in (F := 32) (room := 512) inv.sp st)

theorem loop {plan : AccessPlan} {E : Env} {s : State} {own : Own} {P : BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop} {es : List Item} {name : List (BitVec 8)}
    (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (given : Given own.whole P E s es name) (same : ∀ h q, own.bytes h q ↔ own.whole q)
    (assume : ∀ h v, Comes .quiet fars own E s (.at_ 0x10008880) .call callPC strcmpPC h v → Owed E s (.at_ 0x10008880) .call strcmpPC 512 v → (Known.contract own h .strcmp).Owes 512 E v →
      Behaves .quiet false .call (Known.contract own h .strcmp) E 512 v own h)
    (atCall : ∀ out : StateSnap, out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 → CallSite plan E fars s 0 callPC strcmpPC 512 out)
    (fin : ∀ hist out, AtEnd own.whole s (pick name es) out → Rest plan E P fars Done s hist (site image 16) out) :
    ∀ (n k : Nat) (h : k < es.length) (w : StateSnap) (hist : History), k + 1 + n = es.length → AtCall own.whole s es k h w → pick name (es.drop k) = pick name es →
      Rest plan E P fars Done s hist (site image 11) w := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro k h w hist len inv left
    have at11 : Steps.setting_value.site image 11 = callPC := by decide +kernel
    have at12 : callPC + 4#64 = Steps.setting_value.site image 12 := by decide +kernel
    rw [at11]
    have both : ∀ {v : State} (e : PathCall.Entry E strcmpPC callPC s w v),
        Library.C.Lent (own.bytes hist) 512 v v.regs.gpr[0] (es[k].text ++ [0#8]) ∧ Library.C.Lent (own.bytes hist) 512 v v.regs.gpr[1] (name ++ [0#8]) := by
      intro v e
      have a0 : v.regs.gpr[0] = es[k].ptr := (e.regs.regs 0 (by decide) (by decide)).trans inv.x0
      have a1 : v.regs.gpr[1] = s.regs.gpr[1] := (e.regs.regs 1 (by decide) (by decide)).trans inv.x1
      rw [a0, a1]
      exact ⟨(given.texts k h).lent inv.toFramed (fun q => (same hist q).mp) e, given.name.lent inv.toFramed (fun q => (same hist q).mp) e⟩
    refine Rest.call (c := Known.contract own hist .strcmp) good det (assume hist) (atCall w inv.sp)
      (fun v e => ⟨_, _, (given.texts k h).nonzero, given.name.nonzero, (both e).1, (both e).2⟩) ?_
    intro v d w' enter gives regs _ behind
    rw [at12]
    have none : ∀ {p : BitVec 64} {xs : List (BitVec 8)}, Library.C.Lent (own.bytes hist) 512 v p xs → Library.Area 0 v p xs :=
      fun x => ⟨x.area.low, x.area.read, fun _ _ ⟨_, lt, _⟩ => Nat.not_lt_zero _ lt⟩
    have order : Library.Order d es[k].text name := gives _ _ (given.texts k h).nonzero given.name.nonzero (none (both enter).1) (none (both enter).2)
    have answer : w'.g[0].setWidth 32 = 0#32 ↔ es[k].text = name := by
      rw [regs]
      refine Iff.trans ⟨fun z => by rw [z]; rfl, fun z => BitVec.eq_of_toInt_eq (z.trans (by decide))⟩ order.equal
    -- What is known behind the call.
    have quiet : ∀ q, (Known.contract own hist .strcmp).Changes v q → ¬ Frame 32 s q := fun q c f => given.away q f ((same hist q).mp c)
    have f' : Framed own.whole s w' :=
      ⟨behind.sp.trans inv.sp,
        fun j hj ge a b => (behind.saved j hj (by omega) b).trans (inv.high j hj ge a b),
        fun q far no => (behind.same q (fun c => no ((same hist q).mp c)) (fun c => far (lent_in (F := 32) (room := 512) inv.sp c))).trans (inv.mem q far no),
        behind.slot (F := 32) inv.sp (by decide) quiet (by decide) inv.s29, behind.slot (F := 32) inv.sp (by decide) quiet (by decide) inv.s30,
        behind.slot (F := 32) inv.sp (by decide) quiet (by decide) inv.s19, behind.slot (F := 32) inv.sp (by decide) quiet (by decide) inv.s20⟩
    have x19 : w'.g[19] = s.regs.gpr[0] + BitVec.ofNat 64 (16 * k) := (behind.saved 19 (by decide) (by decide) (by decide)).trans inv.x19
    have x20 : w'.g[20] = s.regs.gpr[1] := (behind.saved 20 (by decide) (by decide) (by decide)).trans inv.x20
    rw [pick_drop name es k h] at left
    by_cases hit : es[k].text = name
    · -- Found: instructions 12 to 16.
      rw [ite_eq_left hit] at left
      have guard12 : (!cbzIsZero 0 0 w'.g) = false := by
        refine (CompareValue.cbnzW w'.g 0 (by decide) rfl).trans ?_
        exact decide_eq_false (not_not_intro (answer.mpr hit))
      have fit : 16 * k + 8 + 8 ≤ 16 * es.length + 8 := by omega
      have loc : baseOf (path4.after12 image w').g (path4.after12 image w').sp 19 + BitVec.ofInt 64 (8) = s.regs.gpr[0] + BitVec.ofNat 64 (16 * k + 8) := by
        change w'.g[19] + BitVec.ofInt 64 8 = _
        rw [x19]; exact step8 _ _
      have span13 := listSpan given.list given.bytes (16 * k + 8) fit (by omega)
      rw [← loc] at span13
      have perm13 : ReadOK s (path4.after12 image w').V (s.regs.gpr[0] + BitVec.ofNat 64 (16 * k + 8)) 8 es[k].data :=
        moveRead (given.list.data k h) fun j hj => f'.mem _ (given.list.apart _ (listByte _ fit j hj)).1 (given.list.apart _ (listByte _ fit j hj)).2
      rw [← loc] at perm13
      have f13 : Framed own.whole s (path4.after13 image w' es[k].data) := by
        have g : (path4.after13 image w' es[k].data).g = w'.g.setIfInBounds 0 es[k].data :=
          congrArg (fun z => w'.g.setIfInBounds 0 z) (Transfer.loadX _)
        refine ⟨f'.sp, fun j hj ge a b => ?_, f'.mem, f'.s29, f'.s30, f'.s19, f'.s20⟩
        rw [g]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact f'.high j hj ge a b
      have x013 : (path4.after13 image w' es[k].data).g[0] = es[k].data := by
        have g : (path4.after13 image w' es[k].data).g = w'.g.setIfInBounds 0 es[k].data :=
          congrArg (fun z => w'.g.setIfInBounds 0 z) (Transfer.loadX _)
        rw [g]; simp
      have ep := epilogue own.whole P E s given.stack given.frame _ f13
      refine Rest.own (path4.body (img := image) l good det s P w' es[k].data s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
        guard12 span13 perm13 ep.1 ep.2.1 ep.2.2.1 ep.2.2.2.1 ep.2.1 ep.2.2.2.2) ?_
      have res := restored s _ f13 (path4.after13 image w' es[k].data).g es[k].data x013 (fun _ _ _ => rfl)
      refine fin _ _ ⟨res.1.trans left, res.2.1, res.2.2, ?_, f13.mem⟩
      change (path4.after13 image w' es[k].data).sp + BitVec.ofInt 64 32 = _
      rw [f13.sp]; exact BitVec.sub_add_cancel _ _
    · -- Not this one: instructions 12, 8, 9.
      rw [ite_eq_right hit] at left
      have guard12 : (!cbzIsZero 0 0 w'.g) = true := by
        refine (CompareValue.cbnzW w'.g 0 (by decide) rfl).trans ?_
        exact decide_eq_true (fun z => hit (answer.mp z))
      have fit : 16 * (k + 1) + 8 ≤ 16 * es.length + 8 := by omega
      have loc : baseOf (path2.after12 image w').g (path2.after12 image w').sp 19 + BitVec.ofInt 64 (16) = s.regs.gpr[0] + BitVec.ofNat 64 (16 * (k + 1)) := by
        change w'.g[19] + BitVec.ofInt 64 16 = _
        rw [x19]; exact step16 _ _
      have span8 := listSpan given.list given.bytes (16 * (k + 1)) fit (by omega)
      rw [← loc] at span8
      have g8 : ∀ d, (path2.after8 image w' d).g = (w'.g.setIfInBounds 0 d).setIfInBounds 19 (s.regs.gpr[0] + BitVec.ofNat 64 (16 * (k + 1))) := by
        intro d
        rw [← loc]
        exact congrArg (fun z => (w'.g.setIfInBounds 0 z).setIfInBounds 19 _) (Transfer.loadX _)
      have f8 : ∀ d, Framed own.whole s (path2.after8 image w' d) := by
        intro d
        refine ⟨f'.sp, fun j hj ge a b => ?_, f'.mem, f'.s29, f'.s30, f'.s19, f'.s20⟩
        rw [g8]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact f'.high j hj ge a b
      have x08 : ∀ d, (path2.after8 image w' d).g[0] = d := by
        intro d; rw [g8]; simp
      first
        | -- `len` with 0 left: the next entry is the terminator.
          (have endk : es.length = k + 1 := by omega
           have perm8 : ReadOK s (path2.after12 image w').V (s.regs.gpr[0] + BitVec.ofNat 64 (16 * (k + 1))) 8 (0#64 : BitVec 64) := by
             have r := given.list.last
             rw [endk] at r
             exact moveRead r fun j hj => f'.mem _ (given.list.apart _ (listByte _ fit j hj)).1 (given.list.apart _ (listByte _ fit j hj)).2
           rw [← loc] at perm8
           have guard9 : cbzIsZero 1 0 (path2.after8 image w' (0#64)).g = true := by
             exact (CompareValue.cbzX _ 0 (by decide) (x08 _)).trans (by decide)
           have ep := epilogue own.whole P E s given.stack given.frame _ (f8 (0#64))
           refine Rest.own (path2.body (img := image) l good det s P w' (0#64) s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
             guard12 span8 perm8 guard9 ep.1 ep.2.1 ep.2.2.1 ep.2.2.2.1 ep.2.1 ep.2.2.2.2) ?_
           have res := restored s _ (f8 (0#64)) (path2.after8 image w' (0#64)).g (0#64) (x08 _) (fun _ _ _ => rfl)
           have nil : es.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
           rw [nil] at left
           refine fin _ _ ⟨res.1.trans left, res.2.1, res.2.2, ?_, (f8 (0#64)).mem⟩
           change (path2.after8 image w' (0#64)).sp + BitVec.ofInt 64 32 = _
           rw [(f8 (0#64)).sp]; exact BitVec.sub_add_cancel _ _)
        | -- There is a next entry: round again.
          (have next : k + 1 < es.length := by omega
           have perm8 : ReadOK s (path3.after12 image w').V (s.regs.gpr[0] + BitVec.ofNat 64 (16 * (k + 1))) 8 es[k + 1].ptr :=
             moveRead (given.list.name (k + 1) next) fun j hj => f'.mem _ (given.list.apart _ (listByte _ fit j hj)).1 (given.list.apart _ (listByte _ fit j hj)).2
           rw [← loc] at perm8
           have guard9 : cbzIsZero 1 0 (path3.after8 image w' es[k + 1].ptr).g = false := by
             refine (CompareValue.cbzX _ 0 (by decide) (show (path3.after8 image w' es[k + 1].ptr).g[0] = es[k + 1].ptr from x08 _)).trans ?_
             exact decide_eq_false (given.list.nonnull (k + 1) next)
           refine Rest.own (path3.body (img := image) l good det s P w' es[k + 1].ptr guard12 span8 perm8 guard9) ?_
           have g10 : (path3.out image w' es[k + 1].ptr).g = (path3.after8 image w' es[k + 1].ptr).g.setIfInBounds 1 s.regs.gpr[1] :=
             congrArg (fun z => (path3.after8 image w' es[k + 1].ptr).g.setIfInBounds 1 z)
               ((show _ = (path3.after9 image w' es[k + 1].ptr).g[20] from Transfer.copyX _ 20 1 (by decide)).trans
                 (show (path2.after8 image w' es[k + 1].ptr).g[20] = _ by rw [g8]; simp [x20]))
           have inv' : AtCall own.whole s es (k + 1) next (path3.out image w' es[k + 1].ptr) := by
             have base := f8 es[k + 1].ptr
             refine ⟨⟨base.sp, fun j hj ge a b => ?_, base.mem, base.s29, base.s30, base.s19, base.s20⟩, ?_, ?_, ?_, ?_⟩
             · rw [g10]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact base.high j hj ge a b
             · rw [g10]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact x08 _
             · rw [g10]; simp
             · rw [g10]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
               show (path2.after8 image w' es[k + 1].ptr).g[19] = _
               rw [g8]; simp
             · rw [g10]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
               show (path2.after8 image w' es[k + 1].ptr).g[20] = _
               rw [g8]; simp [x20]
           exact ih (k + 1) next _ _ (by omega) inv' left)

end CertiFFI.Card.Tests.SettingValue
end
