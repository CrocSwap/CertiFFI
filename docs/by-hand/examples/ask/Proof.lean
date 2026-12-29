/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointVectorJump
import OpenDoor.ask
import OpenDoor.ask.Paths
import CertiFFI.Card.Entry.CallSafety.TransferOps
/-! `return f();` for a function f that returns a double and that nobody knows: gcc makes it a jump through a register. If f answers only with numbers for which R holds, so does `ask`. -/
noncomputable section
namespace OpenDoor.ask
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Interrupt (SpanAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
open Steps.ask
/-- What is ASSUMED about the function behind x0, at the last jump: one double back in d0, the calling convention, at most 512 bytes of stack, and no other byte that we know is changed. -/
abbrev desc : Described :=
  { answer := .void, float := some 64, allowed := fun _ _ => True }
abbrev callback : Assumption :=
  { entry := .behind (.reg 0), room := 512, calls := [], jumps := [0x5d4], says := .described desc }
abbrev header : Header :=
  { code := code, assumed := [callback], free18 := true, kept := 18, vectors := .float [] (some 64), answer := .void }

abbrev Property := BitVec 64 → Prop
def replies (R : Property) : desc.Model := fun _ _ out => R out.float ∧ out.fresh = []
def allowed (a : header.Seen) (_ : header.Held) := a.x 0 ≠ 0
/-- What the other function answers, our function answers, too. -/
def value (R : Property) (_ : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  ∃ y : BitVec 64, R y ∧ e = .returns ⟨(), y, ⟨(),(),(),(),(),()⟩, []⟩
theorem sound : header.sound 512 = true := by decide +kernel
theorem mov (img : Image) (t : StateSnap) : (path0.out img t).g = t.g.setIfInBounds 16 t.g[0] :=
  congrArg (fun x => t.g.setIfInBounds 16 x) (Transfer.copyX t.g 0 16 (by decide))

open IsaWitness.Std.Simd (bank Enabled) in
/-- The jump is really made. If it were not, the assumption would hold for a function that promises `False`, too, and then the end would be false. -/
theorem reached {plan : AccessPlan} {E : Env} {s : State} (R : Property) (base : BitVec 64) (own : Own) (l : Steps.ask.Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (site (image base) 0) s) (link : s.regs.gpr[30] = E.ret) (fp : s.regs.FPCR = 0#64) (on : Enabled s) (stack : StackGiven 512 E s) (there : ∃ w, E.code s.regs.gpr[0] w) :
    ∃ v, Comes .quiet [callback.far base own s] own E s (.behind (.reg 0)) .last (base + BitVec.ofNat 64 0x5d4) s.regs.gpr[0] [] v ∧
      Owed E s (.behind (.reg 0)) .last s.regs.gpr[0] 512 v ∧ (callback.contract (replies R) header.caller base own []).Owes 512 E v := by
  refine Classical.byContradiction fun no => ?_
  let img := image base
  have at1 : site img 1 = base + BitVec.ofNat 64 0x5d4 := by
    change base + 0x5d0#64 + 0#64 + 4#64 = _
    rw [BitVec.add_zero, BitVec.add_assoc]; rfl
  have all : RestFp plan E (InAreas [⟨true, below s 512,512⟩]) [callback.far base own s] (fun _ _ => False) s [] (site img 0) ⟨initial s, bank s⟩ := by
    have ok : ((List.range Steps.ask.listing.count).all fun i => SimdRecord.keepsVectors (Steps.ask.listing.op i)) = true := by decide +kernel
    refine RestFp.scalar l ok (fun _ L => path0.body (img := img) L good det s _ (initial s)) ?_
    let out := path0.out img (initial s)
    have row : JumpSite E [callback.far base own s] s 0 (.reg 0) (site img 1) s.regs.gpr[0] 16 512 out := by
      refine ⟨⟨_,rfl,rfl,rfl,rfl,List.mem_singleton.mpr at1⟩,l.code 1 (by decide),there,by decide,?_,?_,rfl,stack.bytes,stack.aligned⟩
      · change (path0.out img (initial s)).g[16] = _
        rw [mov, Vector.getElem_setIfInBounds_self]; rfl
      · unfold out; rw [mov,Vector.getElem_setIfInBounds_ne _ (by decide)]; rfl
    have saved : SavedGpr s out.g := by
      intro j hj ge _
      unfold out
      rw [mov,Vector.getElem_setIfInBounds_ne _ (by omega)]; rfl
    refine RestFp.jump (c := { callback.contract (replies R) header.caller base own [] with Gives := fun _ _ => False }) (own := own) (signs := false) good det link
      (fun v came due owe => absurd ⟨v, at1 ▸ came, due, owe⟩ no)
      row (by decide +kernel) saved (.refl _) ?_ (fun _ _ no _ _ => no.elim) (fun _ _ _ _ back => back.gives.elim)
    intro v _ _ zero
    refine ⟨⟨nofun,fun _ => zero,⟨(),(),(),(),(),(),()⟩,⟨trivial,trivial,trivial,trivial,trivial,trivial⟩,?_,nofun⟩,trivial⟩
    intro i j hi hj lt
    have : j < 1 := hj
    omega
  obtain ⟨_, _, _, bad⟩ := Sure.way (all s ⟨rfl, .start⟩ start ⟨⟨startSnap s, rfl, on⟩, fp⟩)
  exact bad

theorem works (R : Property) (base : BitVec 64) :
    WorksJoint header (replies R, ()) base allowed (fun _ _ => 512) none (value R) := by
  classical
  refine ⟨nofun, ?_⟩
  intro plan E s loaded_ good det start own hid m hs prem
  let img := image base
  have l : Steps.ask.Loaded img plan E := loaded_
  obtain ⟨_, ⟨assume, _⟩, _, ⟨_, _, _, fp, _⟩, nz, lent, _⟩ := prem
  have stack : StackGiven 512 E s := lent (by decide : (512 : Nat) ≠ 0)
  obtain ⟨there, _, assume⟩ := assume nz
  have at1 : site img 1 = base + BitVec.ofNat 64 0x5d4 := by
    change base + 0x5d0#64 + 0#64 + 4#64 = _
    rw [BitVec.add_zero, BitVec.add_assoc]; rfl
  refine RestFp.ends (all := [⟨true, below s 512,512⟩]) (far := callback.far base own s) (more := []) (lands := [])
    start (startSnap s) fp fun _ link => ?_
  have ok : ((List.range Steps.ask.listing.count).all fun i => SimdRecord.keepsVectors (Steps.ask.listing.op i)) = true := by decide +kernel
  refine RestFp.scalar l ok (fun _ L => path0.body (img := img) L good det s _ (initial s)) ?_
  let out := path0.out img (initial s)
  have row : JumpSite E [callback.far base own s] s 0 (.reg 0) (site img 1) s.regs.gpr[0] 16 512 out := by
    refine ⟨⟨_,rfl,rfl,rfl,rfl,List.mem_singleton.mpr at1⟩,l.code 1 (by decide),there,by decide,?_,?_,rfl,stack.bytes,stack.aligned⟩
    · change (path0.out img (initial s)).g[16] = _
      rw [mov, Vector.getElem_setIfInBounds_self]; rfl
    · unfold out; rw [mov,Vector.getElem_setIfInBounds_ne _ (by decide)]; rfl
  have saved : SavedGpr s out.g := by
    intro j hj ge _
    unfold out
    rw [mov,Vector.getElem_setIfInBounds_ne _ (by omega)]; rfl
  let c := callback.contract (replies R) header.caller base own []
  refine RestFp.jump (c := c) (own := own) (signs := false) good det link
    (fun v came due owe => (assume .last 0x5d4 (List.mem_singleton.mpr rfl) [] v (at1 ▸ came) due owe nofun).1)
    row (by decide +kernel) saved (.refl _) ?_ (fun _ _ gives on zero => ⟨gives.2.2.1 on, gives.2.2.2 zero⟩) ?_
  · intro v _ _ zero
    refine ⟨⟨nofun,fun _ => zero,⟨(),(),(),(),(),(),()⟩,⟨trivial,trivial,trivial,trivial,trivial,trivial⟩,?_,nofun⟩,trivial⟩
    intro i j hi hj lt
    have : j < 1 := hj
    omega
  intro v t handed _ back stop sp regs floats on zero
  obtain ⟨ans, ⟨rel,_⟩, _, result, _⟩ := back.gives.1.2 E ⟨(),(),(),(),(),(),()⟩ ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩
  let V := fun q => if Untagged q then memory t q else memory s q
  refine ⟨on, fun _ => trivial, _, ⟨ans.float, rel, rfl⟩, fun _ => ⟨stop,floats⟩, t.regs.gpr,V,rfl,
    ⟨handed.walk.trans back.walk,rfl,sp,trivial,fun q hq => (ite_eq_left hq).symm⟩,
    ?_,by simp [AllPoint],trivial,nofun,zero,result,?_,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · intro j hj ge ne free
    exact regs j hj (by have : 18 ≤ j := ge; have := free rfl; omega) ne
  · intro q far
    by_cases hq : Untagged q
    · have no : ¬ c.Changes v q := by
        rintro ((h | ⟨_,_,_,_,mem,_⟩) | h)
        · cases h.1
        · cases mem
        · cases h
      have outside : ¬ Library.Stack 512 v q := by
        unfold Library.Stack
        rw [handed.sp]
        exact far _ (List.mem_cons_self ..) rfl
      exact (ite_eq_left hq).trans ((back.same q hq no outside).trans (handed.mem q hq))
    · exact ite_eq_right hq

end OpenDoor.ask
end
