import CertiFFI.Card.Tests.JointClaim.SetText.Put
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

abbrev failSnap (img : Image) (s : State) (w : StateSnap) :=
  path1.out img w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[21] s.regs.gpr[22] s.regs.gpr[29] s.regs.gpr[30]
abbrev okSnap (img : Image) (s : State) (w : StateSnap) :=
  path3.out img w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[21] s.regs.gpr[22] s.regs.gpr[29] s.regs.gpr[30]
structure Back (s : State) (w : StateSnap) (x : BitVec 64) : Prop where
  result : w.g[0] = x
  saved : ∀ j (hj : j < 31), 19 ≤ j → w.g[j] = s.regs.gpr[j]
  sp : w.sp = s.regs.SP_EL0

theorem failBack (fr : SavedFrame own s w) : Back s (failSnap img s w) 0 := by
  constructor
  · simp (disch := decide) only [failSnap, path1.out, path1.after27, path1.after26, path1.after25, path1.after24, path1.after11,
      Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne]
    change KitL1.moveWideG .MoveWideOp_Z ⟨0, 0, 0, 0⟩ (Vector.replicate 31 0) = 0#64
    decide +kernel
  · intro j hj lo
    unfold failSnap path1.out path1.after27 path1.after26 path1.after25 path1.after24 path1.after11
    by_cases e19 : j = 19; · subst j; simp
    by_cases e20 : j = 20; · subst j; simp
    by_cases e21 : j = 21; · subst j; simp
    by_cases e22 : j = 22; · subst j; simp
    by_cases e29 : j = 29; · subst j; simp
    by_cases e30 : j = 30; · subst j; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact fr.saved _ _ (by omega) (by omega)
  · change w.sp + BitVec.ofInt 64 48 = _
    rw [fr.sp]; exact BitVec.sub_add_cancel _ _

theorem okBack (fr : SavedFrame own s w) : Back s (okSnap img s w) 1 := by
  constructor
  · simp (disch := decide) only [okSnap, path3.out, path3.after22, path3.after21, path3.after20, path3.after19, path3.after18,
      Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne]
    change KitL1.moveWideG .MoveWideOp_Z ⟨0, 0, 1, 0⟩ (Vector.replicate 31 0) = 1#64
    decide +kernel
  · intro j hj lo
    unfold okSnap path3.out path3.after22 path3.after21 path3.after20 path3.after19 path3.after18
    by_cases e19 : j = 19; · subst j; simp
    by_cases e20 : j = 20; · subst j; simp
    by_cases e21 : j = 21; · subst j; simp
    by_cases e22 : j = 22; · subst j; simp
    by_cases e29 : j = 29; · subst j; simp
    by_cases e30 : j = 30; · subst j; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact fr.saved _ _ (by omega) (by omega)
  · change w.sp + BitVec.ofInt 64 48 = _
    rw [fr.sp]; exact BitVec.sub_add_cancel _ _

theorem okStore (x21 : w.g[21] = holder.base s) (x20 : w.g[20] = p) (x22 : w.g[22] = size s) :
    Saved.Spill (okSnap img s w).V (holder.base s + BitVec.ofNat 64 0) 8 p ∧
    Saved.Spill (okSnap img s w).V (holder.base s + BitVec.ofNat 64 8) 8 (size s) :=
  FrameSlots.storePair (V := w.V)
    ((Versions.storeReg w.g 20 (by decide)).trans x20)
    ((Versions.storeReg w.g 22 (by decide)).trans x22)
    (congrArg (· + BitVec.ofNat 64 0) x21)

theorem okOff (x21 : w.g[21] = holder.base s) {q : BitVec 64} (no : ¬ bytes (holder.base s) 16 q) :
    (okSnap img s w).V q = w.V q := by
  have addr : baseOf w.g w.sp 21 + BitVec.ofInt 64 0 = holder.base s := (BitVec.add_zero _).trans x21
  unfold okSnap path3.out path3.after22 path3.after21 path3.after20 path3.after19 path3.after18
  simp only [addr]
  exact offPatch no

theorem failPath (a : Facts E s own m) (l : Steps.set_text.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (fr : SavedFrame own s w) (st : StaysFor own.leaves s t) (zero : w.g[0] = 0#64) :
    RecordedContractN plan E (touch s m h) 5 (site img 11) (site img 28)
      (atSnap t w) (atSnap t (failSnap img s w)) := by
  have grant := st.budget a.frame fun q b => .inl (a.clear q (Library.frame_stack b))
  have sp0 := fr.sp.trans (BitVec.add_zero _).symm
  have p16 : w.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
  have p32 : w.sp + BitVec.ofInt 64 32 = frameBase s + BitVec.ofNat 64 32 := FrameSlots.move sp0 (by decide +kernel)
  have a16 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) p16
  have a32 := FrameSlots.grantAt grant 32 16 8 (by decide) (by decide) (by decide) p32
  have a0 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp0
  have al := FrameSlots.aligned grant 0 (by decide) sp0
  exact path1.body (img := img) l good det t _ w _ _ _ _ _ _
    ((CompareValue.cbzX (g := w.g) (r := 0#5) (by decide) zero).trans (by decide))
    (stack_scope h a16.1) al (FrameSlots.readPair grant (by decide) p16 fr.slots.x19 fr.slots.x20)
    (stack_scope h a32.1) al (FrameSlots.readPair grant (by decide) p32 fr.slots.x21 fr.slots.x22)
    (stack_scope h a0.1) al (FrameSlots.readPair grant (by decide) sp0 fr.slots.fp fr.slots.lr)

theorem okPath (a : Facts E s own m) (l : Steps.set_text.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (fr : SavedFrame own s w) (st : StaysFor own.leaves s t) (x21 : w.g[21] = holder.base s) :
    RecordedContractN plan E (touch s m h) 5 (site img 18) (site img 23)
      (atSnap t w) (atSnap t (okSnap img s w)) := by
  have slots : Slots s (okSnap img s w).V :=
    fr.slots.transport fun q stk => okOff x21 (fun b => a.boxFar q b stk)
  have addr : baseOf w.g w.sp 21 + BitVec.ofInt 64 0 = holder.base s + BitVec.ofNat 64 0 :=
    congrArg (· + BitVec.ofNat 64 0) x21
  have write := a.box.store (off := 0) (n := 16) (by decide) (by decide)
  have permitted : ∀ j < 16, own.leaves (holder.base s + BitVec.ofNat 64 0 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_zero]
    exact fun j hj => .inl (a.boxAway _ ⟨j,hj,rfl⟩)
  have grant := st.budget a.frame fun q b => .inl (a.clear q (Library.frame_stack b))
  have sp0 := fr.sp.trans (BitVec.add_zero _).symm
  have p16 : w.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
  have p32 : w.sp + BitVec.ofInt 64 32 = frameBase s + BitVec.ofNat 64 32 := FrameSlots.move sp0 (by decide +kernel)
  have a16 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) p16
  have a32 := FrameSlots.grantAt grant 32 16 8 (by decide) (by decide) (by decide) p32
  have a0 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp0
  have al := FrameSlots.aligned grant 0 (by decide) sp0
  refine path3.body (img := img) l good det t _ w _ _ _ _ _ _ ?_ ?_
    (stack_scope h a16.1) al (FrameSlots.readPair grant (by decide) p16 slots.x19 slots.x20)
    (stack_scope h a32.1) al (FrameSlots.readPair grant (by decide) p32 slots.x21 slots.x22)
    (stack_scope h a0.1) al (FrameSlots.readPair grant (by decide) sp0 slots.fp slots.lr)
  · rw [addr]
    exact fromAreas _ (a.box.span (w := true) (by simp [regions]; exact .inr rfl) (by decide) (by decide) (by decide))
  · rw [addr]
    exact ⟨⟨st.write _ _ permitted write.access, write.inW⟩, fun j hj => st.normal _ (permitted j hj) (write.normal j hj)⟩
end CertiFFI.Card.Tests.SetText
end
