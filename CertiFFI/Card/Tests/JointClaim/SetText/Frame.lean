import CertiFFI.Card.Tests.JointClaim.SetText.Statement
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
open IsaWitness.Release.Export.Entry.CallSafety
set_option maxHeartbeats 1500000
variable {E : Env} {plan : AccessPlan} {base : BitVec 64} {s t u v : State} {m : header.Held} {own : Own} {img : Image} {w z : StateSnap} {h : History} {p : BitVec 64}
theorem loc0 (s : State) :
    (initial s).sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩ =
      frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 48) (by decide +kernel)

theorem loc2 (s : State) :
    (path0.after1 img (initial s)).sp + BitVec.ofInt 64 16 =
      frameBase s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)

theorem loc5 (s : State) :
    (path0.after4 img (initial s)).sp + BitVec.ofInt 64 32 =
      frameBase s + BitVec.ofNat 64 32 :=
  FrameSlots.move (loc0 s) (by decide +kernel)

theorem saved_after1 (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) :
    (path0.after1 img (initial s)).g[j] = s.regs.gpr[j] := by
  change (s.regs.gpr.setIfInBounds 29 _)[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem after4_regs (s : State) :
    (path0.after4 img (initial s)).g =
    ((path0.after1 img (initial s)).g.setIfInBounds 19 s.regs.gpr[1]).setIfInBounds 1 s.regs.gpr[2] := by
  have h3 : (path0.after3 img (initial s)).g =
      (path0.after1 img (initial s)).g.setIfInBounds 19 s.regs.gpr[1] := by
    refine congrArg ((path0.after1 img (initial s)).g.setIfInBounds 19 ·)
      ((Transfer.copyX (path0.after2 img (initial s)).g 1 19 (by decide)).trans (saved_after1 (img := img) s 1 (by decide) (by decide)))
  refine congr (congrArg (fun g : Vector (BitVec 64) 31 => g.setIfInBounds 1) h3)
    ((Transfer.copyX (path0.after3 img (initial s)).g 2 1 (by decide)).trans ?_)
  change (path0.after3 img (initial s)).g[2] = _
  rw [h3]
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
  exact saved_after1 (img := img) s 2 (by decide) (by decide)

theorem saved_after4 (s : State) (j : Nat) (hj : j < 31) (n : j ≠ 29) (n' : j ≠ 19) (l : j ≠ 1) :
    (path0.after4 img (initial s)).g[j] = s.regs.gpr[j] := by
  rw [after4_regs]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact saved_after1 (img := img) s j hj n

abbrev beforeGet (img : Image) (s : State) (m : header.Held) := path0.out img (initial s) (getPtr m)
theorem entry_regs (img : Image) (s : State) (m : header.Held) :
    let g := (beforeGet img s m).g
    (path0.after7 img (initial s)).g[19] = pool.base s ∧
    g[0] = pool.base s ∧ g[1] = size s ∧ g[2] = getPtr m ∧
    g[19] = pool.base s ∧ g[21] = holder.base s ∧ g[22] = size s ∧
    ∀ j (hj : j < 31), 23 ≤ j → j < 29 → g[j] = s.regs.gpr[j] := by
  intro g
  have e6 : (path0.after6 img (initial s)).g =
      (path0.after4 img (initial s)).g.setIfInBounds 22 s.regs.gpr[2] :=
    congrArg ((path0.after4 img (initial s)).g.setIfInBounds 22 ·)
      ((Transfer.copyX (path0.after4 img (initial s)).g 2 22 (by decide)).trans (saved_after4 (img := img) s 2 (by decide) (by decide) (by decide) (by decide)))
  have e7 : (path0.after7 img (initial s)).g =
      (path0.after6 img (initial s)).g.setIfInBounds 21 s.regs.gpr[0] := by
    refine congrArg ((path0.after6 img (initial s)).g.setIfInBounds 21 ·)
      ((Transfer.copyX (path0.after6 img (initial s)).g 0 21 (by decide)).trans ?_)
    change (path0.after6 img (initial s)).g[0] = _
    rw [e6]
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    exact saved_after4 (img := img) s 0 (by decide) (by decide) (by decide) (by decide)
  have e8 : (path0.after8 img (initial s) (getPtr m)).g =
      (path0.after7 img (initial s)).g.setIfInBounds 2 (getPtr m) :=
    congrArg ((path0.after7 img (initial s)).g.setIfInBounds 2 ·) (Transfer.loadX _)
  have e9 : g = (path0.after8 img (initial s) (getPtr m)).g.setIfInBounds 0 s.regs.gpr[1] := by
    refine congrArg ((path0.after8 img (initial s) (getPtr m)).g.setIfInBounds 0 ·)
      ((Transfer.copyX (path0.after8 img (initial s) (getPtr m)).g 19 0 (by decide)).trans ?_)
    change (path0.after8 img (initial s) (getPtr m)).g[19] = _
    simp (disch := decide) only [e8, e7, e6, after4_regs, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  have p : pool.base s = s.regs.gpr[1] := arg_of s 1 (by decide)
  have b : holder.base s = s.regs.gpr[0] := arg_of s 0 (by decide)
  have n : size s = s.regs.gpr[2] := arg_of s 2 (by decide)
  simp (disch := decide) only [e9, e8, e7, e6, after4_regs, p, b, n,
    Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, true_and]
  intro j hj lo hi
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact saved_after1 (img := img) s j hj (by omega)

structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  x20 : Saved.Spill V (frameBase s + BitVec.ofNat 64 24) 8 s.regs.gpr[20]
  x21 : Saved.Spill V (frameBase s + BitVec.ofNat 64 32) 8 s.regs.gpr[21]

  x22 : Saved.Spill V (frameBase s + BitVec.ofNat 64 40) 8 s.regs.gpr[22]

theorem entry_memory (img : Image) (s : State) (m : header.Held) :
    Slots s (beforeGet img s m).V ∧
    Versions.Effect (memory s) (beforeGet img s m).V (frameBase s) 48 := by
  have v1 : (path0.after1 img (initial s)).V =
      patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have s01 : Saved.Spill (path0.after1 img (initial s)).V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧
      Saved.Spill (path0.after1 img (initial s)).V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
    rw [v1]
    exact FrameSlots.storePair (V := (initial s).V)
      ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl)
      ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s)
  have e1 : Versions.Effect (memory s) (path0.after1 img (initial s)).V (frameBase s) 48 := by
    rw [v1]
    exact FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _
  have v2 : (path0.after2 img (initial s)).V =
      patch (path0.after1 img (initial s)).V ((path0.after1 img (initial s)).sp + BitVec.ofInt 64 16) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr (path0.after1 img (initial s)).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (KitL1.onGpr (path0.after1 img (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  have s2 : Saved.Spill (path0.after2 img (initial s)).V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19] ∧
      Saved.Spill (path0.after2 img (initial s)).V (frameBase s + BitVec.ofNat 64 24) 8 s.regs.gpr[20] := by
    rw [v2]
    exact FrameSlots.storePair (V := (path0.after1 img (initial s)).V)
      ((Versions.storeReg (path0.after1 img (initial s)).g 19 (by decide)).trans (saved_after1 (img := img) s 19 (by decide) (by decide)))
      ((Versions.storeReg (path0.after1 img (initial s)).g 20 (by decide)).trans (saved_after1 (img := img) s 20 (by decide) (by decide))) (loc2 (img := img) s)
  have s2fp : Saved.Spill (path0.after2 img (initial s)).V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := by
    rw [v2]
    exact FrameSlots.carry s01.1 (by decide) (by decide) (loc2 (img := img) s) _
  have s2lr : Saved.Spill (path0.after2 img (initial s)).V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
    rw [v2]
    exact FrameSlots.carry s01.2 (by decide) (by decide) (loc2 (img := img) s) _
  have e2 : Versions.Effect (memory s) (path0.after2 img (initial s)).V (frameBase s) 48 := by
    rw [v2]
    exact FrameSlots.effect e1 (by decide) (by decide) (loc2 (img := img) s) _
  have view : (beforeGet img s m).V =
      patch (path0.after2 img (initial s)).V ((path0.after4 img (initial s)).sp + BitVec.ofInt 64 32) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (KitL1.onGpr (path0.after4 img (initial s)).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (KitL1.onGpr (path0.after4 img (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  have last := FrameSlots.storePair (V := (path0.after2 img (initial s)).V)
    ((Versions.storeReg (path0.after4 img (initial s)).g 21 (by decide)).trans (saved_after4 (img := img) s 21 (by decide) (by decide) (by decide) (by decide)))
    ((Versions.storeReg (path0.after4 img (initial s)).g 22 (by decide)).trans (saved_after4 (img := img) s 22 (by decide) (by decide) (by decide) (by decide)))
    (loc5 (img := img) s)
  refine ⟨⟨FrameSlots.carry s2fp (by decide) (by decide) (loc5 (img := img) s) _,
    FrameSlots.carry s2lr (by decide) (by decide) (loc5 (img := img) s) _,
    FrameSlots.carry s2.1 (by decide) (by decide) (loc5 (img := img) s) _,
    FrameSlots.carry s2.2 (by decide) (by decide) (loc5 (img := img) s) _,
    last.1, last.2⟩, ?_⟩
  exact FrameSlots.effect e2 (by decide) (by decide) (loc5 (img := img) s) _

theorem Slots.after {out w : StateSnap} {changes : BitVec 64 → Prop}
    (h : Slots s out.V) (after : AfterHeap 64 out changes w) (sp : out.sp = frameBase s)
    (grant : ByteBudget E s (frameBase s) 48)
    (clear : ∀ q, changes q → ¬ InFootX (frameBase s) 48 q) : Slots s w.V :=
  ⟨after.slot sp grant (by decide) clear (by decide) h.fp,
   after.slot sp grant (by decide) clear (by decide) h.lr,
   after.slot sp grant (by decide) clear (by decide) h.x19,
   after.slot sp grant (by decide) clear (by decide) h.x20,
   after.slot sp grant (by decide) clear (by decide) h.x21,
   after.slot sp grant (by decide) clear (by decide) h.x22⟩

structure SavedFrame (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = frameBase s
  saved : ∀ j (hj : j < 31), 23 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  slots : Slots s w.V
  far : OutsideFrame own s w.V

theorem SavedFrame.afterCall {out w : StateSnap} {changes : BitVec 64 → Prop}
    (frame : SavedFrame own s out) (after : AfterHeap 64 out changes w)
    (clear : Clear own s) (grant : ByteBudget E s (frameBase s) 48)
    (lib : ∀ q, changes q → own.whole q) : SavedFrame own s w :=
  ⟨after.sp.trans frame.sp,
   fun j hj lo hi => (after.saved j hj (by omega) (by omega)).trans (frame.saved j hj lo hi),
   frame.slots.after after frame.sp grant (fun q ch inside => clear q (Library.frame_stack inside) (lib q ch)),
   after.far frame.sp lib frame.far⟩

theorem stack_scope (h : History) {p : BitVec 64} {n a : Nat}
    (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (frameBase s) 48) p n a) :
    CertiFFI.Card.Interrupt.SpanAt (touch s m h) p n a := by
  refine ⟨span.low, span.aligned, ?_⟩
  intro i hi
  have hit := Library.frame_stack (s := s) (F := 48) (room := 64) (span.covers i hi)
  exact .inl ⟨⟨⟨true, below s 112, 112⟩, List.mem_cons_self, hit⟩, block_empty m _⟩

def finalMem (s : State) (z : StateSnap) : Bytes :=
  fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (z.V q) (memory s q)

theorem finalMem_untagged {s : State} {z : StateSnap} {q : BitVec 64} (lo : KitMem.Untagged q) :
    finalMem s z q = z.V q := by
  simp only [finalMem, ite_eq_left lo]

theorem finalMem_tagged {s : State} {z : StateSnap} {q : BitVec 64} (hi : ¬ KitMem.Untagged q) :
    finalMem s z q = memory s q := by
  simp only [finalMem, ite_eq_right hi]

end CertiFFI.Card.Tests.SetText
end
