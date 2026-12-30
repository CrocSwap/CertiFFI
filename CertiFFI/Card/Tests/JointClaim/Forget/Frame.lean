/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Unlink

/-! The 16 bytes immediately below SP hold x29 and x30. The remaining 4608 bytes below that frame are available to free. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety.Versions
open Fields
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Tests.Forget CertiFFI.Card.Tests.Forget.Steps.forget
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
variable {plan : AccessPlan} {E : Env} {s : State} {own : Own} {m : H.Held} {i j k : Nat}
  {t : StateSnap} {a b : BitVec 64} {V : Bytes}

abbrev fp (s : State) := s.regs.gpr[29]
abbrev lr0 (s : State) := s.regs.gpr[30]
abbrev frame (s : State) := below s 16
abbrev spill (s : State) := put (memory s) (frame s) 16 (pair (fp s) (lr0 s))
abbrev edited (s : State) (m : H.Held) (k : Nat) := stores s m k (spill s)
def args (s : State) (m : H.Held) := headA s :: (List.range (nodes m).length).map (nodeA s)

theorem headInside : Memory.Inside ends.size ends.parts := by
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> decide
theorem itemInside : Memory.Inside items.node.size items.node.parts := by
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem describeOnly {es : List Item} :
    Only (InAreas (args s m)) (Described s m a b es) := by
  intro W U eq d
  exact ⟨written_only headInside W U (fun q h => eq q ⟨headA s,List.mem_cons_self ..,h⟩) d.1,
    list_only itemInside W U (fun q ⟨A,ma,h⟩ => eq q ⟨A,List.mem_cons_of_mem _ ma,h⟩) d.2⟩

theorem frame_eq (s : State) : frame s = below s 4624 + 4608#64 := by
  unfold frame below
  rw [show BitVec.ofNat 64 4624 = 16#64 + 4608#64 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem frame_off (s : State) :
    s.regs.SP_EL0 + LoadStore.StpPre.offset ⟨1,126,30,31,29⟩ = frame s := by
  unfold frame below
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem lent_eq (s : State) : frame s - 4608#64 = below s 4624 := by
  rw [frame_eq,BitVec.add_sub_cancel]

theorem frame_mem {q : BitVec 64} (h : Claim.bytes (frame s) 16 q) :
    Claim.bytes (below s 4624) 4624 q := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨4608 + i,by omega,by rw [frame_eq, BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem Facts.frameLoc (c : Facts E s own m) : Loc s m 0 4608 (frame s) 16 :=
  ⟨stackA s,c.stackSlot,show 4608+16 ≤ 4624 by decide,frame_eq s⟩

theorem Facts.stackFar (c : Facts E s own m) {q : BitVec 64} (h : Claim.bytes (below s 4624) 4624 q) :
    ¬ own.whole q := by
  have a := c.away
  cases e : hs s m with
  | nil => rw [e] at a; exact a _ c.stackSlot.mem q h
  | cons b bs => rw [e] at a; exact a.1 _ (List.mem_cons_self ..) q h

theorem Facts.offStack (c : Facts E s own m) {q : BitVec 64} (a : InAreas (args s m) q) :
    ¬ Claim.bytes (below s 4624) 4624 q := by
  obtain ⟨A,hA,h⟩ := a
  rcases List.mem_cons.mp hA with e | e
  · subst A; exact c.headSlot.disjoint c.stackSlot c.apart (by decide) h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
    exact (c.nodeSlot (List.mem_range.mp hj)).disjoint c.stackSlot c.apart (by omega) h

theorem Facts.frameBudget (c : Facts E s own m) : ByteBudget E s (frame s) 16 :=
  Library.StackGiven.frame (room := 4608) c.stack (by decide) (by decide)

theorem Facts.frameLevel (c : Facts E s own m) :
    (frame s).toNat < s.regs.SP_EL0.toNat ∧ (frame s).toNat % 16 = 0 := by
  unfold frame below
  have := c.stack.room
  have := c.stack.aligned
  rw [BitVec.toNat_sub_of_le (by change 16 ≤ s.regs.SP_EL0.toNat; omega)]
  change s.regs.SP_EL0.toNat - 16 < _ ∧ (s.regs.SP_EL0.toNat - 16) % 16 = 0
  omega

theorem Facts.spillPerm (c : Facts E s own m) :
    SpanAt (scope s m []) (frame s) 16 16 ∧ stackOK s.regs.SP_EL0 31 ∧ WriteNormalOK E s (frame s) 16 := by
  refine ⟨inScope ⟨c.frameBudget.low,c.frameLevel.2,fun i hi => ⟨_,c.stackSlot.mem,frame_mem ⟨i,hi,rfl⟩⟩⟩,?_,?_⟩
  · intro _
    have a := c.frameBudget.alignBits 1 (by decide)
    change (s.regs.SP_EL0 - 16#64 + 16#64 != ArmFull.Functions.Align_bits (s.regs.SP_EL0 - 16#64 + 16#64) 16) = false at a
    rwa [BitVec.sub_add_cancel] at a
  · rw [frame_eq]
    exact c.stack.bytes.writeNormal16 (k := 288) (by decide)

theorem Facts.spilled (c : Facts E s own m) :
    Described s m (firstOf m) (lastAt m) (nodes m) (spill s) := by
  apply describeOnly _ _ _ c.start
  intro q hq
  apply putEffect
  apply Classical.byContradiction
  intro h
  have l := Nat.lt_of_not_ge h
  apply c.offStack hq
  apply frame_mem
  refine ⟨_,l,?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem Facts.readPrev (c : Facts E s own m) (hk : k < (nodes m).length) :
    SpanAt (scope s m []) (ptr s k + 0#64) 8 8 ∧
      ReadOK s (spill s) (ptr s k + 0#64) 8 (beforeK m k) := by
  have g := c.list.each _ hk
  rw [show beforeK m k = _ from prevAt hk]
  exact ⟨inScope (g.span (c.nodeSlot hk).mem (off := 0) (show 0+8 ≤ 24 by decide) (show 8%8=0 by decide) (by decide)),
    g.loadNow (.inr rfl) (off := 0) (show 0+8 ≤ 24 by decide)
      ((fieldPrev _).view (c.spilled.2.2 k hk).1)⟩

theorem Facts.spillKept (c : Facts E s own m) (hk : k < (nodes m).length) :
    wordView (edited s m k) (frame s) 16 (pair (fp s) (lr0 s)) := by
  have ef := (c.forward hk).1.same c.apart c.frameLoc (.inl (by unfold fi; omega))
    (putEffect (spill s) (fw s m k) 8 (afterK m k))
  have eb := (c.backward hk).1.same c.apart c.frameLoc (.inl (by unfold bi; split <;> omega))
    (putEffect (storeF s m k (spill s)) (bw s m k) 8 (beforeK m k))
  intro i hi
  exact (eb i hi).trans ((ef i hi).trans (putView _ _ 16 _ (by decide) i hi))

theorem Facts.unchanged (c : Facts E s own m) (hk : k < (nodes m).length) :
    OthersUnchanged s (ours s m) (edited s m k) :=
  (c.backward hk).1.other ((c.forward hk).1.other
    (c.frameLoc.other (OthersUnchanged.start _ _) _) _) _
