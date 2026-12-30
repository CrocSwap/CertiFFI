/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import OpenDoor.copy_text.Paths
import OpenDoor.copy_text
/-! Our own example: `char *copy_text(const char *s) { size_t n = strlen(s) + 1; char *p = malloc(n); if (!p) return 0; memcpy(p, s, n); return p; }`. CONDITIONAL on `strlen`, `malloc` and `memcpy`: assumed, not proved. -/
noncomputable section
namespace OpenDoor.copy_text
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-! ## The header, and what the function gives back -/
/-- The three functions of the C library, each by the address in its BL. 4608 bytes of stack are the author's number: a small number assumes more. -/
def strlen : Assumption := { entry := .at_ 0x100001c0, room := 4608, calls := [0x10000154], says := .library .strlen }
/-- `outside` says that it hands out a new block of as many bytes as x0 holds. -/
def malloc : Assumption := { entry := .at_ 0x10000210, room := 4608, calls := [0x10000160], outside := .system (.gives (.reg 0)), says := .library .malloc }
def memcpy : Assumption := { entry := .at_ 0x100001f0, room := 4608, calls := [0x10000174], says := .library .memcpy }
/-- x0: a text that ends with a zero byte. -/
abbrev header : Header :=
  { code := fun _ => code, arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩], assumed := [strlen, malloc, memcpy], free18 := true, kept := 18, answer := .bits 0 0 64 }
def left (m : header.Held) : header.Left := ⟨(), ((), ()), (), (), (), ()⟩
/-- NULL, and nothing is left behind; or the address of a new block that is ours, as long as the text with its zero byte, with the same bytes. The last part of `.returns`, `fresh`, names EVERY new block that is left at the end: its address and its bytes. The caller must free it. -/
def value (_ : header.Seen) (m : header.Held) (e : End header) : Prop :=
  e = .returns ⟨0#64, (), left m, []⟩ ∨ ∃ p : BitVec 64, p ≠ 0#64 ∧ e = .returns ⟨p, (), left m, [⟨p, m.arrays.1.map some⟩]⟩
/-- C asks for it, and the contract of `strlen` does. -/
def allowed (x : header.Seen) (_ : header.Held) : Prop := x.x 0 ≠ 0#64
theorem header_sound : header.sound 4656 = true := by decide +kernel

open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open Steps.copy_text
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev srcPtr (s : State) := arg 64 s 0
abbrev calls (s : State) (own : Own) :=
  [strlen.far 0 own s, malloc.far 0 own s, memcpy.far 0 own s]
abbrev touch (s : State) (m : header.Held) :=
  header.scope (header.allAreas 0 s () 4656 m ++ []) []
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 48
abbrev targets : List (BitVec 64) := [0x100001c0, 0x10000210, 0x100001f0]

variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}

theorem noFar (only : OnlyThese plan [code]) : NoFar plan (calls s own) := by
  intro f mf x row
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  obtain rfl := List.mem_singleton.mp mc
  have outside : ∀ i : Fin code.text.count,
      0x100001c0#64 ≠ Layout.pc code.pc code.text i ∧
      0x10000210#64 ≠ Layout.pc code.pc code.text i ∧
      0x100001f0#64 ≠ Layout.pc code.pc code.text i := by
    decide +kernel
  simp only [calls, List.mem_cons, List.not_mem_nil, or_false] at mf
  rcases mf with rfl | rfl | rfl
  · exact (outside ⟨i, hi⟩).1 e
  · exact (outside ⟨i, hi⟩).2.1 e
  · exact (outside ⟨i, hi⟩).2.2 e

theorem loc0 (s : State) :
    (initial s).sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩ =
      frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 48) (by decide +kernel)

theorem loc2 (s : State) :
    (path0.after1 image (initial s)).sp + BitVec.ofInt 64 16 =
      frameBase s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)

theorem loc3 (s : State) :
    baseOf (path0.after2 image (initial s)).g (path0.after2 image (initial s)).sp 31 +
      BitVec.ofInt 64 32 = frameBase s + BitVec.ofNat 64 32 :=
  FrameSlots.move (loc0 s) (by decide +kernel)

theorem stack_at (s : State) : (path0.out image (initial s)).sp = frameBase s :=
  (loc0 s).trans (BitVec.add_zero _)

theorem saved_after1 (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) :
    (path0.after1 image (initial s)).g[j] = s.regs.gpr[j] := by
  change (s.regs.gpr.setIfInBounds 29 _)[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem entry_regs (s : State) :
    (path0.out image (initial s)).g[0] = srcPtr s ∧
    (path0.out image (initial s)).g[21] = srcPtr s ∧
    ∀ j (hj : j < 31), 22 ≤ j → j < 29 → (path0.out image (initial s)).g[j] = s.regs.gpr[j] := by
  have val : (path0.out image (initial s)).g =
      (path0.after1 image (initial s)).g.setIfInBounds 21 (path0.after1 image (initial s)).g[0] := by
    unfold path0.out path0.after4 path0.after3 path0.after2
    rw [Transfer.copyX _ _ _ (by decide)]
    rfl
  rw [val]
  refine ⟨?_, ?_, ?_⟩
  · simp [saved_after1 s 0 (by decide) (by decide)]; rfl
  · simp [saved_after1 s 0 (by decide) (by decide)]; rfl
  · intro j hj lo hi
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact saved_after1 s j hj (by omega)

theorem path1_regs (w : StateSnap) {k : Nat} (h0 : w.g[0] = BitVec.ofNat 64 k) :
    (path1.out image w).g[0] = BitVec.ofNat 64 (k + 1) ∧
    (path1.out image w).g[20] = BitVec.ofNat 64 (k + 1) ∧
    ∀ j (hj : j < 31), j ≠ 0 → j ≠ 20 → (path1.out image w).g[j] = w.g[j] := by
  have sum : (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 20, 0, 1, 0⟩ : AddSubImm.Fields)
      (snapRegs (site image 6) w.g w.sp 0#4)).1 = BitVec.ofNat 64 (k + 1) := by
    refine (Transfer.addImm w.g (site image 6) w.sp 20#5 0#5 1#12 (by decide)).trans ?_
    rw [show w.g[(0#5 : BitVec 5).toNat] = BitVec.ofNat 64 k from h0]
    simp [BitVec.ofNat_add]
  have val : (path1.out image w).g =
      (w.g.setIfInBounds 20 (BitVec.ofNat 64 (k + 1))).setIfInBounds 0 (BitVec.ofNat 64 (k + 1)) := by
    unfold path1.out path1.after7 path1.after6
    rw [sum, Transfer.copyX _ _ _ (by decide)]
    simp
    rfl
  rw [val]
  refine ⟨by simp, by simp, ?_⟩
  intro j hj ne0 ne20
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem path2_after9_g (w : StateSnap) :
    (path2.after9 image w).g = w.g.setIfInBounds 19 w.g[0] := by
  unfold path2.after9
  rw [Transfer.copyX _ _ _ (by decide)]
  rfl

theorem path2_guard (w : StateSnap) (hz : w.g[0] = 0#64) :
    cbzIsZero 1 0 (path2.after9 image w).g = true := by
  refine (CompareValue.cbzX (g := (path2.after9 image w).g) (r := 0#5) (v := 0#64) (by decide) ?_).trans (by decide)
  rw [path2_after9_g]
  simpa using hz

theorem path3_after9_g (w : StateSnap) :
    (path3.after9 image w).g = w.g.setIfInBounds 19 w.g[0] := by
  unfold path3.after9
  rw [Transfer.copyX _ _ _ (by decide)]
  rfl

theorem path3_guard (w : StateSnap) (hnz : w.g[0] ≠ 0#64) :
    cbzIsZero 1 0 (path3.after9 image w).g = false := by
  refine (CompareValue.cbzX (g := (path3.after9 image w).g) (r := 0#5) (v := w.g[0]) (by decide) ?_).trans (decide_eq_false hnz)
  rw [path3_after9_g]
  simp

theorem path3_regs (w : StateSnap) :
    (path3.out image w).g[0] = w.g[0] ∧
    (path3.out image w).g[1] = w.g[21] ∧
    (path3.out image w).g[2] = w.g[20] ∧
    (path3.out image w).g[19] = w.g[0] ∧
    ∀ j (hj : j < 31), 22 ≤ j → j < 29 → (path3.out image w).g[j] = w.g[j] := by
  have val : (path3.out image w).g =
      (((w.g.setIfInBounds 19 w.g[0]).setIfInBounds 2 w.g[20]).setIfInBounds 1 w.g[21]) := by
    unfold path3.out path3.after12 path3.after11 path3.after10
    rw [Transfer.copyX _ _ _ (by decide), Transfer.copyX _ _ _ (by decide)]
    change (((path3.after9 image w).g.setIfInBounds 2 (path3.after9 image w).g[20]).setIfInBounds 1
      ((path3.after9 image w).g.setIfInBounds 2 (path3.after9 image w).g[20])[21]) = _
    rw [path3_after9_g]
    simp
  rw [val]
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro j hj lo hi
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem path4_regs (w : StateSnap)
    (same : ∀ j (hj : j < 31), 22 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]) :
    let finish := path4.out image w s.regs.gpr[21] s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
    finish.g[0] = w.g[19] ∧
    ∀ j (hj : j < 31), 19 ≤ j → finish.g[j] = s.regs.gpr[j] := by
  intro finish
  have val : finish.g =
      ((((((w.g.setIfInBounds 21 s.regs.gpr[21]).setIfInBounds 0 w.g[19]).setIfInBounds 19
        s.regs.gpr[19]).setIfInBounds 20 s.regs.gpr[20]).setIfInBounds 29
        s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]) := by
    unfold finish path4.out path4.after17 path4.after16 path4.after15 path4.after14
    rw [Transfer.loadX, Transfer.copyX _ _ _ (by decide)]
    simp
    rfl
  rw [val]
  refine ⟨by simp, ?_⟩
  intro j hj lo
  by_cases h19 : j = 19; · subst j; simp
  by_cases h20 : j = 20; · subst j; simp
  by_cases h21 : j = 21; · subst j; simp
  by_cases h29 : j = 29; · subst j; simp
  by_cases h30 : j = 30; · subst j; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact same j hj (by omega) (by omega)

structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  x20 : Saved.Spill V (frameBase s + BitVec.ofNat 64 24) 8 s.regs.gpr[20]
  x21 : Saved.Spill V (frameBase s + BitVec.ofNat 64 32) 8 s.regs.gpr[21]

theorem entry_memory (s : State) :
    Slots s (path0.out image (initial s)).V ∧
    Versions.Effect (memory s) (path0.out image (initial s)).V (frameBase s) 48 := by
  have v1 : (path0.after1 image (initial s)).V =
      patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have s01 : Saved.Spill (path0.after1 image (initial s)).V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧
      Saved.Spill (path0.after1 image (initial s)).V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
    rw [v1]
    exact FrameSlots.storePair (V := (initial s).V)
      ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl)
      ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s)
  have e1 : Versions.Effect (memory s) (path0.after1 image (initial s)).V (frameBase s) 48 := by
    rw [v1]
    exact FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _
  have v2 : (path0.after2 image (initial s)).V =
      patch (path0.after1 image (initial s)).V ((path0.after1 image (initial s)).sp + BitVec.ofInt 64 16) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr (path0.after1 image (initial s)).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (KitL1.onGpr (path0.after1 image (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  have s2 : Saved.Spill (path0.after2 image (initial s)).V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19] ∧
      Saved.Spill (path0.after2 image (initial s)).V (frameBase s + BitVec.ofNat 64 24) 8 s.regs.gpr[20] := by
    rw [v2]
    exact FrameSlots.storePair (V := (path0.after1 image (initial s)).V)
      ((Versions.storeReg _ 19 (by decide)).trans (saved_after1 s 19 (by decide) (by decide)))
      ((Versions.storeReg _ 20 (by decide)).trans (saved_after1 s 20 (by decide) (by decide))) (loc2 s)
  have s2fp : Saved.Spill (path0.after2 image (initial s)).V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := by
    rw [v2]
    exact FrameSlots.carry s01.1 (by decide) (by decide) (loc2 s) _
  have s2lr : Saved.Spill (path0.after2 image (initial s)).V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
    rw [v2]
    exact FrameSlots.carry s01.2 (by decide) (by decide) (loc2 s) _
  have e2 : Versions.Effect (memory s) (path0.after2 image (initial s)).V (frameBase s) 48 := by
    rw [v2]
    exact FrameSlots.effect e1 (by decide) (by decide) (loc2 s) _
  have view : (path0.out image (initial s)).V =
      patch (path0.after2 image (initial s)).V
        (baseOf (path0.after2 image (initial s)).g (path0.after2 image (initial s)).sp 31 + BitVec.ofInt 64 32) 8
        (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData
          64 21 (KitL1.onGpr (path0.after2 image (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  refine ⟨⟨FrameSlots.carry s2fp (by decide) (by decide) (loc3 s) _,
    FrameSlots.carry s2lr (by decide) (by decide) (loc3 s) _,
    FrameSlots.carry s2.1 (by decide) (by decide) (loc3 s) _,
    FrameSlots.carry s2.2 (by decide) (by decide) (loc3 s) _,
    FrameSlots.storeWord ((Versions.storeReg _ 21 (by decide)).trans (saved_after1 s 21 (by decide) (by decide))) (loc3 s)⟩, ?_⟩
  exact FrameSlots.effect e2 (by decide) (by decide) (loc3 s) _

theorem Slots.after {out w : StateSnap} {changes : BitVec 64 → Prop}
    (h : Slots s out.V) (after : AfterHeap 4608 out changes w) (sp : out.sp = frameBase s)
    (grant : ByteBudget E s (frameBase s) 48)
    (clear : ∀ q, changes q → ¬ InFootX (frameBase s) 48 q) : Slots s w.V :=
  ⟨after.slot sp grant (by decide) clear (by decide) h.fp,
   after.slot sp grant (by decide) clear (by decide) h.lr,
   after.slot sp grant (by decide) clear (by decide) h.x19,
   after.slot sp grant (by decide) clear (by decide) h.x20,
   after.slot sp grant (by decide) clear (by decide) h.x21⟩

def Clear (own : Own) (s : State) := ∀ q, Library.Stack (48 + 4608) s q → ¬ own.whole q

def OutsideFrame (own : Own) (s : State) (V : Bytes) : Prop :=
  ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q →
    ¬ Library.Stack (48 + 4608) s q → V q = memory s q

structure SavedFrame (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = frameBase s
  saved : ∀ j (hj : j < 31), 22 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  slots : Slots s w.V
  far : OutsideFrame own s w.V

theorem SavedFrame.afterCall {out w : StateSnap} {changes : BitVec 64 → Prop}
    (frame : SavedFrame own s out) (after : AfterHeap 4608 out changes w)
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
  have hit := Library.frame_stack (s := s) (F := 48) (room := 4608) (span.covers i hi)
  exact .inl ⟨⟨⟨true, below s 4656, 4656⟩, List.mem_append_left _ List.mem_cons_self, hit⟩, nofun⟩

def finalMem (s : State) (z : StateSnap) : Bytes :=
  fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (z.V q) (memory s q)

theorem finalMem_untagged {s : State} {z : StateSnap} {q : BitVec 64} (lo : KitMem.Untagged q) :
    finalMem s z q = z.V q := by
  simp only [finalMem, ite_eq_left lo]

theorem finalMem_tagged {s : State} {z : StateSnap} {q : BitVec 64} (hi : ¬ KitMem.Untagged q) :
    finalMem s z q = memory s q := by
  simp only [finalMem, ite_eq_right hi]

/-- Shared epilogue (`path4` + `ret`) for both the NULL branch and the copy branch. -/
theorem epilogue {origin : State} {h : History} {z : StateSnap}
    (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
    (apart : NoFar plan (calls s own))
    (clear : Clear own s) (grant : ByteBudget E s (frameBase s) 48)
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (saved : SavedFrame own s z)
    (res : BitVec 64) (fresh : List Fresh) (resEq : z.g[19] = res)
    (valOk : value (header.seen s (header.replies own h)) m (.returns ⟨res, (), left m, fresh⟩))
    (tellsOk : ∀ t : State, Walks (seeReset origin) (seeReset t) →
      (∀ q, KitMem.Untagged q → memory t q = z.V q) →
      header.Tells [] h t (finalMem s z) fresh []) :
    HeapRest plan E (touch s m) (calls s own) own
      (fun h t => (header.vectors.any = true → Simd.Enabled t) ∧
        (true = true → header.Follows 0 own E value s m h) ∧
        ∃ e, value (header.seen s (header.replies own h)) m e ∧
          (true = true → header.Arrives 0 E s t e) ∧
          header.Holds 0 s own m 4656 (header.allAreas 0 s () 4656 m ++ header.errnoArea own) [] h t e)
      s origin h (site image 14) z := by
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack b)) ?_
  intro grant'
  have sp0 : z.sp = frameBase s + BitVec.ofNat 64 0 := saved.sp.trans (BitVec.add_zero _).symm
  have loc14 : baseOf z.g z.sp 31 + BitVec.ofInt 64 32 = frameBase s + BitVec.ofNat 64 32 :=
    FrameSlots.move sp0 (by decide +kernel)
  have loc16 : (path4.after15 image z s.regs.gpr[21]).sp + BitVec.ofInt 64 16 =
      frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
  have a14 := FrameSlots.grantAt grant' 32 8 8 (by decide) (by decide) (by decide) loc14
  have a16 := FrameSlots.grantAt grant' 16 16 8 (by decide) (by decide) (by decide) loc16
  have a17 := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) sp0
  refine HeapRest.path apart (path4.body (img := image) l good det origin _ z
    s.regs.gpr[21] s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
    (stack_scope h a14.1) (FrameSlots.readWord grant' (by decide) loc14 saved.slots.x21)
    (FrameSlots.aligned grant' 0 (by decide) sp0)
    (stack_scope h a16.1) (FrameSlots.aligned grant' 0 (by decide) sp0)
    (FrameSlots.readPair grant' (by decide) loc16 saved.slots.x19 saved.slots.x20)
    (stack_scope h a17.1) (FrameSlots.aligned grant' 0 (by decide) sp0)
    (FrameSlots.readPair grant' (by decide) sp0 saved.slots.fp saved.slots.lr)) ?_
  obtain ⟨g0, regs⟩ := path4_regs z saved.saved
  have lr : (path4.out image z s.regs.gpr[21] s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).g[30] = E.ret :=
    (regs 30 (by decide) (by decide)).trans link
  refine HeapRest.finish good det (Layout.checkedRet l (i := 18) (by decide +kernel)) low lr ?_
  intro endState stop floats stays snap
  have tells := tellsOk endState snap.1 snap.2.2.2.2
  refine ⟨nofun, fun _ => follows_none rfl .., _, valOk, fun _ => ⟨stop, floats⟩,
    (path4.out image z s.regs.gpr[21] s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).g, finalMem s z,
    tells, ?_, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ?_⟩
  · refine ⟨stays.trans (.ofWalks snap.1), snap.2.1, ?_, trivial, ?_⟩
    · refine snap.2.2.1.trans ?_
      change z.sp + BitVec.ofInt 64 48 = _
      rw [saved.sp]
      exact BitVec.sub_add_cancel _ _
    · intro q lo
      exact (snap.2.2.2.2 q lo).trans (finalMem_untagged lo).symm
  · intro j hj ge ne
    exact regs j hj (by have : (18 : Nat) ≤ j := ge; omega)
  · show reg 64 (path4.out image z s.regs.gpr[21] s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).g 0 = res
    simp only [reg]
    exact g0.trans resEq
  · intro q has outside no
    by_cases lo : KitMem.Untagged q
    · rw [finalMem_untagged lo]
      exact saved.far q lo has (fun whole => by obtain ⟨_, mb, _⟩ := no rfl whole; cases mb)
        (fun stk => outside _ (List.mem_append_left _ List.mem_cons_self) rfl stk)
    · exact finalMem_tagged lo
  · exact ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩

theorem works : WorksJoint header ((), (), (), ()) 0 allowed (fun _ _ => 4656) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨askStrlen, askMalloc, askMemcpy, _⟩, _, ⟨_, _, _, _, _, _, text, _⟩, okAllowed, lent, apart, library, away, init⟩ := prem
  have null : srcPtr s ≠ 0#64 := okAllowed
  have given : ArrayGiven ⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩ E s m.arrays.1 := text.1
  obtain ⟨heap, only⟩ := init.1 rfl
  have heap : HeapGiven own E [] := heap
  have st : own.Starts [] := (library rfl).2
  have awayFrom : AwayFrom own (header.allAreas 0 s () 4656 m) := away rfl
  have clear : Clear own s := fun q hit => awayFrom _ List.mem_cons_self q hit
  have stack : StackGiven (48 + 4608) E s := lent (show (4656 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have apartFar := noFar (own := own) (s := s) only
  have textAway : ∀ i < m.arrays.1.length, ¬ own.whole (srcPtr s + BitVec.ofNat 64 i) :=
    fun i hi => awayFrom _ (List.mem_cons_of_mem _ List.mem_cons_self) _ ⟨i, by show i < 1 * _; omega, rfl⟩
  have textClear : ∀ i < m.arrays.1.length, ¬ Library.Stack 4656 s (srcPtr s + BitVec.ofNat 64 i) := by
    intro i hi bad
    obtain ⟨j, hj, e⟩ := bad
    rcases apart 0 1 (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_pos _)) (by decide) with h | h | h | h
    · exact absurd (show true = false from h.1) (by decide)
    · have far : 4656 ≤ (srcPtr s + BitVec.ofNat 64 i - below s 4656).toNat := h i (by show i < 1 * _; omega)
      rw [e] at far
      unfold below at far
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
      omega
    · exact absurd h.1 (by simp)
    · exact absurd h (by simp)
  obtain ⟨ys, cut, nz, lentText⟩ := text_lent (L := own.whole) (room := 48 + 4608) given null textClear textAway
  have count : m.arrays.1.length = ys.length + 1 := by rw [cut]; simp
  have lenSmall : m.arrays.1.length ≤ 2^55 := by
    have hlow : (srcPtr s).toNat + 1 * m.arrays.1.length ≤ 2^55 := given.low
    omega
  have toNatCount : (BitVec.ofNat 64 (ys.length + 1)).toNat = m.arrays.1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), count]
  obtain ⟨thereStrlen, _, callStrlen⟩ := askStrlen (show (0x100001c0 : BitVec 64) ≠ 0#64 by decide)
  obtain ⟨thereMalloc, _, callMalloc⟩ := askMalloc (show (0x10000210 : BitVec 64) ≠ 0#64 by decide)
  obtain ⟨thereMemcpy, _, callMemcpy⟩ := askMemcpy (show (0x100001f0 : BitVec 64) ≠ 0#64 by decide)
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (loc2 s)
  have a3 := FrameSlots.grantAt grant 32 8 8 (by decide) (by decide) (by decide) (loc3 s)
  intro n ours all _ low link
  -- Entry and path0 (instructions 0..4)
  refine HeapRest.start (own := own) (scope := touch s m) (fars := calls s own) start (startSnap s) ?_
  refine HeapRest.path apartFar (path0.body (img := image) l good det s _ (initial s)
    (stack_scope [] a0.1) (FrameSlots.aligned grant 3 (by decide) (FrameSlots.top _ 48)) a0.2
    (stack_scope [] a2.1) (FrameSlots.aligned grant 0 (by decide) (loc0 s)) a2.2
    (stack_scope [] a3.1) a3.2 (FrameSlots.aligned grant 0 (by decide) (loc0 s))) ?_
  have frame0 : SavedFrame own s (path0.out image (initial s)) :=
    ⟨stack_at s, (entry_regs s).2.2, (entry_memory s).1,
     fun q _ _ _ => Library.outside_frame (room := 4608) (entry_memory s).2 q⟩
  -- Call 0: bl strlen (instruction 5, 0x10000154)
  have site5 := Library.Site.of (library := targets) (target := 0x100001c0) (i := 5)
    l good (by decide +kernel) thereStrlen (by decide) stack (stack_at s)
    (by decide) (by decide) (by decide)
  have src0 := source_after_heap lentText (.ofWalks (.refl _)) frame0.sp frame0.far st.within
  refine HeapRest.strlen (k := 0) (distance := 0x100001c0) (f := strlen.far 0 own s)
    (c := strlen.contract () header.caller 0 own []) good det site5 rfl rfl rfl rfl rfl
    (by change site image 5 ∈ [0 + BitVec.ofNat 64 0x10000154]; decide +kernel)
    (fun q lq => clear q (Library.lent_in frame0.sp lq)) heap.tidy st.within
    (Says.IsWith.ofAssumption (a := strlen) () header.caller 0 own [])
    (fun v came owed c ch => by
      have pc5 : site image 5 = 0 + BitVec.ofNat 64 0x10000154 := by decide +kernel
      rw [pc5] at came
      let b := callStrlen .call 0x10000154 (by decide) [] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    (entry_regs s).1 nz src0 ?_
  intro v₁ d₁ r₁ w₁ w1_0 same₁ after₁ _
  rw [show site image 5 + 4#64 = site image 6 by decide +kernel]
  let c₁ : Call := ⟨0, v₁, d₁, r₁⟩
  have tidy₁ : own.Tidy [c₁] := heap.tidy.same same₁
  have within₁ : own.Within [c₁] := fun q b => st.within q ((same₁.1 q).mp b)
  have frame₁ : SavedFrame own s w₁ := frame0.afterCall after₁ clear grant st.within
  have w1_21 : w₁.g[21] = srcPtr s := (after₁.saved 21 (by decide) (by decide) (by decide)).trans (entry_regs s).2.1
  -- path1 (instructions 6..7): add x20, x0, #1; mov x0, x20
  refine HeapRest.path apartFar (path1.body (img := image) l good det d₁ _ w₁) ?_
  obtain ⟨p1_0, p1_20, p1_other⟩ := path1_regs w₁ w1_0
  have frame₁' : SavedFrame own s (path1.out image w₁) :=
    ⟨frame₁.sp, fun j hj lo hi => (p1_other j hj (by omega) (by omega)).trans (frame₁.saved j hj lo hi),
     frame₁.slots, frame₁.far⟩
  have p1_21 : (path1.out image w₁).g[21] = srcPtr s := (p1_other 21 (by decide) (by decide) (by decide)).trans w1_21
  -- Call 1: bl malloc (instruction 8, 0x10000160)
  have site8 := Library.Site.of (library := targets) (target := 0x10000210) (i := 8)
    l good (by decide +kernel) thereMalloc (by decide) stack frame₁'.sp
    (by decide) (by decide) (by decide)
  refine HeapRest.malloc (k := 1) (distance := 0x10000210) (f := malloc.far 0 own s)
    (c := malloc.contract () header.caller 0 own [c₁]) good det site8 rfl rfl rfl rfl rfl
    (by change site image 8 ∈ [0 + BitVec.ofNat 64 0x10000160]; decide +kernel)
    (fun q lq => clear q (Library.lent_in frame₁'.sp lq)) tidy₁ within₁
    (Says.IsWith.ofAssumption (a := malloc) () header.caller 0 own [c₁])
    (fun v came owed c ch => by
      have pc8 : site image 8 = 0 + BitVec.ofNat 64 0x10000160 := by decide +kernel
      rw [pc8] at came
      let b := callMalloc .call 0x10000160 (by decide) [c₁] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    p1_0 ?_ ?_
  · -- Branch 1: malloc returned NULL
    intro v₂ d₂ r₂ w₂ _ w2_0 retZero _ after₂ _
    rw [show site image 8 + 4#64 = site image 9 by decide +kernel]
    have frame₂ : SavedFrame own s w₂ := frame₁'.afterCall after₂ clear grant within₁
    refine HeapRest.path apartFar (path2.body (img := image) l good det d₂ _ w₂ (path2_guard w₂ w2_0)) ?_
    have frame₂' : SavedFrame own s (path2.out image w₂) := by
      refine ⟨frame₂.sp, ?_, frame₂.slots, frame₂.far⟩
      intro j hj lo hi
      change (path2.after9 image w₂).g[j] = _
      rw [path2_after9_g]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      exact frame₂.saved j hj lo hi
    have z19 : (path2.out image w₂).g[19] = 0#64 := by
      change (path2.after9 image w₂).g[19] = 0#64
      rw [path2_after9_g]
      simpa using w2_0
    refine epilogue l good det apartFar clear grant low link frame₂' 0#64 [] z19 (.inl rfl) ?_
    intro endState _ _
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    have newsNull : header.news [⟨1, v₂, d₂, r₂⟩, c₁] = [] := by
      simp [c₁, Header.news, strlen, malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, retZero]
    exact ⟨by rw [newsNull]; exact .refl _, .refl _, nofun⟩
  · -- Branch 2: malloc returned a new block `p ≠ 0`
    intro v₂ d₂ r₂ w₂ mPhys av₂ w2_0 fresh after₂ _
    rw [show site image 8 + 4#64 = site image 9 by decide +kernel]
    let p : BitVec 64 := arg 64 d₂ 0
    let c₂ : Call := ⟨1, v₂, d₂, r₂⟩
    let h₂ : History := [c₂, c₁]
    rw [toNatCount] at fresh
    have frame₂ : SavedFrame own s w₂ := frame₁'.afterCall after₂ clear grant within₁
    have w2_20 : w₂.g[20] = BitVec.ofNat 64 (ys.length + 1) :=
      (after₂.saved 20 (by decide) (by decide) (by decide)).trans p1_20
    have w2_21 : w₂.g[21] = srcPtr s :=
      (after₂.saved 21 (by decide) (by decide) (by decide)).trans p1_21
    have tidy₂ : own.Tidy h₂ := fresh.tidy tidy₁
    have within₂ : own.Within h₂ := fun q b => within₁ q ((fresh.bytes q).mp b).1
    have pWhole : ∀ q, Claim.bytes p m.arrays.1.length q → own.whole q :=
      fun q b => within₁ q (fresh.outOf q (heap_prefix fresh.size.1 b))
    have pNotLib : ∀ q, Claim.bytes p m.arrays.1.length q → ¬ own.bytes h₂ q :=
      fun q b lib => ((fresh.bytes q).mp lib).2 (heap_prefix fresh.size.1 b)
    -- path3 (instructions 9..12): mov x19, x0; cbz (not taken); mov x2, x20; mov x1, x21
    refine HeapRest.path apartFar (path3.body (img := image) l good det d₂ _ w₂ (path3_guard w₂ (w2_0 ▸ fresh.some))) ?_
    obtain ⟨p3_0, p3_1, p3_2, p3_19, p3_other⟩ := path3_regs w₂
    have frame₃ : SavedFrame own s (path3.out image w₂) :=
      ⟨frame₂.sp, fun j hj lo hi => (p3_other j hj lo hi).trans (frame₂.saved j hj lo hi),
       frame₂.slots, frame₂.far⟩
    -- Call 2: bl memcpy (instruction 13, 0x10000174)
    refine HeapRest.stays ?_
    intro staysS
    have src₃_ys := source_after_heap lentText staysS frame₃.sp frame₃.far within₂
    have src₃ : Library.C.Source (own.bytes h₂) d₂ 4608 (path3.out image w₂) (srcPtr s) m.arrays.1 := by
      rw [cut]; exact src₃_ys
    have dst₃ : Library.C.Dest (own.bytes h₂) E d₂ 4608 (path3.out image w₂) p m.arrays.1.length :=
      fresh.usable.dest fresh.some (fun q b => heap.reach q (pWhole q b))
        (fun i hi bad => clear _ (Library.lent_in frame₃.sp bad) (pWhole _ ⟨i, hi, rfl⟩))
        (fun i hi => pNotLib _ ⟨i, hi, rfl⟩)
    have apartCopy : ∀ i < m.arrays.1.length, ∀ j < m.arrays.1.length,
        p + BitVec.ofNat 64 i ≠ srcPtr s + BitVec.ofNat 64 j := by
      intro i hi j hj eq
      have w : own.whole (srcPtr s + BitVec.ofNat 64 j) := eq ▸ pWhole _ ⟨i, hi, rfl⟩
      exact textAway j hj w
    have news₂ : header.news h₂ = [(p, m.arrays.1.length)] := by
      have szV : Size.of v₂ (.reg 0) = m.arrays.1.length := by
        show (arg 64 v₂ 0).toNat = m.arrays.1.length
        rw [av₂]; exact toNatCount
      simp [h₂, c₂, c₁, Header.news, header, strlen, malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack,
        show arg 64 d₂ 0 ≠ 0#64 from fresh.some, szV, p]
    have inScopeP : ∀ q, InFootX p m.arrays.1.length q → touch s m h₂ q := fun q b =>
      .inr ⟨(p, m.arrays.1.length), by rw [Header.mine, news₂]; exact List.mem_cons_self .., b⟩
    have site13 := Library.Site.of (library := targets) (target := 0x100001f0) (i := 13)
      l good (by decide +kernel) thereMemcpy (by decide) stack frame₃.sp
      (by decide) (by decide) (by decide)
    refine HeapRest.memcpy (k := 2) (distance := 0x100001f0) (f := memcpy.far 0 own s)
      (c := memcpy.contract () header.caller 0 own h₂) good det site13 rfl rfl rfl rfl rfl
      (by change site image 13 ∈ [0 + BitVec.ofNat 64 0x10000174]; decide +kernel)
      (fun q lq => clear q (Library.lent_in frame₃.sp lq)) tidy₂ within₂
      (Says.IsWith.ofAssumption (a := memcpy) () header.caller 0 own h₂)
      (fun v came owed c ch => by
        have pc13 : site image 13 = 0 + BitVec.ofNat 64 0x10000174 := by decide +kernel
        rw [pc13] at came
        let b := callMemcpy .call 0x10000174 (by decide) h₂ v came owed c (fun _ => ch)
        exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
      (p3_0.trans w2_0) (p3_1.trans w2_21) (by rw [p3_2, w2_20]; exact toNatCount)
      src₃ dst₃ apartCopy inScopeP ?_
    intro v₃ d₃ r₃ w₃ _ copied w3_mem _ after₃ stays₃
    rw [show site image 13 + 4#64 = site image 14 by decide +kernel]
    have writesWhole : ∀ q, Library.C.Writes (own.bytes h₂) p m.arrays.1.length q → own.whole q :=
      fun q hw => hw.elim (pWhole q) (within₂ q)
    have frame₄ : SavedFrame own s w₃ := frame₃.afterCall after₃ clear grant writesWhole
    have w3_19 : w₃.g[19] = p :=
      (after₃.saved 19 (by decide) (by decide) (by decide)).trans (p3_19.trans w2_0)
    have usable₃ : Usable d₃ p m.arrays.1.length := by
      refine (stays₃.weaken fun q b => .inl (pNotLib q b)).usable fresh.usable ?_
      intro i hi
      rw [← w3_mem, copied i hi]
      rfl
    refine epilogue l good det apartFar clear grant low link frame₄ p [⟨p, m.arrays.1.map some⟩] w3_19
      (.inr ⟨p, fresh.some, rfl⟩) ?_
    intro endState walkEnd memEnd
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    have news₃ : header.news (⟨2, v₃, d₃, r₃⟩ :: h₂) = [(p, m.arrays.1.length)] := by
      unfold Header.news; rw [news₂]; simp [memcpy, Call.new, Call.gone, Outside.handsOut, Outside.takesBack]
    refine ⟨by rw [news₃]; simp, .refl _, ?_⟩
    intro f mf
    obtain rfl := List.mem_singleton.mp mf
    have lenMap : (m.arrays.1.map some).length = m.arrays.1.length := List.length_map _
    refine ⟨?_, ?_⟩
    · rw [lenMap]
      refine Walks.usable walkEnd usable₃ ?_
      intro i hi
      have lo := heap_low fresh.usable.read.low hi
      rw [memEnd _ lo, copied i hi]
      rfl
    · intro i b hb
      rw [List.getElem?_map] at hb
      cases hx : m.arrays.1[i]? with
      | none => rw [hx] at hb; cases hb
      | some a =>
        rw [hx] at hb
        injection hb with hb'
        injection hb' with eqab
        subst eqab
        have hi : i < m.arrays.1.length := List.getElem?_eq_some_iff.mp hx |>.1
        have eqA : m.arrays.1[i] = a := by
          have hget := List.getElem?_eq_getElem hi
          rw [hx] at hget
          exact Option.some.inj hget.symm
        have lo := heap_low fresh.usable.read.low hi
        rw [finalMem_untagged lo, copied i hi, eqA]

end OpenDoor.copy_text
end
