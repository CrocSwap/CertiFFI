module
public import OpenDoor.one
public import OpenDoor.one.Paths
public import CertiFFI.Card.Entry.CallSafety.Claim
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
public import CertiFFI.Card.Entry.CallSafety.LoopScalar

@[expose] public noncomputable section
namespace OpenDoor.one
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 200000
open Steps.one

/-! ## 1. The claim is the library's `Claim.Frame`; the last theorem states it: 32 bytes of stack, registers from x1 on are as before. -/

/-- What the function returns, modulo 2^64. -/
def model (a b : BitVec 64) : BitVec 64 := b

/-! ## 2. Registers: one line for each instruction that writes one. `d` is the number that instruction 3 loads, `q` the one that instruction 5 loads. -/

/-! Registers and memory of a state, for ANY new SP `p`. Never let Lean compare two states. With `rfl` between a field of one state and the same field
of another, Lean first compares the whole states, and with them two different SPs, and does not come back ("maximum recursion depth", "excessive memory
consumption"). So write one small equation for each state and each part, with these two, and rewrite with it. -/
theorem snap_regs (g : Vector (BitVec 64) 31) (p : BitVec 64) (fl : Option (BitVec 4)) (V) : (StateSnap.mk g p fl V).g = g := rfl
theorem snap_memory (g : Vector (BitVec 64) 31) (p : BitVec 64) (fl : Option (BitVec 4)) (V) : (StateSnap.mk g p fl V).V = V := rfl

theorem regs0 (t : StateSnap) : (path0.after0 image t).g = t.g := snap_regs _ _ _ _

section
variable (t : StateSnap) (d q : BitVec 64)

/-- An `add` without a shift. (For `sub` the library has this: `Scalar.subRegX`.) -/
theorem add01 (g : Vector (BitVec 64) 31) : (AddSubShift.result false false ⟨1, 0, 1, 0, 0, 19⟩ (KitL1.onGpr g)).1 = g[0] + g[1] := by
  simpa using Scalar.addLslX g 1 0 19 0 (by decide) (by decide)

/-- add x19, x0, x1 -/
theorem regs1 : (path0.after1 image t).g = t.g.setIfInBounds 19 (t.g[0] + t.g[1]) := by
  simp only [path0.after1, regs0, add01]

/-- ldr x0, [sp, #24] (and the `str` before it, which writes no register) -/
theorem regs3 : (path0.after3 image t d).g = (path0.after1 image t).g.setIfInBounds 0 d :=
  congrArg ((path0.after1 image t).g.setIfInBounds 0) (Transfer.loadX d)

/-- sub x0, x19, x0 -/
theorem regs4 : (path0.after4 image t d).g = (path0.after3 image t d).g.setIfInBounds 0 (t.g[0] + t.g[1] - d) := by
  have h : (path0.after4 image t d).g = (path0.after3 image t d).g.setIfInBounds 0 ((path0.after3 image t d).g[19] - (path0.after3 image t d).g[0]) :=
    congrArg ((path0.after3 image t d).g.setIfInBounds 0) (Scalar.subRegX (path0.after3 image t d).g _ _ _ (by decide) (by decide))
  simp (disch := omega) only [h, regs3, regs1, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]

/-- ldr x19, [sp], #32 -/
theorem regs5 : (path0.out image t d q).g = (path0.after4 image t d).g.setIfInBounds 19 q := by
  dsimp only [path0.out, path0.after5]
  rw [Transfer.loadX]

/-- The result register at the end. -/
theorem value : (path0.out image t d q).g[0] = t.g[0] + t.g[1] - d := by
  simp (disch := omega) only [regs5, regs4, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]

/-- If instruction 5 loads what x19 held at the start, then every register from x1 on is as at the start: the others were never written. -/
theorem others (j : Nat) (hj : j < 31) (from1 : 1 ≤ j) : (path0.out image t d t.g[19]).g[j] = t.g[j] := by
  by_cases a : j = 19
  · subst a; simp only [regs5, Vector.getElem_setIfInBounds_self]
  simp (disch := omega) only [regs5, regs4, regs3, regs1, Vector.getElem_setIfInBounds_ne]
end

/-! ## 3. The stack. `bottom` is the lowest byte of the 32. A SLOT is 8 bytes, counted from `bottom`: slot 0 is for x19 of the caller, slot 24 for t.
Slots 8 and 16 stay unused. The caller promises that these bytes can be written, and nothing about what they hold. So a slot is known from its store
on, never before. -/

section
variable {t : StateSnap} {bottom : BitVec 64}

/-- Instruction 0 stores 8 bytes at the new SP, instruction 2 stores 8 bytes at SP + 24. No other instruction stores. -/
theorem memory0 (t : StateSnap) : ∃ f, (path0.after0 image t).V = patch t.V (t.sp + BitVec.ofInt 64 (-32)) 8 f := by
  dsimp only [path0.after0]; exact ⟨_, rfl⟩
theorem memory2 (t : StateSnap) : ∃ f, (path0.after2 image t).V = patch (path0.after0 image t).V ((path0.after1 image t).sp + BitVec.ofInt 64 24) 8 f := by
  dsimp only [path0.after2, path0.after1]; exact ⟨_, rfl⟩
theorem memoryEnd (t : StateSnap) (d q : BitVec 64) : (path0.out image t d q).V = (path0.after2 image t).V := by
  dsimp only [path0.out, path0.after5, path0.after4, path0.after3]

/-- SP is `bottom` after instruction 0, and t is at `bottom + 24`. -/
theorem sp0 (top : t.sp = bottom + BitVec.ofNat 64 32) : t.sp + BitVec.ofInt 64 (-32) = bottom + BitVec.ofNat 64 0 :=
  FrameSlots.move top (by decide)
theorem sp1 (top : t.sp = bottom + BitVec.ofNat 64 32) : (path0.after1 image t).sp = bottom + BitVec.ofNat 64 0 := sp0 top
theorem sp2 (top : t.sp = bottom + BitVec.ofNat 64 32) : (path0.after1 image t).sp + BitVec.ofInt 64 24 = bottom + BitVec.ofNat 64 24 :=
  FrameSlots.move (sp1 top) (by decide)

/-- SAVE. str x19, [sp, #-32]! fills slot 0 with x19. -/
theorem saved (top : t.sp = bottom + BitVec.ofNat 64 32) : Saved.Spill (path0.after0 image t).V (bottom + BitVec.ofNat 64 0) 8 t.g[19] :=
  FrameSlots.storeWord (V := t.V) (Versions.storeReg _ 19 (by decide)) (sp0 top)

/-- USE. str x0, [sp, #24] fills slot 24 with a, which is still in x0. -/
theorem own (top : t.sp = bottom + BitVec.ofNat 64 32) : Saved.Spill (path0.after2 image t).V (bottom + BitVec.ofNat 64 24) 8 t.g[0] := by
  have a : (path0.after1 image t).g[0] = t.g[0] := by simp (disch := omega) only [regs1, Vector.getElem_setIfInBounds_ne]
  exact FrameSlots.storeWord (V := (path0.after1 image t).V) ((Versions.storeReg _ 0 (by decide)).trans a) (sp2 top)

/-- KEEP. Instruction 2 stores beside slot 0, so slot 0 still holds x19 when instruction 5 loads it. -/
theorem still (top : t.sp = bottom + BitVec.ofNat 64 32) : Saved.Spill (path0.after2 image t).V (bottom + BitVec.ofNat 64 0) 8 t.g[19] := by
  obtain ⟨f, h⟩ := memory2 t
  rw [h]
  exact FrameSlots.carry (j := 24) (saved top) (.inl (by decide)) (by decide) (sp2 top) f

/-- No byte outside the 32 changes. -/
theorem outside (top : t.sp = bottom + BitVec.ofNat 64 32) (d q : BitVec 64) : Versions.Effect t.V (path0.out image t d q).V bottom 32 := by
  obtain ⟨f, h⟩ := memory0 t
  obtain ⟨f', h'⟩ := memory2 t
  have first : Versions.Effect t.V (path0.after0 image t).V bottom 32 := by
    rw [h]; exact FrameSlots.effect (j := 0) (fun _ _ => rfl) (by decide) (by decide) (sp0 top) f
  rw [memoryEnd, h']; exact FrameSlots.effect (j := 24) first (by decide) (by decide) (sp2 top) f'

/-- RESTORE. ldr x19, [sp], #32: SP at the end is SP at the start. -/
theorem spEnd (top : t.sp = bottom + BitVec.ofNat 64 32) (d q : BitVec 64) : (path0.out image t d q).sp = t.sp :=
  (FrameSlots.move (sp1 top) (by decide) : (path0.after1 image t).sp + BitVec.ofInt 64 32 = bottom + BitVec.ofNat 64 32).trans top.symm
end

/-! ## 4. The arithmetic: with d = a, the result is the model. -/

theorem arithmetic (a b : BitVec 64) : a + b - a = model a b := by
  rw [BitVec.add_comm a b, BitVec.add_sub_cancel, model]

theorem reg0 (g : Vector (BitVec 64) 31) : Claim.reg 64 g 0 = g[0] := by simp [Claim.reg]

/-! ## 5. The whole function -/

theorem result : Claim.Frame 64 code 1 0 32 (fun _ => 7) (fun s => model (Claim.arg 64 s 0) (Claim.arg 64 s 1)) := by
  intro plan E s l good det start bottom grant room low lr
  replace l : Loaded image plan E := l
  have x0 : Claim.arg 64 s 0 = (initial s).g[0] := by simp [Claim.arg, Claim.reg, initial]
  have x1 : Claim.arg 64 s 1 = (initial s).g[1] := by simp [Claim.arg, Claim.reg, initial]
  dsimp only
  rw [x0, x1]
  have top : (initial s).sp = bottom + BitVec.ofNat 64 32 := FrameSlots.top _ _
  -- `span` and `perm` of the accesses to the two slots. The numbers: offset, size, alignment.
  have slot0 := FrameSlots.grantAt grant 0 8 8 (by decide) (by decide) (by decide) (sp0 top)
  have slot24 := FrameSlots.grantAt grant 24 8 8 (by decide) (by decide) (by decide) (sp2 top)
  -- `stack`: SP is a multiple of 16. The number counts steps of 16 bytes from `bottom`.
  have even : stackOK (initial s).sp 31 := FrameSlots.aligned grant 2 (by decide) top
  have even' : stackOK (path0.after1 image (initial s)).sp 31 := FrameSlots.aligned grant 0 (by decide) (sp1 top)
  -- `perm` of the two loads: which slot they read.
  have load3 := FrameSlots.readWord grant (by decide) (sp2 top) (own top)
  have load5 := FrameSlots.readWord grant (by decide) (sp1 top) (still top)
  obtain ⟨u, path, there, snap, log⟩ := path0.body l good det s _ (initial s) (initial s).g[0] (initial s).g[19]
    slot0.1 slot0.2 even slot24.1 slot24.2 even' slot24.1 load3 even' slot0.1 load5 even' s start (startSnap s)
  -- Instruction 6 returns to the caller.
  obtain ⟨v, ran, log, stop, h⟩ := Finish.atRet (i := 6) (steps := 7) (Q := atSnap s (path0.out image (initial s) (initial s).g[0] (initial s).g[19]))
    l good det (by decide +kernel) path there snap log low lr (others (initial s) _ 30 (by decide) (by decide)) (fun _ h => h) rfl
  -- What holds then: SP and x1 to x30 as before, no byte outside the 32 changed, and the result.
  exact ⟨v, ran, log, stop, _, _, ⟨h.1, h.2.1, h.2.2.1.trans (spEnd top _ _), trivial, h.2.2.2.2⟩,
    others (initial s) _, outside top _ _, (reg0 _).trans ((value (initial s) _ _).trans (arithmetic _ _))⟩

end OpenDoor.one
end

#print axioms OpenDoor.one.result
