/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Site
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Entry

/-! Field stack calls at a reached execution site. Memory requirements
are separate from the call's argument values, input bytes and code.
Each sub-store gets its own window for the required alias bounds. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CallSite
open CertiFFI.Card.Entry CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Programs.Signer.Function.CTKernel
open IsaWitness.Std
set_option autoImplicit false

variable {v : Site} {base p r x y : BitVec 64} {size depth : Nat}

/-- A caller-owned field buffer. The order constraint places it above
scratch. Input and output buffers may coincide. -/
structure FieldBuffer (v : Site) (p : BitVec 64) : Prop where
  above : v.current.regs.SP_EL0.toNat ≤ p.toNat
  aligned : Holds v (.aligned p 8)
  whole : Holds v (.window p 32)
  pair : ∀ i < 2, Holds v (.window (p + BitVec.ofNat 64 (16 * i)) 16)
  single : ∀ i < 4, Holds v (.window (p + BitVec.ofNat 64 (8 * i)) 8)

theorem FieldBuffer.operand (h : FieldBuffer v p) :
    FE.Operand v.env v.current v.current.regs.SP_EL0 p := by
  have al : Mem.Store.isAligned p 8 = true := beq_iff_eq.mpr h.aligned.2
  have low := h.whole.access.low
  exact ⟨⟨h.whole.normal,al,low⟩,
    ⟨⟨fun i hi => (h.pair i hi).access,al,low,h.whole.inW⟩,
      fun i hi => (h.single i hi).access⟩,h.above⟩

theorem fieldBufferAt (v : Site) (b : ByteBudget v.env v.entry base size)
    (k i : Nat) (sp : v.current.regs.SP_EL0 = base + BitVec.ofNat 64 (16*k))
    (above : 16*k ≤ 8 * i) (fit : 8 * i + 32 ≤ size) :
    FieldBuffer v (base + BitVec.ofNat 64 (8 * i)) := by
  refine ⟨?_,⟨by decide,?_⟩,v.window b _ _ fit,?_,?_⟩
  · rw [sp]
    have low := b.low
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · exact beq_iff_eq.mp (b.align8_at i)
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact v.window b _ _ (by omega)
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact v.window b _ _ (by omega)

/-- The depth is the entire nested stack budget below the incoming SP. -/
structure FieldRequirements (v : Site) (r x y : BitVec 64) (depth : Nat) : Prop where
  frame : Holds v (.frame depth)
  dst : FieldBuffer v r
  lhs : FieldBuffer v x
  rhs : FieldBuffer v y

theorem FieldRequirements.access (h : FieldRequirements v r x y depth) :
    FE.CallAccess v.env v.current v.current.regs.SP_EL0 r x y depth :=
  FE.Workspace.access ⟨⟨h.frame.1,h.frame.2⟩,h.dst.operand,h.lhs.operand,h.rhs.operand⟩

/-- Specialize the maximum transitive frame to a shallower call at the
same site. In-place calls use the same buffer in more than one role. -/
theorem FieldRequirements.limit (h : FieldRequirements v r x y 368)
    (fit : depth ≤ 368) (al : 16 ∣ depth) : FieldRequirements v r x y depth := by
  have f := (h.access.toWorkspace.limit fit al).scratch
  exact ⟨⟨f.room,f.stack⟩,h.dst,h.lhs,h.rhs⟩

theorem fieldRequirements (v : Site) (b : ByteBudget v.env v.entry base size)
    (k d r x y : Nat) (sp : v.current.regs.SP_EL0 = base + BitVec.ofNat 64 (16*k))
    (al : 16 ∣ d) (room : d ≤ 16*k)
    (dr : 16*k ≤ 8*r) (fr : 8*r + 32 ≤ size)
    (dx : 16*k ≤ 8*x) (fx : 8*x + 32 ≤ size)
    (dy : 16*k ≤ 8*y) (fy : 8*y + 32 ≤ size) :
    FieldRequirements v (base + BitVec.ofNat 64 (8*r))
      (base + BitVec.ofNat 64 (8*x)) (base + BitVec.ofNat 64 (8*y)) d :=
  ⟨v.frame b (k-d/16) d (by rw [sp,show 16*(k-d/16)+d = 16*k by omega]) (by omega),
    fieldBufferAt v b k r sp dr fr,fieldBufferAt v b k x sp dx fx,fieldBufferAt v b k y sp dy fy⟩

theorem fieldCall (v : Site) (b : ByteBudget v.env v.entry base size)
    (k d r x y : Nat) (sp : v.current.regs.SP_EL0 = base + BitVec.ofNat 64 (16*k))
    (al : 16 ∣ d) (room : d ≤ 16*k)
    (dr : 16*k ≤ 8*r) (fr : 8*r + 32 ≤ size)
    (dx : 16*k ≤ 8*x) (fx : 8*x + 32 ≤ size)
    (dy : 16*k ≤ 8*y) (fy : 8*y + 32 ≤ size) :
    FE.CallAccess v.env v.current v.current.regs.SP_EL0 (base + BitVec.ofNat 64 (8*r))
      (base + BitVec.ofNat 64 (8*x)) (base + BitVec.ofNat 64 (8*y)) d :=
  (fieldRequirements v b k d r x y sp al room dr fr dx fx dy fy).access

/-- Inversion uses 224 local bytes plus 144 for repeated squaring.
A write boundary that excludes the bottom byte rejects the call, even
when every byte of the local frame is available. -/
theorem rejectShortInv (denied : ¬ TagClosed v.env.writes (v.current.regs.SP_EL0 - 368#64)) :
    ¬ Holds v (.frame 368) := by
  intro h
  exact denied (h.2.inW _ ⟨0,by decide,by simp; rfl⟩)

/-- A four-byte shift of an aligned field pointer cannot be rescued
by granting more memory permissions. -/
theorem rejectShiftedBuffer (al : Holds v (.aligned p 8)) :
    ¬ FieldBuffer v (p + 4#64) := by
  intro h
  have a : p.toNat % 8 = 0 := al.2
  have b : (p + 4#64).toNat % 8 = 0 := h.aligned.2
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at b
  omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CallSite
end
