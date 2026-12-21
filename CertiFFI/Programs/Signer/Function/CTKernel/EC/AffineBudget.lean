/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.DoubleBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejToAffine

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {E : Env} {s t : State} {r a sp : BitVec 64} {d : Nat}

structure AffineOutput (E : Env) (s : State) (r : BitVec 64) : Prop where
  point : PointRead s r 72
  write : ∀ i, i < 2 → FE.FeWriteAccess E s (r + BitVec.ofNat 64 (32 * i))
  inf : WriteOK E s (r + 64#64) 8
  aligned : Mem.Store.isAligned (r + 64#64) 8 = true

theorem affineBudget (h : ByteBudget E s (s.regs.SP_EL0 - 496#64) 496)
    (rd : PointRead s a 96) (wr : AffineOutput E s r)
    (hr : DisjointRange r 72 (s.regs.SP_EL0 - 496#64) 496)
    (ha : DisjointRange a 96 (s.regs.SP_EL0 - 496#64) 496)
    (sep : DisjointRange r 72 a 96)
    (lr : ∃ x, E.code (gprAt s 30) x) :
    GejToAffinePre E fieldDepths (fieldPres E) r a s := by
  let sp := s.regs.SP_EL0
  have win : StackWindow E s sp 128 368 := h.toStackBudget
  have own : ByteBudget E s (sp - 128#64) 128 := by
    have sl := h.slice 23 128 (by decide)
    rwa [show s.regs.SP_EL0 - 496#64 + BitVec.ofNat 64 (16*23) = sp - 128#64 by dsimp [sp]; bv_omega] at sl
  have lo := own.low
  rw [BitVec.toNat_sub,show (128#64).toNat = 128 by decide] at lo
  have top : s.regs.SP_EL0 - 16#64 = sp - 128#64 + 112#64 := by dsimp [sp]; bv_omega
  have prev : s.regs.SP_EL0 - 32#64 = sp - 128#64 + 96#64 := by dsimp [sp]; bv_omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,wr.point.low,rd.low,wr.inf,wr.aligned,sep,
    ?_,?_,?_,?_,?_,?_,lr,frame_subset_scratch sp 128 368,?_⟩
  · simpa [sp] using own.alignBits 0 (by decide)
  · change 128 ≤ sp.toNat; omega
  · change sp.toNat ≤ 2^55; omega
  · rw [top]; exact own.write 112 16 (by decide)
  · rw [top]; exact own.align8_at 14
  · rw [prev]; exact own.write 96 16 (by decide)
  · rw [prev]; exact own.align8_at 12
  · rw [prev]; exact (own.slice 6 32 (by decide)).normal
  · exact fun q hq hs => hr q hq (frame_subset_scratch sp 128 368 q hs)
  · exact fun q hq hs => ha q hq (frame_subset_scratch sp 128 368 q hs)
  · exact fun d hd q hq hs => hr q hq (callee_subset_scratch sp 128 (depth := 368) hd q hs)
  · exact fun d hd q hq hs => ha q hq (callee_subset_scratch sp 128 (depth := 368) hd q hs)
  · exact fun _ hd => win.separate hd
  · intro t w mapped ht
    have call : ∀ d ≤ 368, 16 ∣ 368 - d → FieldCall E d t :=
      fun _ hd al => ⟨win.atCall w ht hd al,mapped⟩
    have arg := fun {d : Nat} (hd : d ≤ 368) =>
      rd.atCall (frame := 128) (depth := 368) (sp := sp) ha w ht hd
    have dest : ∀ i < 2, FieldTarget E t 64 (r + BitVec.ofNat 64 (32 * i)) :=
      fun i hi => ⟨wr.point.atCall (frame := 128) (depth := 368) (sp := sp)
        hr w ht (by decide) i (by omega),(wr.write i hi).carry w⟩
    have slot := fun {d : Nat} (hd : d ≤ 368) => win.target own w ht hd
    have x : FieldTarget E t 64 r := by simpa using dest 0 (by decide)
    have y : FieldTarget E t 64 (r + 32#64) := dest 1 (by decide)
    have z0 : ∀ d ≤ 368, FieldTarget E t d (sp - 128#64) :=
      fun d hd => by simpa using slot hd 0 (by decide)
    have z1 : ∀ d ≤ 368, FieldTarget E t d (sp - 96#64) := by
      intro d hd
      rw [show sp - 96#64 = sp - 128#64 + 32#64 by bv_omega]
      exact slot hd 1 (by decide)
    have z2 : ∀ d ≤ 368, FieldTarget E t d (sp - 64#64) := by
      intro d hd
      rw [show sp - 64#64 = sp - 128#64 + 64#64 by bv_omega]
      exact slot hd 2 (by decide)
    refine ⟨⟨call 48 (by decide) (by decide),arg (d := 48) (by decide) 2 (by decide)⟩,
      ⟨call 368 (by decide) (by decide),z2 368 (by decide),arg (d := 368) (by decide) 2 (by decide)⟩,
      ⟨call 80 (by decide) (by decide),z1 80 (by decide),(z2 80 (by decide)).toFieldSource⟩,
      ⟨call 64 (by decide) (by decide),z0 64 (by decide),(z1 64 (by decide)).toFieldSource,
        (z2 64 (by decide)).toFieldSource⟩,
      ⟨call 64 (by decide) (by decide),x,?_,(z1 64 (by decide)).toFieldSource⟩,
      ⟨call 64 (by decide) (by decide),y,arg (d := 64) (by decide) 1 (by decide),
        (z0 64 (by decide)).toFieldSource⟩,
      ⟨x.read,x.write,mapped⟩,⟨y.read,y.write,mapped⟩⟩
    simpa using arg (d := 64) (by decide) 0 (by decide)
  · exact fun _ hd => callee_subset_scratch sp 128 (depth := 368) hd

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
