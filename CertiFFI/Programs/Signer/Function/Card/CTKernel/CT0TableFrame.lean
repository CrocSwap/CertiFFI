/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableScanWP

open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

open CertiFFI.Programs.Signer.Function.CTKernel.EC CtGeCmovBlocks
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
variable {s t : State} {i : Nat}
theorem stackSpan (off n : Nat) (fit : off+n ≤ 4096) (al : off%8 = 0) :
    SpanAt scope (bottom + BitVec.ofNat 64 off) n 8 := by
  have hb : bottom.toNat = 0x7000dfe0 := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,hb]; omega
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,hb]; omega
  intro j hj
  exact .inl ⟨off+j,by omega,by rw [BitVec.add_assoc,← BitVec.ofNat_add]; rfl⟩

theorem rowSpan (hi : i < 15) (off n : Nat) (fit : off+n ≤ 72) (al : off%8 = 0) :
    SpanAt scope (row i + BitVec.ofNat 64 off) n 8 := by
  have hb : Shared.layout.rodataBase.toNat = 4521848 := by decide +kernel
  have hl : 1152 ≤ Shared.layout.rodataLen := by decide +kernel
  unfold row
  refine ⟨?_,?_,?_⟩
  · simp only [BitVec.toNat_add,BitVec.toNat_ofNat,hb]
    simp only [Nat.mod_eq_of_lt (show 72 * i < 2^64 by omega),Nat.mod_eq_of_lt (show off < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (show (4521848 + 72 % 2^64) % 2^64 + 72 * i < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (show (4521848 + 72 % 2^64) % 2^64 + 72 * i + off < 2^64 by omega)]; omega
  · simp only [BitVec.toNat_add,BitVec.toNat_ofNat,hb]; omega
  intro j hj
  refine .inr ⟨72 + 72 * i + off + j,by omega,?_⟩
  simp only [BitVec.add_assoc,BitVec.ofNat_add]

def FieldProof := ∀ {Q : State → Prop} {s : State} {dst src lr : VA}, Live s →
    s.regs.gpr[0]=dst → s.regs.gpr[1]=src → s.regs.gpr[30]=lr →
    SpanAt scope dst 32 8 → SpanAt scope src 32 8 →
    (∀ off, off+8≤32 → WriteNormalOK env s (dst + BitVec.ofNat 64 off) 8) →
    (∀ t, Live t → t.regs.SP_EL0=s.regs.SP_EL0 →
      (∀ j : Fin 31, 19 ≤ j.val → t.regs.gpr[j]=s.regs.gpr[j]) →
      (∀ q, Untagged q → ¬ inRange dst 32 q → bytes t q = bytes s q) → Q t) →
    field env scope leaf lr Q s

structure Frame (i : Nat) (s : State) : Prop where
  live : Live s
  sp : s.regs.SP_EL0 = top - 176#64
  dst : s.regs.gpr[21] = top - 120#64
  src : s.regs.gpr[20] = row i
  count : s.regs.gpr[22] = BitVec.ofNat 64 (i+1)
  saved : ∃ lo, ReadOK s (bytes s) (top - 48#64) 16 (pair16 lo env.ret)
  lr : ∃ lo, ReadOK s (bytes s) (top - 176#64) 16 (pair16 lo (CtTableSelectBlocks.pcAt base 22))
  ptr : ReadOK s (bytes s) (top - 160#64) 8 (row i)
  out : ∃ lo, ReadOK s (bytes s) (top - 144#64) 16 (pair16 lo bottom)

theorem avoid {p q : VA} {n m j : Nat} (hj : j < n) (hp : p.toNat+n ≤ 2^55)
    (hq : q.toNat+m ≤ 2^55) (sep : p.toNat+n ≤ q.toNat ∨ q.toNat+m ≤ p.toNat) :
    ¬ inRange q m (p + BitVec.ofNat 64 j) := by
  rintro ⟨k,hk,e⟩
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
  omega

theorem preserve {p q : VA} {n m : Nat} {d : BitVec (n*8)}
    (h : ReadOK s (bytes s) p n d) (l : Live t) (sp : SpanAt scope p n 8)
    (sq : SpanAt scope q m 8)
    (eq : ∀ x, Untagged x → ¬ inRange q m x → bytes t x = bytes s x)
    (sep : p.toNat+n ≤ q.toNat ∨ q.toNat+m ≤ p.toNat) : ReadOK t (bytes t) p n d := by
  refine ⟨?_,fun j hj => l.normal _ (sp.covers j hj),sp.low⟩
  intro j hj
  exact (eq _ (low (sp.covers j hj)) (avoid hj sp.low sq.low sep)).trans (h.bytes j hj)

theorem Frame.carry (h : Frame i s) (l : Live t) (e : t.regs.SP_EL0=s.regs.SP_EL0)
    (d : t.regs.gpr[21]=s.regs.gpr[21]) (x : t.regs.gpr[20]=s.regs.gpr[20])
    (c : t.regs.gpr[22]=s.regs.gpr[22])
    (eq : ∀ q, Untagged q → ¬ inRange (top-120#64) 64 q → bytes t q = bytes s q) :
    Frame i t := by
  obtain ⟨a,sa⟩ := h.saved
  obtain ⟨b,sb⟩ := h.lr
  obtain ⟨f,sf⟩ := h.out
  have sq := stackSpan 3976 64 (by decide) (by decide)
  exact ⟨l,e.trans h.sp,d.trans h.dst,x.trans h.src,c.trans h.count,
    ⟨a,preserve sa l (stackSpan 4048 16 (by decide) (by decide)) sq eq (by decide +kernel)⟩,
    ⟨b,preserve sb l (stackSpan 3920 16 (by decide) (by decide)) sq eq (by decide +kernel)⟩,
    preserve h.ptr l (stackSpan 3936 8 (by decide) (by decide)) sq eq (by decide +kernel),
    ⟨f,preserve sf l (stackSpan 3952 16 (by decide) (by decide)) sq eq (by decide +kernel)⟩⟩
end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
