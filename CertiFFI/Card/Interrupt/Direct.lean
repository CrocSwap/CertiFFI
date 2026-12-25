/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayAt

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}


/-- A call-free program. Branches may update different registers. -/
structure Direct (p : Prog) : Prop where
  tail : RegisterTail p
  writes : p.Writes replayWrites
  blind : BtypeFree p
  fits : ∀ {Rel : State → State → Prop}
    {Stop : State → State → State → exception → State → Prop}
    {okCall : {α : Type} → State → Call α → Prop} {I : State → Prop}, Fits Rel Stop @okCall I p

namespace Direct
variable {p q : Prog}

theorem done : Direct .done :=
  ⟨⟨.done,.done,.done⟩,.done,.done,.done⟩

theorem set {g : State → Regs → Regs} {fp : Footprint}
    (ok : ∀ l ∈ fp, l ∈ replayWrites)
    (state : ∀ b (s : State) r, g {s with regs := setBtype b s.regs} r = g s r)
    (regs : ∀ b s r, g s (setBtype b r) = setBtype b (g s r))
    (h : Direct p) : Direct (.setRegs g fp p) :=
  ⟨h.tail.set,.setRegs ok h.writes,
    .setRegs state regs (fun bad => (by decide +kernel : .pstate .BTYPE ∉ replayWrites) (ok _ bad)) h.blind,
    .setRegs (J := fun _ => True) (fun _ _ => trivial) h.fits⟩

theorem setUser {gpr sp} {n z c v : Regs → BitVec 1} {fp : Footprint}
    (ok : ∀ l ∈ fp, l ∈ replayWrites)
    (hg : ∀ b r, gpr (setBtype b r) = gpr r) (hs : ∀ b r, sp (setBtype b r) = sp r)
    (hn : ∀ b r, n (setBtype b r) = n r) (hz : ∀ b r, z (setBtype b r) = z r)
    (hc : ∀ b r, c (setBtype b r) = c r) (hv : ∀ b r, v (setBtype b r) = v r)
    (h : Direct p) : Direct (.setRegs (fun _ r => userWrite gpr sp n z c v r) fp p) :=
  .set ok (fun _ _ _ => rfl) (fun b _ r => userWrite_free hg hs hn hz hc hv b r) h

/-- A register write on top of a flag update `f`, as the flag-setting forms do it. `setUser`
alone makes the kernel compare the register file after the flag update with the one before it,
field by field; where that fails on a flag it computes the flag, and with a large constant
operand (`subs` with an immediate, `sbcs` with the zero register) that does not end. Here the
flag update is compared with `userWrite` once, over the same register file. -/
theorem setOver {f : Regs → Regs} {gpr : Regs → Vector (BitVec 64) 31} {sp : Regs → BitVec 64}
    {n z c v : Regs → BitVec 1} {fp : Footprint}
    (ok : ∀ l ∈ fp, l ∈ replayWrites)
    (hf : ∀ r, f r = userWrite (fun r => r.gpr) (fun r => r.SP_EL0) n z c v r)
    (hg : ∀ b r, gpr (setBtype b r) = gpr r) (hs : ∀ b r, sp (setBtype b r) = sp r)
    (hn : ∀ b r, n (setBtype b r) = n r) (hz : ∀ b r, z (setBtype b r) = z r)
    (hc : ∀ b r, c (setBtype b r) = c r) (hv : ∀ b r, v (setBtype b r) = v r)
    (h : Direct p) :
    Direct (.setRegs (fun _ r => {f r with gpr := gpr r, SP_EL0 := sp r}) fp p) := by
  have e : (fun (_ : State) r => {f r with gpr := gpr r, SP_EL0 := sp r}) =
      (fun _ r => userWrite gpr sp n z c v r) := by
    funext _ r; rw [hf]; rfl
  rw [e]; exact .setUser ok hg hs hn hz hc hv h

theorem bump {i : Nat} (h : Direct p) : Direct (.bump i p) :=
  ⟨⟨.bump h.tail.1,.bump h.tail.2.1,.bump h.tail.2.2⟩,.bump h.writes,.bump h.blind,
    .bump (J := fun _ => True) (fun _ _ _ _ _ => trivial) h.fits⟩

theorem test {c : State → Bool}
    (same : ∀ b (s : State), c {s with regs := setBtype b s.regs} = c s) (l : Direct p) (r : Direct q) : Direct (.test c p q) :=
  ⟨⟨.test l.tail.1 r.tail.1,.test l.tail.2.1 r.tail.2.1,.test l.tail.2.2 r.tail.2.2⟩,
    .test l.writes r.writes,.test same l.blind r.blind,.test l.fits r.fits⟩

end Direct

theorem ReadyAt.direct {r ar : Regs} {mem am : Memory} (kit : Kit Rel Stop R replayWrites @okCall)
    {p : Prog} (h : Direct p) : ReadyAt Rel Stop R am ar mem r p := by
  refine ⟨?_,fun _ s t _ _ err => (noThrow h.tail s t err).elim⟩
  intro rd fr _ s a t g _ rel step
  exact run kit (h.fits (I := fun _ => True)) rd fr h.writes s a t trivial rel step

/-- A direct program needs no agreement on BTYPE. -/
theorem ReadyAt.directOpen {r ar : Regs} {mem am : Memory}
    (kit : Kit Rel Stop (openReads R) replayWrites @okCall)
    {p : Prog} (h : Direct p) : ReadyAt Rel Stop R am ar mem r p :=
  ReadyAt.opened h.blind (ReadyAt.direct kit h)

open IsaWitness.Forms.Impl.BtiStep (ExecSpec cases)
open IsaWitness.Forms.Impl.GuardedBtiStep (formCase afterDecode)

theorem ReadyAt.guarded {real : Type} [Sail.SailReal real] {S : List Loc}
    (kit : Kit Rel Stop S replayWrites @okCall)
    {mem am : Memory} {r ar : Regs} {see : Int} {ks : List Nat} {F : Type}
    {E : ExecSpec F} {x : F} {reject : F → Bool}
    (ref : CertiFFI.Card.Walk.Unfaulted r) (act : CertiFFI.Card.Walk.Unfaulted ar)
    (valid : reject x = false)
    (h : ReadyAt Rel Stop R am (Register.SEE.set see ar) mem (Register.SEE.set see r) (E.prog x))
    {c : Case F} (hc : c ∈ IsaWitness.Forms.Impl.GuardedBtiStep.cases E reject see ks) :
    ReadyAt Rel Stop R am ar mem r (c.prog real x) := by
  refine ReadyAt.single kit ref act (see := see) (ks := ks) ?_ h
  simp only [IsaWitness.Forms.Impl.GuardedBtiStep.cases,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨false,by simp only [formCase,valid,Bool.false_eq_true,↓reduceIte]; rfl⟩
  · exact ⟨true,by simp only [formCase,valid,Bool.false_eq_true,↓reduceIte]; rfl⟩

end CertiFFI.Card.Interrupt.Replay
end
