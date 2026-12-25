/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.HostReads
public import CertiFFI.Card.Interrupt.ReplayWrites

/-! Programs that do not read `PSTATE.BTYPE`. An indirect branch leaves BTYPE nonzero for the first
instruction of the function it enters. A data abort of that instruction may save BTYPE 0, so the
retry starts with another BTYPE than the first attempt. The body of the instruction ignores the
difference: BTYPE can be removed from its read list. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

def setBtype (b : BitVec 2) (r : Regs) : Regs := {r with PSTATE := {r.PSTATE with BTYPE := b}}

/-- A read list without BTYPE. -/
def openReads (R : List Loc) : List Loc := R.filter fun l => decide (l ≠ .pstate .BTYPE)

theorem mem_openReads {R : List Loc} {l : Loc} : l ∈ openReads R ↔ l ∈ R ∧ l ≠ .pstate .BTYPE := by
  simp [openReads]

/-- No function in the program depends on BTYPE, and no update changes it. -/
inductive BtypeFree : Prog → Prop
  | done : BtypeFree .done
  | setRegs {g fp k} : (∀ b (s : State) r, g {s with regs := setBtype b s.regs} r = g s r) →
      (∀ b s r, g s (setBtype b r) = setBtype b (g s r)) → .pstate .BTYPE ∉ fp → BtypeFree k → BtypeFree (.setRegs g fp k)
  | bump {site k} : BtypeFree k → BtypeFree (.bump site k)
  | skip {ks k} : (∀ b r, ks (setBtype b r) = ks r) → BtypeFree k → BtypeFree (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ b r, f (setBtype b r) = f r) → (∀ v, BtypeFree (k v)) →
      BtypeFree (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, BtypeFree (k v)) → BtypeFree (.choose site u k)
  | test {c t e} : (∀ b (s : State), c {s with regs := setBtype b s.regs} = c s) →
      BtypeFree t → BtypeFree e → BtypeFree (.test c t e)
  | call {α} {c : State → Call α} {k} :
      (∀ b (s : State), c {s with regs := setBtype b s.regs} = c s) → (∀ v, BtypeFree (k v)) →
      BtypeFree (.call c k)
  | raise {e} : (∀ b (s : State), e {s with regs := setBtype b s.regs} = e s) → BtypeFree (.raise e)

theorem copy_setBtype {l : Loc} (ne : l ≠ .pstate .BTYPE) (b : BitVec 2) (r t : Regs) :
    l.copy r (setBtype b t) = setBtype b (l.copy r t) := by
  cases l with
  | pstate f => cases f <;> first | rfl | exact (ne rfl).elim
  | field f => cases f <;> rfl
  | _ => rfl

theorem copy_btype {l : Loc} (ne : l ≠ .pstate .BTYPE) (r t : Regs) :
    (l.copy r t).PSTATE.BTYPE = t.PSTATE.BTYPE := by
  cases l with
  | pstate f => cases f <;> first | rfl | exact (ne rfl).elim
  | field f => cases f <;> rfl
  | _ => rfl

/-- Agreement without BTYPE is full agreement after BTYPE is copied. -/
theorem Agree.fill {R : List Loc} {r t : Regs} (h : Agree (openReads R) r t) :
    Agree R r (setBtype r.PSTATE.BTYPE t) := by
  intro l hl
  by_cases e : l = .pstate .BTYPE
  · subst e; rfl
  · rw [copy_setBtype e,h l (mem_openReads.mpr ⟨hl,e⟩)]

theorem HostAgree.fill {R : List Loc} {r t : Regs} (h : HostAgree (openReads R) r t) :
    HostAgree R r (setBtype r.PSTATE.BTYPE t) :=
  ⟨Agree.fill h.same,h.left,(hostOn_congr (r := setBtype r.PSTATE.BTYPE t) rfl rfl rfl).trans h.right⟩

theorem Agree.unfill {fp : List Loc} {r t : Regs} {b : BitVec 2} (no : .pstate .BTYPE ∉ fp)
    (h : Agree fp r (setBtype b t)) : Agree fp r t := by
  intro l hl
  have ne : l ≠ .pstate .BTYPE := fun e => no (e ▸ hl)
  have eq := congrArg (setBtype t.PSTATE.BTYPE) (h l hl)
  rw [copy_setBtype ne] at eq
  calc l.copy r t = setBtype t.PSTATE.BTYPE (setBtype b (l.copy r t)) := by
        rw [← copy_btype ne r t]; rfl
    _ = t := eq

private theorem freeState {α : Sort _} {R : List Loc} {f : State → α}
    (bl : ∀ b (s : State), f {s with regs := setBtype b s.regs} = f s)
    (rd : ∀ s t : State, HostAgree R s.regs t.regs → f s = f t) (s t : State)
    (ag : HostAgree (openReads R) s.regs t.regs) : f s = f t :=
  (rd s {t with regs := setBtype s.regs.PSTATE.BTYPE t.regs} ag.fill).trans (bl _ t)

private theorem freeRegs {α : Sort _} {R : List Loc} {f : Regs → α}
    (bl : ∀ b r, f (setBtype b r) = f r) (rd : ∀ r t : Regs, HostAgree R r t → f r = f t) (r t : Regs)
    (ag : HostAgree (openReads R) r t) : f r = f t := (rd r _ ag.fill).trans (bl _ t)

/-- BTYPE can be removed from the read list of such a program. -/
theorem BtypeFree.reads {p : Prog} {R : List Loc} (h : BtypeFree p) :
    HostReads R p → HostReads (openReads R) p := by
  induction h with
  | done => intro _; exact .done
  | setRegs state regs no _ ih =>
    intro rd
    cases rd with | setRegs hg rk =>
    refine .setRegs (fun s s' r r' es er => ?_) (ih rk)
    have same := hg s {s' with regs := setBtype s.regs.PSTATE.BTYPE s'.regs} r
      (setBtype r.PSTATE.BTYPE r') es.fill er.fill
    rw [state,regs] at same
    exact Agree.unfill no same
  | bump _ ih =>
    intro rd
    cases rd with | bump rk =>
    exact .bump (ih rk)
  | skip same _ ih =>
    intro rd
    cases rd with | skip hk rk =>
    exact .skip (freeRegs same hk) (ih rk)
  | peek same _ ih =>
    intro rd
    cases rd with | peek hf rk =>
    exact .peek (freeRegs same hf) fun v => ih v (rk v)
  | choose _ ih =>
    intro rd
    cases rd with | choose rk =>
    exact .choose fun v => ih v (rk v)
  | test same _ _ l r =>
    intro rd
    cases rd with | test hc a b =>
    exact .test (freeState same hc) (l a) (r b)
  | call same _ ih =>
    intro rd
    cases rd with | call hc rk =>
    exact .call (freeState same hc) fun v => ih v (rk v)
  | raise same =>
    intro rd
    cases rd with | raise he =>
    exact .raise (freeState same he)

theorem openReads_mono {A B : List Loc} (h : ∀ l ∈ A, l ∈ B) : openReads A ⊆ openReads B :=
  fun _ hl => mem_openReads.mpr ((mem_openReads.mp hl).imp_left (h _))

/-- The register file after an ordinary register instruction: new X registers, SP and NZCV. -/
def userWrite (gpr : Regs → Vector (BitVec 64) 31) (sp : Regs → BitVec 64)
    (n z c v : Regs → BitVec 1) (r : Regs) : Regs :=
  {r with gpr := gpr r, SP_EL0 := sp r, PSTATE := {r.PSTATE with N := n r, Z := z r, C := c r, V := v r}}

/-- For such a write only the new values have to ignore BTYPE. A direct comparison of the two
register files is far more expensive for the kernel. -/
theorem userWrite_free {gpr sp} {n z c v : Regs → BitVec 1}
    (hg : ∀ b r, gpr (setBtype b r) = gpr r) (hs : ∀ b r, sp (setBtype b r) = sp r)
    (hn : ∀ b r, n (setBtype b r) = n r) (hz : ∀ b r, z (setBtype b r) = z r)
    (hc : ∀ b r, c (setBtype b r) = c r) (hv : ∀ b r, v (setBtype b r) = v r) (b : BitVec 2)
    (r : Regs) : userWrite gpr sp n z c v (setBtype b r) = setBtype b (userWrite gpr sp n z c v r) := by
  simp only [userWrite,hg,hs,hn,hz,hc,hv]
  rfl

theorem BtypeFree.setUser {gpr sp} {n z c v : Regs → BitVec 1} {fp : List Loc} {k : Prog}
    (hg : ∀ b r, gpr (setBtype b r) = gpr r) (hs : ∀ b r, sp (setBtype b r) = sp r)
    (hn : ∀ b r, n (setBtype b r) = n r) (hz : ∀ b r, z (setBtype b r) = z r)
    (hc : ∀ b r, c (setBtype b r) = c r) (hv : ∀ b r, v (setBtype b r) = v r)
    (no : .pstate .BTYPE ∉ fp) (h : BtypeFree k) :
    BtypeFree (.setRegs (fun _ r => userWrite gpr sp n z c v r) fp k) :=
  .setRegs (fun _ _ _ => rfl) (fun b _ r => userWrite_free hg hs hn hz hc hv b r) no h

/-- Check a closed program node by node. Each function ignores BTYPE by computation. -/
macro "btype_program" : tactic => `(tactic|
  repeat' first
    | exact fun _ _ => rfl
    | exact fun _ _ _ => rfl
    | exact BtypeFree.done
    | decide +kernel
    | apply BtypeFree.setRegs
    | apply BtypeFree.bump
    | apply BtypeFree.skip
    | apply BtypeFree.peek
    | apply BtypeFree.choose
    | apply BtypeFree.test
    | apply BtypeFree.call
    | apply BtypeFree.raise
    | split
    | intro _)

end CertiFFI.Card.Interrupt
end
