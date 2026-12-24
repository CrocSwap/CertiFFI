/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Static
public import CertiFFI.Card.Rules.Release.Export.LineCert.SingleMode

/-! Register reads of a program under a kernel that runs at EL2.

With such a kernel, `SCTLR_EL2` and `TCR_EL2` control EL0, and `SCTLR_EL1` and `TCR_EL1` do not.
A program model still names all four, because it also covers a kernel at EL1. Here two runs are
compared only at states where EL2 is in control. The two EL1 registers may then differ, for example
because a virtual machine ran in between. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.SimdAccess
open IsaWitness.Forms.Impl.BtiStep (bumps decodePrefix)
open IsaWitness.Forms.Impl.EodCases (eodW)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
open CertiFFI.Card.Rules.Release.Export.LineCert (SingleCase)
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The kernel runs at EL2 and controls EL0 from there. -/
def hostOn (r : Regs) : Bool := featureAt r .FEAT_VHE && el2At r && hostBits r

theorem hostOn_congr {r r' : Regs} (feat : r.FeatureImpl = r'.FeatureImpl)
    (scr : r.bank_BitVec_64 .SCR_EL3 = r'.bank_BitVec_64 .SCR_EL3)
    (hcr : r.bank_BitVec_64 .HCR_EL2 = r'.bank_BitVec_64 .HCR_EL2) : hostOn r = hostOn r' := by
  have f : featureAt r = featureAt r' := by funext x; unfold featureAt; rw [feat]
  have s : Register.SCR_EL3.get r = Register.SCR_EL3.get r' := scr
  have h : Register.HCR_EL2.get r = Register.HCR_EL2.get r' := hcr
  unfold hostOn hostBits el2At hasEL2 hasEL3 nonSecure secureEL2 secureEL2Allowed
  rw [f,s,h]

/-- The EL1 registers that do not control EL0 under a kernel at EL2. -/
def guestFields : List Loc := [.bBitVec_64 .SCTLR_EL1,.bBitVec_64 .TCR_EL1]

/-- The locations `ls` agree, and EL2 is in control on both sides. -/
structure HostAgree (ls : List Loc) (r r' : Regs) : Prop where
  same : Agree ls r r'
  left : hostOn r = true
  right : hostOn r' = true

theorem HostAgree.sub {ls ks : List Loc} {r r' : Regs} (h : HostAgree ls r r')
    (sub : ∀ l ∈ ks, l ∈ ls) : HostAgree ks r r' :=
  ⟨fun l hl => h.same l (sub l hl),h.left,h.right⟩

/-- `Prog.Reads` for states where EL2 is in control. -/
inductive HostReads (ls : List Loc) : Prog → Prop where
  | done : HostReads ls .done
  | setRegs {g fp k} :
      (∀ (s s' : State) (r r' : Regs), HostAgree ls s.regs s'.regs → HostAgree ls r r' →
        Agree fp (g s r) (g s' r')) →
      HostReads ls k → HostReads ls (.setRegs g fp k)
  | bump {site k} : HostReads ls k → HostReads ls (.bump site k)
  | skip {ks k} : (∀ r r' : Regs, HostAgree ls r r' → ks r = ks r') → HostReads ls k →
      HostReads ls (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ r r' : Regs, HostAgree ls r r' → f r = f r') →
      (∀ v, HostReads ls (k v)) → HostReads ls (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, HostReads ls (k v)) →
      HostReads ls (.choose site u k)
  | test {c t e} : (∀ s s' : State, HostAgree ls s.regs s'.regs → c s = c s') →
      HostReads ls t → HostReads ls e → HostReads ls (.test c t e)
  | call {α} {c : State → Call α} {k} :
      (∀ s s' : State, HostAgree ls s.regs s'.regs → c s = c s') →
      (∀ v, HostReads ls (k v)) → HostReads ls (.call c k)
  | raise {e} : (∀ s s' : State, HostAgree ls s.regs s'.regs → e s = e s') →
      HostReads ls (.raise e)

theorem HostReads.of {ls : List Loc} {p : Prog} (h : p.Reads ls) : HostReads ls p := by
  induction h with
  | done => exact .done
  | setRegs f _ ih => exact .setRegs (fun s s' r r' a b => f s s' r r' a.same b.same) ih
  | bump _ ih => exact .bump ih
  | skip f _ ih => exact .skip (fun r r' a => f r r' a.same) ih
  | peek f _ ih => exact .peek (fun r r' a => f r r' a.same) ih
  | choose _ ih => exact .choose ih
  | test f _ _ l r => exact .test (fun s s' a => f s s' a.same) l r
  | call f _ ih => exact .call (fun s s' a => f s s' a.same) ih
  | raise f => exact .raise (fun s s' a => f s s' a.same)

/-! ### Programs that do not look at the two registers -/

/-- Other values in the two registers. -/
def guestSet (v w : BitVec 64) (r : Regs) : Regs :=
  { r with bank_BitVec_64 := (r.bank_BitVec_64.set .SCTLR_EL1 v).set .TCR_EL1 w }

/-- With EL2 in control, no step of the program depends on the two registers. -/
inductive Blind : Prog → Prop where
  | done : Blind .done
  | setRegs {g fp k} : (∀ (s : State) (r : Regs) v w v' w', hostOn s.regs = true → hostOn r = true →
        Agree fp (g { s with regs := guestSet v w s.regs } (guestSet v' w' r)) (g s r)) →
      Blind k → Blind (.setRegs g fp k)
  | bump {site k} : Blind k → Blind (.bump site k)
  | skip {ks k} : (∀ r v w, hostOn r = true → ks (guestSet v w r) = ks r) → Blind k →
      Blind (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ r v w, hostOn r = true → f (guestSet v w r) = f r) →
      (∀ v, Blind (k v)) → Blind (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, Blind (k v)) → Blind (.choose site u k)
  | test {c t e} : (∀ (s : State) v w, hostOn s.regs = true →
        c { s with regs := guestSet v w s.regs } = c s) →
      Blind t → Blind e → Blind (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ (s : State) v w, hostOn s.regs = true →
        c { s with regs := guestSet v w s.regs } = c s) →
      (∀ v, Blind (k v)) → Blind (.call c k)

theorem hostOn_guestSet (v w : BitVec 64) (r : Regs) : hostOn (guestSet v w r) = hostOn r :=
  hostOn_congr rfl rfl rfl

/-- No location of the list overlaps the two registers without being one of them. -/
def Apart (ls : List Loc) : Prop :=
  ∀ l ∈ ls, l ∈ guestFields ∨ ∀ w ∈ guestFields, w.overlaps l = false

theorem guestSet_frames (v w : BitVec 64) : Footprint.Frames guestFields (guestSet v w) := by
  intro r
  simp only [guestFields,guestSet,Footprint.restore,List.foldl,Loc.copy]
  congr 1
  funext i
  simp only [RegMap.set]
  split <;> (try split) <;> simp_all

/-- Give the second state the first one's values in the two registers. The other locations agree
already. -/
theorem HostAgree.level {ls : List Loc} {r r' : Regs} (apart : Apart ls)
    (h : HostAgree (ls.filter fun l => decide (l ∉ guestFields)) r r') :
    HostAgree ls r (guestSet (r.bank_BitVec_64 .SCTLR_EL1) (r.bank_BitVec_64 .TCR_EL1) r') := by
  refine ⟨?_,h.left,(hostOn_guestSet _ _ _).trans h.right⟩
  intro l hl
  by_cases g : l ∈ guestFields
  · simp only [guestFields,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl | rfl
    all_goals
      simp only [Loc.copy,guestSet]
      congr 1
      funext i
      simp only [RegMap.set]
      split <;> (try split) <;> simp_all
  · have away := (apart l hl).resolve_left g
    have old : Agree [l] r r' := by
      simpa [Agree] using h.same l (List.mem_filter.mpr ⟨hl,decide_eq_true g⟩)
    exact Facts.agree_trans old (Facts.agree_of_frames (guestSet_frames _ _) away r') l (.head _)

theorem pick {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {l : Loc} (hl : l ∈ ls) :
    Agree [l] r r' := by
  simpa [Agree] using h l hl

theorem Blind.reads {ls : List Loc} (apart : Apart ls) {p : Prog} (b : Blind p)
    (h : HostReads ls p) : HostReads (ls.filter fun l => decide (l ∉ guestFields)) p := by
  have level (s s' : State) (a : HostAgree (ls.filter fun l => decide (l ∉ guestFields))
      s.regs s'.regs) := a.level apart
  induction b with
  | done => exact .done
  | @setRegs g fp k same _ ih =>
    cases h with | setRegs f h =>
    refine .setRegs (fun s s' r r' a b => ?_) (ih h)
    intro l hl
    let v := s.regs.bank_BitVec_64 .SCTLR_EL1
    let w := s.regs.bank_BitVec_64 .TCR_EL1
    let v' := r.bank_BitVec_64 .SCTLR_EL1
    let w' := r.bank_BitVec_64 .TCR_EL1
    have x : Agree fp (g s r) (g { s' with regs := guestSet v w s'.regs } (guestSet v' w' r')) :=
      f s _ r _ (level s s' a) (b.level apart)
    have y := same s' r' v w v' w' a.right b.right
    exact Facts.agree_trans (pick x hl) (pick y hl) l (.head _)
  | bump _ ih => cases h with | bump h => exact .bump (ih h)
  | skip same _ ih =>
    cases h with | skip f h =>
    exact .skip (fun r r' a => (f r _ (a.level apart)).trans (same r' _ _ a.right)) (ih h)
  | peek same _ ih =>
    cases h with | peek f h =>
    exact .peek (fun r r' a => (f r _ (a.level apart)).trans (same r' _ _ a.right))
      fun v => ih v (h v)
  | choose _ ih => cases h with | choose h => exact .choose fun v => ih v (h v)
  | test same _ _ iht ihe =>
    cases h with | test f t e =>
    exact .test (fun s s' a => (f s _ (level s s' a)).trans (same s' _ _ a.right)) (iht t) (ihe e)
  | call same _ ih =>
    cases h with | call f h =>
    exact .call (fun s s' a => (f s _ (level s s' a)).trans (same s' _ _ a.right))
      fun v => ih v (h v)

theorem Blind.bumps {p : Prog} (h : Blind p) (ks : List Nat) :
    Blind (IsaWitness.Forms.Impl.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact h
  | cons _ _ ih => exact .bump ih

/-- The decoder prefix does not look at them either. -/
theorem Blind.single {see : Int} {ks : List Nat} {p q : Prog} (sc : SingleCase see ks q p)
    (h : Blind q) : Blind p := by
  obtain ⟨b,rfl⟩ := sc
  have e : Blind (eodW b q) := by
    cases b
    · exact h
    · exact .test (fun _ _ _ _ => rfl) (.call (fun _ _ _ _ => rfl) fun _ => h) h
  refine .setRegs (fun _ _ _ _ _ _ _ _ l hl => ?_) (e.bumps ks)
  simp only [IsaWitness.Forms.Impl.BtiStep.seeFootprint,List.mem_singleton] at hl
  subst hl
  simp [Loc.copy,Register.SEE]

end CertiFFI.Card.Interrupt
end
