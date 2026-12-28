/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.MemoryEvents
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Caller
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RegLogic

/-! A checked instruction rule derives two-run decode and fetch authority
from the memory views of a single visit. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep (stackOK WriteNormalOK)
open StoreFrame IsaWitness.Std.Mem.Store
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

structure Events : Prop where
  pair : IsaWitness.Release.TwoRun.StpWord.WriteEvents
  pair8 : IsaWitness.Release.TwoRun.StpWord.EventsAt 8
  read : IsaWitness.Release.TwoRun.ScalarLoad.ReadEvents
  write : IsaWitness.Release.TwoRun.ScalarStore.WriteEvents

abbrev Mask := Nat → Bool

structure Rule (w : BitVec 32) where
  check : Mask → Bool
  before : Mask → Bool := fun _ => true
  view : Context → Env → State → Prop
  extra : Context → State → Prop
  dec : ∀ [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts],
    Events → ∀ c f g, (∀ i, f i = true → g i = true) →
      before f = true → check g = true → Dec c f g w (extra c)
  frame : ∀ c, Framed w (extra c)
  auth : ∀ c f E s pc, Cursor (Env.code E) s pc w →
    Physical c.sec c.r0 (seeReset s) → view c E s → AuthorityFor c.sec c.r0 f w (extra c) s

variable {w : BitVec 32} {c : Context} {p q : Point} {mid : Mask}

def Rule.Site (r : Rule w) (c : Context) (s : State) : Prop :=
  ∃ (E : Env) (pc : BitVec 64), Cursor E.code s pc w ∧
    Physical c.sec c.r0 (seeReset s) ∧ r.view c E s

structure Rule.Input (r : Rule w) (c : Context) (p q : Point) (mid : Mask) : Prop where
  mono : ∀ i, p.secret i = true → mid i = true
  site : ∀ s, p.holds s → r.Site c s
  prog : ∀ s, p.holds s → ∃ u, UserCycle Rat fullInventory s u
  up : ∀ s u, p.holds s → UserCycle Rat fullInventory s u → q.holds u
  recover : ∀ (i : Fin 31), mid i.val = true → q.secret i.val = false →
    ∀ s u, q.holds s → q.holds u → Low (kernelLab mid c.sec) s u →
      s.regs.gpr[i] = u.regs.gpr[i]

  base : r.before p.secret = true

theorem weaken {f g : Mask} {D : State → Prop}
    (mono : ∀ i, f i = true → g i = true) (d : Dec c g g w D) : Dec c f g w D := by
  refine ⟨?_, d.2⟩
  intro s t h
  have lg : SLow (kernelDLab g c.sec w c.r0 D) s t :=
    ⟨⟨fun l hl => h.1.regs l (kernelPub_mono mono l hl),h.1.choice,h.1.occ,h.1.mem,
      trivial,trivial⟩,h.2⟩
  obtain ⟨u,es⟩ := d.2 s h.2.1
  obtain ⟨v,et⟩ := d.2 t h.2.2
  have r := d.1 s t lg
  unfold SPairAt at r ⊢
  rw [es,et] at r ⊢
  exact r

def Rule.word [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (r : Rule w) (events : Events) (ok : r.check mid = true) (input : r.Input c p q mid) :
    Word c w p q := by
  refine CT0Caller.word (r.dec events c p.secret mid input.mono input.base ok) (r.frame c)
    input.mono ?_ input.prog input.up input.recover
  intro s h
  obtain ⟨E,pc,cur,phys,v⟩ := input.site s h
  exact r.auth c p.secret E s pc cur phys v

def core (w : BitVec 32) (check : Mask → Bool)
    (dec : ∀ [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts],
      ∀ (c : Context) (f : Mask), check f = true → Dec c f f w (Core c)) : Rule w where
  check := check
  view := fun _ _ _ => True
  extra := Core
  dec := fun _ c _ g mono _ ok => weaken mono (dec c g ok)
  frame := fun c => coreFrame c w
  auth := fun _ f _ _ _ cur phys _ => coreAuth f cur phys

def visible (f : Mask) (rn : BitVec 5) := rn.toNat == 31 || !f rn.toNat

theorem visibleBase {f : Mask} {rn : BitVec 5} (h : visible f rn = true) :
    rn.toNat < 31 → f rn.toNat = false := by
  simp [visible] at h
  intro lt
  exact h.resolve_left (by omega)

def register (op : Op) : Rule op.encode :=
  core _ (fun f => CT0Reg.checkLogic f op)
    fun c _ ok => regDec c (CT0Reg.checkedLogic (fun _ h => h) op ok)

open IsaWitness.Forms.Impl.Forms

def adrp (x : AddressRelative.Adrp.Fields) : Rule (Op.adrp x).encode :=
  core _ (fun _ => true) fun c f _ => regDec c (CT0Reg.adrpPublic x f)

def add (x : AddSubImm.Fields) : Rule (Op.addImm x).encode :=
  core _ (fun f => visible f x.Rn || CT0Reg.checkLogic f (.addImm x)) (by
    intro _ c f h
    simp only [Bool.or_eq_true] at h
    rcases h with hp | hs
    · exact regDec c (CT0StackReg.addPublic x (visibleBase hp))
    exact regDec c (CT0Reg.checkedLogic (fun _ h => h) (.addImm x) hs))

def move (x : LogicalShift.Orr.Fields) : Rule (Op.orr x).encode :=
  core _ (fun f => (!LogicalShift.bad (LogicalShift.Orr.operands x) &&
    visible f x.Rn && visible f x.Rm) || CT0Reg.checkLogic f (.orr x)) (by
    intro _ c f h
    simp only [Bool.or_eq_true] at h
    rcases h with hp | hs
    · simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
      exact regDec c (CT0StackReg.orrPublic x hp.1.1 (visibleBase hp.1.2) (visibleBase hp.2))
    exact regDec c (CT0Reg.checkedLogic (fun _ h => h) (.orr x) hs))

def call (imm : BitVec 26) : Rule (Op.bl imm).encode :=
  core _ (fun _ => true) fun c f _ => branchDec c f imm

def retMask (f : Mask) := !f 30 && f 8 && f 9 && f 10 && f 11

theorem retDec (c : Context) (f : Mask) (ok : retMask f = true) :
    Dec c f f 0xd65f03c0#32 (Core c) := by
  simp only [retMask,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have d := ret_pair_between f (kernelPub_mono (by
    intro i hi
    have ne : i ≠ 30 := fun e => by subst i; simp [ok.1.1.1.1] at hi
    simp [callerGpr,scIsZeroSecGpr,ne]
    omega)) (kernelPub_mono (by
    intro i hi
    simp [scIsZeroSecGpr] at hi
    have e : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases e with rfl|rfl|rfl|rfl
    · exact ok.1.1.1.2
    · exact ok.1.1.2
    · exact ok.1.2
    exact ok.2)) c.sec c.r0
  have sub (s : State) (h : Core c s) : extraAt c.r0 c.sec 7 s :=
    ⟨h.1,h.2.1,fun a => False.elim (by omega),h.2.2.2.1,fun _ => h.2.2.2.2 trivial⟩
  constructor
  · refine SPairM.mono ?_ ?_ (fun _ _ h => h) (fun _ _ h => h) d
    · intro s t h
      exact ⟨h.1,⟨h.2.1.1,h.2.1.2.1,sub _ h.2.1.2.2⟩,⟨h.2.2.1,h.2.2.2.1,sub _ h.2.2.2.2⟩⟩
    intro s t h
    have back (u : State) (a : extraAt c.r0 c.sec 7 u) : Core c u :=
      ⟨a.1,a.2.1,fun b => b.elim,a.2.2.2.1,fun _ => a.2.2.2.2 rfl⟩
    exact ⟨h.1,⟨h.2.1.1,h.2.1.2.1,back _ h.2.1.2.2⟩,⟨h.2.2.1,h.2.2.2.1,back _ h.2.2.2.2⟩⟩
  intro s h
  exact ok_all (fun _ => true) c.sec c.r0 7 (by decide) s ⟨h.1,h.2.1,sub _ h.2.2⟩

def ret (x : Branch.RET.Fields) : Rule (Op.ret x).encode :=
  core _ (fun f => (Op.ret x).encode == 0xd65f03c0#32 && retMask f) (by
    intro _ c f h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨eq,ok⟩ := h
    rw [eq]
    exact retDec c f ok)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
