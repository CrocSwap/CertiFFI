/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Tables
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Flags
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Again
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Machine
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Mask.Path
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.AfterMove

/-! The interrupted instruction inside the callee: what the state there has in common with the start, and
the real return that goes back to it. -/

open IsaWitness.Release.Export.S3RebuildCfg (pstate_IL_of_agree rebuildLocs)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
section Place
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm agree_of_frames)
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.HandlerRun (userR landed spsr)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers SveV1.stepSupplier
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

variable {f : BitVec 4} {pc : BitVec 64} {x t : State}

theorem flip {ls : List Loc} {a b : Regs} (h : Agree ls a b) : Agree ls b a := fun l hl =>
  agree_symm (l := l) (fun k hk => by rw [List.mem_singleton] at hk; subst hk; exact h k hl) l (.head _)

def withSp (v : BitVec 64) (r : Regs) : Regs := { r with SP_EL0 := v }
def withFs (v : BitVec 64) (r : Regs) : Regs := { r with FPSR := v }
def withFlags (f : BitVec 4) (r : Regs) : Regs := { r with PSTATE := { r.PSTATE with
  N := Sail.BitVec.extractLsb f 3 3
  Z := Sail.BitVec.extractLsb f 2 2
  C := Sail.BitVec.extractLsb f 1 1
  V := Sail.BitVec.extractLsb f 0 0 } }
def withSsbs (v : BitVec 1) (r : Regs) : Regs := { r with PSTATE := { r.PSTATE with SSBS := v } }


/-- The registers of the start state, in the form that the return was computed for. -/
theorem regs0 : sC.regs = userR 0#4 (Vector.ofFn callX) 0x7000f000#64 (initial .seal ∅).regs.FPSR pcC := by
  rw [sC_mk]; krfl

/-- The form differs from the registers at the entry only in what a program can see. -/
theorem edited (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) :
    Agree AfterReturn.kept sC.regs (userR f g sp fs pc) := by
  have e : userR f g sp fs pc =
      withFlags f (withSsbs 1#1 (withFs fs (withSp sp (Callees.editRegs sC.regs pc g)))) := by
    rw [regs0]; rfl
  rw [e]
  refine agree_comp (Callees.agree_edit (ls := AfterReturn.kept) _ pc g (by decide +kernel) (by decide +kernel)) ?_
  refine agree_comp (one (l := .field .SP_EL0) (g := withSp sp) (by intro r; rfl) (by decide +kernel) _) ?_
  refine agree_comp (one (l := .field .FPSR) (g := withFs fs) (by intro r; rfl) (by decide +kernel) _) ?_
  refine agree_comp (one (l := .pstate .SSBS) (g := withSsbs 1#1) (by intro r; rfl) (by decide +kernel) _) ?_
  exact one (l := .nzcv) (g := withFlags f) (by intro r; rfl) (by decide +kernel) _

/-- What is known of a state that the program reached from its entry without an interrupt. -/
structure Reached (f : BitVec 4) (pc : BitVec 64) (x : State) : Prop where
  agree : Agree rebuildLocs sC.regs x.regs
  profile : MachineProfile sC x
  extra : ExtraKeptNoDitSsbs sC.regs x.regs
  vec : ∀ r : Fin 32, (x.regs._Z[r]).extractLsb' 0 128 = (sC.regs._Z[r]).extractLsb' 0 128
  at_ : x.regs._PC = pc
  dit : x.regs.PSTATE.DIT = 0#1
  ssbs : x.regs.PSTATE.SSBS = 1#1
  btype : x.regs.PSTATE.BTYPE = 0#2
  n : x.regs.PSTATE.N = Sail.BitVec.extractLsb f 3 3
  z : x.regs.PSTATE.Z = Sail.BitVec.extractLsb f 2 2
  c : x.regs.PSTATE.C = Sail.BitVec.extractLsb f 1 1
  v : x.regs.PSTATE.V = Sail.BitVec.extractLsb f 0 0

/-- The registers the return goes to. -/
abbrev form (f : BitVec 4) (pc : BitVec 64) (x : State) : Regs :=
  userR f x.regs.gpr x.regs.SP_EL0 x.regs.FPSR pc

theorem Reached.el (h : Reached f pc x) : x.regs.PSTATE.EL = 0#2 := h.profile.early.ready.el0

theorem Reached.kept (h : Reached f pc x) : Agree AfterReturn.kept sC.regs x.regs := by
  have tp : Agree templateFields x.regs sC.regs :=
    agree_comp (agree_seeReset (by decide +kernel) x) h.profile.replay.1.fields
  intro l hl
  rcases List.mem_append.mp hl with m | m
  · exact h.agree l m
  · exact flip tp l m

theorem Reached.base (h : Reached f pc x) : Base x (form f pc x) := by
  have r0 := regs0
  have pipe : debugPipe x.regs = debugPipe sC.regs := h.profile.replay.1.debug
  have il : sC.regs.PSTATE.IL = x.regs.PSTATE.IL := pstate_IL_of_agree h.agree
  refine ⟨agree_comp (flip (h.kept)) (edited _ _ _ _ _), ?_, ?_, rfl, ?_⟩
  · have vec : ∀ r : Fin 32, ((form f pc x)._Z[r]).extractLsb' 0 128 = (x.regs._Z[r]).extractLsb' 0 128 := by
      intro r; rw [h.vec r, r0]; rfl
    have fc : (form f pc x).FPCR = x.regs.FPCR := by rw [h.extra.1, r0]; rfl
    have rw' : (form f pc x).bank_BitVec_64 .TPIDR_EL0 = x.regs.bank_BitVec_64 .TPIDR_EL0 := by
      rw [h.extra.2.1, r0]; rfl
    have ro : (form f pc x).bank_BitVec_64 .TPIDRRO_EL0 = x.regs.bank_BitVec_64 .TPIDRRO_EL0 := by
      rw [h.extra.2.2, r0]; rfl
    have pn : (form f pc x).PSTATE.N = x.regs.PSTATE.N := by rw [h.n]; rfl
    have pz : (form f pc x).PSTATE.Z = x.regs.PSTATE.Z := by rw [h.z]; rfl
    have pC : (form f pc x).PSTATE.C = x.regs.PSTATE.C := by rw [h.c]; rfl
    have pv : (form f pc x).PSTATE.V = x.regs.PSTATE.V := by rw [h.v]; rfl
    have pil : (form f pc x).PSTATE.IL = x.regs.PSTATE.IL := by rw [← il, r0]; rfl
    have pd : (form f pc x).PSTATE.DIT = x.regs.PSTATE.DIT := by rw [h.dit]; rfl
    have ps : (form f pc x).PSTATE.SSBS = x.regs.PSTATE.SSBS := by rw [h.ssbs]; rfl
    have pb : (form f pc x).PSTATE.BTYPE = x.regs.PSTATE.BTYPE := by rw [h.btype]; rfl
    have pe : (form f pc x).PSTATE.EL = 0#2 := rfl
    have at' : (form f pc x)._PC = x.regs._PC := by rw [h.at_]; rfl
    have gp : (form f pc x).gpr = x.regs.gpr := rfl
    have sp : (form f pc x).SP_EL0 = x.regs.SP_EL0 := rfl
    have fs : (form f pc x).FPSR = x.regs.FPSR := rfl
    simp only [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, pe, h.el,
      beq_self_eq_true, ite_true, vec, fc, rw', ro, pn, pz, pC, pv, pil, pd, ps, pb, at', gp, sp, fs]
  · rw [pipe, r0]; rfl
  · have z : _get_PMBLIMITR_EL1_Type_E ((initial .seal ∅).regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1 := by
      decide +kernel
    unfold MemModel.Bridge.EL0.SpeOff MemModel.Bridge.EL0.speKey
    exact z

/-- The return to the interrupted instruction leaves what a program can see, and is ready for the
next interrupt. -/
theorem Reached.landing (h : Reached f pc x) (regs : t.regs = landed f x.regs.gpr x.regs.SP_EL0 x.regs.FPSR pc)
    (mem : t.mem = x.mem) :
    Returned x t ∧ Sees (form f pc x) t.regs ∧ Register.__GIC_Pending.get t.regs = none ∧
      Register.__tlb_enabled.get t.regs = false := by
  have w : t.regs = written (form f pc x) pc (spsr f) (form f pc x).SP_EL2 (debugPipe (form f pc x)) := by
    rw [regs, landed]
  obtain ⟨r, see⟩ := Returned.ofList mem (Subsingleton.elim _ _) (h.base) w
  have p : Register.__GIC_Pending.get (initial .seal ∅).regs = none := by decide +kernel
  have l : Register.__tlb_enabled.get (initial .seal ∅).regs = false := by decide +kernel
  obtain ⟨a, b, _⟩ := Comparator.Landed.written_quiet
    (form f pc x) pc (spsr f) (form f pc x).SP_EL2 (debugPipe (form f pc x))
  exact ⟨r, see, by rw [w, a]; exact p, by rw [w, b]; exact l⟩

/-- The state after the return has again the registers of the form. -/
theorem Reached.again (h : Reached f pc x) (regs : t.regs = landed f x.regs.gpr x.regs.SP_EL0 x.regs.FPSR pc)
    (mem : t.mem = x.mem) : Reached f pc t := by
  obtain ⟨r, see, _, _⟩ := h.landing regs mem
  have r0 := regs0
  have ps := see.ps
  refine ⟨agree_comp h.agree r.rebuild, r.profile h.profile, ⟨?_, ?_, ?_⟩, ?_, see.pc, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [see.fc, r0]; rfl
  · rw [see.rw, r0]; rfl
  · rw [see.ro, r0]; rfl
  · intro n; rw [see.z, r0]; rfl
  all_goals rw [ps]
  all_goals rfl

end Place

section Reach
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open OSWitness.Machine OSWitness.Linux OSWitness.Contract OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.HandlerRun (landed Runs)
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness ReturnPage
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CtSign (Open)
open CtSign.Inside (Return eretVA)
open PageOne (viewsEq)
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.Seal.Evidence
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
variable {m : Nat} {x : State} {f : BitVec 4} {pc : BitVec 64}

/-- An address below the stack. -/
def Apart (v : VA) : Prop := v.toNat < 0x70000000
theorem unwritten {v : VA} (far : Apart v) : ¬ TagClosed env.writes v := by
  rintro ⟨y, ⟨j, hj, rfl⟩, tag⟩
  unfold Apart at far
  have clear : ∀ w : VA, w.toNat < 2^55 → IsaWitness.Release.Export.KitMem.untag w = w := by
    intro w hw
    apply BitVec.eq_of_toNat_eq
    unfold IsaWitness.Release.Export.KitMem.untag
    rw [BitVec.toNat_and, show (0x00ffffffffffffff#64).toNat = 2^56 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have l : low.toNat = 0x7000efe0 := by decide +kernel
  have sum : (low + BitVec.ofNat 64 j).toNat = low.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold IsaWitness.Release.Export.KitMem.TagEq at tag
  rw [clear v (by omega), clear _ (by omega)] at tag
  rw [tag, sum] at far
  omega
theorem byteStill (r : Run env m sC x) {v : VA} (far : Apart v) : el0ReadByte? x v = el0ReadByte? sC v := by
  refine r.frame v ?_ (unwritten far)
  unfold Apart at far
  rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (by omega)]
theorem walks (r : Run env m sC x) : Walks sC (seeReset x) := by
  have w := r.walk
  rw [sC_reset] at w
  exact w

/-! ## The start state is open for an interrupt -/
theorem sC_zero : ∀ i < 8, userMem sC (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0 := by
  intro i hi
  have num : ∀ j : Fin 8, let v := ProcessChecks.base + 8 + BitVec.ofNat 64 j.val
      (pageClass (page v)).isSome = true ∧ virtualByte v = 0 ∧ untag v < 2^31 ∧
        vpn v * 4096 = page v ∧
      (0x400510804 ≤ physAt v ∧ (physAt v < base ∨ base + 60 ≤ physAt v)) ∧ isMMIO (physAt v) = false := by decide +kernel
  obtain ⟨cls, val, low, pg, far, io⟩ := num ⟨i,hi⟩
  generalize ProcessChecks.base + 8 + BitVec.ofNat 64 i = v at cls val low pg far io ⊢
  have pa : el0ReadPA? s0 v = some (physAt v) := by
    have eq : el0ReadPA? s0 v = el0ReadPA? state v := by simp only [el0ReadPA?, cfgEq, memEq]
    rw [eq]
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp cls
    exact (views (bt := .seal) low (by rw [pg]; exact hc)).1
  obtain ⟨new, old⟩ := same.byte pa io
  have base : el0ReadByte? s0 v = some 0 := by
    have r := (readback.mem cls).trans (congrArg some val)
    have eq := (viewsEq (s := state) (t := s0) s0_mem cfgEq v).2
    exact eq.trans r
  change el0ReadByte? sC v = some 0
  rw [new, sC_mem, put_other _ _ far.2, PageOne.patch_other _ _ (.inr far.1), ← old]
  exact base
theorem sC_map : userMap sC = userMap state := funext fun v =>
  (same.map v).trans (viewsEq (s := state) (t := s0) s0_mem cfgEq v).1
theorem opened : Open sC := ⟨by rw [regs0]; decide +kernel, sC_map, sC_zero⟩
theorem keysC : pacKeysOf sC = pacKeysOf state := by
  have b : ∀ m, pacKeysOf (initial .seal m) = pacKeysOf (initial .seal ∅) := fun _ => rfl
  have c : pacKeysOf sC = pacKeysOf (initial .seal ∅) := by
    unfold pacKeysOf; rw [regs0]; rfl
  exact c.trans (b (memoryOf .seal)).symm

/-! ## The interrupt mask -/
theorem features : CtSign.Mask.Features sC := by
  constructor <;> rw [sC_regs] <;> decide +kernel
theorem texts : ∀ i : Fin 15, i.val ≠ 11 → CtSign.Mask.ordinary (wordsC.getD i.val 0) = true := by decide +kernel
theorem textKeeps : CtSign.Mask.TextKeeps env := by
  rintro s pc w ⟨i, n, rfl⟩ cur
  obtain ⟨bytes, hi, word⟩ := (cur.image _ _ ⟨i, n, rfl, rfl⟩).image
  have code := hi.codeAt (k := 0) (by decide)
  rw [BitVec.add_zero] at code
  obtain ⟨b0, b1, b2, b3, word', code'⟩ := cur.ready.code
  have one := (IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code).symm.trans (IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code')
  rw [word'] at one
  have same : wordsC.getD i.val 0 = w := word.symm.trans (Option.some.inj one)
  exact same ▸ CtSign.Mask.ordinary_keeps (texts i n)
theorem masked (r : Run env m sC x) : x.regs.PSTATE.I = sC.regs.PSTATE.I :=
  (CtSign.Mask.sysRun_keeps textKeeps kernel features r.toSysRun).1

theorem open_ (r : Run env m sC x) : Open x := by
  refine ⟨(masked r).trans opened.unmasked, ?_, fun j hj => ?_⟩
  · have e : userMap (seeReset x) = userMap x := by
      funext v
      have c : cfgAt (seeReset x) v = cfgAt x v := IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset x v
      have m : memOf (seeReset x) = memOf x := rfl
      simp only [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
        UserTranslation.fetchTranslation, el0ReadPA?, el0FetchPA?, el0Write?, c, m]
    exact e.symm.trans ((mapStill (walks r)).trans opened.map)
  · refine (byteStill r ?_).trans (opened.zero j hj)
    have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    unfold Apart
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem reached (r : Run env m sC x) (profile : MachineProfile sC x) (at_ : x.regs._PC = pc)
    (btype : x.regs.PSTATE.BTYPE = 0#2) (flags : flagsMatch (some f) x) : Reached f pc x := by
  have a := r.agree
  rw [sC_reset] at a
  have e := r.extra
  exact ⟨IsaWitness.Release.Export.CycleKeepsUser.agree_comp a
    (flip (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset (ls := IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs) (by decide +kernel) x)), profile,
    ⟨e.1, e.2.2.2.1, e.2.2.2.2⟩, r.vec, at_, e.2.1.trans (by rw [regs0]; rfl),
    e.2.2.1.trans (by rw [regs0]; rfl), btype, flags.1, flags.2.1, flags.2.2.1, flags.2.2.2⟩

/-- A real return instruction goes back to this state, and leaves what a program can see. -/
theorem goesBack (runs : Runs f pc) (r : Run env m sC x) (h : Reached f pc x) : ∃ t, Return x t := by
  obtain ⟨_, _, _, hyp⟩ := bytes (walks r) (fun j hj => by
    have far : Apart (eretVA + BitVec.ofNat 64 j) := by
      have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      unfold Apart
      rcases c with rfl | rfl | rfl | rfl <;> decide +kernel
    exact (IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset x _).trans (byteStill r far))
  obtain ⟨t, res, regs, mem⟩ := Returned.comes runs
    (Fetch.fetchOk (g := x.regs.gpr) (sp := x.regs.SP_EL0) (fs := x.regs.FPSR) hyp)
  obtain ⟨back, see, idle, _⟩ := h.landing regs mem
  have ps := see.ps
  refine ⟨t, ⟨_, res⟩, back, idle, ?_, ?_⟩
  · refine Eq.trans ?_ (keysC)
    have k : ∀ g sp fs, pacKeysOf { sC with regs := HandlerRun.userR f g sp fs pc } = pacKeysOf sC := by
      intro g sp fs; unfold pacKeysOf; rw [regs0]; rfl
    refine Eq.trans ?_ (k x.regs.gpr x.regs.SP_EL0 x.regs.FPSR)
    unfold pacKeysOf
    simp only [see.wide _ (show ArmFull.Bank_BitVec_64.APIAKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APIAKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APIBKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APIBKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APDAKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APDAKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APDBKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APDBKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APGAKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APGAKeyLo_EL1 ≠ _ by decide) (by decide)]
  · rw [ps]
    refine Eq.trans ?_ opened.unmasked
    rw [regs0]; rfl

end Reach
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
end
