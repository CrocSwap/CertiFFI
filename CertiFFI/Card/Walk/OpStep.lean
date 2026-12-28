/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import CertiFFI.Card.Walk.RegionTemplates
public import CertiFFI.Card.Walk.Access
public import CertiFFI.Card.Walk.CallFrames
public import CertiFFI.Card.Walk.AddSub
public import CertiFFI.Card.Walk.Adds
public import CertiFFI.Card.Walk.Subs
public import CertiFFI.Card.Walk.SubShift
public import CertiFFI.Card.Walk.Shift
public import CertiFFI.Card.Walk.AddSubCarry
public import CertiFFI.Card.Walk.LogicalShift
public import CertiFFI.Card.Walk.LogicalImm
public import CertiFFI.Card.Walk.Orr
public import CertiFFI.Card.Walk.Immediate
public import CertiFFI.Card.Walk.Movk
public import CertiFFI.Card.Walk.MovnAdr
public import CertiFFI.Card.Walk.ExtrRev
public import CertiFFI.Card.Walk.Multiply
public import CertiFFI.Card.Walk.BitfieldMore
public import CertiFFI.Card.Walk.Csel
public import CertiFFI.Card.Walk.CselMore
public import CertiFFI.Card.Walk.Branch
public import CertiFFI.Card.Walk.BcondKept
public import CertiFFI.Card.Walk.Ubfm
public import CertiFFI.Card.Walk.LogicalImmMore
public import CertiFFI.Card.Walk.Cbz
public import CertiFFI.Card.Walk.Direct
public import CertiFFI.Card.Walk.Bl
public import CertiFFI.Card.Walk.Ret

/-! Generic `Region.Contract` single-step lifters over a concrete `(s₀, gpr, sp, nzcv?, Bytes)`
machine snapshot (`atState`), discharging `RegGuard`, `Cursor.advance`, `Continues`, `Walks`,
and `OwnWritesView` once for all generated straight-line and basic-block walk proofs (D2936 Step 1). -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop)
open IsaWitness.Release.Export.KitMem (InFoot Untagged untag)
open IsaWitness.Release.Export.SvebM1b (writesOkL)
open IsaWitness.Release.Export.Walk (candidates pathCalls)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Optional exact match on the 4 PSTATE NZCV condition flags (`none` leaves flags unconstrained). -/
def flagsMatch (fl : Option (BitVec 4)) (s : State) : Prop :=
  match fl with
  | none => True
  | some f =>
    s.regs.PSTATE.N = Sail.BitVec.extractLsb f 3 3 ∧
    s.regs.PSTATE.Z = Sail.BitVec.extractLsb f 2 2 ∧
    s.regs.PSTATE.C = Sail.BitVec.extractLsb f 1 1 ∧
    s.regs.PSTATE.V = Sail.BitVec.extractLsb f 0 0

/-- Concrete register + optional NZCV + low-address byte-view snapshot at a `Region.At` point,
carrying `Walks (seeReset s₀) (seeReset s)` so all memory side-conditions can be stated purely
on the initial state `s₀` and byte view `V`. -/
def atState (s₀ : State) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (s : State) : Prop :=
  Walks (seeReset s₀) (seeReset s) ∧
  s.regs.gpr = g ∧
  s.regs.SP_EL0 = sp ∧
  flagsMatch fl s ∧
  ∀ q, Untagged q → el0ReadByte? (seeReset s) q = V q

/-- Bundled pure machine state snapshot `(g, sp, fl, V)` for O(1) symbolic step chaining. -/
structure StateSnap where
  g : Vector (BitVec 64) 31
  sp : BitVec 64
  fl : Option (BitVec 4)
  V : Bytes

abbrev atSnap (s₀ : State) (st : StateSnap) : State → Prop :=
  atState s₀ st.g st.sp st.fl st.V

/-- Functional code image: each address maps to at most one instruction word. -/
def CodeDet (code : Text) : Prop := ∀ p w₁ w₂, code p w₁ → code p w₂ → w₁ = w₂

/-- Base register value (`SP_EL0` for `r = 31`, `X[r]` otherwise) from `(g, sp)`. -/
def baseOf (g : Vector (BitVec 64) 31) (sp : BitVec 64) (r : BitVec 5) : BitVec 64 :=
  if r.toNat = 31 then sp else IsaWitness.Release.Export.KitL1.rd64G r g

/-- 16-byte stack alignment side-condition when `rn = 31`. -/
def stackOK (sp : BitVec 64) (rn : BitVec 5) : Prop :=
  rn.toNat = 31 → (sp != ArmFull.Functions.Align_bits sp 16) = false

/-- Pure `s₀`/`V` read side-condition for an `n`-byte read at `b` returning `d`. -/
structure ReadOK (s₀ : State) (V : Bytes) (b : BitVec 64) (n : Nat) (d : BitVec (n * 8)) : Prop where
  bytes : ∀ j < n, V (b + BitVec.ofNat 64 j) = some (d.extractLsb' (8 * j) 8)
  normal : ∀ j < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (b + BitVec.ofNat 64 j)
  low : b.toNat + n ≤ 2 ^ 55

/-- Pure `E`/`s₀` write side-condition for an `n`-byte store at `b`. -/
structure WriteOK (E : Env) (s₀ : State) (b : BitVec 64) (n : Nat) : Prop where
  access : StoreAccess s₀ b n
  inW : ∀ q, InFoot b n q → TagClosed E.writes q

/-- `WriteOK` plus per-byte `NormalLeaf` (required for half-aligned `STP` via `stpOffHalfF`). -/
structure WriteNormalOK (E : Env) (s₀ : State) (b : BitVec 64) (n : Nat) : Prop
    extends WriteOK E s₀ b n where
  normal : ∀ j < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (b + BitVec.ofNat 64 j)

/-- Pure `UserRegs` snapshot built from `(pc, g, sp, fl)` (integer/NZCV fields only). -/
def snapRegs (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : BitVec 4) :
    UserView.UserRegs where
  pc := pc
  sp := sp
  gpr := fun i => g[i]
  vlow := fun _ => 0#128
  fpControl := 0#64
  fpStatus := 0#64
  tlsRW := 0#64
  tlsRO := 0#64
  n := Sail.BitVec.extractLsb fl 3 3
  z := Sail.BitVec.extractLsb fl 2 2
  c := Sail.BitVec.extractLsb fl 1 1
  v := Sail.BitVec.extractLsb fl 0 0

/-- Derive `RegGuard s w` automatically from an active `Cursor`, `Continues w`, and `NonRaiserWord w`. -/
theorem regGuardOf {code : Text} {s : State} {pc : BitVec 64} {w : BitVec 32}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) :
    RegGuard s w :=
  cur.guard hw nr

/-- Decidable single-word check implying `Continues w` (works for both register and memory words). -/
def wordContinuesOk (w : BitVec 32) : Bool :=
  writesOkL (rebuildAvoid ++ btLocs) w &&
  ((candidates w).all fun f =>
    match IsaWitness.Release.Export.FormInventory.fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k => decide (k ∈ pathCalls)) &&
  decide (w.extractLsb' 12 20 ≠ eretTop)

private theorem bt_sub_fp : ∀ l ∈ rebuildAvoid ++ btLocs, l ∈ rebuildAvoid ++ fpLocs ++ btLocs := by
  decide +kernel

theorem continues_of_ok {w : BitVec 32} (h : wordContinuesOk w = true) : Continues w := by
  simp only [wordContinuesOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨ChecksFor.avoids ⟨h.1.1, h.1.2⟩ rfl bt_sub_fp, h.2⟩

theorem continues_of_all {words : Nat → BitVec 32} {idxs : List Nat}
    (hall : idxs.all (fun i => wordContinuesOk (words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words i)) = true)
    (i : Nat) (hi : i ∈ idxs) : Continues (words i) := by
  have h := List.all_eq_true.mp hall i hi
  simp only [Bool.and_eq_true] at h
  exact continues_of_ok h.1

theorem nonRaiser_of_all {words : Nat → BitVec 32} {idxs : List Nat}
    (hall : idxs.all (fun i => wordContinuesOk (words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words i)) = true)
    (i : Nat) (hi : i ∈ idxs) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words i) = true := by
  have h := List.all_eq_true.mp hall i hi
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem baseVal_of_atState {s₀ s : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} (h : atState s₀ g sp fl V s) (r : BitVec 5) :
    IsaWitness.Release.Export.KitLdpPost.baseVal r s.regs = baseOf g sp r := by
  unfold IsaWitness.Release.Export.KitLdpPost.baseVal baseOf
  rw [h.2.2.1, AddSubShift.rd64, h.2.1]
  rfl

theorem storeData_of_atState {s₀ s : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} (h : atState s₀ g sp fl V s) (sz : Nat) (r : BitVec 5) :
    IsaWitness.Forms.Impl.LdstKit.storeData sz r s.regs =
      IsaWitness.Forms.Impl.LdstKit.storeData sz r (IsaWitness.Release.Export.KitL1.onGpr g) := by
  unfold IsaWitness.Forms.Impl.LdstKit.storeData
  rw [h.2.1]
  rfl

theorem gprVec_of_atState {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {s : State} (h : atState s₀ g sp fl V s) :
    IsaWitness.Release.Export.KitL1.gprVec (projRegs s) = g := by
  ext i hi
  simp [IsaWitness.Release.Export.KitL1.gprVec, projRegs, h.2.1]

private theorem nzcv_repack (fl : BitVec 4) :
    Sail.BitVec.extractLsb fl 3 3 +++ Sail.BitVec.extractLsb fl 2 2 +++
      Sail.BitVec.extractLsb fl 1 1 +++ Sail.BitVec.extractLsb fl 0 0 = fl := by
  revert fl; decide

theorem flagsMatch_of_eq {fl : Option (BitVec 4)} {s t : State}
    (h : flagsMatch fl s)
    (hN : t.regs.PSTATE.N = s.regs.PSTATE.N)
    (hZ : t.regs.PSTATE.Z = s.regs.PSTATE.Z)
    (hC : t.regs.PSTATE.C = s.regs.PSTATE.C)
    (hV : t.regs.PSTATE.V = s.regs.PSTATE.V) :
    flagsMatch fl t := by
  cases fl with
  | none => trivial
  | some f => exact ⟨hN.trans h.1, hZ.trans h.2.1, hC.trans h.2.2.1, hV.trans h.2.2.2⟩

theorem flagsMatch_of_userNZCV {fl : Option (BitVec 4)} {s t : State}
    (hel : s.regs.PSTATE.EL = 0#2) (h : flagsMatch fl s)
    (hN : t.regs.PSTATE.N = Sail.BitVec.extractLsb (IsaWitness.Release.Export.KitL1.userNZCV (projRegs s)) 3 3)
    (hZ : t.regs.PSTATE.Z = Sail.BitVec.extractLsb (IsaWitness.Release.Export.KitL1.userNZCV (projRegs s)) 2 2)
    (hC : t.regs.PSTATE.C = Sail.BitVec.extractLsb (IsaWitness.Release.Export.KitL1.userNZCV (projRegs s)) 1 1)
    (hV : t.regs.PSTATE.V = Sail.BitVec.extractLsb (IsaWitness.Release.Export.KitL1.userNZCV (projRegs s)) 0 0) :
    flagsMatch fl t := by
  cases fl with
  | none => trivial
  | some f =>
    have hu : IsaWitness.Release.Export.KitL1.userNZCV (projRegs s) = f := by
      simp only [IsaWitness.Release.Export.KitL1.userNZCV, projRegs, hel, beq_self_eq_true, ↓reduceIte,
        h.1, h.2.1, h.2.2.1, h.2.2.2]
      exact nzcv_repack f
    rw [hu] at hN hZ hC hV
    exact ⟨hN, hZ, hC, hV⟩

theorem addSubImmU_of_atState {op : Bool} {x : AddSubImm.Fields}
    {pc : BitVec 64} {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {s : State} (h : atState s₀ g sp fl V s) :
    IsaWitness.Release.Export.KitL1.addSubImmU op x (projRegs s) = IsaWitness.Release.Export.KitL1.addSubImmU op x (snapRegs pc g sp 0#4) := by
  simp only [IsaWitness.Release.Export.KitL1.addSubImmU, IsaWitness.Release.Export.KitL1.op64U, projRegs, snapRegs, h.2.1, h.2.2.1]

theorem addrRelU_of_atState {page : Bool} {o : AddressRelative.Operands}
    {pc : BitVec 64} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {s : State} (hel : s.regs.PSTATE.EL = 0#2) (hpc : s.regs._PC = pc) :
    IsaWitness.Release.Export.KitL1.addrRelU page o (projRegs s) = IsaWitness.Release.Export.KitL1.addrRelU page o (snapRegs pc g sp 0#4) := by
  simp only [IsaWitness.Release.Export.KitL1.addrRelU, projRegs, snapRegs, hel, beq_self_eq_true, ↓reduceIte, hpc]

theorem selectU_of_atState {inc invt : Bool} {o : Conditional.Operands}
    {pc : BitVec 64} {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes} {s : State} (hel : s.regs.PSTATE.EL = 0#2)
    (h : atState s₀ g sp (some fl) V s) :
    IsaWitness.Release.Export.KitL1.selectU inc invt o (projRegs s) = IsaWitness.Release.Export.KitL1.selectU inc invt o (snapRegs pc g sp fl) := by
  have hgv : IsaWitness.Release.Export.KitL1.gprVec (projRegs s) = IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl) := by
    ext i hi; simp [IsaWitness.Release.Export.KitL1.gprVec, projRegs, snapRegs, h.2.1]
  have hhd : IsaWitness.Release.Export.KitL1.holdsU o.condition (projRegs s) = IsaWitness.Release.Export.KitL1.holdsU o.condition (snapRegs pc g sp fl) := by
    have hf := h.2.2.2.1
    simp only [flagsMatch] at hf
    simp only [IsaWitness.Release.Export.KitL1.holdsU, projRegs, snapRegs, hel, beq_self_eq_true, ↓reduceIte,
      hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  simp only [IsaWitness.Release.Export.KitL1.selectU, hgv, hhd]

theorem carryResult_of_atState {sub : Bool} {x : AddSubCarry.Operands}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : BitVec 4}
    {V : Bytes} {s : State} (hel : s.regs.PSTATE.EL = 0#2)
    (h : atState s₀ g sp (some fl) V s) :
    carryResult sub x (projRegs s) = carryVal sub x g (Sail.BitVec.extractLsb fl 1 1) := by
  unfold carryResult
  rw [gprVec_of_atState h]
  have hf := h.2.2.2.1
  simp only [flagsMatch] at hf
  simp only [projRegs, hel, beq_self_eq_true, ↓reduceIte, hf.2.2.1]

open CertiFFI.Card.Rules.Std.Cycle (RunG)
open IsaWitness.Release.Export.FormInventory (fullInventory)

/-- A region contract retaining both the length and the user-cycle witnesses. -/
def Timed (n : Nat) (E : Env) (pc nextPC : BitVec 64) (P Q : State → Prop) : Prop :=
  ∀ s, At E pc s → P s → ∃ t, RunG (UserCycle Rat fullInventory) n s t ∧
    Region.Run E n s t ∧ At E nextPC t ∧ Q t

namespace Timed
variable {E : Env} {n m : Nat} {a b c : BitVec 64} {P Q R : State → Prop}

theorem forget (h : Timed n E a b P Q) : Contract E a b P Q := by
  intro s ha hp
  obtain ⟨t, _, rest⟩ := h s ha hp
  exact ⟨n, t, rest⟩

private theorem join {step : State → State → Prop} {s u t : State}
    (x : RunG step n s u) (y : RunG step m u t) : RunG step (n + m) s t := by
  induction x with
  | zero => simpa using y
  | succ h _ ih =>
    rw [Nat.succ_add]
    exact .succ h (ih y)

theorem seq (x : Timed n E a b P Q) (y : Timed m E b c Q R) :
    Timed (n + m) E a c P R := by
  intro s ha hp
  obtain ⟨u, xu, ru, hb, hq⟩ := x s ha hp
  obtain ⟨t, yt, rt, hc, hr⟩ := y u hb hq
  exact ⟨t, join xu yt, ru.append rt, hc, hr⟩

/-- Compose any prefix of an indexed sequence of single-cycle contracts. -/
theorem prefixOfSteps {count : Nat} (pc : Nat → BitVec 64) (inv : Nat → State → Prop)
    (step : ∀ i < count, Timed 1 E (pc i) (pc (i+1)) (inv i) (inv (i+1)))
    (j : Nat) (hj : j ≤ count) : Timed j E (pc 0) (pc j) (inv 0) (inv j) := by
  induction j with
  | zero => exact fun s atS h => ⟨s, .zero _, .refl _ _, atS, h⟩
  | succ j ih => exact seq (ih (Nat.le_of_lt hj)) (step j hj)

end Timed

/-- Lift a flag-preserving `RegPost`-producing step theorem into a `Region.Contract` on `atState`. -/
theorem contractOfRegKeepTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {d : Nat} {v : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
        RegPost s t w d v (IsaWitness.Release.Export.KitL1.userNZCV (projRegs s))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ (g.setIfInBounds d v) sp fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, rp⟩ := hstep s atPC cur' hSt
  have hp : t.regs._PC = nextPC := by rw [rp.out.1, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepReg good mem nextMem atPC cur' hw rp hp
  refine ⟨t, .succ rp.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [rp.out.2.1, hSt.2.1]
  · rw [rp.out.2.2.2.1, hSt.2.2.1]
  · exact flagsMatch_of_userNZCV cur'.ready.el hSt.2.2.2.1
      rp.out.2.2.1.1 rp.out.2.2.1.2.1 rp.out.2.2.1.2.2.1 rp.out.2.2.1.2.2.2
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, rp.frame q]
    exact hSt.2.2.2.2 q hq

theorem contractOfRegKeep {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {d : Nat} {v : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
        RegPost s t w d v (IsaWitness.Release.Export.KitL1.userNZCV (projRegs s))) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ (g.setIfInBounds d v) sp fl V) :=
  Timed.forget (contractOfRegKeepTimed good det mem nextMem hw hnext hstep)

/-- Lift a flag-setting `RegPost`-producing step theorem into a `Region.Contract` on `atState`. -/
theorem contractOfRegFlagsTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {fl' : BitVec 4} {V : Bytes} {d : Nat} {v : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ RegPost s t w d v fl') :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds d v) sp (some fl') V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, rp⟩ := hstep s atPC cur' hSt
  have hp : t.regs._PC = nextPC := by rw [rp.out.1, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepReg good mem nextMem atPC cur' hw rp hp
  refine ⟨t, .succ rp.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [rp.out.2.1, hSt.2.1]
  · rw [rp.out.2.2.2.1, hSt.2.2.1]
  · exact ⟨rp.out.2.2.1.1, rp.out.2.2.1.2.1, rp.out.2.2.1.2.2.1, rp.out.2.2.1.2.2.2⟩
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, rp.frame q]
    exact hSt.2.2.2.2 q hq

theorem contractOfRegFlags {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {fl' : BitVec 4} {V : Bytes} {d : Nat} {v : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ RegPost s t w d v fl') :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds d v) sp (some fl') V) :=
  Timed.forget (contractOfRegFlagsTimed good det mem nextMem hw hnext hstep)

/-- Lift any `SpPost`-producing step theorem (`add sp, ...` / `sub sp, ...`) into `Region.Contract`. -/
theorem contractOfSpTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp sp' : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ SpPost s t sp') :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp' fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, spPost⟩ := hstep s atPC cur' hSt
  have hp : t.regs._PC = nextPC := by rw [spPost.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw spPost.cycle hp
    spPost.extra spPost.vec (fun q _ => spPost.frame q)
  refine ⟨t, .succ spPost.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, spPost.sp, ?_, ?_⟩
  · rw [spPost.gpr, hSt.2.1]
  · exact flagsMatch_of_eq hSt.2.2.2.1
      spPost.flags.1 spPost.flags.2.1 spPost.flags.2.2.1 spPost.flags.2.2.2
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, spPost.frame q]
    exact hSt.2.2.2.2 q hq

theorem contractOfSp {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp sp' : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ SpPost s t sp') :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp' fl V) :=
  Timed.forget (contractOfSpTimed good det mem nextMem hw hnext hstep)

/-- Lift any `LoadPost`-producing step theorem into `Region.Contract` on `atState`. -/
theorem contractOfLoadTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {Rt : BitVec 5} {v : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ LoadPost s t Rt v) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds Rt.toNat v) sp fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, lp⟩ := hstep s atPC cur' hSt
  have hp : t.regs._PC = nextPC := by rw [lp.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepLoad good mem nextMem atPC cur' hw lp hp
  refine ⟨t, .succ lp.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [lp.gpr, hSt.2.1]
  · rw [lp.kept.1.1, hSt.2.2.1]
  · exact flagsMatch_of_eq hSt.2.2.2.1
      lp.flags.1 lp.flags.2.1 lp.flags.2.2.1 lp.flags.2.2.2
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, lp.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem contractOfLoad {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {Rt : BitVec 5} {v : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ LoadPost s t Rt v) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds Rt.toNat v) sp fl V) :=
  Timed.forget (contractOfLoadTimed good det mem nextMem hw hnext hstep)

/-- A store updates the visible bytes in its footprint and preserves the rest. -/
theorem patch_bytes_of_store {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    {V : Bytes} {s t : State}
    (hlow : va.toNat + n ≤ 2 ^ 55)
    (hView : ∀ q, Untagged q → el0ReadByte? (seeReset s) q = V q)
    (hBytes : ∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8))
    (hFrame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va n q →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q) :
    ∀ q, Untagged q → el0ReadByte? (seeReset t) q =
      patch V va n (fun j => v.extractLsb' (8 * j) 8) q := by
  intro q hq
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
  unfold patch
  by_cases hIn : (q - va).toNat < n
  · rw [ite_eq_left_iff.mpr (fun h => absurd hIn h)]
    have hqEq : va + BitVec.ofNat 64 (q - va).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have hbyte := hBytes (q - va).toNat hIn
    rw [hqEq] at hbyte
    exact hbyte
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hIn)]
    have hNotIn : ¬ InFoot va n q := by
      rintro ⟨j, hj, hteq⟩
      have huj : Untagged (va + BitVec.ofNat 64 j) := CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      have hqEq : q = va + BitVec.ofNat 64 j := by
        have h1 : untag q = q := untag_of_lt (by unfold Untagged at hq; omega)
        have h2 : untag (va + BitVec.ofNat 64 j) = va + BitVec.ofNat 64 j :=
          untag_of_lt (by unfold Untagged at huj; omega)
        rw [← h1, ← h2]; exact hteq
      apply hIn
      rw [hqEq]
      have hsub : va + BitVec.ofNat 64 j - va = BitVec.ofNat 64 j := by bv_omega
      rw [hsub, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le j (2 ^ 64)) hj
    rw [hFrame q hq.low hNotIn]
    exact hView q hq

/-- Lift any `WritePost`-producing step theorem into `Region.Contract` on `atState`,
patching `V` on `[va .. va + n)`. -/
theorem contractOfStoreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hlow : va.toNat + n ≤ 2 ^ 55)
    (inW : ∀ q, InFoot va n q → TagClosed E.writes q)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ WritePost s t va n v) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V va n (fun j => v.extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, wp⟩ := hstep s atPC cur' hSt
  have hp : t.regs._PC = nextPC := by rw [wp.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepStore good mem nextMem atPC cur' hw wp hp inW
  refine ⟨t, .succ wp.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [wp.gpr, hSt.2.1]
  · rw [wp.kept.1.1, hSt.2.2.1]
  · exact flagsMatch_of_eq hSt.2.2.2.1
      wp.kept.1.2.2.1 wp.kept.1.2.2.2.1 wp.kept.1.2.2.2.2.1 wp.kept.1.2.2.2.2.2.1
  · exact patch_bytes_of_store hlow hSt.2.2.2.2 wp.bytes wp.frame

theorem contractOfStore {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hlow : va.toNat + n ≤ 2 ^ 55)
    (inW : ∀ q, InFoot va n q → TagClosed E.writes q)
    (hstep : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ WritePost s t va n v) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V va n (fun j => v.extractLsb' (8 * j) 8))) :=
  Timed.forget (contractOfStoreTimed good det mem nextMem hw hnext hlow inW hstep)

/-! ## Concrete Register & Branch `Op` → `Region.Contract` wrappers -/

theorem stepAddGprTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (dst : x.Rd.toNat < 31)
    (cf : classifyForm w = some AddSubImm.Add.form)
    (enc : AddSubImm.Add.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.addSubImmU false x (snapRegs pc g sp 0#4)).1) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := addGpr cur.ready (regGuardOf cur hw nr) x dst cf enc
    rw [addSubImmU_of_atState (pc := pc) hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAddGpr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (dst : x.Rd.toNat < 31)
    (cf : classifyForm w = some AddSubImm.Add.form)
    (enc : AddSubImm.Add.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.addSubImmU false x (snapRegs pc g sp 0#4)).1) sp fl V) :=
  Timed.forget (stepAddGprTimed good det x mem nextMem hw nr hnext dst cf enc)

theorem stepAddSpTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (dst : ¬ x.Rd.toNat < 31)
    (cf : classifyForm w = some AddSubImm.Add.form)
    (enc : AddSubImm.Add.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g (IsaWitness.Release.Export.KitL1.addSubImmU false x (snapRegs pc g sp 0#4)).1 fl V) :=
  contractOfSpTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, spP⟩ := addSp cur.ready (regGuardOf cur hw nr) x dst cf enc
    rw [addSubImmU_of_atState (pc := pc) hSt] at spP
    exact ⟨t, hc, hel, spP⟩

theorem stepAddSp {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (dst : ¬ x.Rd.toNat < 31)
    (cf : classifyForm w = some AddSubImm.Add.form)
    (enc : AddSubImm.Add.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g (IsaWitness.Release.Export.KitL1.addSubImmU false x (snapRegs pc g sp 0#4)).1 fl V) :=
  Timed.forget (stepAddSpTimed good det x mem nextMem hw nr hnext dst cf enc)

theorem stepSubGprTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (dst : x.Rd.toNat < 31)
    (cf : classifyForm w = some AddSubImm.Sub.form)
    (enc : AddSubImm.Sub.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.addSubImmU true x (snapRegs pc g sp 0#4)).1) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := subGpr cur.ready (regGuardOf cur hw nr) x dst cf enc
    rw [addSubImmU_of_atState (pc := pc) hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSubGpr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (dst : x.Rd.toNat < 31)
    (cf : classifyForm w = some AddSubImm.Sub.form)
    (enc : AddSubImm.Sub.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.addSubImmU true x (snapRegs pc g sp 0#4)).1) sp fl V) :=
  Timed.forget (stepSubGprTimed good det x mem nextMem hw nr hnext dst cf enc)

theorem stepSubSpTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (dst : ¬ x.Rd.toNat < 31)
    (cf : classifyForm w = some AddSubImm.Sub.form)
    (enc : AddSubImm.Sub.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g (IsaWitness.Release.Export.KitL1.addSubImmU true x (snapRegs pc g sp 0#4)).1 fl V) :=
  contractOfSpTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, spP⟩ := subSp cur.ready (regGuardOf cur hw nr) x dst cf enc
    rw [addSubImmU_of_atState (pc := pc) hSt] at spP
    exact ⟨t, hc, hel, spP⟩

theorem stepSubSp {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (dst : ¬ x.Rd.toNat < 31)
    (cf : classifyForm w = some AddSubImm.Sub.form)
    (enc : AddSubImm.Sub.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g (IsaWitness.Release.Export.KitL1.addSubImmU true x (snapRegs pc g sp 0#4)).1 fl V) :=
  Timed.forget (stepSubSpTimed good det x mem nextMem hw nr hnext dst cf enc)

theorem stepSubsImmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubImm.Subs.form)
    (enc : AddSubImm.Subs.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.addSubImmU true x (snapRegs pc g sp 0#4)).1)
        sp (some (IsaWitness.Release.Export.KitL1.addSubImmU true x (snapRegs pc g sp 0#4)).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := subsImm cur.ready (regGuardOf cur hw nr) x cf enc
    rw [addSubImmU_of_atState (pc := pc) hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSubsImm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubImm.Subs.form)
    (enc : AddSubImm.Subs.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.addSubImmU true x (snapRegs pc g sp 0#4)).1)
        sp (some (IsaWitness.Release.Export.KitL1.addSubImmU true x (snapRegs pc g sp 0#4)).2) V) :=
  Timed.forget (stepSubsImmTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepAddsImmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubImm.Adds.form)
    (enc : AddSubImm.Adds.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.addSubImmU false x (snapRegs pc g sp 0#4)).1)
        sp (some (IsaWitness.Release.Export.KitL1.addSubImmU false x (snapRegs pc g sp 0#4)).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := addsImm cur.ready (regGuardOf cur hw nr) x cf enc
    rw [addSubImmU_of_atState (pc := pc) hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAddsImm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubImm.Adds.form)
    (enc : AddSubImm.Adds.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.addSubImmU false x (snapRegs pc g sp 0#4)).1)
        sp (some (IsaWitness.Release.Export.KitL1.addSubImmU false x (snapRegs pc g sp 0#4)).2) V) :=
  Timed.forget (stepAddsImmTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepAdrpTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddressRelative.Adrp.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddressRelative.Adrp.form)
    (enc : AddressRelative.Adrp.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (AddressRelative.Adrp.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands x) (snapRegs pc g sp 0#4))) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s atPC cur _ => by
    obtain ⟨t, hc, hel, rp⟩ := adrp cur.ready (regGuardOf cur hw nr) x cf enc
    rw [addrRelU_of_atState (g := g) (sp := sp) cur.ready.el atPC] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAdrp {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddressRelative.Adrp.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddressRelative.Adrp.form)
    (enc : AddressRelative.Adrp.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (AddressRelative.Adrp.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands x) (snapRegs pc g sp 0#4))) sp fl V) :=
  Timed.forget (stepAdrpTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepExtrTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Extract.Extr.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Extract.Extr.form)
    (enc : Extract.Extr.data.encode x = w)
    (hgood : Extract.bad (Extract.Extr.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (extrVal (Extract.Extr.operands x) g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := extr cur.ready (regGuardOf cur hw nr) x cf enc hgood
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepExtr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Extract.Extr.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Extract.Extr.form)
    (enc : Extract.Extr.data.encode x = w)
    (hgood : Extract.bad (Extract.Extr.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (extrVal (Extract.Extr.operands x) g)) sp fl V) :=
  Timed.forget (stepExtrTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepAddShiftTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubShift.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubShift.Add.form)
    (enc : AddSubShift.Add.data.encode x = w)
    (hgood : AddSubShift.bad x = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (AddSubShift.result false false x (IsaWitness.Release.Export.KitL1.onGpr g)).1) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := addShift cur.ready (regGuardOf cur hw nr) x cf enc hgood
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAddShift {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubShift.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubShift.Add.form)
    (enc : AddSubShift.Add.data.encode x = w)
    (hgood : AddSubShift.bad x = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (AddSubShift.result false false x (IsaWitness.Release.Export.KitL1.onGpr g)).1) sp fl V) :=
  Timed.forget (stepAddShiftTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepSubShiftTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubShift.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubShift.Sub.form)
    (enc : AddSubShift.Sub.data.encode x = w)
    (hgood : AddSubShift.bad x = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (AddSubShift.result false true x (IsaWitness.Release.Export.KitL1.onGpr g)).1) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := subShift cur.ready (regGuardOf cur hw nr) x cf enc hgood
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSubShift {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubShift.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubShift.Sub.form)
    (enc : AddSubShift.Sub.data.encode x = w)
    (hgood : AddSubShift.bad x = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (AddSubShift.result false true x (IsaWitness.Release.Export.KitL1.onGpr g)).1) sp fl V) :=
  Timed.forget (stepSubShiftTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepAddsShiftTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubShift.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubShift.Adds.form)
    (enc : AddSubShift.Adds.data.encode x = w)
    (hgood : AddSubShift.bad x = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (AddSubShift.result true false x (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp (some (AddSubShift.result true false x (IsaWitness.Release.Export.KitL1.onGpr g)).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := addsShift cur.ready (regGuardOf cur hw nr) x cf enc hgood
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAddsShift {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubShift.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubShift.Adds.form)
    (enc : AddSubShift.Adds.data.encode x = w)
    (hgood : AddSubShift.bad x = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (AddSubShift.result true false x (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp (some (AddSubShift.result true false x (IsaWitness.Release.Export.KitL1.onGpr g)).2) V) :=
  Timed.forget (stepAddsShiftTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepSubsShiftTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubShift.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubShift.Subs.form)
    (enc : AddSubShift.Subs.data.encode x = w)
    (hgood : AddSubShift.bad x = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (AddSubShift.result true true x (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp (some (AddSubShift.result true true x (IsaWitness.Release.Export.KitL1.onGpr g)).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := subsShift cur.ready (regGuardOf cur hw nr) x cf enc hgood
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSubsShift {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubShift.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubShift.Subs.form)
    (enc : AddSubShift.Subs.data.encode x = w)
    (hgood : AddSubShift.bad x = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (AddSubShift.result true true x (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp (some (AddSubShift.result true true x (IsaWitness.Release.Export.KitL1.onGpr g)).2) V) :=
  Timed.forget (stepSubsShiftTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepOrrTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Orr.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Orr.form)
    (enc : LogicalShift.Orr.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Orr.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Orr.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := orr cur.ready (regGuardOf cur hw nr) x cf enc hgood
    simp only [orrValue, gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepOrr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Orr.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Orr.form)
    (enc : LogicalShift.Orr.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Orr.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Orr.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  Timed.forget (stepOrrTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepAndRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.And.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.And.form)
    (enc : LogicalShift.And.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.And.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.And.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := andReg cur.ready (regGuardOf cur hw nr) x cf enc hgood
    simp only [logicalValue, gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAndReg {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.And.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.And.form)
    (enc : LogicalShift.And.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.And.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.And.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  Timed.forget (stepAndRegTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepBicTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Bic.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Bic.form)
    (enc : LogicalShift.Bic.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Bic.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Bic.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_AND true (LogicalShift.Bic.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := bic cur.ready (regGuardOf cur hw nr) x cf enc hgood
    simp only [logicalValue, gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepBic {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Bic.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Bic.form)
    (enc : LogicalShift.Bic.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Bic.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Bic.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_AND true (LogicalShift.Bic.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  Timed.forget (stepBicTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepOrnTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Orn.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Orn.form)
    (enc : LogicalShift.Orn.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Orn.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Orn.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_ORR true (LogicalShift.Orn.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := orn cur.ready (regGuardOf cur hw nr) x cf enc hgood
    simp only [logicalValue, gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepOrn {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Orn.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Orn.form)
    (enc : LogicalShift.Orn.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Orn.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Orn.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_ORR true (LogicalShift.Orn.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  Timed.forget (stepOrnTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepEorRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Eor.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Eor.form)
    (enc : LogicalShift.Eor.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Eor.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Eor.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_EOR false (LogicalShift.Eor.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := eorReg cur.ready (regGuardOf cur hw nr) x cf enc hgood
    simp only [logicalValue, gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepEorReg {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Eor.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Eor.form)
    (enc : LogicalShift.Eor.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Eor.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Eor.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_EOR false (LogicalShift.Eor.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  Timed.forget (stepEorRegTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepAndImmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalImm.And.form)
    (enc : LogicalImm.And.data.encode x = w)
    (noReject : LogicalImm.rejectsBeforeBti x = false)
    (hww : LogicalImm.wrongWidth x = false)
    (hm : (LogicalImm.masks x).isSome = true)
    (dst : x.Rd.toNat < 31) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND x.Rn ((LogicalImm.masks x).get hm).1 g) 64))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := andImm cur.ready (regGuardOf cur hw nr) x cf enc noReject hww hm dst
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAndImm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalImm.And.form)
    (enc : LogicalImm.And.data.encode x = w)
    (noReject : LogicalImm.rejectsBeforeBti x = false)
    (hww : LogicalImm.wrongWidth x = false)
    (hm : (LogicalImm.masks x).isSome = true)
    (dst : x.Rd.toNat < 31) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND x.Rn ((LogicalImm.masks x).get hm).1 g) 64))
        sp fl V) :=
  Timed.forget (stepAndImmTimed good det x mem nextMem hw nr hnext cf enc noReject hww hm dst)

theorem stepMovzTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MoveWide.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some MoveWide.Movz.form)
    (enc : MoveWide.Movz.data.encode x = w)
    (hgood : MoveWide.bad x = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z x g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := movz cur.ready (regGuardOf cur hw nr) x cf enc hgood
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepMovz {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MoveWide.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some MoveWide.Movz.form)
    (enc : MoveWide.Movz.data.encode x = w)
    (hgood : MoveWide.bad x = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z x g)) sp fl V) :=
  Timed.forget (stepMovzTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepMovkTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MoveWide.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some MoveWide.Movk.form)
    (enc : MoveWide.Movk.data.encode x = w)
    (hgood : MoveWide.bad x = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_K x g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := movk cur.ready (regGuardOf cur hw nr) x cf enc hgood
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepMovk {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MoveWide.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some MoveWide.Movk.form)
    (enc : MoveWide.Movk.data.encode x = w)
    (hgood : MoveWide.bad x = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_K x g)) sp fl V) :=
  Timed.forget (stepMovkTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepRevTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Reversal.Rev.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Reversal.Rev.form)
    (enc : Reversal.Rev.data.encode x = w)
    (shape : Reversal.Byte.Shape)
    (hshape : (Reversal.Rev.operands x).shape = some shape) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (Reversal.Byte.value shape x.Rn (IsaWitness.Release.Export.KitL1.onGpr g)))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := rev cur.ready (regGuardOf cur hw nr) x cf enc shape hshape
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepRev {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Reversal.Rev.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Reversal.Rev.form)
    (enc : Reversal.Rev.data.encode x = w)
    (shape : Reversal.Byte.Shape)
    (hshape : (Reversal.Rev.operands x).shape = some shape) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (Reversal.Byte.value shape x.Rn (IsaWitness.Release.Export.KitL1.onGpr g)))
        sp fl V) :=
  Timed.forget (stepRevTimed good det x mem nextMem hw nr hnext cf enc shape hshape)

theorem stepMaddTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Madd.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Madd.form)
    (enc : Multiply.Madd.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Madd.op x) (Multiply.Madd.operands x) g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := madd cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepMadd {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Madd.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Madd.form)
    (enc : Multiply.Madd.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Madd.op x) (Multiply.Madd.operands x) g)) sp fl V) :=
  Timed.forget (stepMaddTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepUmulhTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Umulh.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Umulh.form)
    (enc : Multiply.Umulh.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Umulh.op x) (Multiply.Umulh.operands x) g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := umulh cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepUmulh {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Umulh.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Umulh.form)
    (enc : Multiply.Umulh.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Umulh.op x) (Multiply.Umulh.operands x) g)) sp fl V) :=
  Timed.forget (stepUmulhTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepCselTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Conditional.Csel.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.Csel.form)
    (enc : Conditional.Csel.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds (Conditional.Csel.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU false false (Conditional.Csel.operands x) (snapRegs pc g sp fl))) sp (some fl) V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := csel cur.ready (regGuardOf cur hw nr) x cf enc
    rw [selectU_of_atState (pc := pc) cur.ready.el hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepCsel {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Conditional.Csel.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.Csel.form)
    (enc : Conditional.Csel.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds (Conditional.Csel.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU false false (Conditional.Csel.operands x) (snapRegs pc g sp fl))) sp (some fl) V) :=
  Timed.forget (stepCselTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepCsincTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Conditional.Csinc.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.Csinc.form)
    (enc : Conditional.Csinc.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds (Conditional.Csinc.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands x) (snapRegs pc g sp fl))) sp (some fl) V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := csinc cur.ready (regGuardOf cur hw nr) x cf enc
    rw [selectU_of_atState (pc := pc) cur.ready.el hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepCsinc {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Conditional.Csinc.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.Csinc.form)
    (enc : Conditional.Csinc.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds (Conditional.Csinc.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands x) (snapRegs pc g sp fl))) sp (some fl) V) :=
  Timed.forget (stepCsincTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepCsinvTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Conditional.Csinv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.Csinv.form)
    (enc : Conditional.Csinv.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds (Conditional.Csinv.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU false true (Conditional.Csinv.operands x) (snapRegs pc g sp fl))) sp (some fl) V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := csinv cur.ready (regGuardOf cur hw nr) x cf enc
    rw [selectU_of_atState (pc := pc) cur.ready.el hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepCsinv {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Conditional.Csinv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.Csinv.form)
    (enc : Conditional.Csinv.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds (Conditional.Csinv.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU false true (Conditional.Csinv.operands x) (snapRegs pc g sp fl))) sp (some fl) V) :=
  Timed.forget (stepCsinvTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepCsneg {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Conditional.Csneg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.Csneg.form)
    (enc : Conditional.Csneg.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds (Conditional.Csneg.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU true true (Conditional.Csneg.operands x) (snapRegs pc g sp fl))) sp (some fl) V) :=
  contractOfRegKeep good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := csneg cur.ready (regGuardOf cur hw nr) x cf enc
    rw [selectU_of_atState (pc := pc) cur.ready.el hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepBfmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Bitfield.Bfm.form)
    (enc : Bitfield.Bfm.data.encode x = w)
    (noReject : Bitfield.rejectsBeforeBti x = false)
    (hwf : Bitfield.wrongFields x = false)
    (hm : (Bitfield.masks x).isSome = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (IsaWitness.Release.Export.KitL1.bitfieldG false false x ((Bitfield.masks x).get hm).1
          ((Bitfield.masks x).get hm).2 g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := bfm cur.ready (regGuardOf cur hw nr) x cf enc noReject hwf hm
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepBfm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Bitfield.Bfm.form)
    (enc : Bitfield.Bfm.data.encode x = w)
    (noReject : Bitfield.rejectsBeforeBti x = false)
    (hwf : Bitfield.wrongFields x = false)
    (hm : (Bitfield.masks x).isSome = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (IsaWitness.Release.Export.KitL1.bitfieldG false false x ((Bitfield.masks x).get hm).1
          ((Bitfield.masks x).get hm).2 g)) sp fl V) :=
  Timed.forget (stepBfmTimed good det x mem nextMem hw nr hnext cf enc noReject hwf hm)

theorem stepSbfmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Bitfield.Sbfm.form)
    (enc : Bitfield.Sbfm.data.encode x = w)
    (noReject : Bitfield.rejectsBeforeBti x = false)
    (hwf : Bitfield.wrongFields x = false)
    (hm : (Bitfield.masks x).isSome = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (IsaWitness.Release.Export.KitL1.bitfieldG true true x ((Bitfield.masks x).get hm).1
          ((Bitfield.masks x).get hm).2 g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := sbfm cur.ready (regGuardOf cur hw nr) x cf enc noReject hwf hm
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSbfm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Bitfield.Sbfm.form)
    (enc : Bitfield.Sbfm.data.encode x = w)
    (noReject : Bitfield.rejectsBeforeBti x = false)
    (hwf : Bitfield.wrongFields x = false)
    (hm : (Bitfield.masks x).isSome = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (IsaWitness.Release.Export.KitL1.bitfieldG true true x ((Bitfield.masks x).get hm).1
          ((Bitfield.masks x).get hm).2 g)) sp fl V) :=
  Timed.forget (stepSbfmTimed good det x mem nextMem hw nr hnext cf enc noReject hwf hm)

theorem stepAdcTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : AddSubCarry.Adc.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubCarry.Adc.form)
    (enc : AddSubCarry.Adc.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (carryVal false (AddSubCarry.Adc.operands x) g (Sail.BitVec.extractLsb fl 1 1)).1)
        sp (some fl) V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := adc cur.ready (regGuardOf cur hw nr) x cf enc
    rw [carryResult_of_atState cur.ready.el hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAdc {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : AddSubCarry.Adc.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubCarry.Adc.form)
    (enc : AddSubCarry.Adc.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (carryVal false (AddSubCarry.Adc.operands x) g (Sail.BitVec.extractLsb fl 1 1)).1)
        sp (some fl) V) :=
  Timed.forget (stepAdcTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepAdcsTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : AddSubCarry.Adcs.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubCarry.Adcs.form)
    (enc : AddSubCarry.Adcs.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (carryVal false (AddSubCarry.Adcs.operands x) g (Sail.BitVec.extractLsb fl 1 1)).1)
        sp (some (carryVal false (AddSubCarry.Adcs.operands x) g (Sail.BitVec.extractLsb fl 1 1)).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := adcs cur.ready (regGuardOf cur hw nr) x cf enc
    rw [carryResult_of_atState cur.ready.el hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAdcs {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : AddSubCarry.Adcs.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubCarry.Adcs.form)
    (enc : AddSubCarry.Adcs.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (carryVal false (AddSubCarry.Adcs.operands x) g (Sail.BitVec.extractLsb fl 1 1)).1)
        sp (some (carryVal false (AddSubCarry.Adcs.operands x) g (Sail.BitVec.extractLsb fl 1 1)).2) V) :=
  Timed.forget (stepAdcsTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepSbcTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : AddSubCarry.Sbc.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubCarry.Sbc.form)
    (enc : AddSubCarry.Sbc.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (carryVal true (AddSubCarry.Sbc.operands x) g (Sail.BitVec.extractLsb fl 1 1)).1)
        sp (some fl) V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := sbc cur.ready (regGuardOf cur hw nr) x cf enc
    rw [carryResult_of_atState cur.ready.el hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSbc {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : AddSubCarry.Sbc.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubCarry.Sbc.form)
    (enc : AddSubCarry.Sbc.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (carryVal true (AddSubCarry.Sbc.operands x) g (Sail.BitVec.extractLsb fl 1 1)).1)
        sp (some fl) V) :=
  Timed.forget (stepSbcTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepSbcsTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : AddSubCarry.Sbcs.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubCarry.Sbcs.form)
    (enc : AddSubCarry.Sbcs.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (carryVal true (AddSubCarry.Sbcs.operands x) g (Sail.BitVec.extractLsb fl 1 1)).1)
        sp (some (carryVal true (AddSubCarry.Sbcs.operands x) g (Sail.BitVec.extractLsb fl 1 1)).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := sbcs cur.ready (regGuardOf cur hw nr) x cf enc
    rw [carryResult_of_atState cur.ready.el hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSbcs {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : AddSubCarry.Sbcs.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubCarry.Sbcs.form)
    (enc : AddSubCarry.Sbcs.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (carryVal true (AddSubCarry.Sbcs.operands x) g (Sail.BitVec.extractLsb fl 1 1)).1)
        sp (some (carryVal true (AddSubCarry.Sbcs.operands x) g (Sail.BitVec.extractLsb fl 1 1)).2) V) :=
  Timed.forget (stepSbcsTimed good det x mem nextMem hw nr hnext cf enc)

/-- Evaluate an AArch64 condition code directly on a 4-bit NZCV snapshot `fl`. -/
def condHolds (cond : BitVec 4) (fl : BitVec 4) : Bool :=
  IsaWitness.Release.Export.KitL1.holdsU cond (snapRegs 0#64 (Vector.replicate 31 0#64) 0#64 fl)

private theorem holds_eq_condHolds {cond : BitVec 4} {s₀ : State}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : BitVec 4} {V : Bytes} {s : State}
    (h : atState s₀ g sp (some fl) V s) :
    Conditional.holds cond s.regs.PSTATE = condHolds cond fl := by
  have hf := h.2.2.2.1
  simp only [flagsMatch] at hf
  simp only [Conditional.holds, condHolds, IsaWitness.Release.Export.KitL1.holdsU, snapRegs,
    hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]

/-- Conditional branch (`B.cond`) lifted to `Region.Contract`, choosing `takenPC` or `fallPC`
according to `condHolds x.cond fl`. -/
theorem stepBcondTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Branch.BCond.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.BCond.form)
    (enc : Branch.BCond.encode x = w)
    (hlow : (Table.destination pc x.imm19).toNat < 2 ^ 55)
    (hnext : (if condHolds x.cond fl then Table.destination pc x.imm19 else pc + 4#64) = nextPC) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V) (atState s₀ g sp (some fl) V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have rg := regGuardOf cur' hw nr
  have bg : BcondGuard s w' x :=
    { cf := cf, enc := enc, nr := rg.nr, av := rg.av, bt := rg.bt, sep := rg.sep,
      low := by simp only [Branch.Cond.target, Table.destination, atPC] at hlow ⊢; exact hlow }
  obtain ⟨t, _, _, bk⟩ := bcondKept cur'.ready bg
  have hp : t.regs._PC = nextPC := by
    rw [bk.pc, holds_eq_condHolds hSt]
    simp only [Branch.Cond.target, Table.destination, atPC] at hnext ⊢
    exact hnext
  obtain ⟨run, hAt'⟩ := Region.stepBcond good mem nextMem atPC cur' hw bk hp
  refine ⟨t, .succ bk.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [bk.gpr, hSt.2.1]
  · rw [bk.sp, hSt.2.2.1]
  · exact flagsMatch_of_eq hSt.2.2.2.1
      bk.kept.1.2.2.1 bk.kept.1.2.2.2.1 bk.kept.1.2.2.2.2.1 bk.kept.1.2.2.2.2.2.1
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bk.frame q]
    exact hSt.2.2.2.2 q hq

theorem stepBcond {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Branch.BCond.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.BCond.form)
    (enc : Branch.BCond.encode x = w)
    (hlow : (Table.destination pc x.imm19).toNat < 2 ^ 55)
    (hnext : (if condHolds x.cond fl then Table.destination pc x.imm19 else pc + 4#64) = nextPC) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V) (atState s₀ g sp (some fl) V) :=
  Timed.forget (stepBcondTimed good det x mem nextMem hw nr cf enc hlow hnext)

/-- Card-vocabulary helper for taken `B.cond` target PC arithmetic (avoids exposing
`Sail.BitVec.signExtend` in `CertiFFI/Programs/`). -/
theorem bcond_taken_eq (base entry : BitVec 64) (idx tgt : Nat) (imm19 : BitVec 19)
    (h : Table.destination (BitVec.ofNat 64 (4 * idx)) imm19 = BitVec.ofNat 64 (4 * tgt)) :
    Table.destination (base + entry + BitVec.ofNat 64 (4 * idx)) imm19 =
      base + entry + BitVec.ofNat 64 (4 * tgt) := by
  unfold Table.destination at h ⊢
  rw [BitVec.add_assoc, h]

/-- `MOVN` lifted to `Region.Contract`. -/
theorem stepMovnTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MoveWide.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some MoveWide.Movn.form)
    (enc : MoveWide.Movn.data.encode x = w)
    (hgood : MoveWide.bad x = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_N x g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := movn cur.ready (regGuardOf cur hw nr) x cf enc hgood
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepMovn {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MoveWide.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some MoveWide.Movn.form)
    (enc : MoveWide.Movn.data.encode x = w)
    (hgood : MoveWide.bad x = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_N x g)) sp fl V) :=
  Timed.forget (stepMovnTimed good det x mem nextMem hw nr hnext cf enc hgood)

/-- `UBFM` lifted to `Region.Contract`. -/
theorem stepUbfmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Bitfield.Ubfm.form)
    (enc : Bitfield.Ubfm.data.encode x = w)
    (noReject : Bitfield.rejectsBeforeBti x = false)
    (hwf : Bitfield.wrongFields x = false)
    (hm : (Bitfield.masks x).isSome = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (IsaWitness.Release.Export.KitL1.bitfieldG false true x ((Bitfield.masks x).get hm).1
          ((Bitfield.masks x).get hm).2 g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := ubfm cur.ready (regGuardOf cur hw nr) x cf enc noReject hwf hm
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepUbfm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Bitfield.Ubfm.form)
    (enc : Bitfield.Ubfm.data.encode x = w)
    (noReject : Bitfield.rejectsBeforeBti x = false)
    (hwf : Bitfield.wrongFields x = false)
    (hm : (Bitfield.masks x).isSome = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (IsaWitness.Release.Export.KitL1.bitfieldG false true x ((Bitfield.masks x).get hm).1
          ((Bitfield.masks x).get hm).2 g)) sp fl V) :=
  Timed.forget (stepUbfmTimed good det x mem nextMem hw nr hnext cf enc noReject hwf hm)

/-- `ORR` (immediate) lifted to `Region.Contract`. -/
theorem stepOrrImmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalImm.Orr.form)
    (enc : LogicalImm.Orr.data.encode x = w)
    (noReject : LogicalImm.rejectsBeforeBti x = false)
    (hww : LogicalImm.wrongWidth x = false)
    (hm : (LogicalImm.masks x).isSome = true)
    (dst : x.Rd.toNat < 31) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (Sail.BitVec.zeroExtend
          (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_ORR x.Rn ((LogicalImm.masks x).get hm).1 g) 64))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := orrImm cur.ready (regGuardOf cur hw nr) x cf enc noReject hww hm dst
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepOrrImm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalImm.Orr.form)
    (enc : LogicalImm.Orr.data.encode x = w)
    (noReject : LogicalImm.rejectsBeforeBti x = false)
    (hww : LogicalImm.wrongWidth x = false)
    (hm : (LogicalImm.masks x).isSome = true)
    (dst : x.Rd.toNat < 31) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (Sail.BitVec.zeroExtend
          (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_ORR x.Rn ((LogicalImm.masks x).get hm).1 g) 64))
        sp fl V) :=
  Timed.forget (stepOrrImmTimed good det x mem nextMem hw nr hnext cf enc noReject hww hm dst)

/-- `EOR` (immediate) lifted to `Region.Contract`. -/
theorem stepEorImmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalImm.Eor.form)
    (enc : LogicalImm.Eor.data.encode x = w)
    (noReject : LogicalImm.rejectsBeforeBti x = false)
    (hww : LogicalImm.wrongWidth x = false)
    (hm : (LogicalImm.masks x).isSome = true)
    (dst : x.Rd.toNat < 31) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (Sail.BitVec.zeroExtend
          (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_EOR x.Rn ((LogicalImm.masks x).get hm).1 g) 64))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := eorImm cur.ready (regGuardOf cur hw nr) x cf enc noReject hww hm dst
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepEorImm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalImm.Eor.form)
    (enc : LogicalImm.Eor.data.encode x = w)
    (noReject : LogicalImm.rejectsBeforeBti x = false)
    (hww : LogicalImm.wrongWidth x = false)
    (hm : (LogicalImm.masks x).isSome = true)
    (dst : x.Rd.toNat < 31) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (Sail.BitVec.zeroExtend
          (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_EOR x.Rn ((LogicalImm.masks x).get hm).1 g) 64))
        sp fl V) :=
  Timed.forget (stepEorImmTimed good det x mem nextMem hw nr hnext cf enc noReject hww hm dst)

/-- `ANDS` (shifted register) lifted to `Region.Contract` (updates NZCV flags). -/
theorem stepAndsShiftTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Ands.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Ands.form)
    (enc : LogicalShift.Ands.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Ands.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Ands.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_AND false (LogicalShift.Ands.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp (some (LogicalShift.result .LogicalOp_AND false (LogicalShift.Ands.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := andsShift cur.ready (regGuardOf cur hw nr) x cf enc hgood
    unfold logicalValue at rp
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAndsShift {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Ands.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Ands.form)
    (enc : LogicalShift.Ands.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Ands.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Ands.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_AND false (LogicalShift.Ands.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp (some (LogicalShift.result .LogicalOp_AND false (LogicalShift.Ands.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).2) V) :=
  Timed.forget (stepAndsShiftTimed good det x mem nextMem hw nr hnext cf enc hgood)

/-- `BICS` (shifted register) lifted to `Region.Contract` (updates NZCV flags). -/
theorem stepBicsShiftTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Bics.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Bics.form)
    (enc : LogicalShift.Bics.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Bics.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Bics.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_AND true (LogicalShift.Bics.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp (some (LogicalShift.result .LogicalOp_AND true (LogicalShift.Bics.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := bicsShift cur.ready (regGuardOf cur hw nr) x cf enc hgood
    unfold logicalValue at rp
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepBicsShift {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Bics.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Bics.form)
    (enc : LogicalShift.Bics.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Bics.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Bics.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_AND true (LogicalShift.Bics.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp (some (LogicalShift.result .LogicalOp_AND true (LogicalShift.Bics.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).2) V) :=
  Timed.forget (stepBicsShiftTimed good det x mem nextMem hw nr hnext cf enc hgood)

/-- `LSRV` (variable right shift) lifted to `Region.Contract`. -/
theorem stepLsrvTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : VariableShift.Lsrv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some VariableShift.Lsrv.form)
    (enc : VariableShift.Lsrv.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (VariableShift.result .ShiftType_LSR (VariableShift.Lsrv.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := lsrv cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepLsrv {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : VariableShift.Lsrv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some VariableShift.Lsrv.form)
    (enc : VariableShift.Lsrv.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (VariableShift.result .ShiftType_LSR (VariableShift.Lsrv.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)))
        sp fl V) :=
  Timed.forget (stepLsrvTimed good det x mem nextMem hw nr hnext cf enc)

/-- Evaluate the `CBZ` zero-test directly on a GPR snapshot `g`. -/
def cbzIsZero (sf : BitVec 1) (rt : BitVec 5) (g : Vector (BitVec 64) 31) : Bool :=
  ArmFull.Functions.IsZero (Branch.Compare.operand sf rt.toNat (IsaWitness.Release.Export.KitL1.onGpr g))

private theorem cbzIsZero_eq (x : Branch.CBZ.Fields) {s₀ : State}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes} {s : State}
    (h : atState s₀ g sp fl V s) :
    ArmFull.Functions.IsZero (Branch.Compare.operand x.sf x.Rt.toNat s.regs) =
      cbzIsZero x.sf x.Rt g := by
  have hg : s.regs.gpr = (IsaWitness.Release.Export.KitL1.onGpr g).gpr := h.2.1
  unfold cbzIsZero Branch.Compare.operand Branch.Compare.gprValue
  simp [hg]

/-- Card-vocabulary helper for taken `CBZ` target PC arithmetic. -/
theorem cbz_taken_eq (base entry : BitVec 64) (idx tgt : Nat) (imm19 : BitVec 19)
    (h : Table.destination (BitVec.ofNat 64 (4 * idx)) imm19 = BitVec.ofNat 64 (4 * tgt)) :
    Table.destination (base + entry + BitVec.ofNat 64 (4 * idx)) imm19 =
      base + entry + BitVec.ofNat 64 (4 * tgt) :=
  bcond_taken_eq base entry idx tgt imm19 h

/-- `CBZ` lifted to `Region.Contract` (clears tracked NZCV to `none`). -/
theorem stepCbzTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.CBZ.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.CBZ.form)
    (enc : Branch.CBZ.encode x = w)
    (hlow : (Table.destination pc x.imm19).toNat < 2 ^ 55)
    (hnext : (if cbzIsZero x.sf x.Rt g then Table.destination pc x.imm19 else pc + 4#64) = nextPC) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have rg := regGuardOf cur' hw nr
  have cg : CbzGuard s w' x :=
    { cf := cf, enc := enc, nr := rg.nr, av := rg.av, bt := rg.bt, sep := rg.sep,
      low := by simp only [Branch.Compare.target, Table.destination, atPC] at hlow ⊢; exact hlow }
  obtain ⟨t, _, _, cp⟩ := cbz cur'.ready cg
  have hp : t.regs._PC = nextPC := by
    rw [cp.pc, cbzIsZero_eq x hSt]
    simp only [Branch.Compare.target, Table.destination, atPC] at hnext ⊢
    exact hnext
  obtain ⟨run, hAt'⟩ := Region.stepCbz good mem nextMem atPC cur' hw cp hp
  refine ⟨t, .succ cp.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, trivial, ?_⟩
  · rw [cp.gpr, hSt.2.1]
  · rw [cp.sp, hSt.2.2.1]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, cp.frame q]
    exact hSt.2.2.2.2 q hq

theorem stepCbz {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.CBZ.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.CBZ.form)
    (enc : Branch.CBZ.encode x = w)
    (hlow : (Table.destination pc x.imm19).toNat < 2 ^ 55)
    (hnext : (if cbzIsZero x.sf x.Rt g then Table.destination pc x.imm19 else pc + 4#64) = nextPC) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) :=
  Timed.forget (stepCbzTimed good det x mem nextMem hw nr cf enc hlow hnext)

/-- Card-vocabulary helper for unconditional `B` target PC arithmetic. -/
theorem jump_taken_eq (base entry : BitVec 64) (idx tgt : Nat) (imm26 : BitVec 26)
    (h : Table.destination (BitVec.ofNat 64 (4 * idx)) imm26 = BitVec.ofNat 64 (4 * tgt)) :
    Table.destination (base + entry + BitVec.ofNat 64 (4 * idx)) imm26 =
      base + entry + BitVec.ofNat 64 (4 * tgt) := by
  unfold Table.destination at h ⊢
  rw [BitVec.add_assoc, h]

/-- Unconditional branch `B` lifted to `Region.Contract` (clears tracked NZCV to `none`). -/
theorem stepJumpTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : BitVec 26)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.B.form)
    (enc : Branch.B.encode x = w)
    (hlow : (Table.destination pc x).toNat < 2 ^ 55)
    (hnext : Table.destination pc x = nextPC) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have rg := regGuardOf cur' hw nr
  have bg : BGuard s w' x :=
    { cf := cf, enc := enc, nr := rg.nr, av := rg.av, bt := rg.bt, sep := rg.sep,
      low := by simp only [Branch.B.target, Table.destination, atPC] at hlow ⊢; exact hlow }
  obtain ⟨t, _, _, bp⟩ := jump cur'.ready bg
  have hp : t.regs._PC = nextPC := by
    rw [bp.pc]
    simp only [Branch.B.target, Table.destination, atPC] at hnext ⊢
    exact hnext
  obtain ⟨run, hAt'⟩ := Region.stepJump good mem nextMem atPC cur' hw bp hp
  refine ⟨t, .succ bp.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, trivial, ?_⟩
  · rw [bp.gpr, hSt.2.1]
  · rw [bp.sp, hSt.2.2.1]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bp.frame q]
    exact hSt.2.2.2.2 q hq

theorem stepJump {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : BitVec 26)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.B.form)
    (enc : Branch.B.encode x = w)
    (hlow : (Table.destination pc x).toNat < 2 ^ 55)
    (hnext : Table.destination pc x = nextPC) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) :=
  Timed.forget (stepJumpTimed good det x mem nextMem hw nr cf enc hlow hnext)

/-- `BL` (`Branch.BL`) lifted to `Region.Contract`: sets `X30 := pc + 4` and jumps to `targetPC`
(clearing tracked NZCV to `none`). Composes with a callee contract via `Contract.seq` or `stepBlCall`. -/
theorem stepBlTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc targetPC : BitVec 64} {w targetW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : BitVec 26)
    (mem : E.code pc w) (targetMem : E.code targetPC targetW)
    (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.BL.form)
    (enc : Branch.BL.encode x = w)
    (hlow : (Table.destination pc x).toNat < 2 ^ 55)
    (hnext : Table.destination pc x = targetPC) :
    Timed 1 E pc targetPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds 30 (pc + 4#64)) sp none V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have rg := regGuardOf cur' hw nr
  have bg : BlGuard s w' x :=
    { cf := cf, enc := enc, nr := rg.nr, av := rg.av, bt := rg.bt, sep := rg.sep,
      low := by simp only [Branch.BL.target, Table.destination, atPC] at hlow ⊢; exact hlow }
  obtain ⟨t, _, _, bp⟩ := bl cur'.ready bg
  have hp : t.regs._PC = targetPC := by
    rw [bp.pc]
    simp only [Branch.BL.target, Table.destination, atPC] at hnext ⊢
    exact hnext
  obtain ⟨run, hAt'⟩ := Region.stepNoWrite good mem targetMem atPC cur' hw
    bp.cycle hp bp.extra bp.vec (fun q _ => bp.frame q)
  refine ⟨t, .succ bp.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, trivial, ?_⟩
  · rw [bp.gpr, hSt.2.1, atPC]; apply Vector.ext; intro i hi; simp [Vector.setIfInBounds, Array.setIfInBounds]; rfl
  · rw [bp.sp, hSt.2.2.1]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bp.frame q]
    exact hSt.2.2.2.2 q hq

theorem stepBl {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc targetPC : BitVec 64} {w targetW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : BitVec 26)
    (mem : E.code pc w) (targetMem : E.code targetPC targetW)
    (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.BL.form)
    (enc : Branch.BL.encode x = w)
    (hlow : (Table.destination pc x).toNat < 2 ^ 55)
    (hnext : Table.destination pc x = targetPC) :
    Contract E pc targetPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds 30 (pc + 4#64)) sp none V) :=
  Timed.forget (stepBlTimed good det x mem targetMem hw nr cf enc hlow hnext)

/-- One-line `BL` + callee `Region.Contract` composition helper. -/
theorem stepBlCall {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc targetPC : BitVec 64} {w targetW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {Post : State → Prop}
    (x : BitVec 26)
    (mem : E.code pc w) (targetMem : E.code targetPC targetW)
    (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.BL.form)
    (enc : Branch.BL.encode x = w)
    (hlow : (Table.destination pc x).toNat < 2 ^ 55)
    (hnext : Table.destination pc x = targetPC)
    (callee : Contract E targetPC (pc + 4#64)
      (atState s₀ (g.setIfInBounds 30 (pc + 4#64)) sp none V) Post) :
    Contract E pc (pc + 4#64) (atState s₀ g sp fl V) Post :=
  Contract.seq (stepBl good det x mem targetMem hw nr cf enc hlow hnext) callee

/-- Decidable check for `RET` avoiding `rebuildAvoid` (discharged by `decide +kernel`). -/
def wordRetAvoidsOk (w : BitVec 32) : Bool :=
  writesOkL rebuildAvoid w &&
  ((candidates w).all fun f =>
    match IsaWitness.Release.Export.FormInventory.fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k => decide (k ∈ pathCalls))

private theorem rebuild_sub_fp : ∀ l ∈ rebuildAvoid, l ∈ rebuildAvoid ++ fpLocs ++ btLocs := by
  decide +kernel

/-- `RET` (`Branch.RET`, `Rn = X30`) lifted to `Region.Contract`: jumps to `g[30]` preserving
GPRs, `SP_EL0`, and memory view (clearing tracked NZCV to `none`). Connects pre-`RET`
function postconditions to `stepBl` / `stepBlCall`. -/
theorem stepRetTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc retPC : BitVec 64} {w retW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.RET.Fields)
    (mem : E.code pc w) (retMem : E.code retPC retW)
    (av : wordRetAvoidsOk w = true)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.RET.form)
    (enc : Branch.RET.encode x = w)
    (lr : x.Rn = 30#5)
    (ne : w.extractLsb' 12 20 ≠ 0b11010110100111110000#20)
    (hlow : retPC.toNat < 2 ^ 55)
    (hret : g[30] = retPC) :
    Timed 1 E pc retPC (atState s₀ g sp fl V) (atState s₀ g sp none V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hav : FormAvoidsOkPL @IsaWitness.Release.Export.CycleKeepsUserSplitPT.scallPT IsaWitness.Release.Export.CycleKeepsUserSplitPL.userPcall
      IsaWitness.Release.Export.FormInventory.fullInventory rebuildAvoid w' := by
    simp only [wordRetAvoidsOk, Bool.and_eq_true] at av
    exact ChecksFor.avoids ⟨av.1, av.2⟩ rfl rebuild_sub_fp
  have hlr : s.regs.gpr[30] = retPC := by rw [hSt.2.1]; exact hret
  have rg : RetGuard s w' x :=
    { cf := cf, enc := enc, nr := nr, av := hav, bt := cur'.bt, sep := cur'.sep,
      lr := lr, low := by rw [hlr]; exact hlow }
  obtain ⟨t, _, _, rp⟩ := ret cur'.ready rg
  have hp : t.regs._PC = retPC := by rw [rp.pc, hlr]
  have hbt : t.regs.PSTATE.BTYPE = 0#2 := retClear cur'.ready rg ne rp.cycle
  obtain ⟨run, hAt'⟩ := Region.stepNoWriteWithBti good mem retMem atPC cur' hav
    rp.cycle hp hbt (fun _ => hbt) rp.extra rp.vec (fun q _ => rp.frame q)
  refine ⟨t, .succ rp.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, trivial, ?_⟩
  · rw [rp.gpr, hSt.2.1]
  · rw [rp.sp, hSt.2.2.1]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, rp.frame q]
    exact hSt.2.2.2.2 q hq

theorem stepRet {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc retPC : BitVec 64} {w retW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.RET.Fields)
    (mem : E.code pc w) (retMem : E.code retPC retW)
    (av : wordRetAvoidsOk w = true)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.RET.form)
    (enc : Branch.RET.encode x = w)
    (lr : x.Rn = 30#5)
    (ne : w.extractLsb' 12 20 ≠ 0b11010110100111110000#20)
    (hlow : retPC.toNat < 2 ^ 55)
    (hret : g[30] = retPC) :
    Contract E pc retPC (atState s₀ g sp fl V) (atState s₀ g sp none V) :=
  Timed.forget (stepRetTimed good det x mem retMem av nr cf enc lr ne hlow hret)

end CertiFFI.Card.Walk.OpStep
end
