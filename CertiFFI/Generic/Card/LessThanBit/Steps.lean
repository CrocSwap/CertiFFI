module
public import CertiFFI.Generic.Card.LessThanBit.Defs
/-! # CertiFFI.Generic.Card.LessThanBit.Steps

One GPR-level step lemma per register-form word of the body. -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CertiFFI.Generic.Card.LessThanBit

/-! Facts about the register-level run (`Defs`). -/

theorem result (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) : (run a0 a1 a2 a3 b0 b1 b2 b3 g0 35).x0 = flow a0 a1 a2 a3 b0 b1 b2 b3 := rfl

theorem step_x30 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (g : Rs) : (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x30 = g.x30 := by
  unfold step; split <;> rfl

theorem run_x30 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) : ∀ k, (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x30 = g0.x30
  | 0 => rfl
  | k + 1 => by simp only [run, step_x30]; exact run_x30 a0 a1 a2 a3 b0 b1 b2 b3 g0 k

theorem step34 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g : Rs) : step a0 a1 a2 a3 b0 b1 b2 b3 34 g = g := rfl

theorem pc_next (base pc : BitVec 64) (k : Nat) (h : pc = base + BitVec.ofNat 64 (4 * k)) :
    pc + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  subst h; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

/-- A run whose every state before the last has its PC in the region: the run up to (and
including) the first step that leaves the region. -/
inductive RunIn (step : State → State → Prop) (inRegion : BitVec 64 → Prop) :
    Nat → State → State → Prop where
  | zero (s : State) : RunIn step inRegion 0 s s
  | succ {n : Nat} {s u t : State} : inRegion s.regs._PC → step s u → RunIn step inRegion n u t →
      RunIn step inRegion (n + 1) s t

/-- Step safety holds along every run that stays in the region before its last state. -/
theorem runIn_inv (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64)
    (hs : StepSafeG step I inRegion rank ret) :
    ∀ {n : Nat} {s t : State}, RunIn step inRegion n s t → I s.regs._PC s → I t.regs._PC t := by
  intro n s t h
  induction h with
  | zero => exact id
  | succ hin hst _ ih => exact fun hI => ih (hs _ _ _ hin rfl hI hst).1

/-- **x0 and x1 through the body** (F0): words 0–32 write neither (word 33 writes x0). -/
theorem x01_frame (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : ∀ k, k < 33 → ∀ g : Rs,
    (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x0 = g.x0 ∧ (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x1 = g.x1 := by
  intro k hk g
  exact match k, hk with
  | 0, _ => ⟨rfl, rfl⟩
  | 1, _ => ⟨rfl, rfl⟩
  | 2, _ => ⟨rfl, rfl⟩
  | 3, _ => ⟨rfl, rfl⟩
  | 4, _ => ⟨rfl, rfl⟩
  | 5, _ => ⟨rfl, rfl⟩
  | 6, _ => ⟨rfl, rfl⟩
  | 7, _ => ⟨rfl, rfl⟩
  | 8, _ => ⟨rfl, rfl⟩
  | 9, _ => ⟨rfl, rfl⟩
  | 10, _ => ⟨rfl, rfl⟩
  | 11, _ => ⟨rfl, rfl⟩
  | 12, _ => ⟨rfl, rfl⟩
  | 13, _ => ⟨rfl, rfl⟩
  | 14, _ => ⟨rfl, rfl⟩
  | 15, _ => ⟨rfl, rfl⟩
  | 16, _ => ⟨rfl, rfl⟩
  | 17, _ => ⟨rfl, rfl⟩
  | 18, _ => ⟨rfl, rfl⟩
  | 19, _ => ⟨rfl, rfl⟩
  | 20, _ => ⟨rfl, rfl⟩
  | 21, _ => ⟨rfl, rfl⟩
  | 22, _ => ⟨rfl, rfl⟩
  | 23, _ => ⟨rfl, rfl⟩
  | 24, _ => ⟨rfl, rfl⟩
  | 25, _ => ⟨rfl, rfl⟩
  | 26, _ => ⟨rfl, rfl⟩
  | 27, _ => ⟨rfl, rfl⟩
  | 28, _ => ⟨rfl, rfl⟩
  | 29, _ => ⟨rfl, rfl⟩
  | 30, _ => ⟨rfl, rfl⟩
  | 31, _ => ⟨rfl, rfl⟩
  | 32, _ => ⟨rfl, rfl⟩
  | _ + 33, h => absurd h (by omega)

theorem run_x01 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) : ∀ k, k ≤ 33 →
    (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x0 = g0.x0 ∧ (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x1 = g0.x1 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro h
    obtain ⟨h0, h1⟩ := ih (by omega)
    obtain ⟨e0, e1⟩ := x01_frame a0 a1 a2 a3 b0 b1 b2 b3 n (by omega) (run a0 a1 a2 a3 b0 b1 b2 b3 g0 n)
    exact ⟨by simp only [run, e0, h0], by simp only [run, e1, h1]⟩

/-- The low 16 bytes of a 32-byte limb object are the LDP pair of its first two limbs. -/
theorem pair16_lo (a0 a1 a2 a3 : BitVec 64) (i : Nat) (hi : i < 16) :
    (pair16 a0 a1).extractLsb' (8 * i) 8 = limbByte a0 a1 a2 a3 i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [pair16, limbByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  by_cases h : 8 * i + j < 64
  · simp [h]
  · have h2 : 8 * i + j - 64 < 64 := by omega
    simp [h, h2]

/-- The high 16 bytes are the pair of its last two limbs. -/
theorem pair16_hi (a0 a1 a2 a3 : BitVec 64) (i : Nat) (hi : i < 16) :
    (pair16 a2 a3).extractLsb' (8 * i) 8 = limbByte a0 a1 a2 a3 (16 + i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [pair16, limbByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  have n1 : ¬ 8 * (16 + i) + j < 64 := by omega
  have n2 : ¬ 8 * (16 + i) + j - 64 < 64 := by omega
  have e : 8 * (16 + i) + j - 64 - 64 = 8 * i + j := by omega
  by_cases h : 8 * i + j < 64
  · simp [n1, n2, e, h]
  · simp [n1, n2, e, h]

/-- The LDP view of the low pair `[p + 8, p + 24)` of a limb object. -/
private theorem ldpView_lo {u : State} {p w0 w1 w2 w3 : BitVec 64}
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)
    (hb : ∀ i, i < 32 → Translate.el0ReadByte? u (p + 8 + BitVec.ofNat 64 i) =
        some (limbByte w0 w1 w2 w3 i) ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (p + 8 + BitVec.ofNat 64 i))
    (hp : p.toNat + 40 ≤ 2 ^ 55) : LdpView (p + 8) w0 w1 u := by
  refine ⟨sep, fun i hi => ?_, fun i hi => (hb i (by omega)).2, ?_⟩
  · rw [(hb i (by omega)).1, pair16_lo w0 w1 w2 w3 i hi]
  · rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl]
    omega

/-- The LDP view of the high pair `[p + 24, p + 40)` of a limb object. -/
private theorem ldpView_hi {u : State} {p w0 w1 w2 w3 : BitVec 64}
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)
    (hb : ∀ i, i < 32 → Translate.el0ReadByte? u (p + 8 + BitVec.ofNat 64 i) =
        some (limbByte w0 w1 w2 w3 i) ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (p + 8 + BitVec.ofNat 64 i))
    (hp : p.toNat + 40 ≤ 2 ^ 55) : LdpView (p + 24) w2 w3 u := by
  have e : ∀ i, p + 24 + BitVec.ofNat 64 i = p + 8 + BitVec.ofNat 64 (16 + i) := fun i => by
    rw [BitVec.ofNat_add]
    ac_nf
  refine ⟨sep, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [e, (hb (16 + i) (by omega)).1, pair16_hi w0 w1 w2 w3 i hi]
  · rw [e]
    exact (hb (16 + i) (by omega)).2
  · rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl]
    omega

/-- **F1: the LDP sites from the image.** With `XView` at `t`, the tracked registers at word `j`
and the entry `x0 = pa`, `x1 = pb`, the LDP word `j` (0, 1, 12, 15) has its view facts: words 0
and 15 read `x1` (`pb`), words 1 and 12 read `x0` (`pa`), and no word before 33 writes either
(`run_x01`). -/
theorem ldp_of_xview (base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (t : State)
    (j : Nat) (hX : XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 t)
    (htr : track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 j)
    (hj : j = 0 ∨ j = 1 ∨ j = 12 ∨ j = 15) (hpa : g0.x0 = pa) (hpb : g0.x1 = pb) :
    LdpSite a0 a1 a2 a3 b0 b1 b2 b3 j (seeReset t) := by
  obtain ⟨-, sep, hA, hB, hpa', hpb', -, -⟩ := hX
  have hx := run_x01 a0 a1 a2 a3 b0 b1 b2 b3 g0 j (by omega)
  have h0 : (track (seeReset t).regs.gpr).x0 = pa := by
    show (track t.regs.gpr).x0 = pa
    rw [htr, hx.1, hpa]
  have h1 : (track (seeReset t).regs.gpr).x1 = pb := by
    show (track t.regs.gpr).x1 = pb
    rw [htr, hx.2, hpb]
  rcases hj with rfl | rfl | rfl | rfl
  · show LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
      (⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
        ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩) b0 b1 (seeReset t)
    have e : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        (⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs = (track (seeReset t).regs.gpr).x1 := by
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track]
    rw [e, h1, show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
      (⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) = 8
      by decide]
    exact ldpView_lo sep (fun i hi => hB i hi) hpb'
  · show LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
      (⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
        ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩) a0 a1 (seeReset t)
    have e : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        (⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs = (track (seeReset t).regs.gpr).x0 := by
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track]
    rw [e, h0, show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
      (⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) = 8
      by decide]
    exact ldpView_lo sep (fun i hi => hA i hi) hpa'
  · show LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
      (⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
        ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩) a2 a3 (seeReset t)
    have e : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        (⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs = (track (seeReset t).regs.gpr).x0 := by
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track]
    rw [e, h0, show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
      (⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) =
        24 by decide]
    exact ldpView_hi sep (fun i hi => hA i hi) hpa'
  · show LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
      (⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
        ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩) b2 b3 (seeReset t)
    have e : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        (⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs = (track (seeReset t).regs.gpr).x1 := by
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track]
    rw [e, h1, show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
      (⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) =
        24 by decide]
    exact ldpView_hi sep (fun i hi => hB i hi) hpb'

end CertiFFI.Generic.Card.LessThanBit

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

namespace CertiFFI.Generic.Card.LessThanBit.Steps
open IsaWitness.Release.Export.SvebM1b
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
  (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W →
    ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
  (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
  (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)

variable (w : BitVec 32)
  (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
  (hbti : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
    ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
  (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
    ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
    (cs.prog real dd.fields).run sExec = .ok () sMid →
    ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs)
include hCL hS4 hP hClean hDraws H hcyc hs0 hfw hbti hend

/-- Word 2: `orn x12, x8, x9` (0xaa29010c#32). -/
theorem step2 (hw : w = 0xaa29010c#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 12 (s.regs.gpr[8] ||| ~~~s.regs.gpr[9]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 12)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[8]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[9]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 3: `sub x13, x9, x8` (0xcb08012d#32). -/
theorem step3 (hw : w = 0xcb08012d#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 13 (s.regs.gpr[9] - s.regs.gpr[8]) := by
  exact regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 9#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 8#5, 0#6, 9#5, 13#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := addSub_hW _ _ (by decide +kernel)) (d := 13)
    (F := fun g => g[9] - g[8])
    (hWg := fun r => sub_hWg _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)

/-- Word 4: `bic x8, x8, x9` (0x8a290108#32). -/
theorem step4 (hw : w = 0x8a290108#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[8] &&& ~~~s.regs.gpr[9]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 8)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[8]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[9]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 5: `and x9, x13, x12` (0x8a0c01a9#32). -/
theorem step5 (hw : w = 0x8a0c01a9#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 9 (s.regs.gpr[13] &&&s.regs.gpr[12]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 12#5, 0#6, 13#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 12#5, 0#6, 13#5, 9#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 9)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[13]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[12]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 6: `orn x13, x11, x10` (0xaa2a016d#32). -/
theorem step6 (hw : w = 0xaa2a016d#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 13 (s.regs.gpr[11] ||| ~~~s.regs.gpr[10]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 11#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 10#5, 0#6, 11#5, 13#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 13)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[11]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[10]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 7: `orr x8, x9, x8` (0xaa080128#32). -/
theorem step7 (hw : w = 0xaa080128#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[9] |||s.regs.gpr[8]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 8)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[9]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[8]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 8: `sub x9, x10, x11` (0xcb0b0149#32). -/
theorem step8 (hw : w = 0xcb0b0149#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 9 (s.regs.gpr[10] - s.regs.gpr[11]) := by
  exact regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 11#5, 0#6, 10#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 11#5, 0#6, 10#5, 9#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := addSub_hW _ _ (by decide +kernel)) (d := 9)
    (F := fun g => g[10] - g[11])
    (hWg := fun r => sub_hWg _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)

/-- Word 9: `bic x10, x11, x10` (0x8a2a016a#32). -/
theorem step9 (hw : w = 0x8a2a016a#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 10 (s.regs.gpr[11] &&& ~~~s.regs.gpr[10]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 10)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[11]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[10]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 10: `addasr x8, x9, x8` (0x8b88fd28#32). -/
theorem step10 (hw : w = 0x8b88fd28#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[9] + s.regs.gpr[8].sshiftRight 63) := by
  exact regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 2#2, 8#5, 63#6, 9#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false ⟨1#1, 2#2, 8#5, 63#6, 9#5, 8#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := addSub_hW _ _ (by decide +kernel)) (d := 8)
    (F := fun g => g[9] + g[8].sshiftRight 63)
    (hWg := fun r => addAsr_hWg _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)

/-- Word 11: `and x11, x9, x13` (0x8a0d012b#32). -/
theorem step11 (hw : w = 0x8a0d012b#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 11 (s.regs.gpr[9] &&&s.regs.gpr[13]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 13#5, 0#6, 9#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 13#5, 0#6, 9#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 11)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[9]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[13]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 13: `orr x10, x11, x10` (0xaa0a016a#32). -/
theorem step13 (hw : w = 0xaa0a016a#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 10 (s.regs.gpr[11] |||s.regs.gpr[10]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 10)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[11]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[10]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 14: `bic x8, x8, x9` (0x8a290108#32). -/
theorem step14 (hw : w = 0x8a290108#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[8] &&& ~~~s.regs.gpr[9]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 8)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[8]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[9]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 16: `orr x8, x10, x8` (0xaa080148#32). -/
theorem step16 (hw : w = 0xaa080148#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[10] |||s.regs.gpr[8]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 10#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 10#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 8)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[10]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[8]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 17: `sub x10, x13, x12` (0xcb0c01aa#32). -/
theorem step17 (hw : w = 0xcb0c01aa#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 10 (s.regs.gpr[13] - s.regs.gpr[12]) := by
  exact regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 12#5, 0#6, 13#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 12#5, 0#6, 13#5, 10#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := addSub_hW _ _ (by decide +kernel)) (d := 10)
    (F := fun g => g[13] - g[12])
    (hWg := fun r => sub_hWg _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)

/-- Word 18: `orn x11, x12, x13` (0xaa2d018b#32). -/
theorem step18 (hw : w = 0xaa2d018b#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 11 (s.regs.gpr[12] ||| ~~~s.regs.gpr[13]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 13#5, 0#6, 12#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 13#5, 0#6, 12#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 11)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[12]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[13]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 19: `bic x12, x12, x13` (0x8a2d018c#32). -/
theorem step19 (hw : w = 0x8a2d018c#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 12 (s.regs.gpr[12] &&& ~~~s.regs.gpr[13]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 13#5, 0#6, 12#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 13#5, 0#6, 12#5, 12#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 12)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[12]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[13]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 20: `addasr x8, x10, x8` (0x8b88fd48#32). -/
theorem step20 (hw : w = 0x8b88fd48#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[10] + s.regs.gpr[8].sshiftRight 63) := by
  exact regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false ⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := addSub_hW _ _ (by decide +kernel)) (d := 8)
    (F := fun g => g[10] + g[8].sshiftRight 63)
    (hWg := fun r => addAsr_hWg _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)

/-- Word 21: `and x11, x10, x11` (0x8a0b014b#32). -/
theorem step21 (hw : w = 0x8a0b014b#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 11 (s.regs.gpr[10] &&&s.regs.gpr[11]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 11)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[10]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[11]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 22: `orr x11, x11, x12` (0xaa0c016b#32). -/
theorem step22 (hw : w = 0xaa0c016b#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 11 (s.regs.gpr[11] |||s.regs.gpr[12]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 12#5, 0#6, 11#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 12#5, 0#6, 11#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 11)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[11]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[12]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 23: `bic x8, x8, x10` (0x8a2a0108#32). -/
theorem step23 (hw : w = 0x8a2a0108#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[8] &&& ~~~s.regs.gpr[10]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 8)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[8]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[10]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 24: `sub x10, x14, x9` (0xcb0901ca#32). -/
theorem step24 (hw : w = 0xcb0901ca#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 10 (s.regs.gpr[14] - s.regs.gpr[9]) := by
  exact regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 14#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 9#5, 0#6, 14#5, 10#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := addSub_hW _ _ (by decide +kernel)) (d := 10)
    (F := fun g => g[14] - g[9])
    (hWg := fun r => sub_hWg _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)

/-- Word 25: `orr x8, x11, x8` (0xaa080168#32). -/
theorem step25 (hw : w = 0xaa080168#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[11] |||s.regs.gpr[8]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 11#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 11#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 8)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[11]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[8]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 26: `orn x11, x9, x14` (0xaa2e012b#32). -/
theorem step26 (hw : w = 0xaa2e012b#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 11 (s.regs.gpr[9] ||| ~~~s.regs.gpr[14]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 14#5, 0#6, 9#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 14#5, 0#6, 9#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 11)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[9]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[14]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 27: `bic x9, x9, x14` (0x8a2e0129#32). -/
theorem step27 (hw : w = 0x8a2e0129#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 9 (s.regs.gpr[9] &&& ~~~s.regs.gpr[14]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 14#5, 0#6, 9#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 14#5, 0#6, 9#5, 9#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 9)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[9]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[14]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 28: `addasr x8, x10, x8` (0x8b88fd48#32). -/
theorem step28 (hw : w = 0x8b88fd48#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[10] + s.regs.gpr[8].sshiftRight 63) := by
  exact regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false ⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := addSub_hW _ _ (by decide +kernel)) (d := 8)
    (F := fun g => g[10] + g[8].sshiftRight 63)
    (hWg := fun r => addAsr_hWg _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)

/-- Word 29: `and x11, x10, x11` (0x8a0b014b#32). -/
theorem step29 (hw : w = 0x8a0b014b#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 11 (s.regs.gpr[10] &&&s.regs.gpr[11]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 11)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[10]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[11]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 30: `orr x9, x11, x9` (0xaa090169#32). -/
theorem step30 (hw : w = 0xaa090169#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 9 (s.regs.gpr[11] |||s.regs.gpr[9]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 11#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 9#5, 0#6, 11#5, 9#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 9)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[11]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[9]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 31: `bic x8, x8, x10` (0x8a2a0108#32). -/
theorem step31 (hw : w = 0x8a2a0108#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[8] &&& ~~~s.regs.gpr[10]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 8)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_AND g[8]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true g[10]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 32: `orr x8, x9, x8` (0xaa080128#32). -/
theorem step32 (hw : w = 0xaa080128#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 8 (s.regs.gpr[9] |||s.regs.gpr[8]) := by
  have := regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hW := logical_hW _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (d := 8)
    (F := fun g => IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp .LogicalOp_ORR g[9]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false g[8]))
    (hWg := fun r => logical_hWg _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r) (hend := hend)
  simpa [IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2]
    using this

/-- Word 33: `lsr x0, x8, #63` (0xd37ffd00, UBFM). -/
theorem step33 (hw : w = 0xd37ffd00#32) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds 0 (s.regs.gpr[8] >>> 63) := by
  have hm : (IsaWitness.Forms.Impl.Forms.Bitfield.masks U.ux).isSome = true := (by decide +kernel)
  exact regForm_gpr I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.Bitfield.Ubfm.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := U.ux) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.Bitfield.writeResult false true U.ux
      ((IsaWitness.Forms.Impl.Forms.Bitfield.masks U.ux).get hm).1
      ((IsaWitness.Forms.Impl.Forms.Bitfield.masks U.ux).get hm).2)
    (hprog := kit_guardedCases_shape _ _ _ _ _ (by decide +kernel) _ _ _ (kit_bitfield_prog _ _ _ (by decide +kernel) hm) real)
    (hbti := hbti _) (hW := ubfm_hW _ _) (d := 0) (F := fun g => g[8] >>> 63)
    (hWg := fun r => U.lsr_wr_gen _ (by decide +kernel) _ _ (ubfm_masks_get hm).1 (ubfm_masks_get hm).2 r)
    (hend := hend)

end CertiFFI.Generic.Card.LessThanBit.Steps
