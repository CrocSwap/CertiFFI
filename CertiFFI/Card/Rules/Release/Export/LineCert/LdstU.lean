/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import CertiFFI.Card.Rules.Release.Export.SvebD2Arms
public import IsaWitness.Release.Export.DrawsPure
public import CertiFFI.Card.Rules.Release.Export.CardMemArm
public import CertiFFI.Card.Rules.Release.Export.KitStoreUGpr
/-!
# `Release.Export.LineCert.LdstU`: the single unsigned-offset load/store words of any line

D2286 Ph1.1 (P3c). Form-generic over every `loadUProg` / `storeUProg` form (LDR X/W, LDRB, LDRH,
LDRSB/SH/SW; STR X/W, STRB, STRH) with a non-SP base:

* `siteLoadU`, `siteStoreU`: the site facts at `u` (no BTI fault; the read is ready; the write
  is ready and aligned); `loadBinds`: the read loads `val`. Together, the hypotheses of
  `KitLoad.loadU_gpr`, `KitStore.storeU_gpr`;
* `loadUStep`: one user cycle from `Ready k` at a load index: PC + 4 and `Rt := val`;
* `storeUStep`: one user cycle from `Ready k` at a store index: PC + 4, every GPR kept;
* `armLoadU`, `armStoreU`: the progress arms (`CardMemArm.loadUArm`, `storeUArm`) from the sites.
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardMemArm
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.KitStore
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std.Mem.Store

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The single-load site facts at `u` for word `w`: no BTI fault, and every planned read of the
`dbytes dsz` bytes at `X[Rn] + off` is ready. -/
def siteLoadU (w : BitVec 32) (see : Int) (dsz : Nat) (Rn : BitVec 5) (off : BitVec 64)
    (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
    ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.ReadReady st
        (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs + off)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true Dc
          (Register.SEE.set see s0.regs))
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false

/-- The single-load value at `u` for word `w`: every planned read of the `dbytes dsz` bytes at
`X[Rn] + off` loads `val` (after `loadVal dsz regsz sg`). -/
def loadBinds (w : BitVec 32) (see : Int) (dsz regsz : Nat) (sg : Bool) (Rn : BitVec 5)
    (off val : BitVec 64) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    ∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs + off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 →
      IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val

/-- The single-store site facts at `u` for word `w`: no BTI fault; the write of `dbytes dsz`
bytes at `X[Rn] + off` is ready and naturally aligned. -/
def siteStoreU (w : BitVec 32) (see : Int) (dsz : Nat) (Rn : BitVec 5) (off : BitVec 64)
    (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
    ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.WriteReady st (KitStore.storeVA Rn off st.regs)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true Dc st.regs)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
      isAligned (KitStore.storeVA Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true

private theorem baseVal_ne {Rn : BitVec 5} (hRn : Rn.toNat ≠ 31) (r : Regs) :
    KitLdpPost.baseVal Rn r = IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn r := by
  unfold KitLdpPost.baseVal
  split
  · exact absurd ‹_› hRn
  · rfl

private theorem storeVAB_ne {Rn : BitVec 5} (hRn : Rn.toNat ≠ 31) (off : BitVec 64) (r : Regs) :
    KitStore.storeVAB Rn off r = KitStore.storeVA Rn off r := by
  unfold KitStore.storeVAB KitStore.storeVA
  rw [baseVal_ne hRn]

private theorem ne31 {Rn : BitVec 5} (hRn : Rn.toNat ≠ 31) : (Rn.toNat != 31) = true := by
  simp [hRn]

section LdstU
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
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
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- **The single-load step** at index `k`: PC + 4, `Rt := val`, the others kept. -/
theorem loadUStep (k : Nat) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRn : Rn.toNat ≠ 31) (hRt : Rt.toNat ≠ 31) (val : BitVec 64)
    (hsl : ∀ u, Site k u → siteLoadU (words k) see dsz Rn off u)
    (hbind : ∀ u, Site k u → loadBinds (words k) see dsz regsz sg Rn off val u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr.setIfInBounds Rt.toNat val := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg⟩ :=
    KitLoad.loadU_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf D hdata hcf E see ks hc x hx
      dsz regsz sg Rn Rt off hE hRn hRt IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      val (fun s0 h => ⟨(hsl _ hsite s0 h).1, hbind _ hsite s0 h, (hsl _ hsite s0 h).2⟩) hend
  exact ⟨hpc, hg⟩

/-- **The single-store step** at index `k`: PC + 4, every GPR kept. -/
theorem storeUStep (k : Nat) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off) (hRn : Rn.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteStoreU (words k) see dsz Rn off u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, hpc, hg⟩ :=
    KitStore.storeU_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf D hdata hcf E see ks hc x hx
      dsz Rn Rt off hE hRn IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (hsl _ hsite) hend
  exact ⟨hpc, hg⟩

omit hCL hP hClean hDraws in
/-- **The single-load progress arm** (`CardMemArm.loadUArm`) from the load site. -/
theorem armLoadU
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRn : Rn.toNat ≠ 31) (hs : siteLoadU w see dsz Rn off u) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w :=
  CertiFFI.Card.Rules.Release.Export.CardMemArm.loadUArm I hI hcanon hS4 H w D hdata hcf E see ks hc x hx
    dsz regsz sg Rn Rt off hE IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => ⟨(hs s0 h).1, fun h31 => absurd h31 hRn, fun st Dc e m => by
      rw [baseVal_ne hRn, ne31 hRn]
      exact (hs s0 h).2 st Dc e m⟩)

omit hCL hP hClean hDraws in
/-- **The single-store progress arm** (`CardMemArm.storeUArm`) from the store site. -/
theorem armStoreU
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hRn : Rn.toNat ≠ 31) (hs : siteStoreU w see dsz Rn off u) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w :=
  CertiFFI.Card.Rules.Release.Export.CardMemArm.storeUArm I hI hcanon hS4 H w D hdata hcf E see ks hc x hx
    dsz Rn Rt off hE IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => ⟨(hs s0 h).1, fun h31 => absurd h31 hRn, fun st Dc e m => by
      rw [storeVAB_ne hRn, ne31 hRn]
      exact (hs s0 h).2 st Dc e m⟩)

end LdstU
end CertiFFI.Card.Rules.Release.Export.LineCert
