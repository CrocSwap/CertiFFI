/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitLdpPostDefs
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess

/-! Addressing modes and site predicates for single-register transfers. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
open IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Mem.Store

namespace CertiFFI.Card.Rules.Release.Export.KitLoadW
open IsaWitness.Forms.Impl.LdstKit (speGPR loadProg loadVal dbytes spBad)
/-- The registers after `setX Rt v`, the base writeback to `a` (when `wb`) and the SPE tail, from
the post-read registers `r`. -/
def loadWRegs (Rt Rn : BitVec 5) (wb : Bool) (a v : BitVec 64) (r : Regs) : Regs :=
  let r2 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt v r
  let r3 := if wb then
      (if Rn.toNat = 31 then { r2 with SP_EL0 := a }
        else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r2)
    else r2
  if Register.SPESampleInFlight.get r3 then speGPR r3 else r3

/-- The read address: the base (post-index) or `base + off`. -/
def readAddr (post : Bool) (base off : BitVec 64) : BitVec 64 := if post then base else base + off

/-- The GPR file after the load: `X[Rt] := v`, then `X[Rn] := a` when `wb` and `Rn ≠ SP`. -/
def loadWGpr (Rt Rn : BitVec 5) (wb : Bool) (a v : BitVec 64) (g : Vector (BitVec 64) 31) :
    Vector (BitVec 64) 31 :=
  if wb = true ∧ Rn.toNat ≠ 31 then (g.setIfInBounds Rt.toNat v).setIfInBounds Rn.toNat a
  else g.setIfInBounds Rt.toNat v

end CertiFFI.Card.Rules.Release.Export.KitLoadW

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Forms.Impl.LdstKit (loadProg storeProg dbytes)
open IsaWitness.Forms.Impl.Forms.AddSubExtend (regValue extendSites)
open IsaWitness.Forms.Impl.Forms.AddSubShift (rd64)

inductive SingleMode where
  | reg (Rm : BitVec 5) (ext : ExtendType) (shift : Nat)
  | unscaled (imm : BitVec 64)
  | indexed (imm : BitVec 64) (post : Bool)

namespace SingleMode

def offset (m : SingleMode) (r : Regs) : BitVec 64 :=
  match m with
  | .reg rm ext sh => regValue ext sh (rd64 rm r)
  | .unscaled imm | .indexed imm _ => imm

def post : SingleMode → Bool
  | .indexed _ p => p
  | _ => false

def wb : SingleMode → Bool
  | .indexed .. => true
  | _ => false

def tc (m : SingleMode) (rn : BitVec 5) : Bool :=
  match m with
  | .unscaled _ => rn.toNat != 31
  | _ => true

/-- First of the two consecutive draw sites in the model. -/
def first : SingleMode → Nat
  | .reg .. => 4546
  | .unscaled _ => 4614
  | .indexed .. => 4463

/-- Register addressing reads and extends the index before the common transfer. -/
def start (m : SingleMode) (body : BitVec 64 → Prog) : Prog :=
  match m with
  | .reg rm ext sh => .peek (rd64 rm) fun x =>
      IsaWitness.Forms.Impl.BtiStep.bumps extendSites (body (regValue ext sh x))
  | .unscaled imm | .indexed imm _ => body imm

/-- Access displacement. Post-index uses the original base. -/
def delta (m : SingleMode) (off : BitVec 64) : BitVec 64 := if m.post then 0 else off

/-- Exclude constrained-unpredictable writeback overlap for loads and stores. Kept on purpose
although no proof here uses it: it records the CONSTRAINED UNPREDICTABLE overlap the cases avoid. -/
def valid (m : SingleMode) (rn rt : BitVec 5) : Prop :=
  m.wb = true → rn.toNat ≠ 31 → rn ≠ rt

end SingleMode

/-- Displacement at every reachable execute state, before any destination changes. -/
def offsetAt (m : SingleMode) (w : BitVec 32) (see : Int) (off : BitVec 64) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    m.offset (Register.SEE.set see s0.regs) = off

def siteLoadSingle (m : SingleMode) (w : BitVec 32) (see : Int) (dsz : Nat)
    (Rn : BitVec 5) (off : BitVec 64) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
    (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
    ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.ReadReady st (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s0.regs + m.delta off)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (m.tc Rn) Dc
          (Register.SEE.set see s0.regs))
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false

/-- Store site. Its last conjunct requires an aligned access, so unaligned stores are out of
scope here (loads are not: `siteLoadSingle` has no alignment hypothesis, see `SynLdurU`). -/
def siteStoreSingle (m : SingleMode) (w : BitVec 32) (see : Int) (dsz : Nat)
    (Rn : BitVec 5) (off : BitVec 64) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
    (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
    ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.WriteReady st (baseVal Rn st.regs + m.delta off)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (m.tc Rn) Dc st.regs)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
      isAligned (baseVal Rn st.regs + m.delta off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true

/-- The normal end-of-decode path. Undefined options and overlap alternatives must
be ruled out when proving this for each classified case. -/
def SingleCase (see : Int) (ks : List Nat) (q p : Prog) : Prop :=
  ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
    (IsaWitness.Forms.Impl.EodCases.eodW b q)

def loadSingleProg (m : SingleMode) (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) : Prog :=
  m.start fun z => loadProg m.first (m.first + 1) dsz regsz sg Rn Rt z m.post m.wb false (m.tc Rn)

def storeSingleProg (m : SingleMode) (dsz : Nat) (Rn Rt : BitVec 5) : Prog :=
  m.start fun z => storeProg m.first (m.first + 1) dsz Rn Rt z m.post m.wb false false (m.tc Rn)

def storeSingleGpr (m : SingleMode) (Rn : BitVec 5) (off : BitVec 64) (r : Regs) :=
  if m.wb = true ∧ Rn.toNat ≠ 31 then r.gpr.setIfInBounds Rn.toNat (baseVal Rn r + off)
  else r.gpr

def singleSp (m : SingleMode) (Rn : BitVec 5) (off : BitVec 64) (r : Regs) :=
  if m.wb = true ∧ Rn.toNat = 31 then baseVal Rn r + off else r.SP_EL0

end CertiFFI.Card.Rules.Release.Export.LineCert
