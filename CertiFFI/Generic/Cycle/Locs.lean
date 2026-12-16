/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Core.P.Model.Agree
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess
public import IsaWitness.ModelIface.Core.P.Kit.SimdVectorStore
public import IsaWitness.Cycle.Interface.CycleStmt
/-!
# Configuration locations and transfer (M1a P1, Doug D1706)

`cycleKeeps` (M1a) carries the cycle-start configuration across an S3 `.instr` cycle by a frame
argument: the cycle does not write the locations the configuration reads. This file has the
location-level half: an atom over a system register, or a feature bit, has the same value in two
register files that agree on its location (`IsaWitness.Std.Agree`).
-/
@[expose] public section
namespace CertiFFI.Generic.Cycle
open ArmFull IsaWitness.Std
set_option autoImplicit false

/-- The location an atom reads, when it reads one register-bank location. -/
def Atom.loc? : Atom → Option Loc
  | .sys64 k _ _ _ => some (.bBitVec_64 k)
  | .sys32 k _ _ _ => some (.bBitVec_32 k)
  | .sysBool k _ => some (.bBool k)
  | .feature _ _ => some (.field .FeatureImpl)
  | _ => none

/-- An atom whose location two register files agree on has the same value in both. -/
theorem Atom.holds_of_agree {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (a : Atom) {l : Loc}
    (hl : Atom.loc? a = some l) (hm : l ∈ ls) : a.holds r = a.holds r' := by
  cases a with
  | sys64 k lo w v =>
    cases hl; simp only [Atom.holds, agree_b64 h k hm]
  | sys32 k lo w v =>
    cases hl; simp only [Atom.holds, agree_b32 h k hm]
  | sysBool k on =>
    cases hl; simp only [Atom.holds, agree_bBool h k hm]
  | feature f on =>
    cases hl; simp only [Atom.holds, featureAt, SimdAccess.agree_features h hm]
  | _ => cases hl

/-- A context all of whose atoms read locations in `ls` holds in `r'` when it holds in `r` and the
two agree on `ls`. -/
theorem Ctx.holds_of_agree {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (c : Ctx)
    (hc : ∀ a ∈ c, ∃ l, Atom.loc? a = some l ∧ l ∈ ls) (hr : c.Holds r) : c.Holds r' := by
  intro a ha
  obtain ⟨l, hl, hm⟩ := hc a ha
  rw [← Atom.holds_of_agree h a hl hm]
  exact hr a ha

/-- A feature bit is the same in two register files that agree on `FeatureImpl`. -/
theorem featureAt_of_agree {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.field .FeatureImpl ∈ ls) (f : Feature) : featureAt r f = featureAt r' f := by
  simp only [featureAt, SimdAccess.agree_features h hm]

/-- The register-bank locations of the kernel-maintained atoms other than the two EDSCR atoms
(`kernelMaintainedCfgAtoms.drop 2`). EDSCR is in `CycleAmbient`: a cycle may write it, so its atoms
are not frame facts (M1a plan, E3). -/
def kcfgLocs : List Loc :=
  [.bBitVec_32 .EDESR, .bBitVec_32 ._EDECCR, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
   .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMSCR_EL1,
   .bBitVec_64 .PMSCR_EL2, .bBool .SPESampleInFlight, .bBitVec_64 .BRBCR_EL1,
   .bBitVec_64 .BRBCR_EL2]

theorem kcfgAtoms_drop2_of_agree {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hls : ∀ l ∈ kcfgLocs, l ∈ ls) (hr : Ctx.Holds (Cycle.kernelMaintainedCfgAtoms.drop 2) r) :
    Ctx.Holds (Cycle.kernelMaintainedCfgAtoms.drop 2) r' := by
  refine Ctx.holds_of_agree h _ (fun a ha => ?_) hr
  simp only [Cycle.kernelMaintainedCfgAtoms, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨_, rfl, hls _ (by simp [kcfgLocs])⟩

/-- The implementation parameters transfer with the features and the two vector-length maxima. -/
theorem params_of_agree {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hF : Loc.field .FeatureImpl ∈ ls) (hS : Loc.bInt .__max_implemented_sveveclen ∈ ls)
    (hM : Loc.bInt .__max_implemented_smeveclen ∈ ls) (hp : ImplementationParametersWellFormed r) :
    ImplementationParametersWellFormed r' := by
  have eF := featureAt_of_agree h hF
  have eS : Register.__max_implemented_sveveclen.get r = Register.__max_implemented_sveveclen.get r' :=
    SimdReg.agree_bInt h _ hS
  have eM : Register.__max_implemented_smeveclen.get r = Register.__max_implemented_smeveclen.get r' :=
    SimdReg.agree_bInt h _ hM
  obtain ⟨h1, h2⟩ := hp
  refine ⟨?_, fun hsme => ?_⟩
  · simpa only [maximumNonStreamingVectorLength, eS, eM, eF] using h1
  · rw [← eM]; exact h2 (by rw [eF]; exact hsme)

/-- The synchronous-entry configuration (features and parameters) transfers. -/
theorem syncCfg_of_agree {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hF : Loc.field .FeatureImpl ∈ ls) (hS : Loc.bInt .__max_implemented_sveveclen ∈ ls)
    (hM : Loc.bInt .__max_implemented_smeveclen ∈ ls)
    (hc : UserView.CycleSynchronousEntryConfig r) : UserView.CycleSynchronousEntryConfig r' := by
  have eF := featureAt_of_agree h hF
  obtain ⟨⟨a, b, ⟨c1, c2, c3⟩, d, e, f, g, i, p⟩, tme, nv2⟩ := hc
  exact ⟨⟨(eF _).symm.trans a, (eF _).symm.trans b,
    ⟨(eF _).symm.trans c1, (eF _).symm.trans c2, (eF _).symm.trans c3⟩, (eF _).symm.trans d,
    (eF _).symm.trans e, (eF _).symm.trans f, (eF _).symm.trans g, (eF _).symm.trans i,
    params_of_agree h hF hS hM p⟩, (eF _).symm.trans tme, (eF _).symm.trans nv2⟩

end CertiFFI.Generic.Cycle
end
