module
public import CertiFFI.Generic.Card.LessThanBit.Frame
public import OSWitness.Standard.V1Abi
public import IsaWitness.Release.Export.SvebUserKeptProj
/-! # CertiFFI.Generic.Card.LessThanBit.FrameU

The register frame at the ABI view (`abiView (userSide ·)`): `RegFrame` gives the general registers
outside `WriteSet`, `sp` and every `vlow` of the view (`frameU_of_regFrame`; per card cycle with
`frameAll`, per env step with `frameU_of_regs`). Memory on `F` per card cycle is `body_read_frame` (the view's byte is
`el0ReadByte?`, `abiView_mem`). -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b
open OSWitness.Contract OSWitness.Standard

namespace CertiFFI.Generic.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The register frame at the ABI view. -/
def RegFrameU (u0 u : UserSide) : Prop :=
  (∀ i : Fin 31, i.val ∉ WriteSet → (abiView u).gpr i = (abiView u0).gpr i) ∧
    (abiView u).sp = (abiView u0).sp ∧ ∀ i : Fin 32, (abiView u).vlow i = (abiView u0).vlow i

theorem regFrameU_refl (u : UserSide) : RegFrameU u u :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩

theorem regFrameU_trans {u0 u1 u2 : UserSide} (h1 : RegFrameU u0 u1) (h2 : RegFrameU u1 u2) :
    RegFrameU u0 u2 :=
  ⟨fun i hi => (h2.1 i hi).trans (h1.1 i hi), h2.2.1.trans h1.2.1,
    fun i => (h2.2.2 i).trans (h1.2.2 i)⟩

/-- `RegFrame` of the states gives the register frame of their ABI views. -/
theorem frameU_of_regFrame {s t : State} (hR : RegFrame s.regs t.regs) :
    RegFrameU (userSide s) (userSide t) :=
  ⟨fun i hn => hR.1 i.val i.isLt hn, userKept_sp hR.2, userKept_vlow hR.2⟩

/-- Equal registers give the register frame of the ABI views (env steps: `EnvChain` keeps
`regs`). -/
theorem frameU_of_regs {s t : State} (h : t.regs = s.regs) :
    RegFrameU (userSide s) (userSide t) :=
  frameU_of_regFrame (regFrame_of_eq h)

end CertiFFI.Generic.Card.LessThanBit
