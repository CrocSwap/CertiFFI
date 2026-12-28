module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.FrameUDefs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Frame
public import CertiFFI.Card.OS.Standard.V1Abi
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit7
/-! # CertiFFI.Programs.Signer.Function.Card.LessThanBit.FrameU

The register frame at the ABI view (`CertiFFI.Card.OS.Standard.abiView (userSide ·)`): `RegFrame` gives the general registers
outside `WriteSet`, `sp` and every `vlow` of the view (`frameU_of_regFrame`; per card cycle with
`frameAll`, per env step with `frameU_of_regs`). Memory on `F` per card cycle is `body_read_frame` (the view's byte is
`el0ReadByte?`, `CertiFFI.Card.OS.Standard.abiView_mem`). -/
open IsaWitness.Release.Export.SvebM1b (userKept_sp userKept_vlow)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open OSWitness.Contract

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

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

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
