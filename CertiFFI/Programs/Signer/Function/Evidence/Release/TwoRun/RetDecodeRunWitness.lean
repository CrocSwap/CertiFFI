/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrRetWitness

/-!
# `Release.TwoRun.RetDecodeRunWitness`: `ret_decode_run` applies at the CT0 entry states

Non-vacuity (D2049): at `LtbCt0Witness.stK k`, for every `RET Xn` encoding and PC, the decode
returns normally (`ret_decode_ok_ready`) and `ret_decode_run`'s premises hold
(`retDecodeNoErr_nonvacuous`, `btiFault_of_btype`), so its conclusion is reached by a real run.
-/

open IsaWitness.Release.TwoRun (ret_decode_ok_ready ret_decode_run)
public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Forms
open IsaWitness.Forms.Impl
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option autoImplicit false

/-- `RET`'s decode returns normally at `stK k`, and every normal return meets `ret_decode_run`'s
conclusion there (its premises hold at `stK k`). -/
theorem retDecodeRun_nonvacuous {real : Type} [SailReal real] [SailReal.Laws real] (k : Bool)
    (x : Impl.Forms.Branch.RET.Fields) (pc : Int) :
    ∃ t, (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit)
      (stK k) = .ok () t ∧ t.mem = (stK k).mem := by
  obtain ⟨hu, hsr, hb, hg⟩ := retDecodeNoErr_nonvacuous k
  obtain ⟨t, ht⟩ := ret_decode_ok_ready (real := real) x pc hu (btiFault_of_btype hb) hsr hg
  exact ⟨t, ht, (ret_decode_run x pc hu (btiFault_of_btype hb) hsr hg ht).1⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
