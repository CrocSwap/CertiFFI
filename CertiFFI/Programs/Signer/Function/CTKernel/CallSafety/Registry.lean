/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.FunctionalAdapter
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Norm
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.IsZero
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Add
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Mul
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Sqr
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.SqrN
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Cmov
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Inv
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GeCmov
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScFromBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScIsZero

/-! Child contracts required by the trial prefixes and their transitive calls.
The definitions preserve the original quantified premises and output witnesses.
They give no evidence of a particular caller reaching the child's entry. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Registry
open CertiFFI.Card.Entry
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def ct_fe_norm := FunctionalAdapter.build (@FE.ct_fe_norm_contract)
def ct_fe_is_zero := FunctionalAdapter.build (@FE.ct_fe_is_zero_contract)
def ct_fe_add := FunctionalAdapter.build (@FE.ct_fe_add_contract)
def ct_fe_mul := FunctionalAdapter.build (@FE.ct_fe_mul_contract)
def ct_fe_sqr := FunctionalAdapter.build (@FE.ct_fe_sqr_contract)
def ct_fe_sqr_n := FunctionalAdapter.build (@FE.ct_fe_sqr_n_contract)
def ct_fe_cmov := FunctionalAdapter.build (@FE.ct_fe_cmov_contract)
def ct_fe_inv := FunctionalAdapter.build (@FE.ct_fe_inv_contract)
def ct_ge_cmov := FunctionalAdapter.build (@EC.ct_ge_cmov_contract)
def ct_sc_from_bytes := FunctionalAdapter.build (@Scalar.CtScFromBytes.ct_sc_from_bytes_contract)
def ct_sc_is_zero := FunctionalAdapter.build (@Scalar.CtScIsZero.ct_sc_is_zero_contract)

end CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Registry
end
