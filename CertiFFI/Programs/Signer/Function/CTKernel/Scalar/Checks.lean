/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Checks

/-! Cached per-form `RegChecks` certificates (proved once, reused across all 11
Phase 2 `ct_sc_*` proofs for fast `Continues` discharge via `RegChecks.cont`). -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Checks
open CertiFFI.Card.Walk
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem rcMovz      : RegChecks 0xd297d7e9#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcMovk      : RegChecks 0xf2a5f929#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcMovn      : RegChecks 0x92f0000a#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcAddsShift : RegChecks 0xab09011f#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcAddsImm   : RegChecks 0xb100093f#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcSubsShift : RegChecks 0xeb09011f#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcSubsImm   : RegChecks 0xf100011f#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcSbc       : RegChecks 0xda1f03e8#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcSbfm      : RegChecks 0x937ffd08#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcUbfm      : RegChecks 0xd37ffd00#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcCsinc     : RegChecks 0x9a883508#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcCsinv     : RegChecks 0xda9f93e8#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcCsel      : RegChecks 0x9a8903e9#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcOrr       : RegChecks 0xaa080128#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcOrn       : RegChecks 0xaa2903e9#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcAnd       : RegChecks 0x8a0c0129#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcAddShift  : RegChecks 0x8b8a0d08#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcSubShift  : RegChecks 0xcb0803ec#32 := ⟨by decide +kernel, by decide +kernel⟩

theorem rcAdcs      : RegChecks 0xba0a016a#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcAdc       : RegChecks 0x9a0b01ab#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcSbcs      : RegChecks 0xfa1f01bf#32 := ⟨by decide +kernel, by decide +kernel⟩
theorem rcAndImm    : RegChecks 0x9240018c#32 := ⟨by decide +kernel, by decide +kernel⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Checks
end
