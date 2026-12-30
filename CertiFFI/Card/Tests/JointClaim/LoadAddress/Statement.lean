/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.LoadAddress.Code
import CertiFFI.Card.Tests.JointClaim.LoadAddress.TwiceCode
/-! `return f(x) + 1;` in a program with fixed addresses, where the caller promises that f is `twice` (`points`). For such a program the claim speaks only of load address 0. So its example must stand there, too, see Wrong.lean. -/
noncomputable section
namespace CertiFFI.Card.Tests.LoadAddress
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-- x0 is a number and x1 the address of `twice`, at 0x10000000. `twice` is code that Lean knows (`reaches`), and the only place where the `blr` may land. -/
abbrev header : Header := { code := fun _ => code, reaches := fun _ => [CertiFFI.Card.Tests.LoadAddress.twice.code], points := [(.reg 1, 0x10000000)], lands := [0x10000000], free18 := true, kept := 18, answer := .bits 0 0 64 }
def value (x : header.Seen) (_ : header.Held) : End header := .returns ⟨x.x 0 + x.x 0 + 1#64, (), ⟨(), (), (), (), (), ()⟩, []⟩
end CertiFFI.Card.Tests.LoadAddress
end
