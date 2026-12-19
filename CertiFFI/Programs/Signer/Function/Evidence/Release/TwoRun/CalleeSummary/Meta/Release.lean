/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.AllocMeta

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- Push an allocated block onto the local free list. -/
def PageS.release (q : PageS) (a : VA) : PageS :=
  { q with loc := a :: q.loc, alloc := q.alloc.erase a }

/-- Allocator reads retained across a local free. The updated page is listed first.
The two changed fields are excluded, as is the newly freed block. -/
def retained (v : View) (lo : VA) (n : Nat) (m t : VA) (q : PageS) (qs : List PageS)
    (x : VA) : Prop :=
  privMeta v lo n m t qs x ∨
  (∃ j, j < 64 ∧ (j < 16 ∨ 20 ≤ j ∧ j < 24 ∨ 32 ≤ j) ∧ x = addr q.g.base j) ∨
  (∃ b, (b ∈ q.free ∨ b ∈ q.loc) ∧ ∃ i < 8, x = addr b i)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
