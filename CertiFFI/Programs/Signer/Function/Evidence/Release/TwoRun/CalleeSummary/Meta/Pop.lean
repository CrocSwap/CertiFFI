/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.AllocMeta
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false



/-- Pop the head of the direct page's active chain. The local chain stays in place. -/
def PageS.pop (q : PageS) (a : VA) : PageS :=
  { q with free := q.free.tail, alloc := a :: q.alloc }

/-- Per-page reads used to preserve a partition. The active head and used count
are handled separately. Only the surviving links have to be preserved. -/
def PageS.keepFor (q : PageS) (free : List VA) (x : VA) : Prop :=
  (∃ i, i < 64 ∧ (i < 8 ∨ 20 ≤ i) ∧ x = addr q.g.base i) ∨
    ∃ b, (b ∈ free ∨ b ∈ q.loc) ∧ ∃ i, i < 8 ∧ x = addr b i

/-- Reads preserved by the warm stores. In particular the TLS counter may change. -/
def keepPop (v : View) (lo : VA) (n : Nat) (m t : VA) (q : PageS) (qs : List PageS)
    (x : VA) : Prop :=
  (∃ y, InArena lo n y ∧ MapWord v m y x) ∨
  (∃ i, i < 8 ∧ x = addr (addr t 40) i) ∨
  (∃ heap, rd64 v (addr t 40) = some heap ∧ ∃ i, i < 8 ∧ x = addr (addr heap 320) i) ∨
  q.keepFor q.free.tail x ∨
  ∃ r ∈ qs, r.g.InStruct x ∨ r.keepFor r.free x

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
end
