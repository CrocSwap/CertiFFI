/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.InvView
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrameV1
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceImage

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- The fast path's store targets (step 0, 1, 14, 15), as (VA, bytes). -/
def stores : List (BitVec 64 × Nat) :=
  [(e.sp - 32#64, 16), (e.sp - 16#64, 8), (e.a + e.n + 24#64, 1), (e.a + 8#64, 8)]

/-- The fast path's load sources (step 3, 8, 11, 16, 17), as (VA, bytes). -/
def loads : List (BitVec 64 × Nat) :=
  [(e.a + 8#64, 16), (e.a, 4), (e.a + 8#64, 8), (e.sp - 16#64, 8), (e.sp - 32#64, 16)]

/-- The entry data's side conditions. -/
structure Ok : Prop where
  /-- Exclusive: `m_rc = 1`. -/
  rc1 : e.rc = 1#32
  /-- Spare capacity: `n + 1 ≤ c`. -/
  room : e.n.toNat + 1 ≤ e.c.toNat
  /-- The frame `[sp - 32, sp)`: 16-aligned, low. -/
  spAl : e.sp.toNat % 16 = 0
  spLo : 32 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  /-- The object `[a, a + 24 + c)`: 8-aligned, low. -/
  aAl : e.a.toNat % 8 = 0
  aLo : e.a.toNat + 24 + e.c.toNat ≤ 2 ^ 55
  /-- The frame and the object are disjoint. -/
  disjSO : e.sp.toNat ≤ e.a.toNat ∨ e.a.toNat + 24 + e.c.toNat ≤ e.sp.toNat - 32
  /-- The code is disjoint from both. -/
  disjCS : e.pc0.toNat + codeLen ≤ e.sp.toNat - 32 ∨ e.sp.toNat ≤ e.pc0.toNat
  disjCO : e.pc0.toNat + codeLen ≤ e.a.toNat ∨ e.a.toNat + 24 + e.c.toNat ≤ e.pc0.toNat
  /-- The entry view holds the object's `m_rc`, size and capacity. -/
  vRc : ∀ j < 4, e.V (e.a + BitVec.ofNat 64 j) = some (le e.rc j)
  vN : ∀ j < 8, e.V (e.a + 8#64 + BitVec.ofNat 64 j) = some (le e.n j)
  vC : ∀ j < 8, e.V (e.a + 16#64 + BitVec.ofNat 64 j) = some (le e.c j)
  /-- The load base (D2440): 4 KiB-aligned, and the image stays in the low half. -/
  hb : KitPie.Aligned e.b
  hl : KitPie.LowImage e.b hiPush

end Ent

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
