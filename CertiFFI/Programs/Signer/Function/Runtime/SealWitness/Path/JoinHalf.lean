/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.JoinStore

open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

variable {L : Layout} {o s : State} {p q : Point} {m : Bytes}

theorem Visit.writeHalf (h : Visit L o p m s) (e : Ordinary L p q)
    {rn : BitVec 5} {a va : BitVec 64} {n : Nat} (addr : va = a)
    (sp : rn.toNat = 31 → (p.sp != Align_bits p.sp 16) = false)
    (wr : Writable L a n)
    (mp : (List.range n).all (fun j => L.mapped (a + BitVec.ofNat 64 j)) = true)
    (al : Mem.Store.isAligned a (n / 2) = true)
    (low : a.toNat + n ≤ 2 ^ 55) :
    WriteHalfGuard s p.word rn va n := by
  rw [addr]
  exact ⟨e.nr, formAvoidsOkPL_append_left e.cont.av, h.bt e.clear, h.track.small, h.track.sep,
    h.track.pages.alias a n, by rw [h.sp]; exact sp, h.write wr,
    fun i hi => h.track.pages.normal _ (List.all_eq_true.mp mp i (List.mem_range.mpr hi)),
    al, low⟩

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
