/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWrap
public import CertiFFI.Card.Walk.Control
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocSetup
public import CertiFFI.Card.Walk.Thread
public import CertiFFI.Card.Walk.Terminal

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL
open AllocSite
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {e : Alloc.Ent} {k : LinuxK} {s : State}
namespace AllocSite

theorem step3 (x : XA r P e k s) : (allocTable e).Block s 3 1 := by
  walk_tls x.valid
  · exact x.entry.fgt
  · exact pcNext (by decide)
  · have tls : ArmFull.Register.TPIDR_EL0.get s.regs = e.tls := x.entry.tls
    rw [tls]
    rfl

theorem step16 (x : XA r P e k s) : (allocTable e).Block s 16 1 := by
  walk_branch x.valid
  · change (e.pcAt 16 + 44#64).toNat < 2^55
    rw [pcAt_lt e (by decide)]
    have b := x.ok.bLo
    have al := x.ok.bAl
    have room : e.b.toNat + Alloc.entryV2.toNat + 108 < 2^55 := by
      unfold Alloc.warmBytes at b
      have off : (Alloc.entryV2.toNat + 108) % 4096 ≠ 0 := by decide +kernel
      omega
    rw [BitVec.toNat_add]
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    rw [BitVec.toNat_add]
    apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le _ _) _)
    rw [BitVec.toNat_add]
    apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mod_le _ _) _) _)
    change e.b.toNat + Alloc.entryV2.toNat + 64 + 44 < _
    omega
  · intro u h
    have nz : u.regs.gpr[0] ≠ 0#64 := by
      rw [h.gpr]
      change (e.gAt 16)[0] ≠ _
      rw [x0At16]
      exact x.ok.warm
    rw [ite_eq_right]
    · exact pcNext (by decide)
    · change ¬ ArmFull.Functions.IsZero u.regs.gpr[0] = true
      simpa [ArmFull.Functions.IsZero] using nz
  · rfl
  · intro; trivial

theorem finish (x : XA r P e k s) (front : (allocTable e).Block s 0 26) :
    ∃ t, (allocTable e).Returned s t ∧ (allocTable e).Row 27 t := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (Alloc.warmWord 26) :=
    ⟨by decide +kernel, by decide +kernel⟩
  refine Table.returnLR x.valid rfl x.site front x.start ?_ ?_ ?_ ?_
    (ck.indirect (w := Alloc.warmWord 26) rfl) (x30At26 e) rfl rfl rfl rfl (fun _ => trivial)
  all_goals dsimp only [allocTable]; decide +kernel

end AllocSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
