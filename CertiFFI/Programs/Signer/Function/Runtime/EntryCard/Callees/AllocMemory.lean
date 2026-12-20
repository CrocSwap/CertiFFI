/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWrap
public import CertiFFI.Card.Walk.MemoryDecode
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
namespace AllocSite
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {e : Alloc.Ent} {k : LinuxK} {s : State}
theorem readAt (x : XA r P e k s) {i n : Nat} {b : VA} {d : BitVec (n*8)}
    (h : (b,n) ∈ e.loads) (rd : e.Reads i b d) :
    (allocTable e).ReadAt s i b n d := by
  refine ⟨fun j hj => rd j (by omega),x.leaf h,?_⟩
  have sl := x.ok.spLo
  have tl := x.ok.tlsLo
  have pl := x.ok.pgLo
  have bl := x.ok.blkLo
  have l := x.ok.slotLo
  simp only [Alloc.Ent.loads, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ <;> bv_omega

theorem writeAt (x : XA r P e k s) (b : VA) (n : Nat) (h : (b,n) ∈ e.stores) :
    (allocTable e).WriteAt s b n := ⟨x.store h,fun _ q => ⟨(b,n),h,q⟩⟩

theorem fpAligned (ok : e.Ok) : e.fp.toNat % 16 = 0 := by
  have al := ok.spAl
  have lo := ok.spLo
  unfold Alloc.Ent.fp
  bv_omega

theorem stack (ok : e.Ok) (i : Nat) (rn : BitVec 5) : (allocTable e).StackOK i rn := by
  intro _
  have h : (e.spAt i).toNat % 16 = 0 := by
    unfold Alloc.Ent.spAt
    split
    · exact fpAligned ok
    · exact ok.spAl
  have eq : ArmFull.Functions.Align_bits (e.spAt i) 16 = e.spAt i :=
    BitVec.eq_of_toNat_eq (by rw [Mem.Store.alignBits16_toNat]; omega)
  change (e.spAt i != ArmFull.Functions.Align_bits (e.spAt i) 16) = false
  simp [eq]

end AllocSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
