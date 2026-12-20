/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeTable
public import CertiFFI.Card.Walk.Control
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeFlags
public import CertiFFI.Card.Walk.MemoryDecode
public import CertiFFI.Card.Walk.Decode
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
namespace FreeSite
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {e : FreeObj.Ent} {k : LinuxK} {s : State}

theorem pcAdd {i : Nat} {d : BitVec 64} (hi : i + 1 < FreeObj.fastLen)
    (eq : FreeObj.pcOf (FreeObj.idx i) + d = FreeObj.pcOf (FreeObj.idx (i+1))) :
    (freeTable e).pc i + d = (freeTable e).pc (i+1) := by
  change e.pcAt i + d = e.pcAt (i+1)
  simp only [FreeObj.Ent.pcAt, hi, show i < FreeObj.fastLen by omega, ↓reduceIte,
    BitVec.add_assoc, eq]

theorem lowDest (ok : e.Ok) {i n : Nat} {imm : BitVec n} (hi : i < FreeObj.fastLen)
    (lo : (Table.destination (FreeObj.pcOf (FreeObj.idx i)) imm).toNat < FreeObj.mapSlot.toNat + 8) :
    (Table.destination ((freeTable e).pc i) imm).toNat < 2^55 := by
  change (Table.destination (e.pcAt i) imm).toNat < _
  simp only [FreeObj.Ent.pcAt,hi,↓reduceIte,Table.destination,BitVec.add_assoc] at lo ⊢
  have hb : e.b.toNat + (FreeObj.mapSlot.toNat + 8) ≤ 2^55 := ok.bLo
  rw [BitVec.toNat_add]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem gpSame {i : Nat} (eq : ∀ g, e.stepG i g = g) :
    (freeTable e).gpr i = (freeTable e).gpr (i+1) := by
  change e.gAt i = e.gAt (i+1)
  exact (eq (e.gAt i)).symm

theorem readAt (x : XF r P e k s) {i n : Nat} {b : VA} {d : BitVec (n*8)}
    (h : (b,n) ∈ e.loads) (rd : e.Reads i b d) :
    (freeTable e).ReadAt s i b n d := by
  refine ⟨fun j hj => rd j (by omega),x.leaf h,?_⟩
  have a := x.ok.aLo
  have p := x.ok.pgLo
  have l1 := x.ok.l1Lo
  have l2 := x.ok.l2Lo
  have base := x.ok.bLo
  simp only [FreeObj.Ent.loads, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    FreeObj.mapSlot] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ <;> bv_omega

theorem writeAt (x : XF r P e k s) (b : VA) (n : Nat) (h : (b,n) ∈ e.stores) :
    (freeTable e).WriteAt s b n := ⟨x.store h,fun _ q => ⟨(b,n),h,q⟩⟩

end FreeSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
