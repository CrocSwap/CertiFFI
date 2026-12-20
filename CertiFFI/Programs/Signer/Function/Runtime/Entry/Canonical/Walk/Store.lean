/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Scope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main.GAt
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.WritePair
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem2

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open KitMem
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (le wr)

variable {s t : State} {a : VA} {n : Nat} {C : Context} {W : VA → Prop}

structure Writable (s : State) (a : VA) (n : Nat) : Prop where
  alias : WriteNoAlias (seeReset s) a n
  wr : ∀ i < n, (el0Write? (seeReset s) (a + BitVec.ofNat 64 i)).isSome
  align : Mem.Store.isAligned a n = true
  low : a.toNat + n ≤ 2^55

theorem Writable.keep (h : Writable s a n) (walk : KeepsWalk s t) : Writable t a n :=
  ⟨walk (fun u => WriteNoAlias u a n) (fun old hop => hop.wna old) h.alias,
   fun i hi => walk (fun u => (el0Write? u (a + BitVec.ofNat 64 i)).isSome)
     (fun old hop => hop.writable old) (h.wr i hi), h.align, h.low⟩

def SafeText (C : Context) (W : VA → Prop) : Prop :=
  ∀ q b, C.code q b → ∀ i < 4, ¬ TagClosed W (q + BitVec.ofNat 64 i)

def View (s : State) (V : VA → Option (BitVec 8)) : Prop :=
  ∀ q, Untagged q → el0ReadByte? (seeReset s) q = V q

def Outside (s t : State) (a : VA) (n : Nat) : Prop :=
  ∀ q : VA, q.getLsbD 55 = false → ¬ InFoot a n q →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q

theorem Outside.frame (h : Outside s t a n) (incl : ∀ q, InFootX a n q → W q) :
    OwnWritesView s t (TagClosed W) := by
  intro q hq out
  rw [h q hq ?_,el0ReadByte_seeReset]
  rintro ⟨j,hj,eq⟩
  exact out ⟨_,incl _ ⟨j,hj,rfl⟩,eq⟩

theorem Outside.view {V : VA → Option (BitVec 8)} {v : BitVec (n*8)}
    (h : Outside s t a n) (pre : View s V) (low : a.toNat + n ≤ 2^55)
    (bytes : ∀ j < n, el0ReadByte? t (a + BitVec.ofNat 64 j) = some (v.extractLsb' (8*j) 8)) :
    View t (wr V a n (le v)) := by
  intro q hq
  rw [el0ReadByte_seeReset,wr]
  split
  · rename_i hit
    have e := bytes (q-a).toNat hit
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at e
    exact e
  · rename_i miss
    rw [h q (lowBit hq) ?_,pre q hq]
    rintro ⟨j,hj,eq⟩
    have hl : (a + BitVec.ofNat 64 j).toNat < 2^55 := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    rw [TagEq,tagLow hq,tagLow hl] at eq
    rw [eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at miss
    omega

theorem writeStep {i : Nat} (cur : C.At i s) (hi : i+1 < 57)
    (hw : Continues (word i)) (st : LineCert.WordStatic (word (i+1)))
    (cyc : UserCycle Rat IsaWitness.Release.Export.FormInventory.fullInventory s t)
    (extra : SvebM1b.ExtraKept s.regs t.regs)
    (vec : ∀ m : Fin 32, (t.regs._Z[m]).extractLsb' 0 128 = (s.regs._Z[m]).extractLsb' 0 128)
    (hp : t.regs._PC = s.regs._PC + 4#64)
    (safe : SafeText C W) (incl : ∀ q, InFootX a n q → W q) (frame : Outside s t a n) :
    C.Run W 1 s t ∧ C.At (i+1) t :=
  Chunk.advance cur (C.miss (by omega)) hw cyc extra vec
    (by rw [hp,cur.ready.atPC,C.next]) ((C.lowPC hi).trans (C.lowPC (i := i) (by omega)).symm)
    (C.sites _ hi st) (fun q b h j hj => ⟨C.textLow q b h j hj,safe q b h j hj⟩)
    (frame.frame incl)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
