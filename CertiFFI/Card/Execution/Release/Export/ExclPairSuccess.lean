/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreUnaligned
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Card.Execution.Release.Export.ReadCalls
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.MemoryLoadTerminal
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Release.Instruction.Syndrome

theorem exclPair_align {va : BitVec 64} (h : IsAligned__1 va 16 = true) :
    va.toNat % 16 = 0 ∧ IsAligned__1 va 8 = true ∧
    IsAligned__1 (Sail.BitVec.addInt va 8) 8 = true := by
  unfold IsAligned__1 at h
  have e : Align_bits va 16 = va := by symm; simpa using h
  have low := alignBits16_toNat va
  rw [e] at low
  have off : va.toNat % 16 = 0 := by omega
  refine ⟨off, IsaWitness.Std.Mem.Store.isAligned1_of (hMF := instForArch) va 8 (by decide) (by omega), ?_⟩
  apply IsaWitness.Std.Mem.Store.isAligned1_of (hMF := instForArch) _ 8 (by decide)
  erw [IsaWitness.Std.Mem.Store.addInt_natCast va 8, laneQ_toNat va 8 (by omega)]
  omega

theorem exclPair_args {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (ex : acc.exclusive = true) (h : MemReadPremise s va 8 acc) :
    ∃ c, ExclReadArgs s va 8 acc c := by
  rcases h with ⟨_,_,_,_,a,_⟩ | ⟨_,_,_,_,a,_⟩ | ⟨_,_,_,a,_⟩ | ok |
    ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,_,_,_,a,_⟩
  all_goals first | exact ok | contradiction | exact (Bool.noConfusion (ex.symm.trans a.plain.1))

theorem exclPair_translate {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c :
    Translate.Cfg}
    {v : BitVec (8 * 8)} (cfg : cfgAt s va = some c) (gpr : acc.acctype = .AccessType_GPR)
    (aligned : IsAligned__1 va 16 = true)
    (post : ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee 8 v t) :
    cfgAt s (Sail.BitVec.addInt va 8) = some c ∧
      ∃ pa u, okResult (translate c (memOf t) (accessOf acc true) (Sail.BitVec.addInt va 8)) =
          some (pa,u) := by
  obtain ⟨alt,mem,pa,a,g,p,out,_,hm,_⟩ := post
  have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  have ok : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa,alt.update) := by
    rcases dataTranslation_cases c (memOf s) (accessOf acc true) va nf with
      ⟨b,_,_,_,_,eq,_⟩ | faults
    · rw [eq, List.mem_singleton] at mem
      subst b
      unfold okResult
      rw [eq]
      cases alt
      cases out
      rfl
    · obtain ⟨k,l,h⟩ := faults alt mem
      rw [out] at h
      contradiction
  have off := (exclPair_align aligned).1
  obtain ⟨cfg2,ok2⟩ := translateLaneQ s va c _ cfg pa _ ok 8 (by omega)
  erw [IsaWitness.Std.Mem.Store.addInt_natCast va 8]
  refine ⟨cfg2, pa + 8, ?_⟩
  unfold memOf
  rw [hm]
  cases upd : alt.update with
  | none => exact ⟨_,ok2⟩
  | some U =>
    rw [IsaWitness.Std.Mem.Store.memOf_applyUpdate]
    rcases (translate_after_update c (memOf s) _ va _ mem out upd ok2).2 with h | ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩

theorem exclSecondRead_ok {u : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Translate.Cfg} {pa : Nat} {upd : Option LeafUpdate} (args : ExclReadArgs u va 8 acc c)
    (aligned : IsAligned__1 va 8 = true)
    (ok : okResult (translate c (memOf u) (accessOf acc true) va) = some (pa, upd)) :
    ∃ w y, Mem_read va 8 acc u = .ok w y := by
  obtain ⟨scope, gpr, _, _, memory, little, width, backing⟩ := args
  have al : isAligned va 8 = true := by
    cases h : isAligned va 8
    · have bad := IsaWitness.Std.Mem.Store.isAligned1_false (hMF := instForArch) va 8 width h
      exact absurd (bad.symm.trans aligned) (by decide)
    · rfl
  have q := IsaWitness.Std.Mem.Store.inQuantity16_of_aligned width al
  specialize backing q
  rw [show IsAligned__1 va (↑(8 : Nat)) = true from aligned] at backing
  have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf u) (accessOf acc true) va nf with
    ⟨alt, a, attrs, ng, gp, one, success⟩ | faults
  · have hall : ∀ z ∈ (translate c (memOf u) (accessOf acc true) va).alts,
        ∃ p b g k, z.outcome = .ok p b g k ∧ (∀ i < 8, isMMIO (p + i) = false) ∧
          ∀ i < 8, ∃ v, (applyUpdate c.ee u.mem z.update).get? (p + i) = some v := by
      intro z hz
      have same : z = alt := List.mem_singleton.mp (one ▸ hz : z ∈ [alt])
      subst alt
      obtain ⟨ram, _, bytes⟩ := backing z hz a attrs ng gp success
      exact ⟨a, attrs, ng, gp, success, ram, bytes⟩
    obtain ⟨w, y, eq, _⟩ := memRead_run scope gpr memory width q al little hall
    exact ⟨w, y, eq⟩
  · have none := okResult_none_of (r := translate c (memOf u) (accessOf acc true) va) (by
      intro a ha p b g k
      obtain ⟨_, _, bad⟩ := faults a ha
      rw [bad]; simp)
    rw [none] at ok
    contradiction

theorem exclPairSuccess {x s t u : State} {addr : BitVec 64} {acc : AccessDescriptor} {v : BitVec
    (8 * 8)}
    (hs : ExecW x s) (hu : ExecW x u)
    (first : MemReadPremise s addr 8 acc)
    (second : MemReadPremise u (Sail.BitVec.addInt addr 8) 8 acc)
    (gpr : acc.acctype = .AccessType_GPR) (ex : acc.exclusive = true)
    (al : IsAligned__1 addr 16 = true)
    (read : Mem_read addr 8 acc s = .ok v t) (mem : u.mem = t.mem) :
    ∃ w y, Mem_read (Sail.BitVec.addInt addr 8) 8 acc u = .ok w y := by
  obtain ⟨c,scope,_,_,rcw,memory,little,width,back⟩ := exclPair_args ex first
  obtain ⟨d,args⟩ := exclPair_args ex second
  obtain ⟨off,lo,hi⟩ := exclPair_align al
  have q : inQuantity16 addr 8 := IsaWitness.Std.Mem.Store.inQuantity16_of (by omega) (by decide)
  have al8 : isAligned addr 8 = true := by
    cases h : isAligned addr 8
    · have bad := IsaWitness.Std.Mem.Store.isAligned1_false (hMF := instForArch) addr 8 width h
      exact absurd (bad.symm.trans lo) (by decide)
    · rfl
  specialize back q
  have aligned : IsAligned__1 addr (↑(8 : Nat)) = true := lo
  rw [aligned] at back
  have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc true) addr nf with
    ⟨alt, a, attrs, ng, gp, one, success⟩ | faults
  · have hall : ∀ z ∈ (translate c (memOf s) (accessOf acc true) addr).alts,
        ∃ p b g k, z.outcome = .ok p b g k ∧ (∀ i < 8, isMMIO (p + i) = false) ∧
          ∀ i < 8, ∃ v, (applyUpdate c.ee s.mem z.update).get? (p + i) = some v := by
      intro z hz
      have same : z = alt := List.mem_singleton.mp (one ▸ hz : z ∈ [alt])
      subst alt
      obtain ⟨ram, _, bytes⟩ := back z hz a attrs ng gp success
      exact ⟨a, attrs, ng, gp, success, ram, bytes⟩
    obtain ⟨value, final, eq, post⟩ := memRead_run scope gpr memory width q al8 little hall
    cases read.symm.trans eq
    obtain ⟨cfg,pa,upd,ok⟩ := exclPair_translate scope.cfg gpr al post
    have cfgEq : d = c := Option.some.inj (args.1.cfg.symm.trans
      ((hu.2.2.2.2.1 _).trans (((hs.2.2.2.2.1 _).symm).trans cfg)))
    subst d
    apply exclSecondRead_ok args hi (pa := pa) (upd := upd)
    unfold memOf
    rw [mem]
    exact ok
  · have guard : ReadAlignmentGuard s addr 8 acc := by
      intro z _
      rw [aligned]
      exact ⟨false, z, rfl, rfl, IsaWitness.Std.Translate.Proof.Frame.refl z⟩
    obtain ⟨final, trap, _⟩ := memRead_quantity_translationFault_taken_with_terminal scope
      (.inl gpr) (by rw [gpr]; rfl) width guard q memory (by rw [aligned]; exact faults)
      (abort_projection_terminal hs (by rw [gpr]; rfl) s rfl)
    cases read.symm.trans trap

end CertiFFI.Card.Execution.Release.Export.Faults
