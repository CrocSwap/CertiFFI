/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ByteNode

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.Export.PairRetrySupply IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
open IsaWitness.Release.Export.TwoRunCallNodes IsaWitness.Release.Export.TwoRunCallProfile
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable {s t : State} {v : BitVec 64} {c : Cfg} {acc : AccessDescriptor}
open OSWitness.Machine
open IsaWitness.Forms.Impl.Mem (accGPR0)

/-- User-visible effects of a read prefix, including zero or more completed walks. -/
structure ReadPrefix (s t : State) : Prop where
  regs : t.regs = s.regs
  walk : WalkFrame s t
  unchanged : ∀ q, UserByte s q → t.mem.get? q = s.mem.get? q

def ReadByte (s : State) (v : VA) (x : BitVec 8) : Prop :=
  ∃ q, el0ReadPA? s v = some q ∧ s.mem.get? q = some x

def ReadStop (s : State) (c : Cfg) (acc : AccessDescriptor) (t : State) : Prop :=
  ∃ u flag addr, ReadPrefix s u ∧ AbortedAt u c acc flag addr t

variable {u : State} {P : VA → Prop} {n al : Nat}

theorem ReadPrefix.frame (regs : t.regs = s.regs) (mem : t.mem = s.mem) : ReadPrefix s t := by
  have eq : memOf t = memOf s := by unfold memOf; rw [mem]
  exact ⟨regs,⟨fun x => IsaWitness.Std.Translate.Proof.cfgAt_regs_only s t x regs,
    fun _ _ _ _ => by rw [eq],fun _ _ _ _ => by rw [eq],fun _ _ _ _ => by rw [eq],
    fun _ h => by rwa [mem],fun _ _ _ _ h => by rwa [eq]⟩,fun _ _ => by rw [mem]⟩

theorem ReadPrefix.trans (h : ReadPrefix s t) (g : ReadPrefix t u) : ReadPrefix s u := by
  refine ⟨g.regs.trans h.regs,h.walk.trans g.walk,?_⟩
  rintro q b
  obtain ⟨w,lo,tr⟩ := id b
  exact (g.unchanged q ⟨w,lo,(h.walk.translated_iff w q).mpr tr⟩).trans (h.unchanged q b)

variable [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

theorem CallFacts.byte (h : CallFacts P s c) (sp : SpanAt P v 1 al) (pre : ReadPrefix s t)
    (tc : Bool) (D : AccessDescriptor)
    (desc : acc = accGPR0 .MemOp_LOAD false false tc D s.regs) (flag : Bool) :
    (∃ x u, AArch64_MemSingle_read v 1 acc flag t = .ok x u ∧ ReadPrefix s u ∧ ReadByte s v x) ∨
    (∃ u, AArch64_MemSingle_read v 1 acc flag t = .error (.User (.Error_ExceptionTaken ())) u ∧
      ReadStop s c acc u) := by
  subst acc
  have lo := sp.lowBase (by decide)
  have sc := scope h.controls (h.cfg v lo) (h.walk v lo) .MemOp_LOAD tc D
  have st := (midOf pre.walk pre.regs pre.walk.present sc h.controls.ready).1
  have gpr := accGPR0_gpr .MemOp_LOAD false tc D s.regs
  have lr := accGPR0_load false tc D s.regs
  rcases byteNode (h.controls.same pre.regs) st gpr lr (accGPR0_unordered _ false tc D s.regs)
      ((h.reads sp).after pre.walk pre.walk.present) flag with ⟨x,u,run,post⟩ | ⟨u,err,abort⟩
  · have tab := pre.walk.tables h.tables
    obtain ⟨walk,unchanged⟩ := readEffects tab st.cfg (by exact rfl) post
    obtain ⟨q,pa,byte⟩ := loadedByte sp tab
      ⟨st.cfg,gpr,by decide,IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (by decide)
        (by simp [isAligned]; omega)⟩ lr post (i := 0) (by decide)
    simp [pre.walk.read] at pa
    rw [pre.unchanged q ⟨v,lo,.inl pa⟩] at byte
    obtain ⟨_,_,_,_,_,_,_,regs,_⟩ := post
    exact .inl ⟨x,u,run,pre.trans ⟨regs,walk,unchanged⟩,q,pa,by simpa using byte⟩
  · exact .inr ⟨u,err,t,flag,v,pre,abort⟩

end CertiFFI.Card.Interrupt
end
