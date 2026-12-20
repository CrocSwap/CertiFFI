/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.User
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Process
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.System
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LaunchView
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Entry
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open ProgramWitness ArchWitness OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Card.OS.Standard.Call IsaWitness.Std OSWitness.Linux.SealK
open CertiFFI.Programs.Signer.Function.Card.LessThanBit LinkConsumers
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std.Cycle
open Paths.Generated
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch SveV1Closed.arch_ArchFacts_Translate_PropsWalk

abbrev goalPC : VA := addr record Facts.lessThanBitOff

/-- Word in the final patch map. All eight addresses must be mapped. -/
def wordIn (m : Bytes) (p w : VA) : Prop :=
  ∀ i < 8, let v := p + BitVec.ofNat 64 i
           mapped v ∧ m v = octet w i

variable {p : Point} {m : Bytes} {s : State}

theorem wordOfBytes {m : Bytes} {v w : VA}
    (h : ∀ i : Fin 8, let q := v + BitVec.ofNat 64 i.val;
      (pageClass (page q)).isSome ∧ m q = octet w i.val) :
    wordIn m v w := fun i hi => h ⟨i,hi⟩

theorem atByte (visit : Visit (layout goalPC) state p m s) {v : VA}
    (h : mapped v) : userMem s v = some (m v) := by
  have b := visit.content v h
  rw [SvebM1b.el0_seeReset] at b
  exact b

theorem atWord (visit : Visit (layout goalPC) state p m s) {v w : VA}
    (h : wordIn m v w) : WordAt s v w := by
  have hw := SvebAbiView.read64_of_bytes w (CertiFFI.Card.OS.Standard.abiView (userSide s)) 0 v (by
    intro i hi
    rw [Nat.zero_add]
    exact (atByte visit (h i hi).1).trans (congrArg some (h i hi).2))
  have eq : w.extractLsb' 0 64 = w := by apply BitVec.eq_of_toNat_eq; simp
  rw [eq] at hw
  exact hw

/-- Remaining facts about the generated endpoint only. The input values are
obtained by reading this state. -/
structure Endpoint (p : Point) (m : Bytes) : Prop where
  clear : p.clear
  distinct : p.gpr[0] ≠ p.gpr[1]
  left : p.gpr[0].toNat % 8 = 0
  right : p.gpr[1].toNat % 8 = 0
  lowA : p.gpr[0].toNat + 40 ≤ 0x50000000
  lowB : p.gpr[1].toNat + 40 ≤ 0x50000000
  outside : ¬ SvebM1b.InLine goalPC 35 p.gpr[30]
  lr : p.gpr[30].toNat < 2^55
  args : ∀ v, v = p.gpr[0] ∨ v = p.gpr[1] → ∀ i < 32, mapped (v + 8 + BitVec.ofNat 64 i)
  text : ∀ i < 140, let v := goalPC + BitVec.ofNat 64 i
                    m v = virtualByte v
  rseq : ∀ i < 8, m (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = 0
  frames : ∃ y z, wordIn m p.gpr[29] y ∧ wordIn m y z ∧ wordIn m (z + 8) (addr record Facts.sealOff)

/-- The comparator's actual entry facts, independently of the launch
history and of the later card window. -/
theorem entryFactsAtGoal (visit : Visit (layout goalPC) state p m s)
    (pc : s.regs._PC = goalPC) (enc : s.regs.«__ThisInstrEnc» = .__A64)
    (endpt : Endpoint p m) :
    s.regs.PSTATE.EL = 0#2 ∧ IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs ∧
    CardEntryS goalPC p.gpr[0] p.gpr[1] s ∧
    LinuxQuiet (record.tidOf record.main) (SignerFootprint record) kernel (userSide s) ∧
    ∃ a b c d e f g h, CardEntryU a b c d e f g h goalPC p.gpr[0] p.gpr[1] p.gpr[30]
      record.base comparatorImage (userSide s) := by
  have tr := visit.track
  have ready : Ready s goalPC p.word := by rw [← pc,tr.ready.atPC]; exact tr.ready
  have sys := system (pa := p.gpr[0]) (pb := p.gpr[1]) ready tr.sep
    (fun v h i hi => tr.pages.normal _ (endpt.args v h i hi)) tr.controls (by rw [enc]; intro h; cases h)
  have codePage : ∀ i : Fin 140, (pageClass (page (goalPC + BitVec.ofNat 64 i.val))).isSome := by
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,h,ent⟩ := user sys pc (by rw [visit.gpr]) (by rw [visit.gpr])
    (ret := p.gpr[30]) (by rw [visit.gpr]) endpt.outside endpt.lr endpt.lowA endpt.lowB
    (visit.bt endpt.clear) tr.walks (fun i hi =>
      (atByte visit (codePage ⟨i,hi⟩)).trans (congrArg some (endpt.text i hi)))
    (fun v hv i hi => Option.isSome_iff_exists.mpr ⟨_,atByte visit (endpt.args v hv i hi)⟩)
  have csPage : ∀ i : Fin 8, (pageClass (page (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val))).isSome :=
    by decide +kernel
  have quiet := quietAt (s := s) (fun i hi =>
    (atByte visit (csPage ⟨i,hi⟩)).trans (congrArg some (endpt.rseq i hi)))
  exact ⟨ready.el,ready.quiet,sys,quiet,a,b,c,d,e,f,g,h,ent⟩

theorem atGoal (D : DeploymentConstraints record.os) {xs : List State}
    (pre : Steps state xs s) (early : ∀ u ∈ xs, u.regs._PC ≠ goalPC)
    (visit : Visit (layout goalPC) state p m s)
    (pc : s.regs._PC = goalPC) (enc : s.regs.«__ThisInstrEnc» = .__A64)
    (endpt : Endpoint p m) :
    Paths.Joint (setup tables) (input tables) record D comparatorImage := by
  obtain ⟨level,pending,sys,quiet,a,b,c,d,e,f,g,h,ent⟩ := entryFactsAtGoal visit pc enc endpt
  obtain ⟨y,z,xy,yz,mark⟩ := endpt.frames
  have chain := sealChain s p.gpr[29] y z (by rw [visit.gpr]) (atWord visit xy) (atWord visit yz)
    (atWord visit mark)
  exact jointAtEntry record D comparatorImage kernel (by rfl) pre level a b c d e f g h
    _ _ _ endpt.distinct endpt.left endpt.right ent chain (footprint endpt.lowA endpt.lowB)
    joint early quiet isolated sys pending

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
