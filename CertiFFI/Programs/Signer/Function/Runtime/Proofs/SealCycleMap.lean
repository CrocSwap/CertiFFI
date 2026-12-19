/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleComponent
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCyclePositive
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleExecution
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCut

public section
namespace CertiFFI.Programs.Signer.Runtime.SealCycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Programs.Signer.Function.Card.T3N
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open CertiFFI.Card.OS.MemLink T3
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Linux (LinuxK)
open IsaWitness.Std.MemModel (ChipMemConfig)
set_option autoImplicit false
noncomputable section

open IsaWitness.Std (State)
open IsaWitness.Std.MemModel.Bridge
open OSWitness.Standard.V1LaunchK

open CertiFFI.Programs.Signer.Function.Deploy

open IsaWitness.Std.UserView.Abi (read64 readLE)
open CertiFFI.Card.OS.Standard (abiView)

/-- Choosing the first launch PC as the marker relocates the page map
outside the resident entry page. Its first byte is absent at launch. -/
theorem missingMap (r : LaunchRecord)
    (base : r.base = entry - BitVec.ofNat 64 Facts.postSealRootOff) (bits : Nat) :
    read64 (abiView (userSide launch)) (layout r bits).pageMap = none := by
  let root := (layout r bits).pageMap
  have eq : root = entry - BitVec.ofNat 64 Facts.postSealRootOff +
      BitVec.ofNat 64 Facts.miPageMapOff := by
    change r.base + _ = _
    rw [base]
  have low : root.toNat < 2^48 := by rw [eq]; decide
  have absent : (abiView (userSide launch)).mem root = none := by
    cases h : (abiView (userSide launch)).mem root with
    | none => rfl
    | some b =>
      obtain ⟨i,hi,addr,_⟩ := page_launch root b low h
      have off : (root - (entry - BitVec.ofNat 64 Facts.entryOff)).toNat ≥
          (Facts.entryOff - 192) + 4096 := by rw [eq]; decide
      change root = (entry - BitVec.ofNat 64 Facts.entryOff) +
        BitVec.ofNat 64 (Facts.entryOff - 192 + i) at addr
      rw [addr,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at off
      have le := Nat.mod_le (Facts.entryOff - 192 + i) (2^64)
      omega
  change read64 _ root = none
  simp only [read64,readLE,absent]
  rfl

/-- Same execution, deployment, projection and kernel history. At the
original base there is an active launch pin and a miss. At the shifted
base the first actual cycle is a bounded hit, yet even component trust
fails at the signer layout. The second base is a synthetic mismatch,
not a claim that the image was actually loaded at that address. -/
theorem boundedControl (seed : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image) (C : ChipMemConfig) (bits : Nat) :
    let r := {seed with base := entry - BitVec.ofNat 64 Facts.entryOff,
                        fa := CertiFFI.Deploy.Seccomp.seccompFa}
    let r' := {r with base := entry - BitVec.ofNat 64 Facts.postSealRootOff}
    let I := signerImage r img
    let I' := signerImage r' img
    ∃ (x : RealRun) (P : CycleProj) (k : LinuxK) (seq : List RunStep) (c : CycleObs),
      let D := signerD r [] (fun _ => []) F (· = x)
      D = signerD r' [] (fun _ => []) F (· = x) ∧ D.Executes x ∧
      TrustLink r.os Rat D r.tidOf P r.main ∧
      SeqRunKWith r.os Rat D r.tidOf (Recorded P x) r.main x k seq [k,k,k,k] ∧
      0 < cycleIdx seq seq.length ∧ P.obs x 0 = some c ∧ c.start = launch ∧
      sealPos P (I.sealRet r.base) x = none ∧
      RunTrustL Rat D r.tidOf r.main I r.base C P (SealedK T3.sealLauncher (r.tidOf r.main))
        (T3.layout r bits) (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r) ∧
      sealPos P (I'.sealRet r'.base) x = some 0 ∧
      RunConditions Rat D r'.main I' r'.base C P ∧
      ∀ width, read64 (abiView (userSide c.start)) (layout r' width).pageMap = none ∧
        ∀ K, ¬ RunTrust Rat D r'.tidOf r'.main I' r'.base C P K (layout r' width) := by
  intro r r' I I'
  obtain ⟨a,b,t,cs,_,_,_,hx,link,run,_,count,⟨c,obs,start⟩,_,_,miss,_,_,_,_,_,good⟩ :=
    threePinned seed F img C bits
  let x := runN r.main launch [a,b,t] ([],[])
  let P := insertN ⟨fun _ _ => none⟩ x cs
  let D := signerD r [] (fun _ => []) F (· = x)
  have hit : sealPos P (I'.sealRet r'.base) x = some 0 := by
    refine sealPos_eq_some_iff.mpr ⟨⟨c,obs,?_⟩,by intros; omega⟩
    change c.start.regs._PC = _
    rw [start,pc_launch]
    exact (BitVec.sub_add_cancel entry (BitVec.ofNat 64 Facts.postSealRootOff)).symm
  have cond : RunConditions Rat D r'.main I' r'.base C P := by
    refine ⟨good.c2,good.isa,good.range,good.single,?_⟩
    intro y hy noneAt
    change y = x at hy
    change sealPos P (I'.sealRet r'.base) y = none at noneAt
    rw [hy,hit] at noneAt
    cases noneAt
  refine ⟨x,P,_,_,c,rfl,hx,link,run,?_,obs,start,miss,good,hit,cond,?_⟩
  · rw [count]; decide
  · intro width
    have gone : read64 (abiView (userSide c.start)) (layout r' width).pageMap = none := by
      rw [start]
      exact missingMap r' rfl width
    refine ⟨gone,?_⟩
    intro K h
    obtain ⟨_,_,_,_,atStart,_⟩ := h.link x hx 0 c hit obs (h.single x hx)
    exact not_sealAlloc_of_root_none gone atStart.2.1

end
end CertiFFI.Programs.Signer.Runtime.SealCycle
end
