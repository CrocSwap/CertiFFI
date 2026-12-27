/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleGuardControl
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

open OSWitness.Deploy.MemLink (sealPos)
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

open WitnessR
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2 renaming pageByte → witnessByte
open CertiFFI.Programs.Signer.Function.Deploy
/-- At this wrapped base the launch PC is exactly the ELF entry,
but the first resident byte differs from the file. No backing record
can make the image hold. -/
theorem conflictingEntry (r : LaunchRecord) (base : r.base = lbW Facts.entryOff) :
    stR.regs._PC = r.base + BitVec.ofNat 64 SignerImage.entryOff ∧
    (userSide stR).mem 0x80#64 = some (witnessByte 0x80) ∧
    hexByteAt SignerImage.seg1 0 = some (codeByte 1280) ∧
    witnessByte 0x80 ≠ codeByte 1280 ∧
    ∀ k, ¬ ImageAtLaunch r k stR := by
  have pc : stR.regs._PC = r.base + BitVec.ofNat 64 SignerImage.entryOff := by
    rw [base]
    exact (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.pc).trans
      (base_80 Facts.entryOff).symm
  have resident : (userSide stR).mem 0x80#64 = some (witnessByte 0x80) :=
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.readByte 128 (by decide)).1
  have file := hex_entry 0 (by decide)
  have diff : witnessByte 0x80 ≠ codeByte 1280 := by decide +kernel
  refine ⟨pc,resident,file,diff,?_⟩
  intro k h
  let seg := SignerImage.segments[1]
  have hs : seg ∈ SignerImage.segments := List.getElem_mem _
  have addr : r.base + BitVec.ofNat 64 (seg.1 + 0) = 0x80#64 := by
    rw [base]; exact base_80 Facts.entryOff
  have same := h.1 seg hs 0 (by decide)
  rw [addr] at same
  change ((userSide stR).mem 0x80#64 <|> k.stored 0x80#64) = hexByteAt SignerImage.seg1 0 at same
  rw [resident,file] at same
  exact diff (Option.some.inj same)

/-- For every view and every backing record the launch implication is
active and fails at its actual initial state. -/
theorem conflictPin (r : LaunchRecord) (base : r.base = lbW Facts.entryOff) :
    let x := runN r.main stR [] ([],[])
    let pc := r.base + BitVec.ofNat 64 SignerImage.entryOff
    ∀ k ys ks, prevState x r.main ys 0 = some stR ∧
      (CertiFFI.Card.OS.Standard.Call.callProj r.os (.running k stR)).pc = pc ∧
      ¬ LaunchPin r.vvar r.vdso r.fa r.main pc (ImageAtLaunch r) x k ys ks := by
  intro x pc k ys ks
  obtain ⟨entryPC,_,_,_,bad⟩ := conflictingEntry r base
  have first : prevState x r.main ys 0 = some stR := runN_initial (ys := []) _
  have eq : (CertiFFI.Card.OS.Standard.Call.callProj r.os (.running k stR)).pc = pc :=
    (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc _ el_stR).trans entryPC
  exact ⟨first,eq,fun pin => bad k (pin stR first eq)⟩

/-- The self-link at zero never reaches a different frame. At this
entry-aligned witness base its saved LR is not the marker. -/
theorem cleanFrame : FrameSafe (lbW Facts.entryOff) Facts.sealOff (userSide stR) := by
  obtain ⟨head,next,lr⟩ := frame_stR
  refine ⟨fun a => a = 0#64,head,?_,?_⟩
  · rintro _ b rfl hb
    exact Option.some.inj (hb.symm.trans next)
  · rintro _ rfl h
    exact (by decide : ¬ SealAt Facts.entryOff Facts.sealOff) (Option.some.inj (h.symm.trans lr))

/-- At one fixed singleton deployment and projection the guard and
component hold but the signer pin cannot hold, independently of which
kernel or layout is selected. The synthetic base wraps. No statement
about a real signer deployment follows. -/
theorem pinControl (seed : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : IsaWitness.Std.UserView.Abi.Image) (C : ChipMemConfig) :
    let r := {seed with base := lbW Facts.entryOff}
    let x := runN r.main stR [] ([],[])
    let D := signerD r [] (fun _ => []) F (· = x)
    let I := signerImage r img
    let P := ExcessSample.blank
    let pc := r.base + BitVec.ofNat 64 SignerImage.entryOff
    D.Executes x ∧ TrustLink r.os Rat D r.tidOf P r.main ∧ sealPos P (I.sealRet r.base) x = none ∧
    (∀ k ys ks, prevState x r.main ys 0 = some stR ∧
      (CertiFFI.Card.OS.Standard.Call.callProj r.os (.running k stR)).pc = pc ∧
      ¬ LaunchPin r.vvar r.vdso r.fa r.main pc (ImageAtLaunch r) x k ys ks) ∧
    ∀ K A, RunTrust Rat D r.tidOf r.main I r.base C P K A ∧
      ¬ RunTrustL Rat D r.tidOf r.main I r.base C P K A pc (ImageAtLaunch r) := by
  intro r x D I P pc
  obtain ⟨miss,link,good⟩ := emptyComponentAt r F img C stR
    ⟨launchRegs_stR,V1LaunchK.launchKFor_launchK _ _,resumeBase_stR,
      btype_stR,dit_stR,Or.inr ssbs_stR,rfl⟩ cleanFrame
  have bad := conflictPin r rfl
  refine ⟨rfl,link,miss,bad,fun K A => ⟨good K A,?_⟩⟩
  intro h
  obtain ⟨k,ys,ks,_,pin⟩ := h.preNone x rfl miss
  exact (bad k ys ks).2.2 pin

end
end CertiFFI.Programs.Signer.Runtime.SealCycle
end
