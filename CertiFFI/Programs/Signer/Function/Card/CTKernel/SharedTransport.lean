/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.BuilderTransport
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedEntry
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.WalkAccess

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry CertiFFI.Card.Walk
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem ram : DataMemoryBacked cs :=
  (maintained (bt := .ctKernel) (memoryOf .ctKernel) dataBacked).dataBacked

private theorem msgWritable (q : Nat) (h : msgBuffer.contains q) :
    WritablePage cs q := by
  have ok : el0Write? cs args.msg = some (pa args.msg,none) :=
    (views (bt := .ctKernel) (v := args.msg) (w := true) (x := false)
      (by decide +kernel) (by decide +kernel)).2.1
  apply Buffer.writable ok
  change 0x420020000 ≤ q ∧ q < 0x420020020 at h
  change q / 4096 = 0x420020000 / 4096
  omega

private theorem skWritable (q : Nat) (h : descriptor.key.contains q) :
    WritablePage cs q := by
  have ok : el0Write? cs args.sk = some (pa args.sk,none) :=
    (views (bt := .ctKernel) (v := args.sk) (w := true) (x := false)
      (by decide +kernel) (by decide +kernel)).2.1
  apply Buffer.writable ok
  change 0x420010000 ≤ q ∧ q < 0x420010020 at h
  change q / 4096 = 0x420010000 / 4096
  omega

variable (i : Fin 2)

theorem edit : HeapEdit cs (state i) :=
  descriptor.edit (keyBytes i) (Buffer.edit msgWritable) skWritable

theorem cfg : ∀ v, cfgAt (state i) v = cfgAt cs v :=
  descriptor.cfg (keyBytes i) rfl

theorem walk : Walks cs (state i) :=
  descriptor.walk (keyBytes i) (edit i) ram rfl

theorem accessOK {scope : VA → Prop} : EntryY.AccessOK scope k (state i) :=
  descriptor.accessOK (keyBytes i) (edit i) ram rfl (.refl cs) (walkAccess (bt := .ctKernel))

theorem dataBacked : DataMemoryBacked (state i) := by
  haveI := IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
  haveI := SveV1.stepSupplier
  have run := entryRun (bt := .ctKernel) (memoryOf .ctKernel)
  have ch : IsaWitness.Release.Export.Assumptions.ChipPremises (seeReset (stateOf .ctKernel)) := (chip (bt := .ctKernel) (memoryOf .ctKernel)).chip
  rw [resetState] at ch
  apply descriptor.dataBacked (keyBytes i) (edit i) ram rfl
  exact IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree (descriptor.agree (keyBytes i) (s := cs) (seed := seed) rfl)
    ⟨run.el0,run.aarch64,ch.noAArch32Above,ch.aa64el0⟩
    ⟨run.el0,run.aarch64,ch.noAArch32Above,ch.aa64el0⟩ ram.littleEndian

theorem translation {v : VA} {c : Cfg} (h : cfgAt cs v = some c) (a : Access) :
    translate c (memOf (state i)) a v = translate c (memOf cs) a v :=
  (edit i).translation ram h a

theorem readPA (v : VA) : el0ReadPA? (state i) v = el0ReadPA? cs v :=
  Descriptor.readPA ram (edit i) (cfg i) v

theorem write (v : VA) : el0Write? (state i) v = el0Write? cs v :=
  Descriptor.write ram (edit i) (cfg i) v

theorem fetchPA (v : VA) : el0FetchPA? (state i) v = el0FetchPA? cs v :=
  Descriptor.fetchPA ram (edit i) (cfg i) v

theorem outside {p : Nat} (hk : ¬ descriptor.key.contains p) (hm : ¬ msgBuffer.contains p) :
    (state i).mem.get? p = cs.mem.get? p :=
  (descriptor.outside seed (keyBytes i) hk).trans (Buffer.outside hm)

theorem msgRead (j : Fin 32) :
    (state i).mem.get? (pa args.msg + j.val) = some (0#8) := by
  have hk : ¬ descriptor.key.contains (pa args.msg + j.val) := by
    change ¬ (0x420010000 ≤ 0x420020000 + j.val ∧ 0x420020000 + j.val < 0x420010020)
    omega
  have hm : msgBuffer.contains (pa args.msg + j.val) := by
    change 0x420020000 ≤ 0x420020000 + j.val ∧ 0x420020000 + j.val < 0x420020020
    omega
  rw [state,descriptor.outside seed (keyBytes i) hk,seed,Buffer.inside hm]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
