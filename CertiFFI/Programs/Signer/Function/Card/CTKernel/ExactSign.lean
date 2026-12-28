/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ExactTransfer
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ExactEnvelope
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ExactEntry
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedCandidate

/-! The exact signing claim. The uninterrupted run has the exact result by the source contracts; `CtSignExactResult.of_result`
joins it with `ctSignPageAddress`, which covers the interrupted runs. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.CTKernel
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage} {F : ArmFull.Feature → Bool}
  {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s t : State} {E : Env}

/-- A user path keeps the exception level. As the private `pathEL` of EntryRun. -/
private theorem pathLevel {main : Nat} {l : LinuxK} {xs ks os}
    (p : PathOf (user main) k s xs ks os l t) (hs : s.regs.PSTATE.EL = 0#2) : t.regs.PSTATE.EL = 0#2 := by
  induction p with
  | nil => exact hs
  | cons _ e _ ih => exact ih e.2.2.2.2.2.2.2

/-- A byte of the user view is the byte in memory. As the private `logicalByte` of EntryProof. -/
private theorem loadedByte {v : VA} {b : BitVec 8} {u : SysSnap}
    (snap : atSysSnap s u t) (low : v.toNat < 2^48) (read : u.V v = some b) :
    r.os.space.content k (userSide t) v = some b := by
  have h := snap.1.2.2.2.2 v (show v.toNat < 2^55 by omega)
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,read] at h
  change (Translate.el0ReadByte? t v <|> r.os.space.stored k v) = some b
  rw [h]
  rfl

/-- **From a source run to `progress`.** Any uninterrupted `Run` to the caller's return address gives the exact half.
`Run.path` gives the path, `Within` says that no earlier step stands at `E.ret`. -/
private theorem exactProgress_of_run {es : EcdsaSpec} {ctx : Bytes 200} {n : Nat} {u : SysSnap} {ret : BitVec 64} {out : Bytes 65}
    (uniq : PayloadUnique es) (x : CtSignX L a img F sk msg nd r k s) (home : E.ret = a.ret)
    (run : Run E n s t) (stop : t.regs._PC = a.ret) (snap : atSysSnap s u t)
    (fate : Fate es ⟨ctx,sk,msg,nd⟩ ret out) (x0 : u.g[0] = ret) (bytes : SHA.Buffer u.V a.sig65 out) :
    CertiFFI.Card.Interrupt.Entry.progress r.main n a.ret (fun _ _ => True) (CtSignExact r a es ⟨ctx,sk,msg,nd⟩ k) k s := by
  obtain ⟨xs,ks,os,path,len,each⟩ := run.path r.main k
  obtain ⟨one,same⟩ := fate.exact uniq
  have value : t.regs.gpr[0] = ret := by rw [snap.1.2.1]; exact x0
  refine ⟨xs,ks,os,t,path,Nat.le_of_eq len,⟨pathLevel (main := r.main) path x.env.level,stop⟩,
    fun st h early => (each st h).1 (early.2.trans home.symm),⟨by rw [value]; exact one,?_⟩,?_⟩
  · intro j b w i
    obtain rfl := same j b w
    rw [cardByte]
    exact loadedByte snap (x.system.disjoint.low_half _ (.inr (.inr (.inr (.inr ⟨i.val,i.isLt,rfl⟩))))) (bytes i)
  · exact fun _ _ _ _ v _ _ => ⟨v,trivial,rfl⟩

section
variable [Load]
variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}

/-- The exact half at the linked image, for every `Load`. Source contracts only. -/
private theorem exactLoaded (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s) (core : OnCore s)
    (acc : EntryY.AccessOK (ctFullScope Load.layout a) k s) :
    ∃ n, CertiFFI.Card.Interrupt.Entry.progress r.main n a.ret (fun _ _ => True)
      (CtSignExact r a (Secp.spec hp cl ha hs) ⟨ctx,sk,msg,nd⟩ k) k s := by
  let c := entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd
  have inner := (Linked.entryE1 hs ctx x core acc).1
  have pr := witnessPlacement.program (c := c) x.system.disjoint inner
  have start : Envelope.Start (imageEnv Load.layout a witnessImage) c := x.start core.facts acc rfl
  have uniq := Secp.payloadUnique hp cl ha hs
  have range : Secp.secretValid sk = true ↔ 0 < Drbg.decode sk ∧ Drbg.decode sk < Secp.n := decide_eq_true_iff
  obtain ⟨ret,out,fate,loop⟩ := Inner.contractAt (c := c.inner (envBase Load.layout)) uniq inner (Envelope.innerStart (envBase Load.layout) start)
    (Envelope.permissions (envBase Load.layout) start) range
    (Inner.A.entryBodies hf hs ctx x) (Inner.A.entryCompletes hf hs ctx x core acc)
  have atPC := x.atEntry core.facts (witnessPlacement.text (a := a)) x.system.btype x.system.os.dataBacked
  have pc : Load.layout.textBase + BitVec.ofNat 64 Load.layout.envOff =
      Gen.CtEcdsaSignEnvelopeBlocks.pcAt (envBase Load.layout) 0 := by
    simp [Gen.CtEcdsaSignEnvelopeBlocks.pcAt,envPlace]
  rw [pc] at atPC
  have low : s.regs.gpr[30].toNat < 2^55 := by rw [x.user.link]; exact a.ret_low
  obtain ⟨n,t,run,stop,u,x0,bytes,snap⟩ := Envelope.runAt pr start loop low s atPC (entrySnap_at s)
  refine ⟨n,exactProgress_of_run (E := imageEnv Load.layout a witnessImage) uniq x rfl run (stop.trans x.user.link) snap fate x0 ?_⟩
  rw [← x.user.x0]
  exact bytes

end

section
open CertiFFI.Card.Walk.FirstReturn CertiFFI.Card.Interrupt
open ArmFull ArmFull.Functions OSWitness.Deploy
open IsaWitness.Std.Translate IsaWitness.Std.MemModel CertiFFI.Card.Contract

/-- **The exact signing claim**, for every load address that is a multiple of 4096. One half is `ctSignPageAddress`,
unchanged; the exact half is `exactLoaded`. Its type is the body of `CtSignPageAddressExactStatement` (KernelExact.lean),
word for word except `hf` for `_hf`; `ctSignPageAddressExact_statement` below checks that in Lean. -/
theorem ctSignPageAddressExact (hp : Secp.CoprimeP) (hf : Secp.FermatP) (cl : Secp.Closed hp)
    (ha : Secp.Assoc hp) (hs : Secp.VerifyKeySound hp cl ha)
    (page : Nat)
    (r : LaunchRecord) (regs : KernelInputs.Registers) (F : ArmFull.Feature → Bool)
    (ctx : Fin 200 → UInt8) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8))
    (k : LinuxK) (s : State) :
    CtSignExactContract Replay.limit r
      (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
      (KernelInputs.args regs)
      KernelImage.image F (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee
        (Nonce.indexedAt (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
          (KernelInputs.args regs) KernelImage.image r))
      (Sha.buffer 200 ctx) (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) k s := by
  intro enter acc
  have today := ctSignPageAddress hp hf cl ha hs page r regs F ctx sk msg nd k s enter acc
  obtain ⟨x,core⟩ := enter
  obtain ⟨load,same⟩ := KernelImage.loadAt x.system.disjoint
  rw [same] at x acc
  obtain ⟨_,e⟩ := exactLoaded hf hs (Sha.buffer 200 ctx) (KernelImage.entry.mp x) core acc
  exact .of_result today e

/-- The claim proves exactly the statement that was approved (KernelExact.lean, `CtSignPageAddressExactStatement`). -/
theorem ctSignPageAddressExact_statement : CtSignPageAddressExactStatement := ctSignPageAddressExact

end

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
