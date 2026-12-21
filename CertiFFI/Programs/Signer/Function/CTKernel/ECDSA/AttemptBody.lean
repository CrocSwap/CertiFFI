/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptValid
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyKey

/-! Supply the attempt half of Bodies and compose it with the verifier. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open EC FE CertiFFI.Math.WeierstrassJac
open V (Curve TableView Effect Affine encoded transfer)

variable {d k m : Octets} {i n : Nat} {a : GeVal}

open EC.Secp256k1Table

variable (hp : Secp.CoprimeP) (cl : Secp.Closed hp) (ha : Secp.Assoc hp)
  (hs : Secp.VerifyKeySound hp cl ha)
variable {b fe : BitVec 64} {c : Call} {nonce : Bytes 32}

theorem generatorView (tab : V.GeneratorTable c b) (args : AttemptArgs c nonce v) :
    TableView c.s₀ v (tableAddress b) := by
  refine ⟨tab.data,?_,fun q hq => (args.frame q (tab.sep q hq)).trans (tab.bytes q hq)⟩
  intro q hq
  rw [args.sp]
  exact outsideBeyond (tab.sep q hq)

theorem post (args : AttemptArgs c nonce v) (es : c.es = Secp.spec hp cl ha hs)
    (h : Result c.s₀ v (input c.a.sk) (input nonce) (input c.a.msg)
      (Secp.embed (smul (Secp.M hp cl ha) (scFromBytes (input nonce)).1.val Secp.G)) u) :
    AttemptPost c.es c.a nonce v u := by
  obtain ⟨rest,a,t,ca,pt,live,mem⟩ := h
  refine ⟨rest,?_,response t (input c.a.sk) (input nonce) (input c.a.msg) a,?_,
    valid hp cl ha hs es ca pt live⟩
  · intro q out dst
    rw [mem]
    exact external live.frame _ _ _ q out dst
  · rw [mem]
    exact written live.frame args.dstSep _ _ _ _

def Attempted (E : Env) (base : BitVec 64) (c : Call) : Prop :=
  ∀ nonce v, AttemptArgs c nonce v → AttemptAccess E c.s₀ v →
    Contract E (start base) (finish base) (atSnap c.s₀ v)
      (holds c.s₀ (BeforeRet v (AttemptPost c.es c.a nonce v)))

theorem attempt (mach : @Machine E base sc b fe (fpFieldLaw hp))
    (tab : V.GeneratorTable c b) (es : c.es = Secp.spec hp cl ha hs) :
    Attempted E base c := by
  letI := fpFieldLaw hp
  intro nonce v args access
  have run := attemptRun mach (V.secpCurve hp cl ha) access args (generatorView tab args)
  simp only [V.secpCurve] at run
  unfold start finish
  refine Contract.conseq (fun _ h => h) run ?_
  rintro z ⟨u,⟨lr,res⟩,hz⟩
  exact ⟨u,⟨lr,post hp cl ha hs args es res⟩,hz⟩

theorem bodies (mach : @Machine E base sc b fe (fpFieldLaw hp))
    (tab : V.GeneratorTable c b) (es : c.es = Secp.spec hp cl ha hs)
    (verify : V.Verified E base c) : Bodies E base c :=
  ⟨attempt hp cl ha hs mach tab es,verify⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
