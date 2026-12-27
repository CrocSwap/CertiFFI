/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryReplay
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCursor

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open KitMem
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}

open IsaWitness.Release.Export.CodeFetchView (codeWord)

def imageWord (img : CtKernelImage) (i : Nat) :=
  codeWord (img.codeByte i) (img.codeByte (i+1)) (img.codeByte (i+2)) (img.codeByte (i+3))

/-- The byte at each offset is taken from the loaded image, including BL
relocations. The cursor requires a static certificate only for executable sites. -/
def imageEnv (L : CtKernelLayout) (a : CtSignArgs) (img : CtKernelImage) : Env where
  code pc w := LineCert.WordStatic w ∧
    ∃ i, i + 4 ≤ L.textLen ∧ i % 4 = 0 ∧ pc = L.textBase + BitVec.ofNat 64 i ∧ imageWord img i = w
  region pc := ∀ i < 4, ctCodeScope L (pc + BitVec.ofNat 64 i)
  writes := ctWriteScope a
  ret := a.ret

theorem imageEnv_text (first : LineCert.WordStatic (imageWord img L.envOff)) :
    EntryText L img (imageEnv L a img) :=
  ⟨⟨_,first,L.envOff,L.env_in,L.env_align,rfl,rfl⟩,fun _ _ h => h⟩

theorem imageEnv_safe (dis : CtSignDisjoint L a) : (imageEnv L a img).Safe := by
  have region : ∀ pc w, (imageEnv L a img).code pc w → ∀ j < 4,
      ctCodeScope L (pc + BitVec.ofNat 64 j) := by
    rintro _ _ ⟨_,i,fit,_,rfl,_⟩ j hj
    exact ⟨i + j,by omega,by rw [BitVec.add_assoc,← BitVec.ofNat_add]⟩
  have atSite : ∀ pc w, (imageEnv L a img).code pc w → ctCodeScope L pc :=
    fun pc w h => by simpa using region pc w h 0 (by decide)
  refine ⟨region,?_,?_,fun pc w h j hj => dis.codeClear (region pc w h j hj)⟩
  · intro pc w h eq
    change pc = a.ret at eq
    exact dis.ret_out (eq ▸ atSite pc w h)
  · intro pc w h
    have := dis.low_half pc (.inl (atSite pc w h))
    omega

theorem imageEnv_det (dis : CtSignDisjoint L a) : CodeDet (imageEnv L a img).code := by
  have len : L.textLen ≤ 2^64 := by
    apply Nat.le_of_not_gt
    intro h
    have base := dis.low_half L.textBase (.inl ⟨0,by omega,by simp⟩)
    let j := 2^48 - L.textBase.toNat
    have bad := dis.low_half _ (.inl ⟨j,by unfold j; omega,rfl⟩)
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at bad
    unfold j at bad
    omega
  rintro _ _ _ ⟨_,i,hi,_,rfl,rfl⟩ ⟨_,j,hj,_,eq,rfl⟩
  have eq' : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
  have e := congrArg BitVec.toNat eq'
  simp only [BitVec.toNat_ofNat] at e
  rw [show i = j by omega]

/-- Placement and byte correspondence for one generated symbol. Offset
and count are in bytes and words respectively. -/
structure ImageSymbol (L : CtKernelLayout) (img : CtKernelImage)
    (off count : Nat) (words : Nat → BitVec 32) : Prop where
  aligned : off % 4 = 0
  fits : off + 4 * count ≤ L.textLen
  wordsAt : ∀ i < count, imageWord img (off + 4 * i) = words i
  static : ∀ i < count, LineCert.WordStatic (words i)

variable {off count : Nat} {words : Nat → BitVec 32} {base entry : VA}

theorem ImageSymbol.code (h : ImageSymbol L img off count words)
    (place : base + entry = L.textBase + BitVec.ofNat 64 off) (i : Nat) (hi : i < count) :
    (imageEnv L a img).code (base + entry + BitVec.ofNat 64 (4 * i)) (words i) := by
  have := h.aligned
  have := h.fits
  refine ⟨h.static i hi, off + 4 * i, by omega, by omega, ?_, h.wordsAt i hi⟩
  rw [place,BitVec.add_assoc,← BitVec.ofNat_add]

theorem ImageSymbol.low (h : ImageSymbol L img off count words)
    (dis : CtSignDisjoint L a) (place : base + entry = L.textBase + BitVec.ofNat 64 off)
    (i : Nat) (hi : i < count) : (base + entry + BitVec.ofNat 64 (4 * i)).toNat < 2^55 := by
  have lo := (imageEnv_safe (img := img) dis).low _ _ (h.code place i hi)
  omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
