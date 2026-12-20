/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Reject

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

open IsaWitness.Release.Export.CodeFetchView (codeWord)
open CertiFFI.Programs.Signer.Function.Card.IsCanonical

theorem assemble (w : BitVec 32) :
    codeWord (w.extractLsb' 0 8) (w.extractLsb' 8 8) (w.extractLsb' 16 8) (w.extractLsb' 24 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++
    w.extractLsb' 0 8).getLsbD i = _
  simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  split
  · simp_all
  · split
    · simp [show i-8 < 8 by omega,show 8+(i-8) = i by omega]
    · split
      · simp [show i-8-8 < 8 by omega,show 16+(i-8-8) = i by omega]
      · simp [show i-8-8-8 < 8 by omega,show 24+(i-8-8-8) = i by omega]

theorem fetchFromImage {s : State} {base : VA} {n : Nat} {words : Nat → BitVec 32}
    (text : Step.CodeImg (seeReset s) base n
      (fun i => (words (i / 4)).extractLsb' (8 * (i % 4)) 8))
    (align : base.toNat % 4 = 0) (_low : base.toNat + n ≤ 2^55)
    (j : Nat) (bound : 4*j+4 ≤ n) (st : LineCert.WordStatic (words j)) :
    FetchAt s (base + BitVec.ofNat 64 (4*j)) (words j) := by
  refine ⟨?_,st,fun i => (words j).extractLsb' (8 * i) 8,?_,assemble _⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have h := text (4 * j + i) (by omega)
    dsimp only at h
    rw [show (4 * j + i) / 4 = j by omega,show (4 * j + i) % 4 = i by omega] at h
    exact h

/-- A text descriptor includes the caller words and precisely the
additional sites the caller needs to fetch across its direct calls. -/
def context {s : State} {base : VA} {e : IscE Scalar}
    (entry : iscEntry iscLimbs base e (userSide s)) (main : Nat) (k : LinuxK)
    (calls : Text)
    (low : ∀ q b, calls q b → ∀ i < 4, (q + BitVec.ofNat 64 i).getLsbD 55 = false) :
    Context where
  main := main
  k := k
  base := base
  ret := e.ret
  code := fun q b => (∃ j < 57, LineCert.WordStatic (word j) ∧
    q = base + BitVec.ofNat 64 (4*j) ∧ b = word j) ∨ calls q b
  low := entry.1.boundBase
  out := entry.1.retOut
  sites := fun j hj st => .inl ⟨j,hj,st,rfl,rfl⟩
  textLow := by
    rintro q b (⟨j,hj,_,rfl,rfl⟩ | call) i hi
    · have bound := entry.1.boundBase
      apply lowBit
      rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    · exact low q b call i hi

theorem textAt {s : State} {base : VA} {e : IscE Scalar}
    (entry : iscEntry iscLimbs base e (userSide s)) (main : Nat) (k : LinuxK)
    (calls : Text)
    (low : ∀ q b, calls q b → ∀ i < 4, (q + BitVec.ofNat 64 i).getLsbD 55 = false)
    (more : ∀ q b, calls q b → FetchAt s q b)
    (text : Step.CodeImg (seeReset s) base 228 img) :
    TextAt (context entry main k calls low) s := by
  constructor
  rintro q b (⟨j,hj,st,rfl,rfl⟩ | call)
  · exact fetchFromImage (words := word) text entry.1.align entry.1.boundBase j (by omega) st
  · exact more q b call

/-- No allocator, comparator or release premise is needed on the high-limb
branch. The only code image consumed is the caller's own 228 bytes. -/
theorem fast {s : State} {r : LaunchRecord} {e : IscE Scalar} {k : LinuxK}
    (entry : iscEntry iscLimbs (r.base + isCanonicalOff) e (userSide s))
    (sys : EntryS (r.base + isCanonicalOff) e.pa s)
    (text : Step.CodeImg (seeReset s) (r.base + isCanonicalOff) 228 img)
    (quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (ls : featureAt (seeReset s).regs .FEAT_LS64 = false)
    (reject : passes (args e.a r.base s) = false) (W : List RunStep → VA → Prop) :
    progress r.main 15 e.ret W (fun t => t.regs.gpr[0].setWidth 8 = iscRes e.a ∧
      CertiFFI.Card.CardFrame r.os.space (iscFv r e.pa e.sp0) (fun _ => False) iscDepth
        k (userSide s) k (userSide t)) k s :=
  rejectProgress (e := e) (s := s) (C := context entry r.main k (fun _ _ => False) (fun _ _ h => h.elim)) r entry sys
    (textAt entry r.main k (fun _ _ => False) (fun _ _ h => h.elim) (fun _ _ h => h.elim) text)
    quiet ls rfl reject W

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
