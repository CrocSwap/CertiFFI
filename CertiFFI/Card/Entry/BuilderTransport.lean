/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Builder
public import CertiFFI.Card.Walk.Cursor
public import OSWitness.Standard.V1EntryY

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Descriptor
open IsaWitness.ModelIface.Model IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Walk CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

variable (d : Descriptor) {s seed : State} (bytes : Nat → BitVec 8)

/-- The seed may already include public data edits. Both buffers are
certified against the same source translation. -/
theorem edit (pre : HeapEdit s seed) (w : ∀ q, d.key.contains q → WritablePage s q) :
    HeapEdit s (d.build seed bytes) := by
  refine ⟨pre.tags,fun q diff => ?_⟩
  by_cases h : d.key.contains q
  · exact ⟨by rw [build,Buffer.inside h]; rfl,w q h⟩
  · rw [outside d seed bytes h] at diff ⊢
    exact pre.changed q diff

theorem agree (r : seed.regs = s.regs) :
    Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs (d.build seed bytes).regs := by
  rw [← r,regs]
  have hok : ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs,
      (match l with
        | .gpr _ | .field .SP_EL0 | .field ._PC | .z _ | .vlow _ | .p _
        | .pstate .DIT | .pstate .SSBS | .pstate .BTYPE => false
        | _ => true) = true := by decide +kernel
  intro l hl
  have h := hok l hl
  cases l with
  | gpr _ | z _ | vlow _ | p _ => contradiction
  | field f | pstate f => cases f <;> first | contradiction | rfl
  | nzcv => rfl
  | bBitVec_32 k | bVector_BitVec_32_16 k | bVector_BitVec_32_4 k | bVector_BitVec_64_32 k
  | bBitVec_64 k | bVector_BitVec_64_16 k | bVector_BitVec_64_4 k | bVector_BitVec_32_31 k
  | bBool k | bInt k | bBitVec_1 k | bBitVec_56 k | bBitVec_16 k | bBitVec_4 k
  | bBitVec_128 k | bVector_Bool_32 k | bVector_BitVec_64_64 k | bOption_InterruptID k
  | bBitVec_8 k | bBitVec_2 k | bVector_BitVec_64_7 k | bSignal k =>
    dsimp [Loc.copy,init]; simp [LocAlg.regmap_set_self]

theorem cfg (r : seed.regs = s.regs) :
    ∀ v, cfgAt (d.build seed bytes) v = cfgAt s v :=
  IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree (d.agree bytes r)

variable (e : HeapEdit s (d.build seed bytes)) (ram : DataMemoryBacked s) (r : seed.regs = s.regs)
include e ram in
theorem translation {v : BitVec 64} {c : Cfg} (h : cfgAt s v = some c) (a : Access) :
    translate c (memOf (d.build seed bytes)) a v = translate c (memOf s) a v :=
  e.translation ram h a

include e ram r
theorem walk : Walks s (d.build seed bytes) :=
  .snoc (.refl s) ⟨e.taken ram,d.cfg bytes r⟩

/-- Instantiate the platform's access invariant along a prefix to the
source followed by the builder's single translation-preserving hop. -/
theorem accessOK {boot : State} {F : BitVec 64 → Prop} {k : OSWitness.Linux.LinuxK}
    (front : Walks boot s)
    (access : ∀ {u}, Walks boot u → OSWitness.Standard.EntryY.AccessOK F k u) :
    OSWitness.Standard.EntryY.AccessOK F k (d.build seed bytes) :=
  access (front.trans (d.walk bytes e ram r))

theorem dataBacked
    (little : ∀ k : ArmFull.AccessType, runVal (ArmFull.Functions.BigEndian k)
      (d.build seed bytes) = some false) : DataMemoryBacked (d.build seed bytes) :=
  IsaWitness.Release.Export.S3RebuildMem.dataBacked_of_taken ram (d.cfg bytes r) (e.taken ram) little

omit e r
section
variable {t : State} (ed : HeapEdit s t) (cfgEq : ∀ v, cfgAt t v = cfgAt s v)
include ed ram cfgEq
theorem readPA (v : BitVec 64) :
    el0ReadPA? t v = el0ReadPA? s v := by
  unfold el0ReadPA?
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp (ram.cfg v)
  simp only [cfgEq,h,Option.bind_eq_bind,Option.bind_some,ed.translation ram h]

theorem write (v : BitVec 64) :
    el0Write? t v = el0Write? s v := by
  unfold el0Write?
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp (ram.cfg v)
  simp only [cfgEq,h,Option.bind_eq_bind,Option.bind_some,ed.translation ram h]

theorem fetchPA (v : BitVec 64) :
    el0FetchPA? t v = el0FetchPA? s v := by
  unfold el0FetchPA?
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp (ram.cfg v)
  simp only [cfgEq,h,Option.bind_eq_bind,Option.bind_some,ed.translation ram h]

end
end CertiFFI.Card.Entry.Descriptor
end
