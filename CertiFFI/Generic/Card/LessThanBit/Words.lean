module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import IsaWitness.Release.Export.S3Rebuild

/-! **Static next-word facts of every body word after the first** (indices 1..34), at
`fullInventory`: the classified form, the word exclusions, `WordOK357S`, and the retry forms. -/

@[expose] public section
namespace CertiFFI.Generic.Card.LessThanBit.Words
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.ModelIface.Model IsaWitness.Std.Release

theorem static_of (w : BitVec 32)
    (hc : (match classifyForm w with
      | some k => (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome | none => false) = true)
    (hl : LdxpOverlap128Word w = false) (hi : ImpDefSysWord w = false) (he : EsbWord w = false)
    (h3 : ImpDefSysWord w = false ∧ LdxpOverlap128Word w = false ∧ SysTagZeroWord w = false)
    (h31 : (w &&& 0xfff00000#32 == 0xd5300000#32) = false)
    (h32 : (w &&& 0xfff00000#32 == 0xd5100000#32) = false)
    (hr : (classifyForm w).all (fun f0 => (classifyFormAbove f0.seeIndex w).all
      fun f => (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome) = true) :
    (∃ k, classifyForm w = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word w = false ∧ ImpDefSysWord w = false ∧ EsbWord w = false ∧
    WordOK357S w ∧ (∀ f0 f, classifyForm w = some f0 →
      classifyFormAbove f0.seeIndex w = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) := by
  refine ⟨?_, hl, hi, he, ⟨h3, fun e => by rw [e] at h31; simp at h31,
    fun e => by rw [e] at h32; simp at h32⟩, ?_⟩
  · revert hc; cases classifyForm w with
    | none => intro h; cases h
    | some k => intro h; exact ⟨k, rfl, h⟩
  · intro f0 f h0 h1; rw [h0] at hr; simp only [Option.all_some, h1] at hr; exact hr


theorem static_0x8a0b014b :
    (∃ k, classifyForm 0x8a0b014b#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8a0b014b#32 = false ∧ ImpDefSysWord 0x8a0b014b#32 = false ∧ EsbWord 0x8a0b014b#32 = false ∧
    WordOK357S 0x8a0b014b#32 ∧ (∀ f0 f, classifyForm 0x8a0b014b#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8a0b014b#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0x8a0c01a9 :
    (∃ k, classifyForm 0x8a0c01a9#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8a0c01a9#32 = false ∧ ImpDefSysWord 0x8a0c01a9#32 = false ∧ EsbWord 0x8a0c01a9#32 = false ∧
    WordOK357S 0x8a0c01a9#32 ∧ (∀ f0 f, classifyForm 0x8a0c01a9#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8a0c01a9#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0x8a0d012b :
    (∃ k, classifyForm 0x8a0d012b#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8a0d012b#32 = false ∧ ImpDefSysWord 0x8a0d012b#32 = false ∧ EsbWord 0x8a0d012b#32 = false ∧
    WordOK357S 0x8a0d012b#32 ∧ (∀ f0 f, classifyForm 0x8a0d012b#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8a0d012b#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0x8a290108 :
    (∃ k, classifyForm 0x8a290108#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8a290108#32 = false ∧ ImpDefSysWord 0x8a290108#32 = false ∧ EsbWord 0x8a290108#32 = false ∧
    WordOK357S 0x8a290108#32 ∧ (∀ f0 f, classifyForm 0x8a290108#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8a290108#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0x8a2a0108 :
    (∃ k, classifyForm 0x8a2a0108#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8a2a0108#32 = false ∧ ImpDefSysWord 0x8a2a0108#32 = false ∧ EsbWord 0x8a2a0108#32 = false ∧
    WordOK357S 0x8a2a0108#32 ∧ (∀ f0 f, classifyForm 0x8a2a0108#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8a2a0108#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0x8a2a016a :
    (∃ k, classifyForm 0x8a2a016a#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8a2a016a#32 = false ∧ ImpDefSysWord 0x8a2a016a#32 = false ∧ EsbWord 0x8a2a016a#32 = false ∧
    WordOK357S 0x8a2a016a#32 ∧ (∀ f0 f, classifyForm 0x8a2a016a#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8a2a016a#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0x8a2d018c :
    (∃ k, classifyForm 0x8a2d018c#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8a2d018c#32 = false ∧ ImpDefSysWord 0x8a2d018c#32 = false ∧ EsbWord 0x8a2d018c#32 = false ∧
    WordOK357S 0x8a2d018c#32 ∧ (∀ f0 f, classifyForm 0x8a2d018c#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8a2d018c#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0x8a2e0129 :
    (∃ k, classifyForm 0x8a2e0129#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8a2e0129#32 = false ∧ ImpDefSysWord 0x8a2e0129#32 = false ∧ EsbWord 0x8a2e0129#32 = false ∧
    WordOK357S 0x8a2e0129#32 ∧ (∀ f0 f, classifyForm 0x8a2e0129#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8a2e0129#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0x8b88fd28 :
    (∃ k, classifyForm 0x8b88fd28#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8b88fd28#32 = false ∧ ImpDefSysWord 0x8b88fd28#32 = false ∧ EsbWord 0x8b88fd28#32 = false ∧
    WordOK357S 0x8b88fd28#32 ∧ (∀ f0 f, classifyForm 0x8b88fd28#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8b88fd28#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0x8b88fd48 :
    (∃ k, classifyForm 0x8b88fd48#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0x8b88fd48#32 = false ∧ ImpDefSysWord 0x8b88fd48#32 = false ∧ EsbWord 0x8b88fd48#32 = false ∧
    WordOK357S 0x8b88fd48#32 ∧ (∀ f0 f, classifyForm 0x8b88fd48#32 = some f0 →
      classifyFormAbove f0.seeIndex 0x8b88fd48#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xa940a809 :
    (∃ k, classifyForm 0xa940a809#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xa940a809#32 = false ∧ ImpDefSysWord 0xa940a809#32 = false ∧ EsbWord 0xa940a809#32 = false ∧
    WordOK357S 0xa940a809#32 ∧ (∀ f0 f, classifyForm 0xa940a809#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xa940a809#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xa940ac28 :
    (∃ k, classifyForm 0xa940ac28#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xa940ac28#32 = false ∧ ImpDefSysWord 0xa940ac28#32 = false ∧ EsbWord 0xa940ac28#32 = false ∧
    WordOK357S 0xa940ac28#32 ∧ (∀ f0 f, classifyForm 0xa940ac28#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xa940ac28#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xa941a42c :
    (∃ k, classifyForm 0xa941a42c#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xa941a42c#32 = false ∧ ImpDefSysWord 0xa941a42c#32 = false ∧ EsbWord 0xa941a42c#32 = false ∧
    WordOK357S 0xa941a42c#32 ∧ (∀ f0 f, classifyForm 0xa941a42c#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xa941a42c#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xa941b80d :
    (∃ k, classifyForm 0xa941b80d#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xa941b80d#32 = false ∧ ImpDefSysWord 0xa941b80d#32 = false ∧ EsbWord 0xa941b80d#32 = false ∧
    WordOK357S 0xa941b80d#32 ∧ (∀ f0 f, classifyForm 0xa941b80d#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xa941b80d#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa080128 :
    (∃ k, classifyForm 0xaa080128#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa080128#32 = false ∧ ImpDefSysWord 0xaa080128#32 = false ∧ EsbWord 0xaa080128#32 = false ∧
    WordOK357S 0xaa080128#32 ∧ (∀ f0 f, classifyForm 0xaa080128#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa080128#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa080148 :
    (∃ k, classifyForm 0xaa080148#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa080148#32 = false ∧ ImpDefSysWord 0xaa080148#32 = false ∧ EsbWord 0xaa080148#32 = false ∧
    WordOK357S 0xaa080148#32 ∧ (∀ f0 f, classifyForm 0xaa080148#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa080148#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa080168 :
    (∃ k, classifyForm 0xaa080168#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa080168#32 = false ∧ ImpDefSysWord 0xaa080168#32 = false ∧ EsbWord 0xaa080168#32 = false ∧
    WordOK357S 0xaa080168#32 ∧ (∀ f0 f, classifyForm 0xaa080168#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa080168#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa090169 :
    (∃ k, classifyForm 0xaa090169#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa090169#32 = false ∧ ImpDefSysWord 0xaa090169#32 = false ∧ EsbWord 0xaa090169#32 = false ∧
    WordOK357S 0xaa090169#32 ∧ (∀ f0 f, classifyForm 0xaa090169#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa090169#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa0a016a :
    (∃ k, classifyForm 0xaa0a016a#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa0a016a#32 = false ∧ ImpDefSysWord 0xaa0a016a#32 = false ∧ EsbWord 0xaa0a016a#32 = false ∧
    WordOK357S 0xaa0a016a#32 ∧ (∀ f0 f, classifyForm 0xaa0a016a#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa0a016a#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa0c016b :
    (∃ k, classifyForm 0xaa0c016b#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa0c016b#32 = false ∧ ImpDefSysWord 0xaa0c016b#32 = false ∧ EsbWord 0xaa0c016b#32 = false ∧
    WordOK357S 0xaa0c016b#32 ∧ (∀ f0 f, classifyForm 0xaa0c016b#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa0c016b#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa29010c :
    (∃ k, classifyForm 0xaa29010c#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa29010c#32 = false ∧ ImpDefSysWord 0xaa29010c#32 = false ∧ EsbWord 0xaa29010c#32 = false ∧
    WordOK357S 0xaa29010c#32 ∧ (∀ f0 f, classifyForm 0xaa29010c#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa29010c#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa2a016d :
    (∃ k, classifyForm 0xaa2a016d#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa2a016d#32 = false ∧ ImpDefSysWord 0xaa2a016d#32 = false ∧ EsbWord 0xaa2a016d#32 = false ∧
    WordOK357S 0xaa2a016d#32 ∧ (∀ f0 f, classifyForm 0xaa2a016d#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa2a016d#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa2d018b :
    (∃ k, classifyForm 0xaa2d018b#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa2d018b#32 = false ∧ ImpDefSysWord 0xaa2d018b#32 = false ∧ EsbWord 0xaa2d018b#32 = false ∧
    WordOK357S 0xaa2d018b#32 ∧ (∀ f0 f, classifyForm 0xaa2d018b#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa2d018b#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xaa2e012b :
    (∃ k, classifyForm 0xaa2e012b#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xaa2e012b#32 = false ∧ ImpDefSysWord 0xaa2e012b#32 = false ∧ EsbWord 0xaa2e012b#32 = false ∧
    WordOK357S 0xaa2e012b#32 ∧ (∀ f0 f, classifyForm 0xaa2e012b#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xaa2e012b#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xcb08012d :
    (∃ k, classifyForm 0xcb08012d#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xcb08012d#32 = false ∧ ImpDefSysWord 0xcb08012d#32 = false ∧ EsbWord 0xcb08012d#32 = false ∧
    WordOK357S 0xcb08012d#32 ∧ (∀ f0 f, classifyForm 0xcb08012d#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xcb08012d#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xcb0901ca :
    (∃ k, classifyForm 0xcb0901ca#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xcb0901ca#32 = false ∧ ImpDefSysWord 0xcb0901ca#32 = false ∧ EsbWord 0xcb0901ca#32 = false ∧
    WordOK357S 0xcb0901ca#32 ∧ (∀ f0 f, classifyForm 0xcb0901ca#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xcb0901ca#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xcb0b0149 :
    (∃ k, classifyForm 0xcb0b0149#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xcb0b0149#32 = false ∧ ImpDefSysWord 0xcb0b0149#32 = false ∧ EsbWord 0xcb0b0149#32 = false ∧
    WordOK357S 0xcb0b0149#32 ∧ (∀ f0 f, classifyForm 0xcb0b0149#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xcb0b0149#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xcb0c01aa :
    (∃ k, classifyForm 0xcb0c01aa#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xcb0c01aa#32 = false ∧ ImpDefSysWord 0xcb0c01aa#32 = false ∧ EsbWord 0xcb0c01aa#32 = false ∧
    WordOK357S 0xcb0c01aa#32 ∧ (∀ f0 f, classifyForm 0xcb0c01aa#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xcb0c01aa#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xd37ffd00 :
    (∃ k, classifyForm 0xd37ffd00#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xd37ffd00#32 = false ∧ ImpDefSysWord 0xd37ffd00#32 = false ∧ EsbWord 0xd37ffd00#32 = false ∧
    WordOK357S 0xd37ffd00#32 ∧ (∀ f0 f, classifyForm 0xd37ffd00#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xd37ffd00#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem static_0xd65f03c0 :
    (∃ k, classifyForm 0xd65f03c0#32 = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word 0xd65f03c0#32 = false ∧ ImpDefSysWord 0xd65f03c0#32 = false ∧ EsbWord 0xd65f03c0#32 = false ∧
    WordOK357S 0xd65f03c0#32 ∧ (∀ f0 f, classifyForm 0xd65f03c0#32 = some f0 →
      classifyFormAbove f0.seeIndex 0xd65f03c0#32 = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem words_static : ∀ j : Nat, 1 ≤ j → j < 35 →
    (∃ k, classifyForm (words j) = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word (words j) = false ∧ ImpDefSysWord (words j) = false ∧ EsbWord (words j) = false ∧
    WordOK357S (words j) ∧ (∀ f0 f, classifyForm (words j) = some f0 →
      classifyFormAbove f0.seeIndex (words j) = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true)
  | 1, _, _ => static_0xa940a809
  | 2, _, _ => static_0xaa29010c
  | 3, _, _ => static_0xcb08012d
  | 4, _, _ => static_0x8a290108
  | 5, _, _ => static_0x8a0c01a9
  | 6, _, _ => static_0xaa2a016d
  | 7, _, _ => static_0xaa080128
  | 8, _, _ => static_0xcb0b0149
  | 9, _, _ => static_0x8a2a016a
  | 10, _, _ => static_0x8b88fd28
  | 11, _, _ => static_0x8a0d012b
  | 12, _, _ => static_0xa941b80d
  | 13, _, _ => static_0xaa0a016a
  | 14, _, _ => static_0x8a290108
  | 15, _, _ => static_0xa941a42c
  | 16, _, _ => static_0xaa080148
  | 17, _, _ => static_0xcb0c01aa
  | 18, _, _ => static_0xaa2d018b
  | 19, _, _ => static_0x8a2d018c
  | 20, _, _ => static_0x8b88fd48
  | 21, _, _ => static_0x8a0b014b
  | 22, _, _ => static_0xaa0c016b
  | 23, _, _ => static_0x8a2a0108
  | 24, _, _ => static_0xcb0901ca
  | 25, _, _ => static_0xaa080168
  | 26, _, _ => static_0xaa2e012b
  | 27, _, _ => static_0x8a2e0129
  | 28, _, _ => static_0x8b88fd48
  | 29, _, _ => static_0x8a0b014b
  | 30, _, _ => static_0xaa090169
  | 31, _, _ => static_0x8a2a0108
  | 32, _, _ => static_0xaa080128
  | 33, _, _ => static_0xd37ffd00
  | 34, _, _ => static_0xd65f03c0
  | 0, h, _ => absurd h (by decide)
  | _ + 35, _, h => absurd h (by omega)

/-- The static facts of the entry word (an LDP). -/
theorem word0_static :
    (∃ k, classifyForm (words 0) = some k ∧ (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome) ∧
    LdxpOverlap128Word (words 0) = false ∧ ImpDefSysWord (words 0) = false ∧ EsbWord (words 0) = false ∧
    WordOK357S (words 0) ∧ (∀ f0 f, classifyForm (words 0) = some f0 →
      classifyFormAbove f0.seeIndex (words 0) = some f → (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) :=
  static_0xa940ac28


/-! ## No card word is an LS64 word (LS64 route B: the card runs at an inventory without them) -/

/-- No LS64 form's pattern matches a card word. -/
theorem words_noLs64 : ∀ k, k < 35 → ∀ f ∈ ls64Forms, matchesForm f (words k) = false := by
  decide +kernel

/-- A card word classifies to no LS64 form. -/
theorem form_noLs64 {k : Nat} (hk : k < 35) {f : Form} (h : classifyForm (words k) = some f) :
    f ∉ ls64Forms := fun hm => by
  have hmatch := List.find?_some h
  rw [words_noLs64 k hk f hm] at hmatch
  cases hmatch

/-- A card word re-decodes (above any SEE) to no LS64 form. -/
theorem formAbove_noLs64 {k : Nat} (hk : k < 35) {see : Int} {f : Form}
    (h : classifyFormAbove see (words k) = some f) : f ∉ ls64Forms := fun hm => by
  have hmatch := List.find?_some h
  rw [words_noLs64 k hk f hm, Bool.and_false] at hmatch
  cases hmatch

/-! ## The card's inventory without LS64 -/

/-- A decode at a sub-inventory is a decode at the larger one, with the same witness. -/
theorem classify_sub {inv inv' : InventoryWitnesses}
    (hsub : ∀ f W, inv f = some W → inv' f = some W) {w : BitVec 32} {d : DecodedForm inv}
    (h : classify inv w = some d) :
    ∃ d' : DecodedForm inv', classify inv' w = some d' ∧ d'.form = d.form ∧
      HEq d'.witness d.witness := by
  unfold classify at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · rename_i W hW
      split at h
      · rename_i hm
        cases h
        refine ⟨⟨f, W, hsub f W hW, Classical.choose (W.spec.encode_onto w hm.1 hm.2)⟩, ?_, rfl,
          HEq.rfl⟩
        unfold classify
        split
        · rename_i hn; rw [hf] at hn; cases hn
        · rename_i f2 hf2
          rw [hf] at hf2; cases hf2
          split
          · rename_i hn; rw [hsub f W hW] at hn; cases hn
          · rename_i W2 hW2
            have e := (hsub f W hW).symm.trans hW2
            cases e
            rw [dite_cond_eq_true (eq_true hm)]
      · cases h

theorem classifyAbove_sub {inv inv' : InventoryWitnesses}
    (hsub : ∀ f W, inv f = some W → inv' f = some W) {see : Int} {w : BitVec 32}
    {d : DecodedForm inv} (h : classifyAbove inv see w = some d) :
    ∃ d' : DecodedForm inv', classifyAbove inv' see w = some d' ∧ d'.form = d.form ∧
      HEq d'.witness d.witness := by
  unfold classifyAbove at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · rename_i W hW
      split at h
      · rename_i hm
        cases h
        refine ⟨⟨f, W, hsub f W hW, Classical.choose (W.spec.encode_onto w hm.1 hm.2)⟩, ?_, rfl,
          HEq.rfl⟩
        unfold classifyAbove
        split
        · rename_i hn; rw [hf] at hn; cases hn
        · rename_i f2 hf2
          rw [hf] at hf2; cases hf2
          split
          · rename_i hn; rw [hsub f W hW] at hn; cases hn
          · rename_i W2 hW2
            have e := (hsub f W hW).symm.trans hW2
            cases e
            rw [dite_cond_eq_true (eq_true hm)]
      · cases h

/-- `FormAvoidsOkPL` passes to a sub-inventory. -/
theorem formAvoidsOkPL_sub {S : ∀ {α : Type}, State → Call α → Prop} {P : State → Prop}
    {inv inv' : InventoryWitnesses} (hsub : ∀ f W, inv f = some W → inv' f = some W)
    {ls : List Loc} {w : BitVec 32} (h : FormAvoidsOkPL S P inv' ls w) :
    FormAvoidsOkPL S P inv ls w := by
  intro d hd
  obtain ⟨d', hd', hf, hw⟩ : ∃ d' : DecodedForm inv',
      (classify inv' w = some d' ∨ ∃ see, classifyAbove inv' see w = some d') ∧
        d'.form = d.form ∧ HEq d'.witness d.witness := by
    rcases hd with hd | ⟨see, hd⟩
    · obtain ⟨d', h1, h2, h3⟩ := classify_sub hsub hd
      exact ⟨d', .inl h1, h2, h3⟩
    · obtain ⟨d', h1, h2, h3⟩ := classifyAbove_sub hsub hd
      exact ⟨d', .inr ⟨see, h1⟩, h2, h3⟩
  have H := h d' hd'
  obtain ⟨f, W, _, _⟩ := d
  obtain ⟨f', W', _, _⟩ := d'
  dsimp only at hf hw H ⊢
  subst hf
  cases eq_of_heq hw
  exact H

/-- `fullInventory` without the four LS64 forms: the card's inventory (LS64 route B). -/
noncomputable def invNoLs64 : InventoryWitnesses := fun f =>
  if f ∈ ls64Forms then none else IsaWitness.Release.Export.L6Retry.fullInventory f

theorem invNoLs64_sub : ∀ f W, invNoLs64 f = some W →
    IsaWitness.Release.Export.L6Retry.fullInventory f = some W := by
  intro f W h; unfold invNoLs64 at h; split at h
  · cases h
  · exact h


theorem invNoLs64_of_full : ∀ f, f ∉ ls64Forms →
    (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (invNoLs64 f).isSome := by
  intro f hf h; unfold invNoLs64; rw [if_neg hf]; exact h

theorem invNoLs64_ls64 : ∀ f ∈ ls64Forms, invNoLs64 f = none := by
  intro f hf; unfold invNoLs64; rw [if_pos hf]

end CertiFFI.Generic.Card.LessThanBit.Words
