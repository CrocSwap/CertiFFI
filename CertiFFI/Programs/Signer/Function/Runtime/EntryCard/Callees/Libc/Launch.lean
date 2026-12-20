/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Loaded
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.LoadedWc
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.MemmoveCopy

/-! End-to-end callee walk theorems driven by the launch record (`SysAt`) and entry state
(`EntAt`/`WcAt`): table validity, `entryLow`, `ReturnSite`, and the row-0 code cursor (`At s 0 s`)
are all derived from the generated `Facts`/`Image` theorems and plain caller facts. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.Bind
open CertiFFI.Card.Walk
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove (Ent)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen (Wc)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (Untagged)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Forms.Impl.LdstKit (dbytes)
open OSWitness.Contract
set_option autoImplicit false
set_option maxRecDepth 20000

namespace Strlen

theorem run {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Strlen.entry)
    (ret : ∀ i < Listings.Strlen.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (low : e.g0[0].toNat + e.n + 1 ≤ 2 ^ 55)
    (bytes : ∀ j < e.n, ∃ b, e.V (e.g0[0] + BitVec.ofNat 64 j) = some b ∧ b ≠ 0#8)
    (last : e.V (e.g0[0] + BitVec.ofNat 64 e.n) = some 0#8)
    (normal : ∀ j ≤ e.n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (e.g0[0] + BitVec.ofNat 64 j)) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.table e).Returned s₀ t ∧
      t.regs.gpr[0] = BitVec.ofNat 64 e.n ∧
      (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.length
    ⟨valid sys.image he ret, low, entryLow sys.image he, bytes, last, normal,
      returnSiteReadOnly (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h),
      start sys at0 he⟩

end Strlen

namespace Memset

theorem run {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Memset.entry)
    (ret : ∀ i < Listings.Memset.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (retSep : e.dst.toNat + e.n ≤ e.g0[30].toNat ∨ e.g0[30].toNat + 4 ≤ e.dst.toNat)
    (pos : 0 < e.n) (count : e.g0[2] = BitVec.ofNat 64 e.n)
    (low : e.dst.toNat + e.n ≤ 2 ^ 55)
    (sep : e.dst.toNat + e.n ≤ e.entry.toNat ∨ e.entry.toNat + 24 ≤ e.dst.toNat)
    (store : ∀ j < e.n, StoreAccess s₀ (e.dst + BitVec.ofNat 64 j) (dbytes 8)) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.table e).Returned s₀ t ∧
      (∀ i < e.n, el0ReadByte? (seeReset t) (e.dst + BitVec.ofNat 64 i) =
        some (e.g0[1].setWidth 8)) ∧
      (∀ q, Untagged q → ¬ (q - e.dst).toNat < e.n →
        el0ReadByte? (seeReset t) q = e.V q) ∧
      t.regs.gpr[0] = e.dst :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.filled
    ⟨valid sys.image he ret low sep, pos, count, low, entryLow sys.image he, store,
      returnSiteInFootX (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h)
        low retSep,
      start sys at0 he⟩

theorem runZero {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Memset.entry)
    (ret : ∀ i < Listings.Memset.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (count : e.g0[2] = 0#64) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.Zero.table e).Returned s₀ t ∧
      (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) ∧ t.regs.gpr[0] = e.dst :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.Zero.returned
    ⟨zeroValid sys.image he ret, count, entryLow sys.image he,
      returnSiteReadOnly (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h),
      zeroStart sys at0 he⟩

end Memset

namespace Memcpy

theorem run {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Memcpy.entry)
    (ret : ∀ i < Listings.Memcpy.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (retSep : e.dst.toNat + e.n ≤ e.g0[30].toNat ∨ e.g0[30].toNat + 4 ≤ e.dst.toNat)
    (pos : 0 < e.n) (count : e.g0[2] = BitVec.ofNat 64 e.n)
    (low : e.dst.toNat + e.n ≤ 2 ^ 55) (srcLow : e.src.toNat + e.n ≤ 2 ^ 55)
    (sepBuf : e.dst.toNat + e.n ≤ e.src.toNat ∨ e.src.toNat + e.n ≤ e.dst.toNat)
    (sepCode : e.dst.toNat + e.n ≤ e.entry.toNat ∨ e.entry.toNat + 28 ≤ e.dst.toNat)
    (readable : ∀ j < e.n, ∃ b, e.V (e.src + BitVec.ofNat 64 j) = some b)
    (normal : ∀ j < e.n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (e.src + BitVec.ofNat 64 j))
    (store : ∀ j < e.n, StoreAccess s₀ (e.dst + BitVec.ofNat 64 j) (dbytes 8)) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.table e).Returned s₀ t ∧
      (∀ i < e.n, el0ReadByte? (seeReset t) (e.dst + BitVec.ofNat 64 i) =
        e.V (e.src + BitVec.ofNat 64 i)) ∧
      (∀ q, Untagged q → ¬ (q - e.dst).toNat < e.n →
        el0ReadByte? (seeReset t) q = e.V q) ∧
      t.regs.gpr[0] = e.dst :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.copied
    ⟨valid sys.image he ret low sepCode, pos, count, low, srcLow, sepBuf, entryLow sys.image he,
      readable, normal, store,
      returnSiteInFootX (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h)
        low retSep,
      start sys at0 he⟩

theorem runZero {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Memcpy.entry)
    (ret : ∀ i < Listings.Memcpy.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (count : e.g0[2] = 0#64) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.Zero.table e).Returned s₀ t ∧
      (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) ∧ t.regs.gpr[0] = e.dst :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.Zero.returned
    ⟨zeroValid sys.image he ret, count, entryLow sys.image he,
      returnSiteReadOnly (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h),
      zeroStart sys at0 he⟩

end Memcpy

namespace Memmove

theorem runForward {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Memmove.entry)
    (ret : ∀ i < Listings.Memmove.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (retSep : e.dst.toNat + e.n ≤ e.g0[30].toNat ∨ e.g0[30].toNat + 4 ≤ e.dst.toNat)
    (pos : 0 < e.n) (count : e.g0[2] = BitVec.ofNat 64 e.n)
    (below : e.dst.toNat < e.src.toNat) (low : e.src.toNat + e.n ≤ 2 ^ 55)
    (sepCode : e.dst.toNat + e.n ≤ e.entry.toNat ∨ e.entry.toNat + 84 ≤ e.dst.toNat)
    (readable : ∀ j < e.n, ∃ b, e.V (e.src + BitVec.ofNat 64 j) = some b)
    (normal : ∀ j < e.n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (e.src + BitVec.ofNat 64 j))
    (store : ∀ j < e.n, StoreAccess s₀ (e.dst + BitVec.ofNat 64 j) 1) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e).Returned s₀ t ∧
      (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e).Row (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e).len t :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.forward
    ⟨forwardValid sys.image he ret (by omega) sepCode, pos, count, below, low,
      entryLow sys.image he, readable, normal, store,
      returnSiteInFootX (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h)
        (by omega) retSep,
      forwardStart sys at0 he⟩


theorem runForwardCopy {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Memmove.entry)
    (ret : ∀ i < Listings.Memmove.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (retSep : e.dst.toNat + e.n ≤ e.g0[30].toNat ∨ e.g0[30].toNat + 4 ≤ e.dst.toNat)
    (pos : 0 < e.n) (count : e.g0[2] = BitVec.ofNat 64 e.n)
    (below : e.dst.toNat < e.src.toNat) (low : e.src.toNat + e.n ≤ 2 ^ 55)
    (sepCode : e.dst.toNat + e.n ≤ e.entry.toNat ∨ e.entry.toNat + 84 ≤ e.dst.toNat)
    (readable : ∀ j < e.n, ∃ b, e.V (e.src + BitVec.ofNat 64 j) = some b)
    (normal : ∀ j < e.n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (e.src + BitVec.ofNat 64 j))
    (store : ∀ j < e.n, StoreAccess s₀ (e.dst + BitVec.ofNat 64 j) 1) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e).Returned s₀ t ∧
      (∀ i < e.n, el0ReadByte? (seeReset t) (e.dst + BitVec.ofNat 64 i) =
        e.V (e.src + BitVec.ofNat 64 i)) ∧
      (∀ q, Untagged q → ¬ (q - e.dst).toNat < e.n →
        el0ReadByte? (seeReset t) q = e.V q) ∧
      t.regs.gpr[0] = e.dst :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.forwardCopy
    ⟨forwardValid sys.image he ret (by omega) sepCode, pos, count, below, low,
      entryLow sys.image he, readable, normal, store,
      returnSiteInFootX (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h)
        (by omega) retSep,
      forwardStart sys at0 he⟩

theorem runBackward {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Memmove.entry)
    (ret : ∀ i < Listings.Memmove.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (retSep : e.dst.toNat + e.n ≤ e.g0[30].toNat ∨ e.g0[30].toNat + 4 ≤ e.dst.toNat)
    (pos : 0 < e.n) (count : e.g0[2] = BitVec.ofNat 64 e.n)
    (above : e.src.toNat < e.dst.toNat) (low : e.dst.toNat + e.n ≤ 2 ^ 55)
    (sepCode : e.dst.toNat + e.n ≤ e.entry.toNat ∨ e.entry.toNat + 84 ≤ e.dst.toNat)
    (readable : ∀ j < e.n, ∃ b, e.V (e.src + BitVec.ofNat 64 j) = some b)
    (normal : ∀ j < e.n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (e.src + BitVec.ofNat 64 j))
    (store : ∀ j < e.n, StoreAccess s₀ (e.dst + BitVec.ofNat 64 j) 1) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.table e).Returned s₀ t ∧
      (∀ i < e.n, el0ReadByte? (seeReset t) (e.dst + BitVec.ofNat 64 i) =
        e.V (e.src + BitVec.ofNat 64 i)) ∧
      (∀ q, Untagged q → ¬ (q - e.dst).toNat < e.n →
        el0ReadByte? (seeReset t) q = e.V q) ∧
      t.regs.gpr[0] = e.dst :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.backwardCopy
    ⟨backwardValid sys.image he ret low sepCode, pos, count, above, low,
      entryLow sys.image he, readable, normal, store,
      returnSiteInFootX (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h)
        low retSep,
      backwardStart sys at0 he⟩

theorem runZero {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Memmove.entry)
    (ret : ∀ i < Listings.Memmove.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (count : e.g0[2] = 0#64) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Zero.table e).Returned s₀ t ∧
      (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) ∧ t.regs.gpr[0] = e.dst :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Zero.returned
    ⟨zeroValid sys.image he ret, count, entryLow sys.image he,
      returnSiteReadOnly (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h),
      zeroStart sys at0 he⟩

theorem runSame {r : LaunchRecord} {e : Ent} {s₀ : State} (sys : SysAt r s₀) (at0 : EntAt e s₀)
    (he : e.entry = r.base + Listings.Memmove.entry)
    (ret : ∀ i < Listings.Memmove.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (nonzero : e.g0[2] ≠ 0#64) (same : e.g0[0] = e.g0[1]) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Same.table e).Returned s₀ t ∧
      (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) ∧ t.regs.gpr[0] = e.dst :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Same.returned
    ⟨sameValid sys.image he ret, nonzero, same, entryLow sys.image he,
      returnSiteReadOnly (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h),
      sameStart sys at0 he⟩

end Memmove

namespace Wcslen

theorem run {r : LaunchRecord} {e : Wc} {s₀ : State} (sys : SysAt r s₀) (at0 : WcAt e s₀)
    (he : e.entry = r.base + Listings.Wcslen.entry)
    (ret : ∀ i < Listings.Wcslen.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (retSep : e.fp.toNat + 16 ≤ e.g0[30].toNat ∨ e.g0[30].toNat + 4 ≤ e.fp.toNat)
    (xlo : 1 ≤ e.x) (xhi : e.x ≤ 4)
    (nonzero : ∀ i < e.L, e.c i ≠ 0#32) (zero : e.c e.L = 0#32)
    (chars : ∀ i ≤ e.L, ∀ j < 4, e.V (e.src + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      some ((e.c i).extractLsb' (8 * j) 8))
    (normal : ∀ i ≤ e.L, ∀ j < 4, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (e.src + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j))
    (srcAligned : e.src.toNat % 4 = 0) (srcLow : e.src.toNat + 4 * (e.L + 1) ≤ 2 ^ 55)
    (spLow : e.sp.toNat ≤ 2 ^ 55) (spRoom : 16 ≤ e.sp.toNat) (spAligned : e.sp.toNat % 16 = 0)
    (spOK : (e.sp != ArmFull.Functions.Align_bits e.sp 16) = false)
    (fpOK : (e.fp != ArmFull.Functions.Align_bits e.fp 16) = false)
    (sep : e.src.toNat + 4 * (e.L + 1) ≤ e.fp.toNat ∨ e.sp.toNat ≤ e.src.toNat)
    (sepCode : e.fp.toNat + 16 ≤ e.entry.toNat ∨ e.entry.toNat + 120 ≤ e.fp.toNat)
    (frameStore : StoreAccess s₀ e.fp 16)
    (frameNormal : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (e.fp + BitVec.ofNat 64 j)) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.table e).Returned s₀ t ∧ t.regs.gpr[0] = BitVec.ofNat 64 e.L ∧
      t.regs.gpr[29] = e.g0[29] ∧ t.regs.gpr[30] = e.g0[30] ∧ t.regs.SP_EL0 = e.sp ∧
      ∀ q, Untagged q → ¬ (q - e.fp).toNat < 16 → el0ReadByte? (seeReset t) q = e.V q :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.length
    ⟨valid sys.image he ret spLow spRoom sepCode, xlo, xhi, nonzero, zero, chars, normal,
      srcAligned, srcLow, spLow, spRoom, spAligned, spOK, fpOK, sep, frameStore, frameNormal,
      entryLow sys.image he,
      returnSiteInFootX (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h)
        (by show (e.sp - 16#64).toNat + 16 ≤ 2 ^ 55; bv_omega) retSep,
      start sys at0 he⟩

theorem runEmpty {r : LaunchRecord} {e : Wc} {s₀ : State} (sys : SysAt r s₀) (at0 : WcAt e s₀)
    (he : e.entry = r.base + Listings.Wcslen.entry)
    (ret : ∀ i < Listings.Wcslen.count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (retAligned : e.g0[30].toNat % 4 = 0) (retLow : e.g0[30].toNat + 4 ≤ 2 ^ 55)
    (retSep : e.fp.toNat + 16 ≤ e.g0[30].toNat ∨ e.g0[30].toNat + 4 ≤ e.fp.toNat)
    (zero : e.c 0 = 0#32)
    (chars : ∀ j < 4, e.V (e.src + BitVec.ofNat 64 j) = some ((e.c 0).extractLsb' (8 * j) 8))
    (normal : ∀ j < 4, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (e.src + BitVec.ofNat 64 j))
    (srcAligned : e.src.toNat % 4 = 0) (srcLow : e.src.toNat + 4 ≤ 2 ^ 55)
    (spLow : e.sp.toNat ≤ 2 ^ 55) (spRoom : 16 ≤ e.sp.toNat) (spAligned : e.sp.toNat % 16 = 0)
    (spOK : (e.sp != ArmFull.Functions.Align_bits e.sp 16) = false)
    (fpOK : (e.fp != ArmFull.Functions.Align_bits e.fp 16) = false)
    (sep : e.src.toNat + 4 ≤ e.fp.toNat ∨ e.sp.toNat ≤ e.src.toNat)
    (sepCode : e.fp.toNat + 16 ≤ e.entry.toNat ∨ e.entry.toNat + 120 ≤ e.fp.toNat)
    (frameStore : StoreAccess s₀ e.fp 16)
    (frameNormal : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (e.fp + BitVec.ofNat 64 j)) :
    ∃ t, (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.Empty.table e).Returned s₀ t ∧ t.regs.gpr[0] = 0#64 ∧
      t.regs.gpr[29] = e.g0[29] ∧ t.regs.gpr[30] = e.g0[30] ∧ t.regs.SP_EL0 = e.sp ∧
      ∀ q, Untagged q → ¬ (q - e.fp).toNat < 16 → el0ReadByte? (seeReset t) q = e.V q :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.Empty.length
    ⟨emptyValid sys.image he ret spLow spRoom sepCode, zero, chars, normal,
      srcAligned, srcLow, spLow, spRoom, spAligned, spOK, fpOK, sep, frameStore, frameNormal,
      entryLow sys.image he,
      returnSiteInFootX (congrArg (fun g => g[30]) at0.gpr.symm) retAligned retLow (fun _ h => h)
        (by show (e.sp - 16#64).toNat + 16 ≤ 2 ^ 55; bv_omega) retSep,
      emptyStart sys at0 he⟩

end Wcslen

end CertiFFI.Programs.Signer.Runtime.Bind
end
