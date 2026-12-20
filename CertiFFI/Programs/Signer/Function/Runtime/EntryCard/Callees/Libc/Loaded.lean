/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Text
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Bind
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Zero
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Same
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.StrlenFacts
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.StrlenImage
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.MemsetFacts
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.MemsetImage
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.MemcpyFacts
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.MemcpyImage
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.MemmoveFacts
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.MemmoveImage

/-! Derive `Loaded`, `Reads`, table validity, `entryLow`, and the row-0 code cursor (`At s 0 s`)
for strlen, memset (loop + zero), memcpy (loop + zero), and memmove (forward + backward + zero +
same) from the generated `Facts`/`Image` theorems and the launch record. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.Bind
open CertiFFI.Card.Walk
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove (Ent)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open OSWitness.Contract
set_option autoImplicit false
set_option maxRecDepth 20000

/-- Launch-time system and image facts shared by all callee walks. -/
structure SysAt (r : LaunchRecord) (s : State) : Prop where
  image : ImageAt r s
  sys : SysEntry s
  level : s.regs.PSTATE.EL = 0#2
  pending : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)

/-- Register and memory view agreement at entry for an `Ent`-parameterised walk. -/
structure EntAt (e : Ent) (s : State) : Prop where
  pc : s.regs._PC = e.entry
  gpr : s.regs.gpr = e.g0
  sp : s.regs.SP_EL0 = e.sp
  view : ∀ q, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.V q

namespace Strlen
open CertiFFI.Programs.Signer.Runtime.Listings.Strlen

theorem loaded {r : LaunchRecord} {s : State} (h : ImageAt r s) :
    Loaded listing (r.base + entry) s :=
  Loaded.ofImage h (fun _ hi => facts hi) (image h) (by decide) (by decide)

theorem reads (e : Ent) :
    Reads (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.table e) listing e.entry (Loop.sidx (e.n + 1)) where
  inside := fun k hk => by
    have hk' : k < 2 * e.n + 6 := hk
    show Loop.sidx (e.n + 1) k < 6
    unfold Loop.sidx
    split
    · rcases (by omega : k = 0) with rfl; decide
    · split
      · omega
      · omega
  word := fun k _ => (table_eq e).2.1 k
  pc := fun k hk => by
    have hk' : k < 2 * e.n + 6 := hk
    rw [(table_eq e).2.2 k]
    unfold Loop.pcAt
    rw [ite_eq_left (by omega)]

theorem valid {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30]) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.table e).Valid :=
  (reads e).validReadOnly (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret

theorem start {r : LaunchRecord} {e : Ent} {s : State} (sys : SysAt r s) (at0 : EntAt e s)
    (he : e.entry = r.base + entry) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.table e).At s 0 s :=
  (reads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨by simpa [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.table, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.pcAt,
        CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen.sidx] using at0.pc,
      at0.gpr, at0.sp, at0.view, trivial⟩
    (by show 0 < 2 * e.n + 6; omega)

theorem entryLow {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry) : e.entry.toNat + 24 ≤ 2 ^ 55 :=
  (he ▸ loaded h).low

end Strlen

namespace Memset
open CertiFFI.Programs.Signer.Runtime.Listings.Memset

theorem loaded {r : LaunchRecord} {s : State} (h : ImageAt r s) :
    Loaded listing (r.base + entry) s :=
  Loaded.ofImage h (fun _ hi => facts hi) (image h) (by decide) (by decide)

theorem reads (e : Ent) :
    Reads (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.table e) listing e.entry (Loop.sidx e.n) where
  inside := fun k hk => by
    have hk' : k < 3 * e.n + 3 := hk
    show Loop.sidx e.n k < 6
    unfold Loop.sidx
    split
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
    · split
      · omega
      · decide
  word := fun k _ => (table_eq e).2.1 k
  pc := fun k hk => by
    have hk' : k < 3 * e.n + 3 := hk
    rw [(table_eq e).2.2 k]
    unfold Loop.pcAt
    rw [ite_eq_left (by omega)]

theorem valid {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (low : e.dst.toNat + e.n ≤ 2 ^ 55)
    (sep : e.dst.toNat + e.n ≤ e.entry.toNat ∨ e.entry.toNat + 24 ≤ e.dst.toNat) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.table e).Valid :=
  (reads e).validInFootX (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret low sep

theorem start {r : LaunchRecord} {e : Ent} {s : State} (sys : SysAt r s) (at0 : EntAt e s)
    (he : e.entry = r.base + entry) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.table e).At s 0 s :=
  (reads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨by simpa [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.table, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.pcAt,
        CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.sidx, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.initial] using at0.pc,
      at0.gpr, at0.sp, at0.view, fun _ _ h => by omega⟩
    (by show 0 < 3 * e.n + 3; omega)

theorem entryLow {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry) : e.entry.toNat + 24 ≤ 2 ^ 55 :=
  (he ▸ loaded h).low

theorem zeroReads (e : Ent) :
    Reads (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.Zero.table e) listing e.entry
      (fun k => if k = 0 then 0 else 5) where
  inside := fun k _ => by split <;> decide
  word := fun k hk => by
    have hk' : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  pc := fun k hk => by
    have hk' : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.Zero.table]
    · simp [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.Zero.table]

theorem zeroValid {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30]) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.Zero.table e).Valid :=
  (zeroReads e).validReadOnly (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret

theorem zeroStart {r : LaunchRecord} {e : Ent} {s : State} (sys : SysAt r s) (at0 : EntAt e s)
    (he : e.entry = r.base + entry) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memset.Zero.table e).At s 0 s :=
  (zeroReads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨at0.pc, at0.gpr, at0.sp, at0.view, trivial⟩ (by show 0 < 2; decide)

end Memset

namespace Memcpy
open CertiFFI.Programs.Signer.Runtime.Listings.Memcpy

theorem loaded {r : LaunchRecord} {s : State} (h : ImageAt r s) :
    Loaded listing (r.base + entry) s :=
  Loaded.ofImage h (fun _ hi => facts hi) (image h) (by decide) (by decide)

theorem reads (e : Ent) :
    Reads (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.table e) listing e.entry (Loop.sidx e.n) where
  inside := fun k hk => by
    have hk' : k < 4 * e.n + 3 := hk
    show Loop.sidx e.n k < 7
    unfold Loop.sidx
    split
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
    · split
      · omega
      · decide
  word := fun k _ => (table_eq e).2.1 k
  pc := fun k hk => by
    have hk' : k < 4 * e.n + 3 := hk
    rw [(table_eq e).2.2 k]
    unfold Loop.pcAt
    rw [ite_eq_left (by omega)]

theorem valid {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (low : e.dst.toNat + e.n ≤ 2 ^ 55)
    (sep : e.dst.toNat + e.n ≤ e.entry.toNat ∨ e.entry.toNat + 28 ≤ e.dst.toNat) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.table e).Valid :=
  (reads e).validInFootX (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret low sep

theorem start {r : LaunchRecord} {e : Ent} {s : State} (sys : SysAt r s) (at0 : EntAt e s)
    (he : e.entry = r.base + entry) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.table e).At s 0 s :=
  (reads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨by simpa [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.table, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.pcAt,
        CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.sidx, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.initial] using at0.pc,
      at0.gpr, at0.sp, at0.view, fun _ _ h => by omega⟩
    (by show 0 < 4 * e.n + 3; omega)

theorem entryLow {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry) : e.entry.toNat + 28 ≤ 2 ^ 55 :=
  (he ▸ loaded h).low

theorem zeroReads (e : Ent) :
    Reads (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.Zero.table e) listing e.entry
      (fun k => if k = 0 then 0 else 6) where
  inside := fun k _ => by split <;> decide
  word := fun k hk => by
    have hk' : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  pc := fun k hk => by
    have hk' : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.Zero.table]
    · simp [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.Zero.table]

theorem zeroValid {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30]) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.Zero.table e).Valid :=
  (zeroReads e).validReadOnly (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret

theorem zeroStart {r : LaunchRecord} {e : Ent} {s : State} (sys : SysAt r s) (at0 : EntAt e s)
    (he : e.entry = r.base + entry) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy.Zero.table e).At s 0 s :=
  (zeroReads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨at0.pc, at0.gpr, at0.sp, at0.view, trivial⟩ (by show 0 < 2; decide)

end Memcpy

namespace Memmove
open CertiFFI.Programs.Signer.Runtime.Listings.Memmove

theorem loaded {r : LaunchRecord} {s : State} (h : ImageAt r s) :
    Loaded listing (r.base + entry) s :=
  Loaded.ofImage h (fun _ hi => facts hi) (image h) (by decide) (by decide)

theorem entryLow {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry) : e.entry.toNat + 84 ≤ 2 ^ 55 :=
  (he ▸ loaded h).low

theorem forwardReads (e : Ent) :
    Reads (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e) listing e.entry (Forward.sidx e.n) where
  inside := fun k hk => by
    have hk' : k < 6 * e.n + 6 := hk
    show Forward.sidx e.n k < 21
    unfold Forward.sidx
    split
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · split
      · omega
      · decide
  word := fun k _ => (forward_eq e).2.1 k
  pc := fun k hk => by
    have hk' : k < 6 * e.n + 6 := hk
    rw [(forward_eq e).2.2 k]
    unfold Forward.pcAt
    rw [ite_eq_left (by omega)]

theorem forwardValid {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (low : e.dst.toNat + e.n ≤ 2 ^ 55)
    (sep : e.dst.toNat + e.n ≤ e.entry.toNat ∨ e.entry.toNat + 84 ≤ e.dst.toNat) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e).Valid :=
  (forwardReads e).validInFootX (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret low sep

theorem forwardStart {r : LaunchRecord} {e : Ent} {s : State} (sys : SysAt r s) (at0 : EntAt e s)
    (he : e.entry = r.base + entry) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table e).At s 0 s :=
  (forwardReads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨by simpa [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.table, Ent.pcAt, Ent.sidx] using at0.pc,
      at0.gpr, at0.sp, at0.view, fun h => by omega⟩
    (by show 0 < 6 * e.n + 6; omega)

theorem backwardReads (e : Ent) :
    Reads (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.table e) listing e.entry (Backward.sidx e.n) where
  inside := fun k hk => by
    have hk' : k < 6 * e.n + 7 := hk
    show Backward.sidx e.n k < 21
    unfold Backward.sidx
    split
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · split
      · omega
      · decide
  word := fun k _ => (backward_eq e).2.1 k
  pc := fun k hk => by
    have hk' : k < 6 * e.n + 7 := hk
    rw [(backward_eq e).2.2 k]
    unfold Backward.pcAt
    rw [ite_eq_left (by omega)]

theorem backwardValid {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (low : e.dst.toNat + e.n ≤ 2 ^ 55)
    (sep : e.dst.toNat + e.n ≤ e.entry.toNat ∨ e.entry.toNat + 84 ≤ e.dst.toNat) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.table e).Valid :=
  (backwardReads e).validInFootX (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret low sep

theorem backwardStart {r : LaunchRecord} {e : Ent} {s : State} (sys : SysAt r s) (at0 : EntAt e s)
    (he : e.entry = r.base + entry) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.table e).At s 0 s :=
  (backwardReads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨by simpa [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.table, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.pcAt,
        CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back.sidx] using at0.pc,
      at0.gpr, at0.sp, at0.view, fun h => by omega⟩
    (by show 0 < 6 * e.n + 7; omega)

theorem zeroReads (e : Ent) :
    Reads (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Zero.table e) listing e.entry
      (fun k => if k = 0 then 0 else 12) where
  inside := fun k _ => by split <;> decide
  word := fun k hk => by
    have hk' : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  pc := fun k hk => by
    have hk' : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Zero.table]
    · simp [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Zero.table]

theorem zeroValid {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30]) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Zero.table e).Valid :=
  (zeroReads e).validReadOnly (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret

theorem zeroStart {r : LaunchRecord} {e : Ent} {s : State} (sys : SysAt r s) (at0 : EntAt e s)
    (he : e.entry = r.base + entry) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Zero.table e).At s 0 s :=
  (zeroReads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨at0.pc, at0.gpr, at0.sp, at0.view, trivial⟩ (by show 0 < 2; decide)

theorem sameReads (e : Ent) :
    Reads (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Same.table e) listing e.entry
      (fun k => if k < 3 then k else 12) where
  inside := fun k _ => by show (if k < 3 then k else 12) < 21; split <;> omega
  word := fun k hk => by
    have hk' : k < 4 := hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  pc := fun k hk => by
    have hk' : k < 4 := hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp [CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Same.table]

theorem sameValid {r : LaunchRecord} {e : Ent} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30]) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Same.table e).Valid :=
  (sameReads e).validReadOnly (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret

theorem sameStart {r : LaunchRecord} {e : Ent} {s : State} (sys : SysAt r s) (at0 : EntAt e s)
    (he : e.entry = r.base + entry) :
    (CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Same.table e).At s 0 s :=
  (sameReads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨at0.pc, at0.gpr, at0.sp, at0.view, fun h => by omega⟩ (by show 0 < 4; decide)

end Memmove

end CertiFFI.Programs.Signer.Runtime.Bind
end
