/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Text
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Loaded
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.BindWc
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.WcslenFacts
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.WcslenImage

/-! Derive `Loaded`, `Reads`, table validity, `entryLow`, and the row-0 code cursor (`At s 0 s`)
for `wcslen` (all four exits and the empty-string path) from `WcslenFacts`, `WcslenImage`, and the
launch record. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.Bind.Wcslen
open CertiFFI.Card.Walk
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Runtime.Listings.Wcslen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open OSWitness.Contract
set_option autoImplicit false
set_option maxRecDepth 20000

/-- Register and memory view agreement at entry for `wcslen`. -/
structure WcAt (e : Wc) (s : State) : Prop where
  pc : s.regs._PC = e.entry
  gpr : s.regs.gpr = e.g0
  sp : s.regs.SP_EL0 = e.sp
  view : ∀ q, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.V q

theorem loaded {r : LaunchRecord} {s : State} (h : ImageAt r s) :
    Loaded listing (r.base + entry) s :=
  Loaded.ofImage h (fun _ hi => facts hi) (image h) (by decide) (by decide)

theorem entryLow {r : LaunchRecord} {e : Wc} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry) : e.entry.toNat + 120 ≤ 2 ^ 55 :=
  (he ▸ loaded h).low

private theorem cyc_lt (r : Nat) : Wc.cyc r < 30 := by
  unfold Wc.cyc
  split <;> decide

private theorem tail_lt (e : Wc) (p : Nat) : e.tail p < 30 := by
  unfold Wc.tail
  split <;> decide

private theorem sidx_lt (e : Wc) (k : Nat) : e.sidx k < 30 := by
  unfold Wc.sidx
  split
  · omega
  · split
    · exact cyc_lt _
    · exact tail_lt e _

private theorem fpLow (e : Wc) (spLow : e.sp.toNat ≤ 2 ^ 55) (spRoom : 16 ≤ e.sp.toNat) :
    e.fp.toNat + 16 ≤ 2 ^ 55 := by
  show (e.sp - 16#64).toNat + 16 ≤ 2 ^ 55
  bv_omega

theorem reads (e : Wc) : Reads (table e) listing e.entry e.sidx where
  inside := fun k _ => sidx_lt e k
  word := fun k _ => words_eq (e.sidx k)
  pc := fun k hk => by
    show e.pcAt k = _
    have hk' : k < e.len := hk
    unfold Wc.pcAt
    rw [ite_eq_left hk']

theorem valid {r : LaunchRecord} {e : Wc} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (spLow : e.sp.toNat ≤ 2 ^ 55) (spRoom : 16 ≤ e.sp.toNat)
    (sep : e.fp.toNat + 16 ≤ e.entry.toNat ∨ e.entry.toNat + 120 ≤ e.fp.toNat) :
    (table e).Valid :=
  (reads e).validInFootX (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret
    (fpLow e spLow spRoom) sep

theorem start {r : LaunchRecord} {e : Wc} {s : State} (sys : SysAt r s) (at0 : WcAt e s)
    (he : e.entry = r.base + entry) :
    (table e).At s 0 s :=
  (reads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨by
      show s.regs._PC = e.pcAt 0
      unfold Wc.pcAt Wc.sidx
      have pos : 0 < e.len := by unfold Wc.len Wc.T; omega
      simp only [pos, ↓reduceIte, show (0 : Nat) < 10 by decide, Nat.mul_zero]
      simpa using at0.pc,
      at0.gpr, at0.sp, at0.view, trivial⟩
    (by show 0 < e.len; unfold Wc.len Wc.T; omega)

private theorem empty_sidx_lt (k : Nat) : Empty.sidx k < 30 := by
  unfold Empty.sidx
  split <;> decide

theorem emptyReads (e : Wc) : Reads (Empty.table e) listing e.entry Empty.sidx where
  inside := fun k _ => empty_sidx_lt k
  word := fun k _ => words_eq (Empty.sidx k)
  pc := fun k hk => by
    have hk' : k < 9 := hk
    show (if k < 9 then e.entry + BitVec.ofNat 64 (4 * Empty.sidx k) else e.g0[30]) = _
    rw [ite_eq_left hk']

theorem emptyValid {r : LaunchRecord} {e : Wc} {s : State} (h : ImageAt r s)
    (he : e.entry = r.base + entry)
    (ret : ∀ i < count, e.entry + BitVec.ofNat 64 (4 * i) ≠ e.g0[30])
    (spLow : e.sp.toNat ≤ 2 ^ 55) (spRoom : 16 ≤ e.sp.toNat)
    (sep : e.fp.toNat + 16 ≤ e.entry.toNat ∨ e.entry.toNat + 120 ≤ e.fp.toNat) :
    (Empty.table e).Valid :=
  (emptyReads e).validInFootX (he ▸ loaded h) (fun _ h => h) (fun _ h => h) ret
    (fpLow e spLow spRoom) sep

theorem emptyStart {r : LaunchRecord} {e : Wc} {s : State} (sys : SysAt r s) (at0 : WcAt e s)
    (he : e.entry = r.base + entry) :
    (Empty.table e).At s 0 s :=
  (emptyReads e).start (he ▸ loaded sys.image) sys.sys sys.level sys.pending sys.rdd
    ⟨by simpa [Empty.table, Empty.sidx] using at0.pc,
      at0.gpr, at0.sp, at0.view, trivial⟩
    (by show 0 < 9; decide)

end CertiFFI.Programs.Signer.Runtime.Bind.Wcslen
end
