/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Alloc
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.DirectReady
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.StaticSys

/-! D2712. The warm allocation's entry as a walk start: the entry predicate gives the cycle-start
facts at the first word and the fetch facts of all 27 words. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The 27 words of the warm path at their addresses. -/
@[expose] def allocText (e : Alloc.Ent) (p : BitVec 64) (w : BitVec 32) : Prop :=
  ∃ k < Alloc.warmLen, p = e.b + Alloc.entryV2 + BitVec.ofNat 64 (4 * k) ∧ w = Alloc.warmWord k

theorem warmStatic : ∀ k, k < 27 → LineCert.WordStatic (Alloc.warmWord k)
  | 0, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 1, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 2, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 3, _ => DecRef.wordStatic_of_okR (by decide +kernel) (by decide +kernel) (by
      simp only [IsaWitness.Std.Release.regFields357S, IsaWitness.Std.Release.read357S,
        IsaWitness.Std.Cycle.Proof.SysGen.NotImpDefEnc, IsaWitness.Std.Cycle.Proof.NotPmxevCntrEnc]
      decide +kernel)
  | 4, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 5, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 6, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 7, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 8, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 9, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 10, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 11, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 12, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 13, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 14, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 15, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 16, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 17, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 18, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 19, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 20, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 21, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 22, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 23, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 24, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 25, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | 26, _ => Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)
  | k + 27, h => absurd h (by omega)

theorem warmWordEq : ∀ k, k < 27 →
    codeWord (Alloc.warmImg (4 * k)) (Alloc.warmImg (4 * k + 1)) (Alloc.warmImg (4 * k + 2))
      (Alloc.warmImg (4 * k + 3)) = Alloc.warmWord k
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | k + 27, h => absurd h (by omega)

/-- Four bytes of a code image are a code image. -/
theorem codeSlice {u : State} {base : BitVec 64} {len : Nat} {img : Nat → BitVec 8}
    (h : Step.CodeImg u base len img) {k : Nat} (hk : k + 4 ≤ len) :
    Step.CodeImg u (base + BitVec.ofNat 64 k) 4 (fun i => img (k + i)) := by
  intro i hi
  have e : base + BitVec.ofNat 64 k + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (k + i) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [e]
  exact h (k + i) (by omega)

private theorem mod4 (x : Nat) : x % 2 ^ 64 % 4 = x % 4 :=
  Nat.mod_mod_of_dvd x ⟨2 ^ 62, by decide⟩

/-- A word offset from an aligned base and entry is aligned. -/
theorem wordAligned {b v : BitVec 64} (al : b.toNat % 4096 = 0) (ev : v.toNat % 4 = 0) (j : Nat) :
    (b + v + BitVec.ofNat 64 (4 * j)).toNat % 4 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, mod4]
  omega

variable {r : LaunchRecord} {P : VA → Prop} {e : Alloc.Ent} {k : LinuxK} {s : State}

theorem XA.fetch (x : XA r P e k s) {p : BitVec 64} {w : BitVec 32} (h : allocText e p w) :
    FetchAt s p w := by
  obtain ⟨j, hj, rfl, rfl⟩ := h
  have hj' : j < 27 := hj
  have img : Step.CodeImg (seeReset s) (e.b + Alloc.entryV2 + BitVec.ofNat 64 (4 * j)) 4
      (fun i => Alloc.warmImg (4 * j + i)) :=
    codeSlice x.entry.code (k := 4 * j) (by show 4 * j + 4 ≤ 108; omega)
  exact ⟨wordAligned x.ok.bAl (by decide +kernel) j, warmStatic j hj', _, img, warmWordEq j hj'⟩

/-- An entry state is ready to run a word it fetches at its PC. -/
theorem SysEntry.ready {s : State} {p : BitVec 64} {w : BitVec 32} (sys : SysEntry s)
    (level : s.regs.PSTATE.EL = 0#2)
    (pending : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (pc : s.regs._PC = p) (ft : FetchAt s p w) : Ready s p w := by
  obtain ⟨img, hi, eq⟩ := ft.image
  have code := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at code
  have pcr : (seeReset s).regs._PC = p := pc
  obtain ⟨cls, l, i, es, k357, retry, _, _⟩ := ft.static
  rw [← eq] at cls l i es k357 retry
  have N : S3Rebuild.NextWordFacts fullInventory (seeReset s) (img 0) (img 1) (img 2) (img 3) :=
    ⟨sys.cfg0, by rw [pcr]; exact ft.aligned, by rw [pcr]; exact code, cls, l, i, es, k357,
      retry⟩
  have st := S3RebuildStart.start_of_entry (real := Rat) sys.chip sys.os sys.run
    sys.cfgScope sys.emu sys.user N
    (fun h => by rw [sys.ls64] at h; cases h) (fun _ _ h => h)
  rw [eq] at st
  exact ⟨pc, level, pending, sys.btypeNext, ft.aligned,
    ⟨_, _, _, _, eq, code⟩, fun j hj => hi.backed hj, st⟩

theorem SysEntry.small {s : State} (sys : SysEntry s) : Small s := by
  obtain ⟨c, acc, _, scope, oa⟩ := sys.cfg0
  intro d hd
  have h : cfgAt (seeReset s) s.regs._PC = some c := scope.cfg
  rw [h] at hd
  cases hd
  exact oa

/-- The entry state is ready to run the first word. -/
theorem XA.ready (x : XA r P e k s) : Ready s (e.b + Alloc.entryV2) (Alloc.warmWord 0) :=
  x.system.ready x.env.level x.env.pending x.entry.pc
    (x.fetch ⟨0, by decide, by simp, rfl⟩)

theorem XA.small (x : XA r P e k s) : Small s := x.system.small

/-- Every store byte is untagged. -/
theorem footUntagged {e : Alloc.Ent} (ok : e.Ok) {v : BitVec 64} (h : e.foot v) :
    KitMem.Untagged v := by
  obtain ⟨r, hr, j, hj, rfl⟩ := h
  have sl := ok.spLo
  have tl := ok.tlsLo
  have pl := ok.pgLo
  have bl := ok.blkLo
  unfold KitMem.Untagged
  simp only [Alloc.Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hj ⊢ <;> bv_omega

/-- Every code byte is untagged. -/
theorem codeUntagged {e : Alloc.Ent} (ok : e.Ok) {i : Nat} (hi : i < 108) :
    KitMem.Untagged (e.b + Alloc.entryV2 + BitVec.ofNat 64 i) := by
  have lo : e.b.toNat + Alloc.entryV2.toNat + 108 ≤ 2 ^ 55 := ok.bLo
  unfold KitMem.Untagged
  bv_omega

/-- No tagged twin of a store byte is a code byte. -/
theorem codeClear {e : Alloc.Ent} (ok : e.Ok) {i : Nat} (hi : i < 108) :
    ¬ KitMem.TagClosed e.foot (e.b + Alloc.entryV2 + BitVec.ofNat 64 i) := by
  rintro ⟨v, hv, tw⟩
  have hq := codeUntagged ok hi
  have hu := footUntagged ok hv
  unfold KitMem.Untagged at hq hu
  have eq := (KitMem.tagEq_iff_of_lt (by omega) (by omega)).mp tw
  exact ok.code i hi (eq ▸ hv)

/-- The first row: the entry registers and view. -/
theorem XA.row (x : XA r P e k s) :
    s.regs._PC = e.pcAt 0 ∧ s.regs.gpr = e.gAt 0 ∧ s.regs.SP_EL0 = e.spAt 0 ∧
      ∀ q, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt 0 q :=
  ⟨x.entry.pc.trans (by simp [Alloc.Ent.pcAt]), x.entry.gpr, x.entry.sp, x.entry.view⟩

/-- No path word is the return address. -/
theorem XA.miss (x : XA r P e k s) {i : Nat} (hi : i < 27) : e.pcAt i ≠ e.g0[30] := by
  intro h
  refine x.link.2.2.1 ⟨i, hi, ?_⟩
  rw [← h]
  simp [Alloc.Ent.pcAt, hi]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
