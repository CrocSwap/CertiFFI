/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinStartConditions
public import CertiFFI.Card.Entry.CallSafety.Access
public import CertiFFI.Card.Rules.Release.Export.SeeResetView

/-! Entry grants for a generated certificate, using only At, Twin and
Ready at its start. No read or write translation is required at the real
start. Grants concern the cycle-start view of the all-present twin. -/
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Rules.Release.Export KitMem
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s t : State} {k : LinuxK} {P : VA → Prop} {r : Launch} {E : Env}
  {pc b v : VA} {n p : Nat}

/-- The OS conditions on a twin specialize to AccessOK at EL0. -/
theorem twinAccess (start : At E pc t) (same : Interrupted.Twin r P k t s) :
    EntryY.AccessOK (TagClosed P) k t := by
  obtain ⟨_, _, _, cursor⟩ := start
  have cert := same.certified
  unfold entryConfig EntryY.Config at cert
  rw [ite_eq_left cursor.ready.el] at cert
  exact cert.2

/-- On a successful data read, the attributes in the answer come from
the descriptor at the reached leaf. -/
private theorem readLeaf {m : Translate.PhysMem} {c : Cfg} {l a : Nat} {d : BitVec 64}
    {tp : TablePerms} {attrs : Attrs} {ng gp : Bool} {u : Option LeafUpdate}
    (leaf : (translate c m ⟨false, true, false, true⟩ v).leaf = some (l, a, d, tp))
    (mem : Alt.mk (.ok p attrs ng gp) u ∈ (translate c m ⟨false, true, false, true⟩ v).alts) :
    c.attrs ⟨false, true, false, true⟩ d.toNat = attrs := by
  unfold translate at leaf mem
  split at leaf
  · cases leaf
  rename_i allow
  rw [ite_eq_right allow] at mem
  generalize c.walkFrom m v 4 c.startLevel c.tableBase0 {} = w at leaf mem
  obtain ⟨reads, e | ⟨level, addr, desc, table⟩⟩ := w
  · cases leaf
  · dsimp only at leaf
    cases leaf
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      Bool.true_and, Bool.or_false, ite_false] at mem
    split at mem
    · simp only [List.mem_flatMap, List.mem_map] at mem
      obtain ⟨_, _, _, _, eq⟩ := mem
      cases eq
    · simp only [List.mem_singleton] at mem
      cases mem
      rfl

/-- For a declared successful read, Linux's normal user mapping is the
one seen by the aligned data access used in NormalLeaf. -/
theorem normalOfAccess {F : VA → Prop} (access : EntryY.AccessOK F k t) (hv : F v)
    (rd : el0ReadPA? t v = some p) : NormalLeaf (seeReset t) v := by
  obtain ⟨_, _, m, got, _, normal⟩ := access.ram v p hv (.inl rd)
  intro c cfg level addr desc table leaf
  change cfgAt (resetSeeV42 t) v = some c at cfg
  rw [(WalkFrame.reset t).cfg] at cfg
  change (translate c (memOf t) ⟨false, true, false, true⟩ v).leaf = _ at leaf
  simp only [el0ReadPA?, Option.bind_eq_bind, Option.bind_eq_some_iff] at rd
  obtain ⟨d, hd, ⟨paRead, u⟩, ok, _⟩ := rd
  rw [cfg] at hd
  cases hd
  unfold okResult at ok
  split at ok
  · rename_i pa attrs ng gp update alts
    cases ok
    have ar : okAttrs (translate c (memOf t) ⟨false, true, false, true⟩ v) = some (paRead, attrs) := by
      unfold okAttrs UserTranslation.okAttrs
      rw [alts]
    have view : (userMap t v).map (fun a => a.attrs.device) = some attrs.device := by
      simp [userMap, readTranslation, UserTranslation.readTranslation, cfg, ar, Option.filter]
    rw [got, Option.map_some, normal] at view
    rw [readLeaf (p := paRead) (ng := ng) (gp := gp) (u := u) (attrs := attrs) leaf (by simp [alts])]
    exact (Option.some.inj view).symm
  · cases ok

/-- At the entry of the generated certificate its memory view has the
real logical contents, including bytes Linux kept for absent pages. -/
theorem Ready.memory_eq (h : Ready P k s t) (hv : TagClosed P v) (lo : Untagged v) :
    memory t v = Interrupt.content k s v := by
  obtain ⟨_, mem, real⟩ := h.bytes v hv (h.plain v hv lo false)
  unfold memory
  rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
  exact mem.trans real.symm

private theorem byteLow (low : b.toNat + n ≤ 2 ^ 55) {j : Nat} (lt : j < n) :
    Untagged (b + BitVec.ofNat 64 j) := by
  unfold Untagged
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Read permission, normal leaves and bytes in the actual certificate view. -/
theorem Ready.readGrant (h : Ready P k s t) (start : At E pc t) (same : Interrupted.Twin r P k t s)
    (low : b.toNat + n ≤ 2 ^ 55) (decl : ∀ j < n, TagClosed P (b + BitVec.ofNat 64 j)) :
    Access.ReadGrant t b n := by
  refine ⟨⟨low, ?_⟩, ?_⟩
  · intro j lt
    obtain ⟨_, rd, _⟩ := h.read _ (decl j lt) (h.plain _ (decl j lt) (byteLow low lt) false)
    exact normalOfAccess (twinAccess start same) (decl j lt) rd
  · intro j lt
    obtain ⟨_, _, real⟩ := h.bytes _ (decl j lt) (h.plain _ (decl j lt) (byteLow low lt) false)
    change (memory t _).isSome = true
    rw [h.memory_eq (decl j lt) (byteLow low lt), real]
    rfl

/-- A declared write cannot alias a distinct untagged byte. No descriptor
on any walk can contain the written byte, and no walk of this byte can
read a descriptor containing a readable byte. -/
theorem storeOfAccess {F : VA → Prop} (access : EntryY.AccessOK F k t) (hv : F v)
    (low : Untagged v) (write : (Leak.el0WritePA? t v).isSome) : StoreAccess t v 1 := by
  obtain ⟨q, wr⟩ := Option.isSome_iff_exists.mp write
  have readReset : ∀ x, el0ReadPA? (seeReset t) x = el0ReadPA? t x := (WalkFrame.reset t).read
  have cfgReset : ∀ x, cfgAt (seeReset t) x = cfgAt t x := (WalkFrame.reset t).cfg
  have lo : v.getLsbD 55 = false := Nat.testBit_lt_two_pow low
  have one (j : Nat) (lt : j < 1) : v + BitVec.ofNat 64 j = v := by
    rw [show j = 0 by omega]; exact BitVec.add_zero _
  refine ⟨⟨?_, ?_, ?_⟩, ?_, low⟩
  · intro x lx j lt p rd rx
    rw [one j lt, readReset] at rd
    rw [readReset] at rx
    have eq := access.tags v v p q hv rfl (.inl rd) (.inr (.inl wr))
    subst q
    have tag := aliasEq (access.aliases v x p (.inl hv) wr lx (.inl rx))
    exact ⟨0, by decide, by rw [one 0 (by decide)]; exact Eq.symm tag⟩
  · intro j lt p rd y c a cfg d mem bad
    rw [one j lt, readReset] at rd
    rw [cfgReset] at cfg
    exact access.tables v p lo (.inl rd) y c cfg a d mem (p - d) (by omega) (by omega)
  · intro x p lx rx j lt c a cfg d mem i hi
    rw [readReset] at rx
    rw [cfgReset] at cfg
    exact access.tables x p lx (.inl rx) _ c cfg a d mem i hi
  · intro j lt
    rw [one j lt]
    have w : Leak.el0WritePA? (seeReset t) v = some q := ((WalkFrame.reset t).write v).trans wr
    obtain ⟨_, eq, _⟩ := Option.map_eq_some_iff.mp w
    rw [eq]
    rfl

/-- A write grant on a region declared writable by the program. The only
additional permission tests are Linux's write right and WXN on code pages. -/
theorem Ready.writeGrant (h : Ready P k s t) (start : At E pc t) (same : Interrupted.Twin r P k t s)
    (low : b.toNat + n ≤ 2 ^ 55) (decl : ∀ j < n, TagClosed P (b + BitVec.ofNat 64 j))
    (permit : ∀ j < n, space.Allows k (b + BitVec.ofNat 64 j) .write)
    (wx : ∀ j < n, ∀ c, cfgAt s (b + BitVec.ofNat 64 j) = some c → c.wxn = true →
      ¬ space.Allows k (b + BitVec.ofNat 64 j) .exec)
    (inside : ∀ q, InFoot b n q → TagClosed E.writes q) :
    Access.WriteGrant E t b n := by
  refine ⟨(h.readGrant start same low decl).toNormal, ?_, inside⟩
  intro j lt
  have rv := h.plain _ (decl j lt) (byteLow low lt) false
  obtain ⟨c, cfg, _⟩ := rv.2
  exact storeOfAccess (twinAccess start same) (decl j lt) (byteLow low lt)
    ((h.write _ (decl j lt) rv c cfg).mpr ⟨permit j lt, wx j lt c cfg⟩)

end CertiFFI.Card.Entry.CallSafety.Claim
end
