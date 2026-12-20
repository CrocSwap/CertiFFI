/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0
public import CertiFFI.Card.Entry.Transfer
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
import CertiFFI.Card.Bridge.ModelIface.Step.Export.HalfA6
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeObjState
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.StraddleWriteP
public import IsaWitness.Cycle.Export.FetchReadAgree

/-! D2781. Non-vacuity of the CT0 entry card: one X pair whose secrets differ. The first
entry is the generated seal route's comparator entry. The second is the same state with one
limb byte of `a` changed in place: a memory-only edit on a writable data page, carried over as a
`Step.Hop` (the D2712 pattern), so every entry fact transfers. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

/-- The state `s` with the byte at physical address `q` set to `b`. -/
@[expose] noncomputable def poke (s : State) (q : Nat) (b : BitVec 8) : State :=
  { s with mem := IsaWitness.Std.Mem.Store.storeBytes s.mem q (n := 1) b }

theorem poke_regs (s : State) (q : Nat) (b : BitVec 8) : (poke s q b).regs = s.regs := rfl

/-- A memory-only edit leaves every translation configuration unchanged. -/
theorem poke_cfg (s : State) (q : Nat) (b : BitVec 8) (va : BitVec 64) :
    cfgAt (poke s q b) va = cfgAt s va :=
  S3RebuildCfg.cfgAt_of_agree (a := s) (b := poke s q b)
    (fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _) va

/-- A one-byte store to an EL0-writable PA of a data-backed state is a hop. -/
theorem poke_hop {s : State} (backed : DataMemoryBacked s) {va : BitVec 64} {q : Nat}
    {u : Option LeafUpdate}
    (w : el0Write? s va = some (q, u)) (b : BitVec 8) : Step.Hop s (poke s q b) := by
  unfold el0Write? at w
  cases hc : cfgAt s va with
  | none => simp [hc] at w
  | some c =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some] at w
    obtain ⟨at', nG, gp, alts⟩ := IsaWitness.Cycle.Proof.User.Translation.okResult_some w
    refine ⟨?_, fun v => poke_cfg s q b v⟩
    exact IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_store' backed
      (S3RebuildMem.takenInv_refl s) hc rfl rfl (by rw [alts]; exact List.mem_singleton_self _)
      rfl (n := 1) b (fun i hi => by omega) rfl rfl


/-! ## Translation results along walks -/

/-- Every hop keeps each translation configuration. -/
theorem walks_cfg {s t : State} (p : CertiFFI.Card.Walk.Walks s t) (v : BitVec 64) :
    cfgAt t v = cfgAt s v := by
  induction p with
  | refl => rfl
  | snoc _ hop ih => exact (hop.2 v).trans ih

/-- Along walks, a walk reads the same descriptor addresses. -/
theorem walks_reads {s t : State} (p : CertiFFI.Card.Walk.Walks s t) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt s v = some c) (acc : Access) :
    (translate c (memOf t) acc v).reads = (translate c (memOf s) acc v).reads := by
  induction p with
  | refl => rfl
  | snoc front hop ih =>
    have hc' := (walks_cfg front v).trans hc
    exact (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' hop.1 hc' acc).1.trans ih

/-- Along walks, every successful outcome was already a successful outcome at the start. -/
theorem walks_ok {s t : State} (p : CertiFFI.Card.Walk.Walks s t) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt s v = some c) (acc : Access) :
    ∀ alt' ∈ (translate c (memOf t) acc v).alts, ∀ pa attrs nG gp,
      alt'.outcome = .ok pa attrs nG gp →
      ∃ alt ∈ (translate c (memOf s) acc v).alts, alt.outcome = .ok pa attrs nG gp := by
  induction p with
  | refl => exact fun alt h pa attrs nG gp o => ⟨alt, h, o⟩
  | snoc front hop ih =>
    intro alt' h pa attrs nG gp o
    have hc' := (walks_cfg front v).trans hc
    obtain ⟨alt, h1, o1⟩ :=
      (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' hop.1 hc' acc).2 alt' h pa attrs nG gp o
    exact ih alt h1 pa attrs nG gp o1

/-- Along walks, a successful translation result has the start's physical address. -/
theorem walks_okResult {s t : State} (p : CertiFFI.Card.Walk.Walks s t) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt s v = some c) (acc : Access) {q : Nat} {u : Option LeafUpdate}
    (h : okResult (translate c (memOf t) acc v) = some (q, u)) :
    ∃ attrs nG gp, ∃ alt ∈ (translate c (memOf s) acc v).alts, alt.outcome = .ok q attrs nG gp := by
  obtain ⟨at', nG, gp, alts⟩ := IsaWitness.Cycle.Proof.User.Translation.okResult_some h
  obtain ⟨alt, h1, o1⟩ := walks_ok p hc acc _ (by rw [alts]; exact List.mem_singleton_self _) q at' nG gp rfl
  exact ⟨at', nG, gp, alt, h1, o1⟩


/-! ## The witness -/

theorem poke_mem (s : State) (q : Nat) (b : BitVec 8) : (poke s q b).mem = s.mem.insert q b := by
  simp [poke, IsaWitness.Std.Mem.Store.storeBytes, List.ofFn, Fin.foldr_succ, Fin.foldr_zero]


/-! ## A one-byte data edit keeps every translation -/

abbrev rdAcc : Access := { fetch := false, read := true, write := false, aligned := true }

private theorem lowOnesCT0 {a b : Nat} (h : a ≤ b) : (2 ^ b - 1) % 2 ^ a = 2 ^ a - 1 := by
  have p := Nat.two_pow_pos a
  have q := Nat.two_pow_pos b
  have l := Nat.mod_lt (2 ^ b - 1) p
  have z : (2 ^ b - 1 + 1) % 2 ^ a = 0 := by
    rw [Nat.sub_add_cancel q]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)
  rw [← Nat.mod_add_mod] at z
  apply Classical.byContradiction
  intro bad
  have less : (2 ^ b - 1) % 2 ^ a + 1 < 2 ^ a := by omega
  rw [Nat.mod_eq_of_lt less] at z
  omega

private theorem inRangeRead (c : Cfg) (acc : Access) (x : BitVec 64)
    (ok : c.vaOutOfRange acc x = false) : c.vaOutOfRange rdAcc x = false := by
  have le : c.addrTop rdAcc ≤ c.addrTop acc := by
    simp only [Cfg.addrTop, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> decide
  unfold Cfg.vaOutOfRange at *
  dsimp only at *
  split
  · rfl
  next h =>
    have ok1 : if upperHalf x = true then
        field x.toNat (c.addrTop acc) c.iaBits = 2 ^ (c.addrTop acc + 1 - c.iaBits) - 1
      else field x.toNat (c.addrTop acc) c.iaBits = 0 := by
      simpa [show ¬ c.addrTop acc < c.iaBits by omega] using ok
    have width : c.addrTop rdAcc + 1 - c.iaBits ≤ c.addrTop acc + 1 - c.iaBits := by omega
    unfold field at *
    rw [← Nat.mod_mod_of_dvd (x.toNat >>> c.iaBits) (Nat.pow_dvd_pow 2 width)]
    cases u : upperHalf x <;> simp [u] at ok1 ⊢
    · rw [ok1, Nat.zero_mod]
    · rw [ok1, lowOnesCT0 width]


theorem readsSubsetRead (c : Cfg) (m : IsaWitness.Std.Translate.PhysMem) (acc : Access) (va : BitVec 64)
    {a : Nat} (ha : a ∈ (translate c m acc va).reads) :
    a ∈ (translate c m rdAcc va).reads := by
  have gate (hc : ¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true) :
      ¬(c.epd || c.vaOutOfRange rdAcc va || c.e0pd) = true := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc ⊢
    exact ⟨⟨hc.1.1, inRangeRead c acc va hc.1.2⟩, hc.2⟩
  rcases (inferInstance : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts).translate_cases c m acc va with
      hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, lv, addr, d, t, hw⟩
  · rw [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_noleaf c m acc va hc] at ha; cases ha
  · rw [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_walkErr c m acc va hc hw] at ha
    rw [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_walkErr c m _ va (gate hc) hw]; exact ha
  · rw [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_reads c m acc va hc] at ha
    rw [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_reads c m _ va (gate hc)]; exact ha

/-- Under read/descriptor disjointness, an EL0-readable byte is no walk byte, for any access. -/
theorem readPA_not_desc {t : State}
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint t) {va : BitVec 64} {q : Nat}
    (hr : IsaWitness.Std.Translate.el0ReadPA? t va = some q) {v : BitVec 64} {c : Cfg} (hc : cfgAt t v = some c)
    (acc : Access) : ∀ a ∈ (translate c (memOf t) acc v).reads, ∀ i < 8, q ≠ a + i :=
  fun a ha i hi => rdd va v c q hc hr a (readsSubsetRead c _ acc v ha) i hi

/-- Editing an EL0-readable byte changes no translation. -/
theorem poke_translate {t : State}
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint t) {va : BitVec 64} {q : Nat}
    (hr : IsaWitness.Std.Translate.el0ReadPA? t va = some q) (b : BitVec 8) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt t v = some c) (acc : Access) :
    translate c (memOf (poke t q b)) acc v = translate c (memOf t) acc v := by
  apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
  intro a ha i hi
  have ne := readPA_not_desc rdd hr hc acc a ha i hi
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, poke_mem, Std.ExtHashMap.getElem?_insert,
    beq_iff_eq]
  rw [if_neg ne]


/-- Inserting at keys other than `q` keeps "equal except `q` holds `b`", pointwise. -/
theorem foldl_insert_rel (L : List (Nat × BitVec 8)) (q : Nat) (b : BitVec 8)
    (hL : ∀ p ∈ L, p.1 ≠ q) : ∀ (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)),
    (∀ y, m₁[y]? = if q = y then some b else m₂[y]?) →
    ∀ x, (L.foldl (fun m p => m.insert p.1 p.2) m₁)[x]? =
      if q = x then some b else (L.foldl (fun m p => m.insert p.1 p.2) m₂)[x]? := by
  induction L with
  | nil => intro m₁ m₂ h x; exact h x
  | cons p L ih =>
    intro m₁ m₂ h x
    simp only [List.foldl_cons]
    have hp : p.1 ≠ q := hL p List.mem_cons_self
    apply ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    intro y
    simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq]
    by_cases k : p.1 = y
    · subst k; simp [hp, Ne.symm hp]
    · simp only [k, ite_false]; exact h y

theorem foldl_insert_get (L : List (Nat × BitVec 8)) (q : Nat) (b : BitVec 8)
    (m : Std.ExtHashMap Nat (BitVec 8)) (hL : ∀ p ∈ L, p.1 ≠ q) (x : Nat) :
    (L.foldl (fun m p => m.insert p.1 p.2) (m.insert q b))[x]? =
      if q = x then some b else (L.foldl (fun m p => m.insert p.1 p.2) m)[x]? :=
  foldl_insert_rel L q b hL _ _ (fun y => by simp [Std.ExtHashMap.getElem?_insert]) x

/-- A leaf update away from `q` commutes with the edit at `q`, pointwise. -/
theorem applyUpdate_insert_get (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (q : Nat)
    (b : BitVec 8) (u : Option LeafUpdate)
    (away : ∀ w, u = some w → ∀ i < 8, w.addr + i ≠ q) (x : Nat) :
    (applyUpdate ee (m.insert q b) u)[x]? = if q = x then some b else (applyUpdate ee m u)[x]? := by
  cases u with
  | none => simp [applyUpdate, Std.ExtHashMap.getElem?_insert]
  | some w =>
    have h := foldl_insert_get ((List.range 8).map fun i =>
      (w.addr + i, BitVec.ofNat 8 (w.new.toNat >>> (8 * (if ee then 7 - i else i))))) q b m
      (by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        exact away w rfl i (List.mem_range.mp hi)) x
    simpa [applyUpdate, List.foldl_map] using h



/-- The leaf update of a successful read translation never touches an EL0-readable byte. -/
theorem update_away {t : State}
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint t) {va : BitVec 64} {q : Nat}
    (hr : IsaWitness.Std.Translate.el0ReadPA? t va = some q) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt t v = some c) {pa : Nat} {u : Option LeafUpdate}
    (ho : okResult (translate c (memOf t) rdAcc v) = some (pa, u)) :
    ∀ w, u = some w → ∀ i < 8, w.addr + i ≠ q := by
  intro w hw i hi
  obtain ⟨at', nG, gp, alts⟩ := IsaWitness.Cycle.Proof.User.Translation.okResult_some ho
  have mem : w.addr ∈ (translate c (memOf t) rdAcc v).reads :=
    IsaWitness.Std.MemModel.Bridge.WalkDisj.update_addr_mem_reads c (memOf t) rdAcc v
      (alt := { outcome := .ok pa at' nG gp, update := u })
      (by rw [alts]; exact List.mem_singleton_self _) hw
  exact Ne.symm (readPA_not_desc rdd hr hc rdAcc w.addr mem i hi)

/-- After the edit, a byte whose PA is not `q` reads as before. -/
theorem poke_read_other {t : State}
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint t) {va : BitVec 64} {q : Nat}
    (hr : IsaWitness.Std.Translate.el0ReadPA? t va = some q) (b : BitVec 8) (v : BitVec 64)
    (ne : IsaWitness.Std.Translate.el0ReadPA? t v ≠ some q) :
    el0ReadByte? (poke t q b) v = el0ReadByte? t v := by
  unfold el0ReadByte?
  unfold IsaWitness.Std.Translate.el0ReadPA? at ne
  rw [poke_cfg]
  cases hc : cfgAt t v with
  | none => simp
  | some c =>
    simp only [hc, Option.bind_eq_bind, Option.bind] at ne ⊢
    rw [poke_translate rdd hr b hc]
    cases ho : okResult (translate c (memOf t) rdAcc v) with
    | none => simp
    | some pu =>
      obtain ⟨pa,u⟩ := pu
      simp only [ho, Option.bind, Option.pure_def, ne_eq, Option.some.injEq] at ne ⊢
      congr 1
      funext _
      rw [poke_mem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
        applyUpdate_insert_get c.ee t.mem q b u (update_away rdd hr hc ho) pa, if_neg (Ne.symm ne)]

/-- After the edit, a readable byte at PA `q` reads the new value. -/
theorem poke_read_at {t : State}
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint t) {va : BitVec 64} {q : Nat}
    (hr : IsaWitness.Std.Translate.el0ReadPA? t va = some q) (b : BitVec 8) (v : BitVec 64)
    (at_ : IsaWitness.Std.Translate.el0ReadPA? t v = some q) (ok : (el0ReadByte? t v).isSome) :
    el0ReadByte? (poke t q b) v = some b := by
  unfold el0ReadByte? at ok ⊢
  unfold IsaWitness.Std.Translate.el0ReadPA? at at_
  rw [poke_cfg]
  cases hc : cfgAt t v with
  | none => simp [hc] at at_
  | some c =>
    simp only [hc, Option.bind_eq_bind, Option.bind] at at_ ok ⊢
    rw [poke_translate rdd hr b hc]
    cases ho : okResult (translate c (memOf t) rdAcc v) with
    | none => simp [ho] at at_
    | some pu =>
      obtain ⟨pa,u⟩ := pu
      simp only [ho, Option.bind, Option.pure_def, Option.some.injEq] at at_ ok ⊢
      subst at_
      cases hm : isMMIO pa
      · simp only [need, Bool.not_false, ite_true, Option.bind_some]
        rw [poke_mem, Std.ExtHashMap.get?_eq_getElem?,
          applyUpdate_insert_get c.ee t.mem pa b u (update_away rdd hr hc ho) pa, if_pos rfl]
      · simp [need, hm] at ok


open IsaWitness.ModelIface.Model IsaWitness.Chip
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe)

/-- Both hardware ID registers and the feature vector survive the entry path
(as in `EntryCard.Witness`, where it is private). -/
theorem visitedCoreCT0 {s : State}
    (visit : Visit (SealWitness.Path.layout goalPC) state Places.p585 Places.m585 s) :
    CoreMatches (GB10.core witnessPe) s.regs := by
  have init (m : Memory) : CoreMatches (GB10.core witnessPe) (initial .seal m).regs :=
    (core (bt := .seal)).1
  have root := init (memoryOf .seal)
  have eq := congrArg ArmFull.Regs.FeatureImpl
    (visit.track.controls (.field .FeatureImpl) (by decide +kernel))
  change state.regs.FeatureImpl = s.regs.FeatureImpl at eq
  refine ⟨?_,?_,?_⟩
  · intro b h
    have id : ArmFull.Register.MIDR_EL1.get s.regs = ArmFull.Register.MIDR_EL1.get state.regs :=
      visit.fp .MIDR_EL1 (by decide)
    rw [id]
    exact root.1 b h
  · intro b h
    have id : ArmFull.Register.REVIDR_EL1.get s.regs = ArmFull.Register.REVIDR_EL1.get state.regs :=
      visit.fp .REVIDR_EL1 (by decide)
    rw [id]
    exact root.2.1 b h
  · intro f v h
    unfold IsaWitness.Std.featureAt
    rw [← eq]
    exact root.2.2 f v h

theorem linkCT0 : Places.p585.gpr[30].toNat % 4 = 0 := by decide +kernel

/-- The route's comparator entry with all its entry facts, keeping the state and its route
invariant available. -/
theorem routeEntry : ∃ s e, Visit (SealWitness.Path.layout goalPC) state Places.p585 Places.m585 s ∧
    CardEntryS goalPC Places.p585.gpr[0] Places.p585.gpr[1] s ∧
    XL record e kernel s ∧ OnCore s ∧ InitialAccess record kernel s ∧
    e.pa = Places.p585.gpr[0] ∧ e.pb = Places.p585.gpr[1] ∧ e.ret = Places.p585.gpr[30] := by
  obtain ⟨_,s,_,_,_,visit,pc,enc⟩ := Places.journey
  have ep := Places.finalEndpoint
  obtain ⟨level,pending,sys,quiet,a,b,c,d,e,f,g,h,ent⟩ :=
    entryFactsAtGoal visit pc enc ep
  have proc := joint.2.1
  have flags : readLE (userMem s) (record.rseqArea + 16) 4 = some 0 := by
    have bytes : ∀ i : Fin 4, let v := ProcessChecks.base + 16 + BitVec.ofNat 64 i.val;
                               (pageClass (page v)).isSome ∧ Places.m585 v = 0 := by decide +kernel
    apply ProcessChecks.zeroRead
    intro i hi
    exact (atByte visit (bytes ⟨i,hi⟩).1).trans (congrArg some (bytes ⟨i,hi⟩).2)
  have env : Environment record (SignerFootprint record) kernel s :=
    ⟨level,pending,proc.policy.1,proc.policy.2.2.2.1,proc.filter,proc.policy.2.2.2.2,
      proc.mode,quiet,isolated,proc.registered,flags,proc.tagged⟩
  have align : s.regs.SP_EL0.toNat % 16 = 0 := by rw [visit.sp]; decide +kernel
  exact ⟨s,⟨⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩⟩,⟨⟨e⟩,⟨f⟩,⟨g⟩,⟨h⟩⟩,
    Places.p585.gpr[0],Places.p585.gpr[1],Places.p585.gpr[30]⟩,visit,sys,
    ⟨env,footprint ep.lowA ep.lowB,ep.left,ep.right,linkCT0,align,ent,sys,
    EntryTransfer.resident_of_entry ent⟩,⟨witnessPe,visitedCoreCT0 visit⟩,
    accessOfResetWalk (bt := .seal) visit.track.walks,rfl,rfl,rfl⟩

theorem seeReset_poke (s : State) (q : Nat) (b : BitVec 8) :
    seeReset (poke s q b) = poke (seeReset s) q b := rfl

theorem cfg_seeReset (s : State) (v : BitVec 64) : cfgAt (seeReset s) v = cfgAt s v :=
  IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset s v

theorem rdd_of_seeReset {s : State}
    (h : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s := by
  intro x y c pa hc hr
  have hc' : cfgAt (seeReset s) y = some c := (cfg_seeReset s y).trans hc
  have hr' : IsaWitness.Std.Translate.el0ReadPA? (seeReset s) x = some pa := by
    unfold IsaWitness.Std.Translate.el0ReadPA? at hr ⊢
    rw [cfg_seeReset]; exact hr
  exact h x y c pa hc' hr'


/-- The system half of the card entry survives a one-byte data edit (a hop with the same registers),
given that the limb bytes were readable before it. -/
theorem sysPoke {s t : State} {base pa pb : BitVec 64} (sys : CardEntryS base pa pb s)
    (hop : Step.Hop (seeReset s) (seeReset t)) (regs : t.regs = s.regs)
    (pcb : s.regs._PC = base)
    (rdA : ∀ i < 32, (el0ReadByte? (seeReset s) (pa + 8 + BitVec.ofNat 64 i)).isSome)
    (rdB : ∀ i < 32, (el0ReadByte? (seeReset s) (pb + 8 + BitVec.ofNat 64 i)).isSome) :
    CardEntryS base pa pb t := by
  have rr : (seeReset t).regs = (seeReset s).regs := by
    show Register.SEE.set (-1) t.regs = Register.SEE.set (-1) s.regs
    rw [regs]
  have F : CertiFFI.Card.Entry.Facts (seeReset s) :=
    ⟨sys.host, sys.chip, sys.os, sys.run, sys.cfgScope, sys.emu, sys.user, sys.cfg0⟩
  have back : Step.FetchBacked (seeReset t) (seeReset s).regs._PC := by
    intro c hc
    have hc' : cfgAt (seeReset s) (seeReset s).regs._PC = some c := (hop.2 _).symm.trans hc
    apply hop.fetchReads hc'
    have w := sys.walks 0 (by decide) c
    have e : base + BitVec.ofNat 64 (4 * 0) = (seeReset s).regs._PC := by
      show _ = s.regs._PC
      rw [pcb]; simp
    rw [e] at w
    exact w hc'
  have G := F.transfer (t := seeReset t) (pc := (seeReset s).regs._PC)
    (g := (seeReset s).regs.gpr) (by rw [rr]) (by rw [rr]; exact fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _)
    hop.1 rfl back
  have tr {P : State → Prop} (h : P s) (k : ∀ u v : State, u.regs = v.regs → P u → P v) : P t :=
    k s t regs.symm h
  refine ⟨hop.rdd sys.rdd,
    fun i hi _ => SvebLeafFlags.normalLeaf_of_taken hop.1 hop.2 (sys.leafA i hi (rdA i hi)),
    fun i hi _ => SvebLeafFlags.normalLeaf_of_taken hop.1 hop.2 (sys.leafB i hi (rdB i hi)),
    ?_, G.host, G.chip, G.os, G.run, G.cfgScope, G.emu, G.user, G.cfg0,
    by rw [rr]; exact sys.btypeNext, by rw [regs]; exact sys.feat, by rw [regs]; exact sys.featOff,
    by rw [regs]; exact sys.tlb, by rw [regs]; exact sys.a64⟩
  intro j hj c hc
  have hc' := (hop.2 _).symm.trans hc
  exact hop.fetchReads hc' (sys.walks j hj c hc')


/-- Along walks from the initial state, every successful translation of a low mapped VA lands at
its linear physical address. -/
theorem okPA {t : State} (wk : CertiFFI.Card.Walk.Walks (seeReset state) (seeReset t))
    {v : BitVec 64} (hv : untag v < 2^31) (hcls : (pageClass (vpn v * 4096)).isSome)
    {c : Cfg} (hc : cfgAt (seeReset t) v = some c) (acc : Access) {p : Nat}
    {u : Option LeafUpdate}
    (h : okResult (translate c (memOf (seeReset t)) acc v) = some (p,u)) : p = physAt v := by
  rw [resetState (bt := .seal)] at wk
  obtain ⟨⟨w,x⟩, hpc⟩ := Option.isSome_iff_exists.mp hcls
  obtain ⟨c0, h0, lo, tb⟩ := lowConfig (bt := .seal) hv
  have hc0 : cfgAt state v = some c := (walks_cfg wk v).symm.trans hc
  have e : c0 = c := Option.some.inj (h0.symm.trans hc0)
  subst e
  obtain ⟨_,_,_,alt,mem,o⟩ := walks_okResult wk h0 acc h
  rw [(translations (bt := .seal) lo tb hv hpc acc).2.2] at mem
  split at mem
  · rw [List.mem_singleton] at mem
    subst mem
    simp [good] at o
    exact o.1.symm
  · rw [List.mem_singleton] at mem
    subst mem
    simp at o

theorem readPA_of_some {t : State} {v : BitVec 64} (h : (el0ReadByte? t v).isSome) :
    ∃ c p u, cfgAt t v = some c ∧ okResult (translate c (memOf t) rdAcc v) = some (p,u) ∧
      IsaWitness.Std.Translate.el0ReadPA? t v = some p := by
  unfold el0ReadByte? at h
  unfold IsaWitness.Std.Translate.el0ReadPA?
  cases hc : cfgAt t v with
  | none => simp [hc] at h
  | some c =>
    cases ho : okResult (translate c (memOf t) rdAcc v) with
    | none => simp [hc, ho] at h
    | some pu =>
      obtain ⟨p,u⟩ := pu
      exact ⟨c, p, u, rfl, ho, by simp [ho]⟩

theorem paNe {t : State} (wk : CertiFFI.Card.Walk.Walks (seeReset state) (seeReset t))
    {v va : BitVec 64} {q : Nat} (hv : untag v < 2^31) (hcls : (pageClass (vpn v * 4096)).isSome)
    (hq : q = physAt va) (ne : physAt v ≠ physAt va) :
    IsaWitness.Std.Translate.el0ReadPA? (seeReset t) v ≠ some q := by
  intro h
  unfold IsaWitness.Std.Translate.el0ReadPA? at h
  cases hc : cfgAt (seeReset t) v with
  | none => simp [hc] at h
  | some c =>
    cases ho : okResult (translate c (memOf (seeReset t)) rdAcc v) with
    | none => simp [hc, ho] at h
    | some pu =>
      obtain ⟨p,u⟩ := pu
      simp [hc, ho] at h
      exact ne (by rw [← hq, ← h]; exact (okPA wk hv hcls hc rdAcc ho).symm)

theorem limbA0 : untag (Places.p585.gpr[0] + 8 + BitVec.ofNat 64 0) < 2^31 ∧
    (pageClass (vpn (Places.p585.gpr[0] + 8 + BitVec.ofNat 64 0) * 4096)).isSome := by
  decide +kernel


theorem userRegs_poke (s : State) (q : Nat) (b : BitVec 8) : userRegs (poke s q b) = userRegs s :=
  rfl

theorem pcGoal : Places.p585.pc = goalPC := by decide +kernel

abbrev vaA : BitVec 64 := Places.p585.gpr[0] + 8 + BitVec.ofNat 64 0

theorem codePageCT0 : ∀ i : Fin 140, (pageClass (page (goalPC + BitVec.ofNat 64 i.val))).isSome := by
  decide +kernel

theorem codeFar : ∀ i : Fin 140, untag (goalPC + BitVec.ofNat 64 i.val) < 2^31 ∧
    (pageClass (vpn (goalPC + BitVec.ofNat 64 i.val) * 4096)).isSome ∧
    physAt (goalPC + BitVec.ofNat 64 i.val) ≠ physAt vaA := by
  decide +kernel

theorem csPageCT0 : ∀ i : Fin 8,
    (pageClass (page (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val))).isSome := by
  decide +kernel

theorem csFar : ∀ i : Fin 8, untag (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val) < 2^31 ∧
    (pageClass (vpn (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val) * 4096)).isSome ∧
    physAt (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val) ≠ physAt vaA := by
  decide +kernel

theorem flagsBytes : ∀ i : Fin 4, let v := ProcessChecks.base + 16 + BitVec.ofNat 64 i.val;
    (pageClass (page v)).isSome ∧ Places.m585 v = 0 := by
  decide +kernel

theorem flagsFar : ∀ i : Fin 4, untag (ProcessChecks.base + 16 + BitVec.ofNat 64 i.val) < 2^31 ∧
    (pageClass (vpn (ProcessChecks.base + 16 + BitVec.ofNat 64 i.val) * 4096)).isSome ∧
    physAt (ProcessChecks.base + 16 + BitVec.ofNat 64 i.val) ≠ physAt vaA := by
  decide +kernel

theorem lowByte {V : IsaWitness.Std.UserView.Abi.View} {p : BitVec 64} {w : BitVec 64}
    {b : BitVec 8} (h : IsaWitness.Std.UserView.Abi.read64 V p = some w) (hb : V.mem p = some b) :
    w.toNat % 256 = b.toNat := by
  unfold IsaWitness.Std.UserView.Abi.read64 IsaWitness.Std.UserView.Abi.readLE at h
  simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
  cases hr : IsaWitness.Std.UserView.Abi.readLE V (IsaWitness.Std.UserView.Abi.addr p 1) 7 with
  | none => simp [hr] at h
  | some r =>
    simp [hr] at h
    subst h
    have lt := b.isLt
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^64)]
    omega

theorem not_ne_self (x : BitVec 8) : x ≠ ~~~x := by
  intro h
  have := congrArg (fun y : BitVec 8 => y.getLsbD 0) h
  simp at this


abbrev g0 : BitVec 64 := Places.p585.gpr[0]
abbrev g1 : BitVec 64 := Places.p585.gpr[1]

theorem limbFacts : ∀ k : Fin 32,
    (untag (g0 + 8 + BitVec.ofNat 64 k.val) < 2^31 ∧
      (pageClass (vpn (g0 + 8 + BitVec.ofNat 64 k.val) * 4096)).isSome) ∧
    (untag (g1 + 8 + BitVec.ofNat 64 k.val) < 2^31 ∧
      (pageClass (vpn (g1 + 8 + BitVec.ofNat 64 k.val) * 4096)).isSome) := by
  decide +kernel

theorem codeFetch : ∀ j : Fin 35, untag (goalPC + BitVec.ofNat 64 (4 * j.val)) < 2^31 ∧
    (pageClass (vpn (goalPC + BitVec.ofNat 64 (4 * j.val)) * 4096)).isSome := by
  decide +kernel

theorem codeVsLimb : ∀ j : Fin 35, ∀ i : Fin 4, ∀ k : Fin 32,
    physAt (goalPC + BitVec.ofNat 64 (4 * j.val)) + i.val ≠ physAt (g0 + 8 + BitVec.ofNat 64 k.val) ∧
    physAt (goalPC + BitVec.ofNat 64 (4 * j.val)) + i.val ≠ physAt (g1 + 8 + BitVec.ofNat 64 k.val) := by
  decide +kernel

theorem limbOf {v : BitVec 64} (hv : v = g0 ∨ v = g1) {k : Nat} (hk : k < 32) :
    untag (v + 8 + BitVec.ofNat 64 k) < 2^31 ∧
      (pageClass (vpn (v + 8 + BitVec.ofNat 64 k) * 4096)).isSome := by
  rcases hv with rfl | rfl
  · exact (limbFacts ⟨k, hk⟩).1
  · exact (limbFacts ⟨k, hk⟩).2

/-- A secret byte is the linear image of a limb VA. -/
theorem secPA {s : State} (wks : CertiFFI.Card.Walk.Walks (seeReset state) (seeReset s))
    {x : Nat} (h : limbSec g0 g1 s x) :
    ∃ v, (v = g0 ∨ v = g1) ∧ ∃ k, k < 32 ∧ x = physAt (v + 8 + BitVec.ofNat 64 k) := by
  obtain ⟨v,hv,k,hk,c,hc,q,u,ho,hq⟩ := h
  have lf := limbOf hv hk
  have e := okPA wks lf.1 lf.2 ((cfg_seeReset s _).trans hc) _ ho
  exact ⟨v, hv, k, hk, by rw [← hq, ← e]⟩

/-- The layout policy at any state reached by hops from the initial state, for the limb bytes of
another such state. -/
theorem policyAt {s t : State} (wks : CertiFFI.Card.Walk.Walks (seeReset state) (seeReset s))
    (wkt : CertiFFI.Card.Walk.Walks (seeReset state) (seeReset t))
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset t))
    (rd : ∀ p, p = g0 ∨ p = g1 → ∀ i < 32,
      (el0ReadByte? (seeReset t) (p + 8 + BitVec.ofNat 64 i)).isSome) :
    Policy (limbSec g0 g1 s) goalPC t := by
  constructor
  · intro j hj c hc pa u ho i hi hs
    obtain ⟨v,hv,k,hk,hx⟩ := secPA wks hs
    obtain ⟨fv, fc⟩ := codeFetch ⟨j,hj⟩
    have e := okPA wkt fv fc ((cfg_seeReset t _).trans hc) _ ho
    have d := codeVsLimb ⟨j,hj⟩ ⟨i,hi⟩ ⟨k,hk⟩
    have hx' : physAt (goalPC + BitVec.ofNat 64 (4 * j)) + i = physAt (v + 8 + BitVec.ofNat 64 k) := by
      rw [← e]; exact hx
    rcases hv with rfl | rfl
    · exact d.1 hx'
    · exact d.2 hx'
  · intro va c acc hc a ha i hi hs
    have hc' : cfgAt (seeReset t) va = some c := (cfg_seeReset t va).trans
      ((CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none t va).symm.trans hc)
    obtain ⟨v,hv,k,hk,hx⟩ := secPA wks hs
    have lf := limbOf hv hk
    obtain ⟨c',p',u',hc2,ho2,hr2⟩ := readPA_of_some (rd v hv k hk)
    have ep := okPA wkt lf.1 lf.2 hc2 _ ho2
    exact readPA_not_desc rdd hr2 hc' acc a ha i hi (ep.trans hx.symm)

/-- D2781 non-vacuity: an X pair whose secrets differ. -/
theorem ct0Witness : CT0Witness := by
  obtain ⟨s,e₁,visit,sys,x₁,core₁,acc₁,hpa,hpb,hret⟩ := routeEntry
  have ep := Places.finalEndpoint
  have wk := visit.track.walks
  obtain ⟨va, hva⟩ : ∃ va : BitVec 64, va = Places.p585.gpr[0] + 8 + BitVec.ofNat 64 0 := ⟨_, rfl⟩
  have hwr : (el0Write? (seeReset s) va).isSome := by
    rw [hva]; exact visit.track.pages.write _ (by decide +kernel)
  obtain ⟨⟨q,u⟩,hw⟩ := Option.isSome_iff_exists.mp hwr
  have lA : untag va < 2^31 ∧ (pageClass (vpn va * 4096)).isSome := by rw [hva]; exact limbA0
  have hq : q = physAt va := by
    unfold el0Write? at hw
    cases hc : cfgAt (seeReset s) va with
    | none => simp [hc] at hw
    | some c =>
      simp only [hc, Option.bind_eq_bind, Option.bind] at hw
      exact okPA wk lA.1 lA.2 hc _ hw
  have rd0 : (el0ReadByte? (seeReset s) va).isSome := by
    rw [SvebM1b.el0_seeReset, hva]
    exact Option.isSome_iff_exists.mpr ⟨_, atByte visit (ep.args _ (.inl rfl) 0 (by decide))⟩
  have hr : IsaWitness.Std.Translate.el0ReadPA? (seeReset s) va = some q := by
    obtain ⟨c,p,u',hc,ho,hr⟩ := readPA_of_some rd0
    rw [hr, okPA wk lA.1 lA.2 hc _ ho, hq]
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp rd0
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : State, s₂ = poke s q (~~~ old) := ⟨_, rfl⟩
  have hop : Step.Hop (seeReset s) (seeReset s₂) := by
    rw [hs₂, seeReset_poke]; exact poke_hop sys.os.dataBacked hw _
  have regs₂ : s₂.regs = s.regs := by rw [hs₂]; rfl
  have mem₂ : ∀ v, userMem s₂ v = el0ReadByte? (poke (seeReset s) q (~~~old)) v := by
    intro v
    show el0ReadByte? s₂ v = _
    rw [← SvebM1b.el0_seeReset, hs₂, seeReset_poke]
  have kp : ∀ v, untag v < 2^31 → (pageClass (vpn v * 4096)).isSome → physAt v ≠ physAt vaA →
      userMem s₂ v = userMem s v := by
    intro v hv hc ne'
    have ne : physAt v ≠ physAt va := by rw [hva]; exact ne'
    rw [mem₂, poke_read_other sys.rdd hr _ v (paNe wk hv hc hq ne)]
    exact SvebM1b.el0_seeReset s v
  have rdS : ∀ p, p = Places.p585.gpr[0] ∨ p = Places.p585.gpr[1] → ∀ i < 32,
      (el0ReadByte? (seeReset s) (p + 8 + BitVec.ofNat 64 i)).isSome := by
    intro p hp i hi
    rw [SvebM1b.el0_seeReset]
    exact Option.isSome_iff_exists.mpr ⟨_, atByte visit (ep.args p hp i hi)⟩
  have present : ∀ p, p = Places.p585.gpr[0] ∨ p = Places.p585.gpr[1] → ∀ i < 32,
      (userMem s₂ (p + 8 + BitVec.ofNat 64 i)).isSome := by
    intro p hp i hi
    rw [mem₂]
    by_cases h : IsaWitness.Std.Translate.el0ReadPA? (seeReset s) (p + 8 + BitVec.ofNat 64 i) = some q
    · rw [poke_read_at sys.rdd hr _ _ h (rdS p hp i hi)]; rfl
    · rw [poke_read_other sys.rdd hr _ _ h]; exact rdS p hp i hi
  have pcG : s.regs._PC = goalPC := visit.track.ready.atPC.trans pcGoal
  have sys₂ : CardEntryS goalPC Places.p585.gpr[0] Places.p585.gpr[1] s₂ :=
    sysPoke sys hop regs₂ pcG (rdS _ (.inl rfl)) (rdS _ (.inr rfl))
  have codeB : ∀ i < 140, let p := goalPC + BitVec.ofNat 64 i
      userMem s₂ p = some (virtualByte p) := by
    intro i hi
    obtain ⟨hv, hc, ne⟩ := codeFar ⟨i, hi⟩
    exact (kp _ hv hc ne).trans
      ((atByte visit (codePageCT0 ⟨i,hi⟩)).trans (congrArg some (ep.text i hi)))
  have walks₂ : CertiFFI.Card.Walk.Walks (seeReset state) (seeReset s₂) :=
    CertiFFI.Card.Walk.Walks.snoc wk hop
  obtain ⟨a0,a1,a2,a3,b0,b1,b2,b3,ent₂⟩ :=
    CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join.user sys₂ (by rw [regs₂]; exact pcG)
      (by rw [regs₂, visit.gpr]) (by rw [regs₂, visit.gpr]) (ret := Places.p585.gpr[30])
      (by rw [regs₂, visit.gpr]) ep.outside ep.lr ep.lowA ep.lowB
      (by rw [regs₂]; exact visit.bt ep.clear) walks₂ codeB present
  have quiet₂ := quietAt (s := s₂) (fun i hi => by
    obtain ⟨hv, hc, ne⟩ := csFar ⟨i, hi⟩
    exact (kp _ hv hc ne).trans
      ((atByte visit (csPageCT0 ⟨i,hi⟩)).trans (congrArg some (ep.rseq i hi))))
  have flags₂ : readLE (userMem s₂) (record.rseqArea + 16) 4 = some 0 := by
    apply ProcessChecks.zeroRead
    intro i hi
    obtain ⟨hv, hc, ne⟩ := flagsFar ⟨i, hi⟩
    exact (kp _ hv hc ne).trans
      ((atByte visit (flagsBytes ⟨i,hi⟩).1).trans (congrArg some (flagsBytes ⟨i,hi⟩).2))
  have env₂ : Environment record (SignerFootprint record) kernel s₂ :=
    ⟨by rw [regs₂]; exact x₁.env.level, by rw [regs₂]; exact x₁.env.pending, x₁.env.threads,
      x₁.env.signals, x₁.env.filter, x₁.env.installed, x₁.env.mode, quiet₂, x₁.env.isolated,
      x₁.env.registered, flags₂, x₁.env.tagged⟩
  let e₂ : LArgs := ⟨⟨⟨a0⟩,⟨a1⟩,⟨a2⟩,⟨a3⟩⟩,⟨⟨b0⟩,⟨b1⟩,⟨b2⟩,⟨b3⟩⟩,
    Places.p585.gpr[0],Places.p585.gpr[1],Places.p585.gpr[30]⟩
  have x₂ : XL record e₂ kernel s₂ := by
    refine ⟨env₂, footprint ep.lowA ep.lowB, ep.left, ep.right, linkCT0, ?_, ent₂, sys₂,
      EntryTransfer.resident_of_entry ent₂⟩
    show (userRegs s₂).sp.toNat % 16 = 0
    rw [hs₂, userRegs_poke]
    exact x₁.stack
  have core₂ : OnCore s₂ := by subst hs₂; exact core₁
  have acc₂ : InitialAccess record kernel s₂ := accessOfResetWalk (bt := .seal) walks₂
  have differ : e₁.a ≠ e₂.a := by
    intro h
    have w1 := x₁.entry.objA 0 (by decide)
    have w2 := ent₂.objA 0 (by decide)
    rw [hpa] at w1
    have m1 : (CertiFFI.Card.OS.Standard.abiView (userSide s)).mem
        (IsaWitness.Std.UserView.Abi.addr Places.p585.gpr[0] (8 + 8 * 0)) = some old := by
      show el0ReadByte? s _ = _
      rw [← SvebM1b.el0_seeReset]; rw [hva] at hold; exact hold
    have m2 : (CertiFFI.Card.OS.Standard.abiView (userSide s₂)).mem
        (IsaWitness.Std.UserView.Abi.addr Places.p585.gpr[0] (8 + 8 * 0)) = some (~~~old) := by
      show userMem s₂ _ = _
      rw [mem₂]
      have h' := poke_read_at sys.rdd hr (~~~old) va hr rd0
      rw [hva] at h'
      exact h'
    have l1 := lowByte w1 m1
    have l2 := lowByte w2 m2
    have eq : e₁.a.w0.toBitVec = a0 := by rw [h]
    simp only [List.getD_cons_zero] at l1 l2
    rw [eq] at l1
    exact not_ne_self old (BitVec.eq_of_toNat_eq (by omega))
  have pol₁ : Policy (limbSec g0 g1 s) goalPC s := policyAt wk wk sys.rdd rdS
  have pol₂ : Policy (limbSec g0 g1 s) goalPC s₂ := policyAt wk walks₂ sys₂.rdd (by
    intro p hp i hi
    rw [SvebM1b.el0_seeReset]
    exact present p hp i hi)
  have secq : limbSec g0 g1 s q := by
    obtain ⟨c,p,u',hc,ho,hr'⟩ := readPA_of_some rd0
    have pq : p = q := Option.some.inj (hr'.symm.trans hr)
    subst pq
    rw [hva] at hc ho
    exact ⟨g0, .inl rfl, 0, by decide, c, (cfg_seeReset s _).symm.trans hc, p, u', ho, rfl⟩
  have low : IsaWitness.Std.TwoRun.Low (ct0Lab (limbSec e₁.pa e₁.pb s) 0) s s₂ := by
    rw [hpa, hpb]
    refine ⟨?_, by rw [hs₂]; rfl, by rw [hs₂]; rfl, ?_, trivial, trivial⟩
    · rw [regs₂]; exact fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _
    · intro x hx
      have nx : q ≠ x := fun e => hx (e ▸ secq)
      rw [hs₂, poke_mem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
        Std.ExtHashMap.getElem?_insert]
      simp [nx]
  have content : IsaWitness.Std.Leak.UserContentRegsEq s.regs s₂.regs := by
    rw [regs₂]; exact (IsaWitness.Std.Leak.userContentOf_self s.regs).symm
  refine ⟨record, kernel, kernel, s, s₂, e₁, e₂, ⟨⟨x₁, core₁⟩, ⟨x₂, core₂⟩, ⟨acc₁, acc₂⟩,
    hpa, hpb, hret, ?_, low, content, by rw [regs₂]; exact ⟨rfl, rfl, rfl⟩⟩, differ⟩
  rw [hpa, hpb]
  exact ⟨pol₁, pol₂⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
