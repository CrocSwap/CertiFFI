/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpResDefs
public import CertiFFI.Card.Execution.Release.Export.FaultQuantity
public import CertiFFI.Card.Bridge.Release.TwoRun.PairReadScopeAF
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserPairFault
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserReadRegs
public import CertiFFI.Card.Rules.Release.Export.GprLoadAccess
public import CertiFFI.Card.Bridge.Release.Export.UserReadAlignProjection
public import CertiFFI.Card.Bridge.Release.Instruction.Lanes.ReadTerminal
public import CertiFFI.Card.Rules.Release.Export.SvebLdp
public import CertiFFI.Card.Rules.Release.Export.SvebSiteMem
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Card.Rules.Release.TwoRun.DataBackedFrame
public import CertiFFI.Card.Rules.Release.Export.SvebLdpStep
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import CertiFFI.Card.Bridge.Cycle.Export.S3CallSub
public import CertiFFI.Card.Bridge.Cycle.Export.UserL5DReadPairErrorCalls
public import CertiFFI.Card.Execution.Release.Export.SveStoreTaken
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.CallNoSee
public import CertiFFI.Card.Rules.Release.Export.CardFetchAbortExit
public import CertiFFI.Card.Execution.Release.Export.L5CProjections
public import CertiFFI.Card.Execution.Release.Export.FetchFaultAt
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.SveV1.EntryBranch
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.ArchFacts
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.C3

/-!
# D2376 V2d-2b: LDP residency (`LdpRes`) from the LDP program's ok run

At a cycle start `u` (the card's S3 bundle), at an `ldp` site (`LdpOffset`, 64-bit, `Xn ≠ SP`), if
the exec state's case program returns `.ok` then every byte of the 16-byte pair read at
`Xn + offset` (read at `u`) is visible to `el0ReadByte? u`, at any alignment: an 8-aligned pair
read is one quantity or two 8-byte halves (`ReadResidentCross.pair_resident`), a misaligned one is
read byte by byte (`ReadResidentCross.byte_resident`). `ldp_res_of_cycle` states it at the card's
hypotheses (a user cycle ending at EL0). EL2&0 (VHE host) regime only.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

section ReadResident
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak
variable [IsaWitness.ModelIface.Step.StepFacts]
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

/-- **Read ok ⇒ translation ok.** A single-quantity, aligned EL0 data read (single or pair) that
returns `.ok` had a successful translation of its first byte. -/
private theorem read_okResult {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg}
    (ready : CycleExecReady s ∧ ExecFrame s.regs) (scope : InScope s va acc c)
    (host : c.regime = .Regime_EL20) (load : DataLoadAcc acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (pair : Bool)
    (aligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
      = true)
    {v : BitVec (n * 8)} (hr : Mem_read__2 va n acc pair false s = .ok v t) :
    ∃ pa u, okResult (translate c (memOf s) (accessOf acc true) va) = some (pa, u) := by
  have data : (accessOf acc true).fetch = false := by
    rcases load.data with e | e <;> unfold accessOf <;> rw [e] <;> rfl
  rcases dataTranslation_cases c (memOf s) _ va data with
    ⟨alt, pa, attrs, ng, gp, alts, ok⟩ | faults
  · refine ⟨pa, alt.update, ?_⟩
    unfold okResult
    rw [alts]
    cases alt with
    | mk outcome update => simp only at ok; subst ok; rfl
  · exfalso
    rw [← aligned] at faults
    have ht := CertiFFI.Card.Execution.Std.Leak.abort_terminal_readyV3 (n := n) ready scope host load.data _ faults
    obtain ⟨t', ab, -⟩ :=
      memRead2_data_quantity_fault_taken_with_terminal (terminal := fun _ => True)
        memory width whole pair
        (fun t _ => by
          simpa only [aligned, Bool.not_true, Bool.false_eq_true, ite_false] using
            (_root_.IsaWitness.Std.Translate.Proof.Runs.pure
              ⟨rfl, IsaWitness.Std.Translate.Proof.Frame.refl t⟩ :
              Runs (pure false) t
                (fun b u => b = false ∧ IsaWitness.Std.Translate.Proof.Frame t u)))
        quantity
        (fun x fr => by
          obtain ⟨ad, u, h1, h2, t, h3, -⟩ := ht x fr
          exact ⟨ad, u, h1, h2, t, h3, trivial⟩)
    rw [hr] at ab
    cases ab

/-- The EL0 read view's access. -/
private abbrev el0Acc : Access := { fetch := false, read := true, write := false, aligned := true }

omit asf sl in
/-- A data translation with an ok alternative has that alternative as its `okResult`. -/
private theorem okResult_of_mem_ok {c : Cfg} {m : PhysMem} {acc : Access} {va : BitVec 64}
    (data : acc.fetch = false) {alt : Alt} (h : alt ∈ (translate c m acc va).alts)
    {pa : Nat} {a : Attrs} {g : Bool} {p : _} (hok : alt.outcome = .ok pa a g p) :
    okResult (translate c m acc va) = some (pa, alt.update) := by
  rcases dataTranslation_cases c m acc va data with ⟨alt0, pa0, a0, g0, p0, alts, ok0⟩ | faults
  · rw [alts] at h
    rw [List.mem_singleton] at h
    subst h
    unfold okResult
    rw [alts]
    cases alt with
    | mk outcome update => simp only at hok ok0; subst hok; rfl
  · obtain ⟨k, l, hf⟩ := faults alt h
    rw [hf] at hok
    cases hok

omit [IsaWitness.ModelIface.Step.StepFacts] asf sl in
/-- **One lane is visible.** From an ok EL0 read translation of `x` and `DataMemoryBacked`, every
byte `x + i` of the same 16-byte quantity is visible to `el0ReadByte?`, and backed RAM. -/
private theorem lane_backed [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s : State}
    (backed : DataMemoryBacked s) {x : BitVec 64} {c : Cfg} (cfg : cfgAt s x = some c)
    {pa : Nat} {u : Option LeafUpdate}
    (ok : okResult (translate c (memOf s) el0Acc x) = some (pa, u)) (i : Nat)
    (hi : x.toNat % 16 + i < 16) :
    (el0ReadByte? s (x + BitVec.ofNat 64 i)).isSome ∧ BackedRam s (pa + i) ∧
      pa + i + 1 ≤ 2 ^ 56 := by
  obtain ⟨cfg', ok'⟩ := translateLaneQ s x c _ cfg pa u ok i hi
  obtain ⟨attrs, nG, gp, alts⟩ := _root_.IsaWitness.Std.UserView.okResult_singleton _ _ _ ok'
  have pb := backed.pageBacked (x + BitVec.ofNat 64 i) c cfg' _ rfl _
    (by rw [alts]; exact List.mem_singleton_self _) (pa + i) attrs nG gp rfl
  have bk := pb.2 ((pa + i) % 4096) (Nat.mod_lt _ (by decide))
  have eq : pageBase (pa + i) + (pa + i) % 4096 = pa + i := by unfold pageBase; omega
  rw [eq] at bk
  refine ⟨?_, bk, ?_⟩
  · unfold el0ReadByte?
    rw [cfg']
    simp only [bind, Option.bind, ok', bk.2, need, Bool.not_false, ite_true]
    cases u with
    | none => exact bk.1
    | some u =>
      exact (IsaWitness.Release.TwoRun.PairReadScopeAF.isSome_applyUpdate_iff _ _ _ _).mpr
        (Or.inl bk.1)
  · have := pb.1
    unfold pageBase at this
    omega

/-- **Read ok ⇒ resident (V2d-1a).** Under `DataMemoryBacked`, every byte of a successful aligned
in-quantity EL0 data read (single or pair) is visible to the EL0 read view. -/
private theorem read_resident [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s t : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (ready : CycleExecReady s ∧ ExecFrame s.regs) (scope : InScope s va acc c)
    (host : c.regime = .Regime_EL20) (load : DataLoadAcc acc) (memory : MemPremises s)
    (backed : DataMemoryBacked s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (inq : va.toNat % 16 + n ≤ 16)
    (pair : Bool)
    (aligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
      = true)
    (view : accessOf acc true = { fetch := false, read := true, write := false, aligned := true })
    {v : BitVec (n * 8)} (hr : Mem_read__2 va n acc pair false s = .ok v t) :
    ∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome := by
  have n1 : 1 ≤ n := by omega
  obtain ⟨pa, u, ok⟩ := read_okResult ready scope host load memory whole width
    (_root_.IsaWitness.Std.Mem.Store.inQuantity16_of inq n1) pair aligned hr
  rw [view] at ok
  intro i hi
  exact (lane_backed backed scope.cfg ok i (by omega)).1

end ReadResident

section ReadResidentCross
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle (DataMemoryBacked BackedRam)
open IsaWitness.Std.UserView (CycleExecReady)
open IsaWitness.Std.Cycle.Proof (ExecFrame)
variable [IsaWitness.ModelIface.Step.StepFacts]

open IsaWitness.Release.TwoRun.PairReadScopeAF in
/-- **Crossing pair read ok ⇒ resident (V2d-1b).** An aligned EL0 GPR pair read of 16 bytes whose
start is 8 mod 16 (so it splits into two 8-byte halves) that returns `.ok` read only bytes visible
to `el0ReadByte?` at its start state: the first half's translation was ok at `s`, and the second
half's, made after the first half's access-flag update, was ok at `s` too (`translate_corr`). -/
private theorem cross_resident [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {T : State → Prop} {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c₁ c₂ : Cfg}
    (scope : InScope s va acc c₁) (data : DataLoadAcc acc) (memory : MemPremises s)
    (backed : DataMemoryBacked s)
    (aligned : isAligned va 8 = true) (mid : va.toNat % 16 = 8)
    (gpr : acc.acctype = .AccessType_GPR) (little : runVal (BigEndian acc.acctype) s = some false)
    (view : accessOf acc true = el0Acc)
    (scope₂ : ∀ alt₁ ∈ (translate c₁ (memOf s) (accessOf acc true) va).alts,
      InScope { s with mem := applyUpdate c₁.ee s.mem alt₁.update }
        (BitVec.addInt va (readHalf 16)) acc c₂)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith T t acc) :
    (∀ (v : BitVec (16 * 8)) (t : State), Mem_read__2 va 16 acc true false s = .ok v t →
      ∀ i < 16, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome) ∧
    (∀ (e : Sail.Error ArmFull.exception) (t : State),
      Mem_read__2 va 16 acc true false s = .error e t →
      e = .User (.Error_ExceptionTaken ()) ∧ T t) := by
  have crosses : ¬ inQuantity16 va 16 := fun h => by
    have := _root_.IsaWitness.Std.Mem.Store.inQuantity16_toNat h (by decide) (by decide)
    omega
  have h8 : readHalf 16 = 8 := by rw [_root_.IsaWitness.Std.Mem.Store.readHalf_eq]
  have halfWidth : readHalf 16 = 1 ∨ readHalf 16 = 2 ∨ readHalf 16 = 4 ∨ readHalf 16 = 8 ∨
      readHalf 16 = 16 := by rw [h8]; decide
  have hw : (accessOf acc true).write = false := by rw [view]
  have noFetch : (accessOf acc true).fetch = false := by rw [view]
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (_root_.IsaWitness.Std.Mem.Store.runVal_regs
        (_root_.IsaWitness.Std.Mem.Store.alignmentEnforced_det s scope.execEL0) regs).trans
        memory.noAlignCheck⟩
  -- the backing of one half, from `DataMemoryBacked` at `s`
  have halfBase : ∀ {x : BitVec 64} {c : Cfg}, cfgAt s x = some c → x.toNat % 16 + 8 ≤ 16 →
      ∀ alt ∈ (translate c (memOf s) (accessOf acc true) x).alts, ∀ pa a g p,
        alt.outcome = .ok pa a g p →
        (∀ i < 8, BackedRam s (pa + i)) ∧ pa + 8 ≤ 2 ^ 56 := by
    intro x c cfg hx alt halt pa a g p hok
    have ok := okResult_of_mem_ok noFetch halt hok
    rw [view] at ok
    refine ⟨fun i hi => (lane_backed backed cfg ok i (by omega)).2.1, ?_⟩
    have := (lane_backed backed cfg ok 7 (by omega)).2.2
    omega
  have toReadBacked : ∀ {m : Std.ExtHashMap Nat (BitVec 8)} {pa : Nat} (st : State),
      (∀ x, (s.mem.get? x).isSome = true → (m.get? x).isSome = true) →
      (∀ i < 8, BackedRam s (pa + i)) → st.mem = m → ReadBacked 8 pa st := by
    intro m pa st mono hb hst i hi
    rw [hst]
    exact Option.isSome_iff_exists.mp (mono _ (hb i hi).1)
  have monoUpd : ∀ (ee : Bool) (u : Option LeafUpdate) (m : Std.ExtHashMap Nat (BitVec 8)) x,
      (m.get? x).isSome = true → ((applyUpdate ee m u).get? x).isSome = true := by
    intro ee u m x h
    cases u with
    | none => exact h
    | some u => exact (isSome_applyUpdate_iff _ _ _ _).mpr (Or.inl h)
  have firstQuantity : inQuantity16 va (readHalf 16) := by
    rw [h8]; exact _root_.IsaWitness.Std.Mem.Store.inQuantity16_of (by omega) (by decide)
  have va₂mod : (BitVec.addInt va (readHalf 16)).toNat % 16 = 0 := by
    rw [_root_.IsaWitness.Std.Mem.Store.addInt_natCast, h8]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have secondQuantity : inQuantity16 (BitVec.addInt va (readHalf 16)) (readHalf 16) := by
    rw [h8]; exact _root_.IsaWitness.Std.Mem.Store.inQuantity16_of (by rw [← h8]; omega)
      (by decide)
  have lanes₂ : ∀ j, (BitVec.addInt va (readHalf 16)) + BitVec.ofNat 64 j =
      va + BitVec.ofNat 64 (8 + j) := by
    intro j
    rw [_root_.IsaWitness.Std.Mem.Store.addInt_natCast, h8, BitVec.add_assoc, ← BitVec.ofNat_add]
  have raw := read2_alignedPairCross_with_terminal_R (terminal := T)
    (∀ i < 16, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome) scope data memory (Or.inr rfl)
    aligned crosses gpr little
    (fun t => ∃ low, ReadPost s (translate c₁ (memOf s) (accessOf acc true) va) c₁.ee
      (readHalf 16) low t) ?_ ?_
  case refine_1 =>
    intro t frame
    have translated :=
      _root_.IsaWitness.Std.Translate.Proof.inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have runHalf := memSingleRead_dataChunk_normal_or_fault_with_terminal translated halfWidth data
        true firstQuantity (premises frame.1) (fun _ => rfl)
      (by
        rw [sameMem]
        intro alt member pa attrs ng gp outcome
        obtain ⟨hb, wrap⟩ := halfBase scope.cfg (by omega) alt member pa attrs ng gp outcome
        refine ⟨fun i hi => (hb i (by rw [h8] at hi; exact hi)).2, by rw [h8]; exact wrap, ?_⟩
        rw [h8]
        exact toReadBacked _ (fun x hx => monoUpd _ _ _ x (by rw [frame.2.1]; exact hx)) hb rfl)
      (entry t frame.1)
    unfold AArch64_MemSingle_read
    dsimp only
    rcases runHalf with ⟨val, u, completed, post⟩ | fault
    · rw [sameMem] at post
      have same : u.regs = t.regs := by
        obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
        exact regs
      exact Or.inl ⟨val, u, completed, same.trans frame.1, val,
        _root_.IsaWitness.Std.Mem.Store.ReadPost.before frame post⟩
    · exact Or.inr fault
  case refine_2 =>
    intro t regs post
    obtain ⟨low, alt₁, halt₁, pa₁, a₁, g₁, p₁, hok₁, tregs, tmem, -⟩ := post
    have sc₂ := scope₂ alt₁ halt₁
    have here : InScope t (BitVec.addInt va (readHalf 16)) acc c₂ :=
      _root_.IsaWitness.Std.Translate.Proof.inScope_same_regs_mem sc₂ tregs tmem
    have cfg₂ : cfgAt s (BitVec.addInt va (readHalf 16)) = some c₂ :=
      (IsaWitness.Release.TwoRun.cfgAt_with_mem s _ _).symm.trans sc₂.cfg
    -- the second half's ok translations after the update were ok at `s`
    have corr : ∀ alt' ∈ (translate c₂ (memOf t) (accessOf acc true)
        (BitVec.addInt va (readHalf 16))).alts, ∀ pa a g p, alt'.outcome = .ok pa a g p →
        ∃ alt ∈ (translate c₂ (memOf s) (accessOf acc true)
            (BitVec.addInt va (readHalf 16))).alts,
          alt.outcome = .ok pa a g p := by
      intro alt' halt' pa a g p hok
      have memT : memOf t = memOf { s with mem := applyUpdate c₁.ee s.mem alt₁.update } := by
        unfold memOf; rw [tmem]
      rw [memT] at halt'
      cases hu : alt₁.update with
      | none =>
        rw [hu] at halt'
        exact ⟨alt', by simpa only [applyUpdate] using halt', hok⟩
      | some u₁ =>
        obtain ⟨a0, ha8, hha0, hform⟩ :=
          translate_read_update_spec c₁ (memOf s) _ va hw halt₁ hu
        rw [hform] at halt'
        have hsh := IsaWitness.Export.C3.cfgAtSharedWalkControls s _ va c₂ c₁ cfg₂ scope.cfg
        have hst : AFStep c₂.ee s
            { s with mem := applyUpdate c₂.ee s.mem (leafUpdate a0 (readDesc (memOf s) c₂.ee a0)
              true false) } := by
          rw [hsh.2.1]; exact afStep_self_leaf c₁.ee s ha8
        rw [← hsh.2.1] at halt'
        obtain ⟨alt, halt, hokf, -⟩ :=
          translate_corr c₂ s _ _ _ (hsh.2.2.1.trans hha0) hw hst halt'
        exact ⟨alt, halt, hokf _ _ _ _ hok⟩
    have runHalf := memSingleRead_dataChunk_normal_or_fault_with_terminal here halfWidth data true
        secondQuantity (premises regs) (fun _ => rfl)
      (by
        intro alt' member pa attrs ng gp outcome
        obtain ⟨alt, halt, hok⟩ := corr alt' member pa attrs ng gp outcome
        obtain ⟨hb, wrap⟩ := halfBase cfg₂ (by omega) alt halt pa attrs ng gp hok
        refine ⟨fun i hi => (hb i (by rw [h8] at hi; exact hi)).2, by rw [h8]; exact wrap, ?_⟩
        rw [h8]
        exact toReadBacked _ (fun x hx => monoUpd _ _ _ x (by rw [tmem]; exact monoUpd _ _ _ x hx))
          hb rfl)
      (entry t regs)
    unfold AArch64_MemSingle_read
    dsimp only
    rcases runHalf with ⟨val, u, completed, post₂⟩ | fault
    · obtain ⟨alt₂, halt₂, pa₂, a₂, g₂, p₂, hok₂, same, -⟩ := post₂
      refine Or.inl ⟨val, u, completed, same.trans regs, ?_⟩
      intro i hi
      by_cases lo : i < 8
      · have ok₁ := okResult_of_mem_ok noFetch halt₁ hok₁
        rw [view] at ok₁
        exact (lane_backed backed scope.cfg ok₁ i (by omega)).1
      · obtain ⟨alt, halt, hok⟩ := corr alt₂ halt₂ pa₂ a₂ g₂ p₂ hok₂
        have ok₂ := okResult_of_mem_ok noFetch halt hok
        rw [view] at ok₂
        have := (lane_backed backed cfg₂ ok₂ (i - 8) (by omega)).1
        rwa [lanes₂, show 8 + (i - 8) = i by omega] at this
    · exact Or.inr fault
  refine ⟨fun v t hr => ?_, fun e t hr => ?_⟩
  · rcases raw with ⟨_, _, _, _, hR⟩ | ⟨fin, fault, -⟩
    · exact hR
    · rw [hr] at fault
      cases fault
  · rcases raw with ⟨_, _, hok, -⟩ | ⟨fin, fault, hT⟩
    · rw [hr] at hok; cases hok
    · rw [hr] at fault; cases fault; exact ⟨rfl, hT⟩

/-- **In-quantity pair read error ⇒ taken, with the terminal (V2g).** An aligned 16-byte EL0 GPR
pair read inside one 16-byte quantity that errors raised `ExceptionTaken`, and its final state
satisfies the data-abort terminal `T` (`memRead2_pair_quantity_normal_or_fault_with_terminal`; the
ok alternatives are backed RAM by `DataMemoryBacked`). -/
private theorem quantity_taken [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {T : State → Prop} {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s)
    (backed : DataMemoryBacked s) (gpr : acc.acctype = .AccessType_GPR)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (view : accessOf acc true = el0Acc) (aligned : isAligned va 8 = true)
    (inq : inQuantity16 va 16) (entry : DataAbortEntryWith T s acc)
    {e : Sail.Error ArmFull.exception} {t : State}
    (hr : Mem_read__2 va 16 acc true false s = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧ T t := by
  have noFetch : (accessOf acc true).fetch = false := by rw [view]
  have q0 := _root_.IsaWitness.Std.Mem.Store.inQuantity16_toNat inq (by decide) (by decide)
  have al8 : isAligned va (16 / 2) = true := aligned
  have raw := memRead2_pair_quantity_normal_or_fault_with_terminal (terminal := T) scope data
    gpr unordered memory (Or.inr rfl) inq little ?_ entry
  · rcases raw with ⟨_, _, hok, -⟩ | ⟨fin, fault, hT⟩
    · rw [hr] at hok; cases hok
    · rw [hr] at fault; cases fault; exact ⟨rfl, hT⟩
  · intro alt halt pa attrs ng gp hok
    rw [al8] at halt
    have ok := okResult_of_mem_ok noFetch halt hok
    rw [view] at ok
    refine ⟨fun i hi => (lane_backed backed scope.cfg ok i (by omega)).2.1.2, ?_, ?_⟩
    · have := (lane_backed backed scope.cfg ok 15 (by omega)).2.2
      omega
    · intro i hi
      have bk := (lane_backed backed scope.cfg ok i (by omega)).2.1
      apply Option.isSome_iff_exists.mp
      cases hu : alt.update with
      | none => simpa only [applyUpdate] using bk.1
      | some u =>
        exact (IsaWitness.Release.TwoRun.PairReadScopeAF.isSome_applyUpdate_iff _ _ _ _).mpr
          (Or.inl bk.1)

omit [IsaWitness.ModelIface.Step.StepFacts] in
open IsaWitness.Release.TwoRun.PairReadScopeAF in
/-- Access-flag steps compose. -/
private theorem afStep_trans {ee : Bool} {s m t : State} (h1 : AFStep ee s m)
    (h2 : AFStep ee m t) : AFStep ee s t := by
  obtain ⟨r1, d1, p1, e1⟩ := h1
  obtain ⟨r2, d2, p2, e2⟩ := h2
  refine ⟨r2.trans r1, fun a ha => ⟨fun k hk => ((d2 a ha).1 k hk).trans ((d1 a ha).1 k hk),
    fun h => (d2 a ha).2 ((d1 a ha).2 h)⟩, fun x hx => p2 x (p1 x hx), fun a ha => ?_⟩
  rcases e2 a ha with h | h
  · rcases e1 a ha with h' | h'
    · exact .inl (h.trans h')
    · exact .inr fun j hj => p2 _ (h' j hj)
  · exact .inr h

omit [IsaWitness.ModelIface.Step.StepFacts] in
open IsaWitness.Release.TwoRun.PairReadScopeAF in
/-- An access-flag step depends on the target's registers and memory only. -/
private theorem afStep_congr {ee : Bool} {s t t' : State} (h : AFStep ee s t)
    (hr : t'.regs = t.regs) (hm : t'.mem = t.mem) : AFStep ee s t' := by
  have hmo : memOf t' = memOf t := by unfold memOf; rw [hm]
  obtain ⟨r, d, p, e⟩ := h
  exact ⟨hr.trans r, by rw [hmo]; exact d, by rw [hm]; exact p, by rw [hmo, hm]; exact e⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- A data translation's normal alternative is also one of the aligned access's (the alignment
flag only adds Device alignment faults). -/
private theorem translate_flag_ok {c : Cfg} {m : PhysMem} {a : Access} (hf : a.fetch = false)
    {va : BitVec 64} {alt : Alt} (halt : alt ∈ (translate c m a va).alts) {pa : Nat}
    {at' : Attrs} {g p : Bool} (hok : alt.outcome = .ok pa at' g p) :
    alt ∈ (translate c m { a with aligned := true } va).alts := by
  have hv : c.vaOutOfRange { a with aligned := true } va = c.vaOutOfRange a va := rfl
  unfold translate at halt ⊢
  rw [hv]
  split at halt
  · simp only [List.mem_singleton] at halt; subst halt; cases hok
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ite_false]
    dsimp only at halt ⊢
    rcases hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with ⟨reads, w⟩
    rw [hw] at halt
    cases w with
    | error e =>
      simp only [List.mem_singleton] at halt; subst halt; cases hok
    | ok q =>
      obtain ⟨level, ad, d, tp⟩ := q
      dsimp only at halt ⊢
      simp only [hf] at halt ⊢
      split at halt
      · exfalso
        simp only [List.mem_flatMap, List.mem_map] at halt
        obtain ⟨_, _, _, _, rfl⟩ := halt
        cases hok
      · simpa [Cfg.attrs, hf] using halt

open IsaWitness.Release.TwoRun.PairReadScopeAF in
/-- **Misaligned pair read ok ⇒ resident (V2d unaligned).** A GPR pair read of 16 bytes whose
start is not 8-aligned crosses its 16-byte quantity, so the model reads it byte by byte
(`memRead2_byteCross_of_guard_with_terminal`); each lane's translation is made after the earlier
lanes' access-flag updates (`AFStep` from `s`), and its normal outcome was one at `s` too
(`translate_corr`), so every byte read is in the EL0 view at `s`. -/
private theorem byte_resident [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {T : State → Prop} {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c₀ : Cfg}
    (scope : InScope s va acc c₀)
    (scopes : ∀ i < 16, ∃ c, InScope s (va + BitVec.ofNat 64 i) acc c)
    (data : DataLoadAcc acc) (memory : MemPremises s) (backed : DataMemoryBacked s)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (gpr : acc.acctype = .AccessType_GPR) (view : accessOf acc true = el0Acc)
    (misaligned : va.toNat % 8 ≠ 0)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith T t acc) :
    (∀ (v : BitVec (16 * 8)) (t : State), Mem_read__2 va 16 acc true false s = .ok v t →
      ∀ i < 16, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome) ∧
    (∀ (e : Sail.Error ArmFull.exception) (t : State),
      Mem_read__2 va 16 acc true false s = .error e t →
      e = .User (.Error_ExceptionTaken ()) ∧ T t) := by
  have hwA : ∀ al, (accessOf acc al).write = false := fun _ => by
    have : (accessOf acc true).write = false := by rw [view]
    exact this
  have noFetchA : ∀ al, (accessOf acc al).fetch = false := fun _ => by
    have : (accessOf acc true).fetch = false := by rw [view]
    exact this
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (_root_.IsaWitness.Std.Mem.Store.runVal_regs
        (_root_.IsaWitness.Std.Mem.Store.alignmentEnforced_det s scope.execEL0) regs).trans
        memory.noAlignCheck⟩
  have monoUpd : ∀ (ee : Bool) (u : Option LeafUpdate) (m : Std.ExtHashMap Nat (BitVec 8)) x,
      (m.get? x).isSome = true → ((applyUpdate ee m u).get? x).isSome = true := by
    intro ee u m x h
    cases u with
    | none => exact h
    | some u => exact (isSome_applyUpdate_iff _ _ _ _).mpr (Or.inl h)
  have mis : IsAligned__1 va (if true then Int.toNatChecked ((16 : Int).ediv 2) else (16 : Int))
      = false :=
    _root_.IsaWitness.Std.Mem.Store.readAlignment (pair := true) (aligned := false)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ => Or.inr rfl)
      (by unfold isAligned; simpa using misaligned)
  have crosses : ¬ inQuantity16 va 16 := fun h => by
    have := _root_.IsaWitness.Std.Mem.Store.inQuantity16_toNat h (by decide) (by decide)
    omega
  have noHalves : (acc.acctype == .AccessType_ASIMD && 16 == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  have raw := memRead2_byteCross_of_guard_with_terminal (terminal := T) scope data
    memory
    (fun _ frame => IsaWitness.Std.Mem.Store.unalignedFaultsL_run scope data notOrdered memory
      frame.1)
    (Or.inr (Or.inr (Or.inr rfl))) true mis crosses noHalves
    (fun i regs mem => ∀ t' : State, t'.regs = regs → t'.mem = mem →
      AFStep c₀.ee s t' ∧ (c₀.ha = false → t'.mem = s.mem) ∧
      ∀ j < i, (el0ReadByte? s (va + BitVec.ofNat 64 j)).isSome) ?_ ?_
  case refine_1 =>
    intro t' hr' hm'
    exact ⟨afStep_congr (afStep_refl _ s) hr' hm', fun _ => hm',
      fun j hj => absurd hj (by omega)⟩
  case refine_2 =>
    intro i hi al t regs V
    obtain ⟨hst, hmem, hprev⟩ := V t rfl rfl
    obtain ⟨cy, scy⟩ := scopes i hi
    have hsh := IsaWitness.Export.C3.cfgAtSharedWalkControls s _ va cy c₀ scy.cfg scope.cfg
    have hstY : AFStep cy.ee s t := by rw [hsh.2.1]; exact hst
    have corr :
        ∀ alt' ∈ (translate cy (memOf t) (accessOf acc al) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt'.outcome = .ok pa a g p →
        ∃ alt ∈ (translate cy (memOf s) (accessOf acc al) (va + BitVec.ofNat 64 i)).alts,
          alt.outcome = .ok pa a g p := by
      intro alt' halt' pa a g p hok
      cases hha : cy.ha
      · have hm : memOf t = memOf s := by
          unfold memOf; rw [hmem (by rw [← hsh.2.2.1]; exact hha)]
        rw [hm] at halt'
        exact ⟨alt', halt', hok⟩
      · obtain ⟨alt, halt, hokf, -⟩ := translate_corr cy s t _ _ hha (hwA al) hstY halt'
        exact ⟨alt, halt, hokf _ _ _ _ hok⟩
    have resS :
        ∀ alt ∈ (translate cy (memOf s) (accessOf acc al) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
        (el0ReadByte? s (va + BitVec.ofNat 64 i + BitVec.ofNat 64 0)).isSome ∧
          BackedRam s (pa + 0) ∧ pa + 0 + 1 ≤ 2 ^ 56 := by
      intro alt halt pa a g p hok
      have h1 :
          alt ∈ (translate cy (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).alts :=
        translate_flag_ok (noFetchA al) halt hok
      have ok := okResult_of_mem_ok (noFetchA true) h1 hok
      rw [view] at ok
      exact lane_backed backed scy.cfg ok 0 (by omega)
    have here : InScope t (va + BitVec.ofNat 64 i) acc cy :=
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.inScope_transport scy
        regs (translate_reads_eq10 cy _ _ _ _ fun a ha => (hstY.2.1 a ha).1) hstY.2.2.1
    have runLane :=
      memSingleRead_dataChunk_normal_or_fault_with_terminal (terminal := T)
      here (Or.inl rfl) data al
      (_root_.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (Or.inl rfl)
        (by rw [isAligned, Nat.mod_one]; rfl))
      (premises regs) (fun on => by rw [notOrdered] at on; cases on)
      (by
        intro alt' member pa attrs ng gp outcome
        obtain ⟨alt, halt, hok⟩ := corr alt' member pa attrs ng gp outcome
        obtain ⟨-, hb, wrap⟩ := resS alt halt pa attrs ng gp hok
        refine ⟨fun k hk => ?_, by omega, fun k hk => ?_⟩
        · obtain rfl : k = 0 := by omega
          exact hb.2
        · obtain rfl : k = 0 := by omega
          exact Option.isSome_iff_exists.mp (monoUpd _ _ _ _ (hstY.2.2.1 _ hb.1)))
      (entry t regs)
    rcases runLane with ⟨val, u, completed, post⟩ | fault
    · obtain ⟨alt', halt', pa, a, g, p, hok, uregs, umem, -⟩ := post
      refine Or.inl ⟨val, u, completed, uregs.trans regs, ?_⟩
      intro t' hr' hm'
      have stepTU : AFStep c₀.ee t t' := by
        cases hu : alt'.update with
        | none =>
          rw [hu] at umem
          exact afStep_congr (afStep_refl _ t) (hr'.trans uregs) (hm'.trans umem)
        | some u1 =>
          obtain ⟨a0, ha8, -, hform⟩ :=
            translate_read_update_spec cy (memOf t) _ _ (hwA al) halt' hu
          rw [hform] at umem
          have := afStep_congr (t := { t with
              mem := applyUpdate cy.ee t.mem
                (leafUpdate a0 (readDesc (memOf t) cy.ee a0) true false) })
            (afStep_self_leaf cy.ee t ha8) (hr'.trans uregs) (hm'.trans umem)
          rwa [hsh.2.1] at this
      refine ⟨afStep_trans hst stepTU, fun h0 => ?_, fun j hj => ?_⟩
      · cases hu : alt'.update with
        | none =>
          rw [hu] at umem
          exact (hm'.trans umem).trans (hmem h0)
        | some u1 =>
          obtain ⟨-, -, hha0, -⟩ :=
            translate_read_update_spec cy (memOf t) _ _ (hwA al) halt' hu
          rw [hsh.2.2.1, h0] at hha0
          cases hha0
      · by_cases hji : j < i
        · exact hprev j hji
        · obtain rfl : j = i := by omega
          obtain ⟨alt, halt, hokS⟩ := corr alt' halt' pa a g p hok
          have := (resS alt halt pa a g p hokS).1
          simpa using this
    · exact Or.inr fault
  refine ⟨fun v t hr => ?_, fun e t hr => ?_⟩
  · rcases raw with ⟨_, t', -, -, V⟩ | ⟨fin, fault, -⟩
    · exact (V t' rfl rfl).2.2
    · rw [hr] at fault
      cases fault
  · rcases raw with ⟨_, _, hok, -⟩ | ⟨fin, fault, hT⟩
    · rw [hr] at hok; cases hok
    · rw [hr] at fault; cases fault; exact ⟨rfl, hT⟩

/-- **An 8-aligned LDP pair read that returns ok read resident bytes.** The EL0 GPR load pair read
(`Mem.accGPR0 .MemOp_LOAD … true D r`, 16 bytes, `va` 8-aligned) of any access-ready register file
`r`, in the pair read scope `PairAlignedInScopeAtP` (one quantity, or two halves): every byte is
visible to `el0ReadByte?`. Dispatches to `read_resident` (`va % 16 = 0`) or `cross_resident`
(`va % 16 = 8`). EL2&0 (VHE host) regime only. -/
private theorem pair_resident [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {T : State → Prop} {s : State} {va : BitVec 64} {D : AccessDescriptor} {r : Regs}
    (hP : IsaWitness.Release.TwoRun.PairAlignedInScopeAtP va 16 true s)
    (hr : IsaWitness.Release.TwoRun.AccRegsOk r)
    (ready : CycleExecReady s ∧ ExecFrame s.regs)
    (host : ∀ c, cfgAt s va = some c → c.regime = .Regime_EL20)
    (memory : MemPremises s) (backed : DataMemoryBacked s)
    (little : runVal (BigEndian AccessType.AccessType_GPR) s = some false)
    (entry : ∀ t, t.regs = s.regs →
      DataAbortEntryWith T t (Mem.accGPR0 .MemOp_LOAD false false true D r)) :
    (∀ (v : BitVec (16 * 8)) (t : State),
      Mem_read__2 va 16 (Mem.accGPR0 .MemOp_LOAD false false true D r) true false s = .ok v t →
      ∀ i < 16, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome) ∧
    (∀ (e : Sail.Error ArmFull.exception) (t : State),
      Mem_read__2 va 16 (Mem.accGPR0 .MemOp_LOAD false false true D r) true false s = .error e t →
      e = .User (.Error_ExceptionTaken ()) ∧ T t) := by
  obtain ⟨hal, hall⟩ := hP
  obtain ⟨hA, hB⟩ := hall D r hr
  have data : DataLoadAcc (Mem.accGPR0 .MemOp_LOAD false false true D r) :=
    ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
  have view : accessOf (Mem.accGPR0 .MemOp_LOAD false false true D r) true = el0Acc :=
    CertiFFI.Card.Rules.Release.Export.GprLoadAccess.accessOf_load true D r
  have h8 : va.toNat % 8 = 0 := by simpa [isAligned] using hal
  by_cases hq : inQuantity16 va 16
  · obtain ⟨c, sc, -⟩ := hA hq
    have inq := _root_.IsaWitness.Std.Mem.Store.inQuantity16_toNat hq (by decide) (by decide)
    refine ⟨fun v t hrun => read_resident ready sc (host c sc.cfg) data memory backed rfl
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) inq true
      (_root_.IsaWitness.Std.Mem.Store.readAlignment (pair := true) (aligned := true)
        (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        (fun _ => Or.inr rfl) (by simpa using hal)) view hrun,
      fun e t herr => quantity_taken sc data memory backed rfl rfl little view
        (by simpa using hal) hq (entry s rfl) herr⟩
  · obtain ⟨c₁, c₂, sc₁, -, hsec⟩ := hB hq
    have mid : va.toNat % 16 = 8 := by
      have : ¬ va.toNat % 16 + 16 ≤ 16 := fun h =>
        hq (_root_.IsaWitness.Std.Mem.Store.inQuantity16_of h (by decide))
      omega
    have half : ((readHalf 16 : Nat) : Int) = ((16 / 2 : Nat) : Int) := by
      rw [_root_.IsaWitness.Std.Mem.Store.readHalf_eq]
    exact cross_resident sc₁ data memory backed (by simpa using hal) mid rfl little view
      (fun alt h => by rw [half]; exact (hsec alt h).1) entry

/-- **The data-abort entry premise from register facts alone** (reviewer-2 item 1): at any state
`z` with the registers of an exec-ready `u`, a translation-fault `AArch64_Abort` of a data access
raises `ExceptionTaken` (`UserReadAlignProjection.abort_ready_terminal`, terminal forgotten). -/
private theorem entry_of_ready [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    {u : State} (ready : CycleExecReady u) (frame : ExecFrame u.regs) {acc : AccessDescriptor}
    (data : (acc.acctype == .AccessType_IFETCH) = false) :
    ∀ z, z.regs = u.regs → DataAbortEntryWith (fun _ => True) z acc := by
  intro z hz va fault before shape access rb
  obtain ⟨t, run, -⟩ :=
    IsaWitness.Release.Instruction.Syndrome.abort_ready_terminal ready frame data z hz va fault before shape
      access rb
  exact ⟨t, run, trivial⟩

end ReadResidentCross

section LdpReadOk
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export.SvebM1b

private theorem run_call_error {α : Type} (c : State → Call α) (k : α → Prog) (s : State)
    (e : Sail.Error ArmFull.exception) (t : State)
    (h : (c s).run s = .error e t) : (Prog.call c k).run s = .error e t := by
  show (do let s ← get; let v ← (c s).run; (k v).run) s = .error e t
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]

/-- **Pair-load program ok ⇒ its pair read ok.** -/
private theorem pairLoad_call_ok (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (hRn : Rn.toNat ≠ 31)
    (s : State) (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure) {t : State}
    (hok : (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false Rn Rt Rt2 off false false false
      false true).run s = .ok () t) :
    ∃ (st : State) (D : AccessDescriptor)
      (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (t1 : State),
      st.regs = s.regs ∧ st.mem = s.mem ∧
      (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s.regs + off)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs) true)).run st =
          .ok v t1 := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4456 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4457 s1
  obtain ⟨s3, h3, r3, m3⟩ := run_bump 4458 s2
  obtain ⟨D, s4, h4, r4, m4⟩ := run_choose 769 _ hpure s3
  obtain ⟨s5, h5, r5, m5⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s4
  have e5 : s5.regs = s.regs := by rw [r5, r4, r3, r2, r1]
  have f5 : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  unfold IsaWitness.Forms.Impl.LdstKit.pairLoadProg at hok
  rw [h1, h2, h3] at hok
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg at hok
  rw [h4, h5, run_peek] at hok
  unfold IsaWitness.Forms.Impl.LdstKit.baseProg at hok
  rw [ite_eq_right_of_eq_false _ _ (eq_false hRn), run_peek, run_test] at hok
  have hl : (featureAt s5.regs .FEAT_LSE2 && !false) = true := by rw [e5, hlse]; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at hok
  simp only [Bool.not_false, ite_true] at hok
  rcases hc : (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s5.regs
      + off) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s5.regs) true)).run s5
    with ⟨v, t1⟩ | ⟨e, t1⟩
  · refine ⟨s5, D, v, t1, e5, f5, ?_⟩
    rw [← e5]
    exact hc
  · rw [run_call_error _ _ s5 e t1 hc] at hok
    cases hok

/-- **The `ldp` case program runs its pair-load program** at the SEE-set state (`tc` holds:
`Rn ≠ 31`; the BTI test passes). -/
private theorem ldp_case_prog (real : Type) [SailReal real]
    (x : Forms.LoadStore.LdpOffset.Fields)
    (hRn : x.Rn.toNat ≠ 31) (p : Prog) (hp : ∃ b : Bool, p =
        IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpOffset.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg
            x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
      s.regs) } = false) :
    p.run s = (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false x.Rn x.Rt x.Rt2
      (Forms.LoadStore.LdpOffset.offset x) false false false false true).run
      { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs) } := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
    s.regs) }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.LdpOffset.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x))).run s = (ldpProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  have htc : Forms.LoadStore.LdpOffset.tc x = true := by
    simp [Forms.LoadStore.LdpOffset.tc, hRn]
  rw [hrun]
  unfold ldpProg
  rw [htc]

/-- **`ldp` case program ok ⇒ its pair read ok** (inverse of `ldp_case_run`). -/
private theorem ldp_case_call_ok (real : Type) [SailReal real]
    (x : Forms.LoadStore.LdpOffset.Fields)
    (hRn : x.Rn.toNat ≠ 31) (p : Prog) (hp : ∃ b : Bool, p =
        IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpOffset.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg
            x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
      s.regs) } = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure) {t : State}
    (hok : p.run s = .ok () t) :
    ∃ (st : State) (D : AccessDescriptor)
      (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (t1 : State),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs ∧
      st.mem = s.mem ∧
      (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s.regs +
        Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs)) true)).run st =
        .ok v t1 := by
  rw [ldp_case_prog real x hRn p hp s hbti] at hok
  have hseeRd : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn
      (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs) =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s.regs := rfl
  obtain ⟨st, D, v, t1, est, mst, hc⟩ := pairLoad_call_ok x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpOffset.offset x) hRn
    { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs) } hlse hpure
    hok
  refine ⟨st, D, v, t1, est, mst, ?_⟩
  rw [← hseeRd]
  exact hc

/-- **`ldp` case program error ⇒ its pair read's error** (V2g): the program's error is the
`readP` call's, at the call state (`SvebLdp.pairLoad_cases`). -/
private theorem ldp_case_call_error (real : Type) [SailReal real]
    (x : Forms.LoadStore.LdpOffset.Fields)
    (hRn : x.Rn.toNat ≠ 31) (p : Prog) (hp : ∃ b : Bool, p =
        IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpOffset.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg
            x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
      s.regs) } = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    {e : Sail.Error ArmFull.exception} {t : State} (herr : p.run s = .error e t) :
    ∃ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs ∧
      st.mem = s.mem ∧
      (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s.regs +
        Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs)) true)).run st =
        .error e t := by
  rw [ldp_case_prog real x hRn p hp s hbti] at herr
  obtain ⟨st, D, est, mst, hok, herr'⟩ := pairLoad_cases x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpOffset.offset x) hRn
    { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs) } hlse hpure
  have hseeRd : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn
      (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs) =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s.regs := rfl
  refine ⟨st, D, est, mst, ?_⟩
  rw [← hseeRd]
  rcases hc : (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn
        (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs) +
        Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs)) true)).run st
    with ⟨v, t2⟩ | ⟨e2, t2⟩
  · obtain ⟨t', ht, -⟩ := hok v t2 hc
    rw [ht] at herr
    cases herr
  · rw [herr' e2 t2 hc] at herr
    cases herr
    rfl

end LdpReadOk

section Final
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate CertiFFI.Card.Rules.Release.Export.SvebM1b

/-- **The `ldp` pair read, both ways (V2d-2b / V2g).** At the `ldp`'s `readP` call state `st`
(the SEE-set registers and memory of the execute state `s0`), the read at the cycle start's address:
an ok outcome read bytes resident in `u`'s EL0 read view; an error is `ExceptionTaken`, ending in
any data-abort terminal `T` that every abort entry from `st`'s registers meets (`mkT`; e.g.
`L5A.read_terminal`: a data abort to EL1/EL2 with `ELR = st.PC`, the user registers kept). Any
alignment. -/
private theorem ldp_read_both [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {u sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG canon inv u c acc) (reach : ReachExec u sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (host : ∀ x c', cfgAt u x = some c' → c'.regime = .Regime_EL20)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
    (hlow : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x).toNat + 16 ≤ 2 ^ 55)
    {st : State} {D : AccessDescriptor}
    (est : st.regs = Register.SEE.set
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs)
    (mst : st.mem = s0.mem) {T : State → Prop}
    (mkT : ExecW st st → ∀ z, z.regs = st.regs →
      IsaWitness.Std.Translate.Proof.DataAbortEntryWith T z
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
            s0.regs))) :
    (∀ (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (t1 : State),
      (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
            s0.regs)) true)).run st =
        .ok v t1 →
      ∀ i < 16, (el0ReadByte? u (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x + BitVec.ofNat 64 i)).isSome) ∧
    (∀ (e : Sail.Error ArmFull.exception) (t1 : State),
      (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
            s0.regs)) true)).run st =
        .error e t1 →
      e = .User (.Error_ExceptionTaken ()) ∧ T t1) := by
  let see := IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
  obtain ⟨phase, back, mem, ei⟩ :=
    IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) reach H.memCfg
  have phaseU := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready (s := s0) see phase
  have phaseS : IsaWitness.Std.UserView.CycleExecReady st :=
    ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.stepReady_same_regs est phaseU.1,
      by rw [est]; exact phaseU.2⟩
  obtain ⟨bS, mS, eS⟩ := IsaWitness.Std.SveV1.sveWalkFrame back mem ei est mst phaseS
  obtain ⟨rd, -, gpr⟩ := site_view hCL hS4 H reach sep est mst
  -- the read's address is the cycle start's
  have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [(reach_regs hS4 H reach).1]
  -- configurations at the call state are the cycle start's
  obtain ⟨-, cfgF, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
  have cst : ∀ y, cfgAt st y = cfgAt u y := fun y =>
    ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
      { s0 with regs := Register.SEE.set see s0.regs } st y est).trans
      (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 see y)).trans (cfgF y)
  have ready : IsaWitness.Std.UserView.CycleExecReady st ∧ ExecFrame st.regs :=
    ⟨eS.1.1.1, eS.1.1.2.1⟩
  have hNonSec : IsaWitness.Std.UserView.NonSecureCycle st.regs := eS.1.1.1.2
  have hTme : featureAt st.regs .FEAT_TME = false := eS.1.1.2.1.1.2.1
  have accOk : ∀ (D' : AccessDescriptor) (r : Regs), IsaWitness.Release.TwoRun.AccRegsOk r →
      CertiFFI.Card.Rules.Release.Export.ReadReadyView.MachineScope st
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D' r) := by
    intro D' r hr
    have S := CertiFFI.Card.Rules.Release.Export.ReadReadyView.accScope_accGPR0 D' r hr.1 hr.2
    obtain ⟨c1, sc⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bS eS
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs) _ S.el0 S.nonsecure S.kind S.plain
    refine ⟨?_, sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet⟩
    intro y c' hc'
    obtain ⟨c2, sc2⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bS eS y _
      S.el0 S.nonsecure S.kind S.plain
    rw [sc2.cfg] at hc'
    cases hc'
    exact sc2.s1on
  have hss : Mem.security0 st.regs = SecurityState.SS_NonSecure := by
    have h1 := hNonSec.1
    have h2 := hNonSec.2.1
    have h3 := hNonSec.2.2
    unfold Mem.security0
    rw [h1, h2, h3]
    rfl
  have htme : Mem.tmeFlag st.regs = false := by simp [Mem.tmeFlag, hTme]
  have hrOk : IsaWitness.Release.TwoRun.AccRegsOk (Register.SEE.set see s0.regs) := by
    rw [← est]; exact ⟨hss, htme⟩
  have hmodel : (Call.mem (Mem.Call.readP
        (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set see s0.regs)) true)).run st =
      ArmFull.Functions.Mem_read__2
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs
      + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x) 16
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
        (Register.SEE.set see s0.regs)) true false st := by
    rw [hva, ← IsaWitness.Std.Mem.Store.regsReadPair_model _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
    all_goals rfl
  have entryR := mkT eS.1.1
  have both : (∀ (v : BitVec (16 * 8)) (t1 : State), ArmFull.Functions.Mem_read__2
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs
      + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x) 16
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
        (Register.SEE.set see s0.regs)) true false st = .ok v t1 →
      ∀ i < 16, (el0ReadByte? st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x + BitVec.ofNat 64 i)).isSome) ∧
    (∀ (e : Sail.Error ArmFull.exception) (t1 : State), ArmFull.Functions.Mem_read__2
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs
      + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x) 16
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
        (Register.SEE.set see s0.regs)) true false st = .error e t1 →
      e = .User (.Error_ExceptionTaken ()) ∧ T t1) := by
    by_cases hal : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x).toNat % 8 = 0
    · -- 8-aligned: one quantity or two 8-byte halves
      have hP : IsaWitness.Release.TwoRun.PairAlignedInScopeAtP
          (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
            IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x) 16 true st :=
        CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope.pairAligned_of_backed bS accOk hal hlow
      exact pair_resident hP hrOk ready
        (fun c' h => host _ c' ((cst _).symm.trans h)) mS bS (bS.littleEndian .AccessType_GPR)
        entryR
    · -- misaligned: byte by byte
      have S := CertiFFI.Card.Rules.Release.Export.ReadReadyView.accScope_accGPR0 D
        (Register.SEE.set see s0.regs) hrOk.1 hrOk.2
      have scopeAt : ∀ y, ∃ c', InScope st y
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set see s0.regs)) c' := fun y =>
        IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bS eS y _ S.el0 S.nonsecure
          S.kind S.plain
      obtain ⟨c0, sc0⟩ := scopeAt (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
      exact byte_resident sc0 (fun _ _ => scopeAt _) ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ mS bS
        rfl rfl (CertiFFI.Card.Rules.Release.Export.GprLoadAccess.accessOf_load true D _) hal entryR
  refine ⟨fun v t1 hc i hi => ?_, fun e t1 hc => both.2 e t1 (by rw [← hmodel]; exact hc)⟩
  rw [← rd]
  exact both.1 v t1 (by rw [← hmodel]; exact hc) i hi

/-- **V2d-2b: an ok `ldp` program run read resident bytes** (any alignment). -/
theorem ldp_res_of_prog_ok [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {u sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG canon inv u c acc) (reach : ReachExec u sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (host : ∀ x c', cfgAt u x = some c' → c'.regime = .Regime_EL20)
    (real : Type) [SailReal real] (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
    (hRn : x.Rn.toNat ≠ 31) (p : Prog) (hp : ∃ b : Bool, p =
        IsaWitness.Forms.Impl.BtiStep.decodePrefix
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)))
    (hbti : btiFault { s0 with regs :=
      (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
      s0.regs) } = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hlow : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x).toNat + 16 ≤ 2 ^ 55)
    {sMid : State} (hok : p.run s0 = .ok () sMid) :
    ∀ i < 16, (el0ReadByte? u (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x + BitVec.ofNat 64 i)).isSome := by
  have hlse : featureAt s0.regs .FEAT_LSE2 = true :=
    (site_mem IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex H reach).2.2.2.2
  obtain ⟨st, D, v, t1, est, mst, hc⟩ :=
    ldp_case_call_ok real x hRn p hp s0 hbti hlse hpure hok
  exact (ldp_read_both hCL hS4 H reach sep host x hlow est mst
    (fun h => IsaWitness.Release.Instruction.Lanes.read_terminal h rfl)).1 v t1 hc

end Final

section Bridge
/-! ## V2d-2b: the card's cycle (ends at EL0) ⇒ the `ldp` program ran `.ok`

A taken `ldp` read enters an exception at EL1/EL2 (`ExcTakenDone`, `receiptHigher`), so the
cycle's taken-at-EL0 disjunct is empty; a memory call raises no SEE (`primNoSee_call`), so the
`ldp` word is not SEE-retried. -/
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Forms.Impl

/-- `Exception.Disj` is decidable (two Boolean overlap checks). -/
private instance disjDec : DecidableRel IsaWitness.Std.Exception.Disj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxHeartbeats 1800000 in
/-- The empty footprint is entry-compatible. -/
private theorem wfp0 : WriteFpOK [] := by
  refine ⟨fun el hel => ?_, List.Pairwise.nil, List.nodup_nil⟩
  rcases hel with rfl | rfl <;> decide +kernel

/-- The read call state's frame: backed, memory premises, `ExecInvW []`, ready. -/
private theorem call_frame
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {canon inv : InventoryWitnesses} {u sF s0 st : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (see : Int) (H : S3HypFullG canon inv u c acc) (reach : ReachExec u sF s0 drawn w)
    (est : st.regs = Register.SEE.set see s0.regs) (mst : st.mem = s0.mem) :
    DataMemoryBacked st ∧ IsaWitness.Std.Mem.Store.MemPremises st ∧ ExecInvW [] st st ∧
      IsaWitness.Std.UserView.CycleExecReady st := by
  obtain ⟨phase, back, mem, ei⟩ :=
    IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) reach H.memCfg
  have phaseU := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready (s := s0) see phase
  have phaseS : IsaWitness.Std.UserView.CycleExecReady st :=
    ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.stepReady_same_regs est phaseU.1,
      by rw [est]; exact phaseU.2⟩
  obtain ⟨bS, mS, eS⟩ := IsaWitness.Std.SveV1.sveWalkFrame back mem ei est mst phaseS
  exact ⟨bS, mS, eS, phaseS⟩

/-- **An `ldp` program error** is no SEE, and a taken one ends above EL0. -/
private theorem ldp_prog_error
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.ModelIface.Step.S3CallSub.Facts]
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {u sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG canon inv u c acc) (reach : ReachExec u sF s0 drawn w)
    (real : Type) [SailReal real] (x : Forms.LoadStore.LdpOffset.Fields)
    (hRn : x.Rn.toNat ≠ 31) (p : Prog) (hp : ∃ b : Bool, p =
        IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.LdpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)))
    (hbti : btiFault { s0 with regs :=
      (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) } = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    {e : ArmFull.exception} {t1 : State} (herr : p.run s0 = .error (.User e) t1) :
    ArmFull.Functions.IsSEE e = false ∧
      (ArmFull.Functions.IsExceptionTaken e = true → t1.regs.PSTATE.EL ≠ 0#2) := by
  obtain ⟨b, rfl⟩ := hp
  have hlse : featureAt s0.regs .FEAT_LSE2 = true :=
    (site_mem Forms.LoadStore.LdpOffset.form.seeIndex H reach).2.2.2.2
  let s' : State :=
    { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.LdpOffset.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x))).run s0 = (ldpProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  have htc : Forms.LoadStore.LdpOffset.tc x = true := by
    simp [Forms.LoadStore.LdpOffset.tc, hRn]
  rw [hrun] at herr
  unfold ldpProg at herr
  rw [htc] at herr
  obtain ⟨st, D, est, mst, hok, herr'⟩ := pairLoad_cases x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpOffset.offset x) hRn s' hlse hpure
  rcases hc : (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s'.regs +
      Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s'.regs) true)).run st
    with ⟨v, t2⟩ | ⟨e2, t2⟩
  · obtain ⟨t, ht, -⟩ := hok v t2 hc
    rw [ht] at herr
    cases herr
  · have h2 := herr' e2 t2 hc
    rw [h2] at herr
    simp only [EStateM.Result.error.injEq] at herr
    obtain ⟨rfl, rfl⟩ := herr
    refine ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee _ (by intro h; cases h) st
      t2 e hc,
      fun htk => ?_⟩
    obtain ⟨bS, mS, eS, phaseS⟩ :=
      call_frame Forms.LoadStore.LdpOffset.form.seeIndex H reach est mst
    have ha64 : st.regs.PSTATE.nRW = 0#1 := by
      rw [est]
      show s0.regs.PSTATE.nRW = 0#1
      rw [(reach_regs hS4 H reach).2.2]
      exact H.ready.aarch64
    have hQ : ReadPQ st (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s'.regs) true :=
      ⟨by decide, fun _ => by decide,
        CertiFFI.Card.Rules.Release.Export.ReadReadyView.dataLoadAcc_accGPR0 D _, Or.inr rfl,
        Or.inl (by rw [est]; rfl), Or.inl (by rw [est]; rfl), rfl, rfl, rfl, rfl, rfl⟩
    have R := IsaWitness.Cycle.Export.UserL5DReadPairErrorCalls.readP_runOK2
      IsaWitness.Cycle.Export.S3CallSub.callSub wfp0 ha64 bS mS eS
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s'.regs +
        Forms.LoadStore.LdpOffset.offset x) _ _ _ hQ
    rw [hc] at R
    obtain ⟨-, h3⟩ := R
    simp only [htk, ite_true] at h3
    exact CertiFFI.Card.Execution.Std.SveV1.receiptHigher h3

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **V2d-2b: an `ldp` user cycle read resident bytes.** At what the card holds: the S3 bundle at
`seeReset s` (EL2&0) and a user cycle `s → t` (ends at EL0, no exception) whose fetched word is an
`ldp` (64-bit, `Xn ≠ SP`, `Xt ≠ Xt2`), at any alignment: the 16 bytes at `Xn + off` are in the
EL0 read view at `seeReset s`. -/
theorem ldp_res_of_cycle
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.ModelIface.Step.S3CallSub.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv (seeReset s) c0 acc)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (host : ∀ y c', cfgAt (seeReset s) y = some c' → c'.regime = .Regime_EL20)
    (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2)
    (hcyc : UserCycle real inv s t) (w : BitVec 32)
    {sF0 : State}
    (hf : __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF0)
    (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false) (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hlow : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn (seeReset s).regs +
      Forms.LoadStore.LdpOffset.offset x).toNat + 16 ≤
      2 ^ 55) :
    ∀ i < 16, (el0ReadByte? (seeReset s)
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn (seeReset s).regs +
      Forms.LoadStore.LdpOffset.offset x + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := by
      rw [hf] at hfetch
      cases hfetch
      rfl
    subst hw
    obtain ⟨sF, drawn, hre⟩ := hexec
    obtain ⟨hcs, _, harm⟩ := hform
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Forms.LoadStore.LdpOffset.data rfl w' hcf x hx
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.LdpOffset.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)))
        (ldp_shape x hsf hne real) d' hd' c' hc'
    have hbti := site_bti hS4 Forms.LoadStore.LdpOffset.form.seeIndex H hre hbt
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, hsee, _⟩
    · rcases hmid with hok | ⟨herr, hel⟩
      · exact ldp_res_of_prog_ok hCL hS4 H hre sep host real x hRn _ (hshape d hd cs hcs) hbti
          hpure hlow hok
      · exact absurd hel ((ldp_prog_error hS4 H hre real x hRn _ (hshape d hd cs hcs) hbti
          hpure herr).2 rfl)
    · have hno := (ldp_prog_error hS4 H hre real x hRn _ (hshape d0 hd0 c0' hc0') hbti
        hpure herr).1
      rw [hsee] at hno
      cases hno

end Bridge

section LdpExit
/-!
## The `ldp` exit above EL0 (D2376 V2g)

D2376 V2g: the exit of a card cycle at an `ldp` (64-bit, signed offset, no writeback, `Xn ≠ SP`)
that ends above EL0. Such a cycle is an interrupt entry (`InterruptOutcome`), or the `ldp`'s own
data abort. A data abort here is any fault of the pair read: translation, access flag, permission
or alignment, on the first page or (a crossing pair) the second (`LdpRes.ldp_read_both`, error
direction). The abort ends at `el ∈ {1, 2}`, with `ELR_ELx = u.PC` (the faulting `ldp` is the
return address), its PC on a synchronous vector slot (bits [8:7] = 0), and `HCR_EL2` and the user
registers (`projRegs`) the cycle start's.

The other S3 arms are empty at an `ldp` word: the fetch is mapped (`fetchWord?` at the PC), so it
does not fault (`UserFetchFaultAt.reach_fetch_scope`); an `ldp` program error is `ExceptionTaken`,
so it is not UNDEFINED; it raises no SEE (`LdpRes.ldp_prog_error`), so there is no SEE retry.
-/

open Sail ArmFull ArmFull.Functions

open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Release
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.S3Fetch CertiFFI.Card.Rules.Release.Export.SvebM1b

set_option maxHeartbeats 1800000 in
/-- **The card's `ldp` words, decided.** Each classifies as the signed-offset `ldp` form (no
writeback) and encodes fields with `sf = 1` (64-bit), `Xt ≠ Xt2` and base `Xn ∈ {x0, x1}` (so
`Xn ≠ SP`). -/
private theorem card_ldp_words : ∀ w ∈ cardLdpWords,
    classifyForm w = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form ∧
    ∃ x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields,
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w ∧ x.sf = 1#1 ∧
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false ∧ x.Rn.toNat ≤ 1 := by
  intro w hw
  simp only [cardLdpWords, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩, by decide, rfl, by decide, by decide⟩
  · exact ⟨by decide +kernel, ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩, by decide, rfl, by decide, by decide⟩
  · exact ⟨by decide +kernel, ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩, by decide, rfl, by decide, by decide⟩
  · exact ⟨by decide +kernel, ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩, by decide, rfl, by decide, by decide⟩

/-- The `ldp` exit terminal: an `ldp` read's abort from the call state `u` ends at `t` ready for
the cycle epilogue, with the user registers kept, `__BranchTaken` set, and a data-abort entry to
EL1 or EL2 whose return address is `u.PC` (the `L5A.ReadTerminal` facts, plus `__BranchTaken`). -/
private def LdpExitTerm (u t : State) : Prop :=
  CycleEpilogueReady t ∧ projRegs t = projRegs u ∧ t.regs.__BranchTaken = true ∧
  ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry : State),
    (el = 1#2 ∨ el = 2#2) ∧ rec.exceptype = .Exception_DataAbort ∧ entry.regs = u.regs ∧
    t.regs.PSTATE.EL = el ∧ Iesb.Receipt Iesb.entrySub el rec u.regs._PC 0 entry t ∧
    ∃ b : State, b.regs = u.regs ∧ t.regs.PSTATE.EL =
      IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled b).1
      ((Register.HCR_EL2.get b.regs).getLsbD 27) false

/-- Every data abort from `u`'s registers meets `LdpExitTerm u` (`S3DataAbort.dataAbort_take`,
`L5C.abort_projection_terminal`, `SveV1.entryBranch`). -/
private theorem ldp_exit_term [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    {sX u : State} (h : ExecW sX u) {acc : AccessDescriptor}
    (data : (acc.acctype == .AccessType_IFETCH) = false) (z : State) (hz : z.regs = u.regs) :
    IsaWitness.Std.Translate.Proof.DataAbortEntryWith (LdpExitTerm u) z acc := by
  intro va fault before shape access rb
  obtain ⟨t, err, ep, proj⟩ :=
    IsaWitness.Release.Instruction.Syndrome.abort_projection_terminal h data z hz va fault before shape access rb
  have bregs := rb.trans hz
  have frame := h.2.1
  have not16 : u.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [frame.2]; intro e; cases e
  obtain ⟨el, rec, entry, v, lvl, kind, same, _, _, ctx, quiet, take, run, ht, hr, _⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.Facts.dataAbort_take u before va fault h.1 frame.1.1
      frame.1.2.1 frame.1.2.2 not16 bregs shape (by rw [access]; exact data)
  have hlev := CertiFFI.Card.Execution.Release.Export.L5CProjections.dataAbort_level h va acc data fault
    before t shape access bregs err
  cases err.symm.trans run
  have branch := IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet take
  rw [bregs] at hr
  exact ⟨t, err, ep, proj, branch, el, rec, entry, lvl, kind, same, ht, hr, before, bregs, hlev⟩

section LdpExitCard

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3CallSub.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]

/-- **D2376 V2g.** A card cycle at an `ldp` word (64-bit, `Xn ≠ SP`, `Xt ≠ Xt2`, any alignment)
whose fetch is mapped (`fetchWord?` at the 4-aligned PC is the word) and that ends above EL0 is
an interrupt entry, or the `ldp`'s data abort: the end state `s'` is at `el ∈ {1, 2}`,
`ELR_ELx = u.PC`, its PC is on a synchronous vector slot (bits [8:7] = 0), and `HCR_EL2` and the
user registers are the cycle start's, and so is the EL0 configuration (`cfgAt`, register-only:
a hardware access-flag write by a crossing pair's first half does not move it); `SPSR_ELx` is
the entry's saved PSR from a `Reads` query
at a state whose `PSTATE` and features are the cycle start's (as `el_ne0_fetchAbort_exit`).

Named exclusions: SCTLR alignment checking is off (`MemPremises.noAlignCheck` at the read's call
state, from `H.memCfg`), so no alignment fault is raised before translation. That is a hypothesis
here; at claim level it is a deployment fact (M0'-CFG row 10, D1700: `INIT_SCTLR_EL1_MMU_ON`,
`arch/arm64/include/asm/sysreg.h:863`, has no `SCTLR_ELx_A`; SCTLR_EL2 under VHE). Debug is quiet
(`H`), so no watchpoint fires. `hlow` keeps both 8-byte halves of an aligned pair in the TTBR0
range, where `TwoRunLdpScope.pairAligned_of_backed` puts them in scope. -/
theorem ldp_ne0_exit_poll
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (host : ∀ y c', Translate.cfgAt u y = some c' → c'.regime = .Regime_EL20)
    (hbt : u.regs.PSTATE.BTYPE = 0#2)
    (hal : u.regs._PC.toNat % 4 = 0) {w : BitVec 32}
    (hword : IsaWitness.Std.UserView.fetchWord? u u.regs._PC = some w)
    (hcf : classifyForm w = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hlow : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x).toNat + 16 ≤ 2 ^ 55)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    ((¬ (∃ req s0 s1, cycleDraws u = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1)) ∧
      (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s')) ∨
    ∃ (el : BitVec 2) (rec : ExceptionRecord), (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧ s'.regs.PSTATE.EL = el ∧
      el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled u).1
        ((Register.HCR_EL2.get u.regs).getLsbD 27) false ∧
      s'.regs.bank_BitVec_64 (elrOf el) = u.regs._PC ∧
      s'.regs._PC.extractLsb' 7 2 = 0#2 ∧
      Register.HCR_EL2.get s'.regs = Register.HCR_EL2.get u.regs ∧
      projRegs s' = projRegs u ∧ (∀ va, Translate.cfgAt s' va = Translate.cfgAt u va) ∧
      ∃ (p : State) (q : EntryQ) (d : EntryDraws),
        q.Reads el rec 0 p ∧ s'.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        p.regs.PSTATE.BTYPE = u.regs.PSTATE.BTYPE ∧ p.regs.PSTATE.nRW = u.regs.PSTATE.nRW ∧
        p.regs.FeatureImpl = u.regs.FeatureImpl := by
  by_cases hp : (∃ req s0 s1, cycleDraws u = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1)
  rotate_left
  · obtain ⟨req, s0, hd, htaken | ⟨s1, htpi⟩⟩ :=
      IsaWitness.Export.S3Interrupt.s3_partInterrupt inv u c acc H
    · obtain ⟨t, hcatch, cls, hP, hInt, -⟩ :=
        htaken (do resetCheck; (userBody (real := real) : SailM Unit))
      have htop := IsaWitness.Cycle.Proof.S3V2Top.Leaves.topLevel_eq real u H.ready.cfg.debugOff
      rw [htop] at hrun
      simp only [bind, EStateM.bind, hd] at hrun
      simp only [bind] at hcatch
      rw [hcatch] at hrun
      cases hrun
      exact .inl ⟨hp, cls, hP, hInt⟩
    · exact absurd ⟨req, s0, s1, hd, htpi⟩ hp
  obtain ⟨req, s0, s1, hd, htpi⟩ := hp
  obtain ⟨t, hrun', -, hcase, -, -⟩ :=
    s3_body_of_notTaken_proved real inv u c acc H hCfg wr hS hd htpi
  have ht : s' = t := (EStateM.Result.ok.inj (hrun.symm.trans hrun')).2
  subst ht
  -- the fetch from any pre-fetch state of this run returns `w`
  have fetchW : ∀ s4 drawn, ReachFetch u s4 drawn → ∃ sF,
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF := by
    intro s4 drawn hRF
    obtain ⟨sc4, pc4, fw4⟩ :=
      CertiFFI.Card.Execution.Release.Export.FetchFaultAt.reach_fetch_scope H hRF hal
    obtain ⟨sF, hF⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped s4 sc4 w
      (by rw [pc4, fw4]; exact hword)
    rw [pc4] at hF
    exact ⟨sF, hF⟩
  have wordEq : ∀ sF sX drawn w', ReachExec u sF sX drawn w' → w' = w := by
    rintro sF sX drawn w' ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', hF'⟩ := fetchW s4 drawn hRF
    rw [hF'] at hF
    cases hF
    rfl
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) H.invCanon _
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)))
      (ldp_shape x hsf hne real) d' hd' c' hc'
  -- an `ldp` program error raises no SEE
  have noSee : ∀ sF sX drawn, ReachExec u sF sX drawn w → ∀ (d' : DecodedForm inv),
      classify inv w = some d' → ∀ c' ∈ d'.witness.spec.cases, ∀ e s1,
      (c'.prog real d'.fields).run sX = .error (.User e) s1 → IsSEE e = false :=
    fun sF sX drawn hre d' hd' c' hc' e s1 herr =>
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes.ldp_prog_error hS4 H hre real x hRn _
        (hshape d' hd' c' hc') (site_bti hS4 _ H hre hbt) hpure herr).1
  -- an `ldp` program error is its pair read's abort
  have readErr : ∀ sF sX drawn, ReachExec u sF sX drawn w → ∀ (d' : DecodedForm inv),
      classify inv w = some d' → ∀ c' ∈ d'.witness.spec.cases, ∀ e tE,
      (c'.prog real d'.fields).run sX = .error e tE → ∃ st : State,
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
          sX.regs ∧ e = .User (.Error_ExceptionTaken ()) ∧ LdpExitTerm st tE := by
    intro sF sX drawn hre d' hd' c' hc' e tE herr
    obtain ⟨st, D, est, mst, hc⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes.ldp_case_call_error real x hRn
      _ (hshape d' hd' c' hc') sX (site_bti hS4 _ H hre hbt)
      (site_mem IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex H hre).2.2.2.2
      hpure herr
    obtain ⟨he, hT⟩ := (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes.ldp_read_both hCL hS4 H hre sep host x
      hlow est mst (fun h => ldp_exit_term h rfl)).2 _ _ hc
    exact ⟨st, est, he, hT⟩
  rcases hcase with h | ⟨cls, hs⟩ | hr
  · exact absurd h hel
  · cases hs with
    | fetch _ s4 tE drawn hreach hseg _ _ =>
      obtain ⟨sF, hF⟩ := fetchW s4 drawn hreach
      rw [hF] at hseg
      cases hseg
    | taken _ sF sX sExec tE drawn w' d cs hexec hform hrunP _ hend =>
      obtain rfl := wordEq _ _ _ _ hexec
      obtain ⟨hcs, -, harm⟩ := hform
      rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, e, hd0, hc0, -, herr, hsee, -⟩
      · obtain ⟨st, est, -, ep, proj, branch, el, rec, entry, lvl, kind, ereg, tEL, receipt, b,
          breg, blev⟩ :=
          readErr sF sExec drawn hexec d hd cs hcs _ _ hrunP
        have regs := reach_regs hS4 H hexec
        have h0 : tE.regs.PSTATE.EL ≠ 0#2 := by
          rw [tEL]; rcases lvl with rfl | rfl <;> decide
        obtain ⟨projE, bankE, levE, -⟩ :=
          IsaWitness.Std.Release.entryEnd_regs hend ep h0
        obtain ⟨hpc, -, -⟩ := IsaWitness.Std.SveV1.takenBank ep.1 branch hend.1
        have bits := CertiFFI.Card.Rules.Release.Export.CardFetchAbortExit.receiptBits0 receipt
        have receipt0 := receipt
        obtain ⟨q, dd, hreads, helr, hspsr, -, -, -, hfp, -, -⟩ := receipt
        have stPC : st.regs._PC = sExec.regs._PC := by rw [est]; rfl
        have stHCR : Register.HCR_EL2.get st.regs = Register.HCR_EL2.get sExec.regs := by
          rw [est]; rfl
        have agH : Agree [.bBitVec_64 .HCR_EL2] u.regs sExec.regs :=
          IsaWitness.Std.Cycle.InstrFrame.reachExec_agree (by decide +kernel) hS4
            (reachFetchHyp H) hexec
        have xHCR : Register.HCR_EL2.get sExec.regs = Register.HCR_EL2.get u.regs :=
          (congrArg Register.HCR_EL2.get (agH _ (List.mem_singleton_self _)).symm).trans rfl
        have eHCR : Register.HCR_EL2.get tE.regs = Register.HCR_EL2.get entry.regs :=
          CertiFFI.Card.Rules.Release.Export.CardFetchAbortExit.hcr_of_restore hfp
            (by rcases lvl with rfl | rfl <;> decide)
        have stProj : projRegs st = projRegs sExec := by unfold projRegs; rw [est]; rfl
        have agF : Agree [.field .FeatureImpl] u.regs sExec.regs :=
          IsaWitness.Std.Cycle.InstrFrame.reachExec_agree (by decide +kernel) hS4
            (reachFetchHyp H) hexec
        have xF : sExec.regs.FeatureImpl = u.regs.FeatureImpl :=
          (congrArg Regs.FeatureImpl (agF _ (List.mem_singleton_self _)).symm).trans rfl
        have ePS : entry.regs.PSTATE = u.regs.PSTATE := by
          rw [ereg, est]; exact regs.2.2
        -- the EL0 configuration: s' ~ tE (userEnd frame), tE ~ entry (entry receipt),
        -- entry ~ sExec (SEE write only), sExec ~ u (reach frame)
        have hIn : Translate.InScope u u.regs._PC acc c := by cases H.tr <;> assumption
        have agX : Agree IsaWitness.Std.ArchFacts.translationControlLocs u.regs sExec.regs :=
          IsaWitness.Std.Cycle.InstrFrame.reachExec_agree (by decide +kernel) hS4
            (reachFetchHyp H) hexec
        have cfgEn : ∀ va, Translate.cfgAt entry va = Translate.cfgAt u va := fun va =>
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { sExec with regs := (Register.SEE.set
              IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex sExec.regs) }
            entry va (ereg.trans est)).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt sExec _ va)).trans
            (hCL u sExec va agX)
        have hostU : Translate.runVal (TranslationRegime EL0) u = some .Regime_EL20 := by
          obtain ⟨_, f⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hIn.cfg
          rw [f.regime, host _ _ hIn.cfg]
        have hostE := (CertiFFI.Card.Rules.Release.Export.SvcCycle.regime_of_cfgEq hIn.cfg
          (cfgEn _)).trans hostU
        obtain ⟨-, cfgT, -⟩ := CertiFFI.Card.Rules.Release.Export.SvcCycle.keeps_of_receipt lvl receipt0
          (by rw [ePS]; exact H.ready.el0) (by rw [ePS]; exact H.ready.aarch64)
          ((cfgEn _).trans hIn.cfg) hostE
        have dZ : ∀ l ∈ IsaWitness.Std.ArchFacts.translationControlLocs,
            ∀ y ∈ IsaWitness.ModelIface.Step.UserEndFrame.userEndFp, y.overlaps l = false := by
          decide +kernel
        have agZ : Agree IsaWitness.Std.ArchFacts.translationControlLocs tE.regs s'.regs :=
          IsaWitness.Std.Cycle.InstrFrame.agree_of_singletons fun l hl =>
            IsaWitness.ModelIface.Step.UserEndFrame.Facts.userEnd_agree tE s' ep.1 (fun hs => by
              have hr := ep.2 hs
              exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
                hr.2.2.2.2.2.2⟩)
              hend.1 l (dZ l hl)
        -- the exit level at the cycle start: `b` has the abort state's registers, whose
        -- `FeatureImpl`, `SCR_EL3` and `HCR_EL2` are `u`'s (reach frame; SEE write only)
        have agS : Agree [.bBitVec_64 .SCR_EL3] u.regs sExec.regs :=
          IsaWitness.Std.Cycle.InstrFrame.reachExec_agree (by decide +kernel) hS4
            (reachFetchHyp H) hexec
        have xS : Register.SCR_EL3.get sExec.regs = Register.SCR_EL3.get u.regs :=
          (congrArg Register.SCR_EL3.get (agS _ (List.mem_singleton_self _)).symm).trans rfl
        have bEn := CertiFFI.Card.Rules.Release.Export.CardFetchAbortExit.el2En_congr (a := b) (b := u)
          H.ready.noAArch32Above H.ready.aa64el0 (by rw [breg, est]; exact xF)
          (by rw [breg, est]; exact xS)
        have bH : Register.HCR_EL2.get b.regs = Register.HCR_EL2.get u.regs := by
          rw [breg, stHCR, xHCR]
        have lvU : el = IsaWitness.Std.Exception.abortTarget
            (IsaWitness.Std.Regime.el2Enabled u).1
            ((Register.HCR_EL2.get u.regs).getLsbD 27) false := by
          rw [← tEL, blev, bEn, bH]
        refine .inr ⟨el, rec, lvl, kind, levE.trans tEL, lvU, ?_, by rw [hpc]; exact bits, ?_, ?_,
          fun va => (hCL tE s' va agZ).trans ((cfgT va).trans (cfgEn va)),
          entry, q, dd, hreads, by rw [bankE]; exact hspsr, by rw [ePS], by rw [ePS],
          by rw [ereg, est]; exact xF⟩
        · rw [bankE, helr, stPC, regs.2.1]
        · have h1 : Register.HCR_EL2.get s'.regs = Register.HCR_EL2.get tE.regs := by
            show s'.regs.bank_BitVec_64 .HCR_EL2 = tE.regs.bank_BitVec_64 .HCR_EL2
            rw [bankE]
          rw [h1, eHCR, ereg, stHCR, xHCR]
        · rw [projE, proj, stProj, IsaWitness.Cycle.Proof.User.projRegs_of_reachExec hCL hS4 H
            hexec]
      · have hno := noSee sF sX drawn hexec d0 hd0 c0 hc0 e sExec herr
        rw [hsee] at hno
        cases hno
    | undefined sF sX sExec tU drawn w' d cs e hexec hform hrunP hkind _ _ =>
      obtain rfl := wordEq _ _ _ _ hexec
      obtain ⟨hcs, -, harm⟩ := hform
      rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, e0, hd0, hc0, -, herr, hsee, -⟩
      · obtain ⟨-, -, he, -⟩ := readErr sF sExec drawn hexec d hd cs hcs _ _ hrunP
        cases he
        exact absurd hkind (by decide)
      · have hno := noSee sF sX drawn hexec d0 hd0 c0 hc0 e0 sExec herr
        rw [hsee] at hno
        cases hno
  · obtain ⟨sF, sX, drawn, w', d, cs, e, s1, e', tE, hre, hd, hcs, -, herr, hsee, -⟩ := hr
    obtain rfl := wordEq _ _ _ _ hre
    have hno := noSee sF sX drawn hre d hd cs hcs e s1 herr
    rw [hsee] at hno
    cases hno

/-- Projection forgetting the interrupt poll. -/
theorem ldp_ne0_exit
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (host : ∀ y c', Translate.cfgAt u y = some c' → c'.regime = .Regime_EL20)
    (hbt : u.regs.PSTATE.BTYPE = 0#2)
    (hal : u.regs._PC.toNat % 4 = 0) {w : BitVec 32}
    (hword : IsaWitness.Std.UserView.fetchWord? u u.regs._PC = some w)
    (hcf : classifyForm w = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hlow : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x).toNat + 16 ≤ 2 ^ 55)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s') ∨
    ∃ (el : BitVec 2) (rec : ExceptionRecord), (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧ s'.regs.PSTATE.EL = el ∧
      el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled u).1
        ((Register.HCR_EL2.get u.regs).getLsbD 27) false ∧
      s'.regs.bank_BitVec_64 (elrOf el) = u.regs._PC ∧
      s'.regs._PC.extractLsb' 7 2 = 0#2 ∧
      Register.HCR_EL2.get s'.regs = Register.HCR_EL2.get u.regs ∧
      projRegs s' = projRegs u ∧ (∀ va, Translate.cfgAt s' va = Translate.cfgAt u va) ∧
      ∃ (p : State) (q : EntryQ) (d : EntryDraws),
        q.Reads el rec 0 p ∧ s'.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        p.regs.PSTATE.BTYPE = u.regs.PSTATE.BTYPE ∧ p.regs.PSTATE.nRW = u.regs.PSTATE.nRW ∧
        p.regs.FeatureImpl = u.regs.FeatureImpl := by
  exact Or.imp And.right id (ldp_ne0_exit_poll I hI hCL hS4 H hCfg wr hS sep host hbt hal
    hword hcf x hx hsf hne hRn hpure hlow hrun hel)

/-- **D2376 V2g, card form.** `ldp_ne0_exit` at any of the card's `ldp` words
(`card_ldp_words`), with the read address `Xn + off` below `2^55`. -/
theorem card_ldp_ne0_exit_poll
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (host : ∀ y c', Translate.cfgAt u y = some c' → c'.regime = .Regime_EL20)
    (hbt : u.regs.PSTATE.BTYPE = 0#2)
    (hal : u.regs._PC.toNat % 4 = 0) {w : BitVec 32}
    (hword : IsaWitness.Std.UserView.fetchWord? u u.regs._PC = some w) (hw : w ∈ cardLdpWords)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hlow : ∀ x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields,
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w →
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x).toNat + 16 ≤ 2 ^ 55)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    ((¬ (∃ req s0 s1, cycleDraws u = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1)) ∧
      (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s')) ∨
    ∃ (el : BitVec 2) (rec : ExceptionRecord), (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧ s'.regs.PSTATE.EL = el ∧
      el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled u).1
        ((Register.HCR_EL2.get u.regs).getLsbD 27) false ∧
      s'.regs.bank_BitVec_64 (elrOf el) = u.regs._PC ∧
      s'.regs._PC.extractLsb' 7 2 = 0#2 ∧
      Register.HCR_EL2.get s'.regs = Register.HCR_EL2.get u.regs ∧
      projRegs s' = projRegs u ∧ (∀ va, Translate.cfgAt s' va = Translate.cfgAt u va) ∧
      ∃ (p : State) (q : EntryQ) (d : EntryDraws),
        q.Reads el rec 0 p ∧ s'.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        p.regs.PSTATE.BTYPE = u.regs.PSTATE.BTYPE ∧ p.regs.PSTATE.nRW = u.regs.PSTATE.nRW ∧
        p.regs.FeatureImpl = u.regs.FeatureImpl := by
  obtain ⟨hcf, x, hx, hsf, hne, hRn⟩ := card_ldp_words w hw
  exact ldp_ne0_exit_poll I hI hCL hS4 H hCfg wr hS sep host hbt hal hword hcf x hx hsf hne
    (by omega) hpure (hlow x hx) hrun hel

/-- Projection forgetting the interrupt poll. -/
theorem card_ldp_ne0_exit
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (host : ∀ y c', Translate.cfgAt u y = some c' → c'.regime = .Regime_EL20)
    (hbt : u.regs.PSTATE.BTYPE = 0#2)
    (hal : u.regs._PC.toNat % 4 = 0) {w : BitVec 32}
    (hword : IsaWitness.Std.UserView.fetchWord? u u.regs._PC = some w) (hw : w ∈ cardLdpWords)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hlow : ∀ x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields,
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w →
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x).toNat + 16 ≤ 2 ^ 55)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s') ∨
    ∃ (el : BitVec 2) (rec : ExceptionRecord), (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧ s'.regs.PSTATE.EL = el ∧
      el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled u).1
        ((Register.HCR_EL2.get u.regs).getLsbD 27) false ∧
      s'.regs.bank_BitVec_64 (elrOf el) = u.regs._PC ∧
      s'.regs._PC.extractLsb' 7 2 = 0#2 ∧
      Register.HCR_EL2.get s'.regs = Register.HCR_EL2.get u.regs ∧
      projRegs s' = projRegs u ∧ (∀ va, Translate.cfgAt s' va = Translate.cfgAt u va) ∧
      ∃ (p : State) (q : EntryQ) (d : EntryDraws),
        q.Reads el rec 0 p ∧ s'.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        p.regs.PSTATE.BTYPE = u.regs.PSTATE.BTYPE ∧ p.regs.PSTATE.nRW = u.regs.PSTATE.nRW ∧
        p.regs.FeatureImpl = u.regs.FeatureImpl := by
  exact Or.imp And.right id (card_ldp_ne0_exit_poll I hI hCL hS4 H hCfg wr hS sep host hbt hal
    hword hw hpure hlow hrun hel)

end LdpExitCard

end LdpExit

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes
