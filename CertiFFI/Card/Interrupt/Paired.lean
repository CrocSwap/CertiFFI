/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.RegPair
public import CertiFFI.Card.Interrupt.Descriptor
public import IsaWitness.Release.Export.TwoRunCallNodes

/-! The scalar memory calls of a replay under two descriptors. The reference call succeeded. The
actual call returns the same value and keeps the relation between the runs, or takes a data abort
from the actual state before the call. What the two states must supply is stated per call. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
open IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
open IsaWitness.Release.Export.TwoRunPairRetry
open IsaWitness.Release.Export.TwoRunCallNodes
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.Mem.Store (PairPost)
open IsaWitness.Std.UserView (CycleExecReady)
set_option autoImplicit false

/-- A general-purpose access at `va`, in scope from the ready state `a`, took a data abort to
`t`. No data byte was written from `a`. -/
def AbortedAt (a : State) (c : Cfg) (acc : AccessDescriptor) (al : Bool) (va : BitVec 64)
    (t : State) : Prop :=
  InScope a va acc c ∧ acc.acctype = .AccessType_GPR ∧ CycleExecReady a ∧
    IsaWitness.Std.Cycle.Proof.ExecFrame a.regs ∧
    DataAbortWitness a c acc al va t ∧ AbortUserProjectionReady a c acc al va t

/-- The successful alternatives of a translation reach RAM. -/
def Ram (s : State) (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56

/-- The successful alternatives of a translation reach backed RAM after their own update. -/
def RamRead (s : State) (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}

/-- What a scalar load of `n` bytes at `va` needs of a related pair of states. `same` and `keep`
are the two facts about memory: the loads read equal bytes, and they keep the memory relation. -/
structure LoadOk (M : Memory → Memory → Prop) (accR accA : AccessDescriptor) (va : BitVec 64)
    (n : Nat) (r a : State) : Prop where
  cfg : ∃ cR cA, Profile r va n accR cR ∧ Profile a va n accA cA ∧
    DataLoadAcc accR ∧ DataLoadAcc accA ∧
    (accR.acqsc || accR.acqpc || accR.relsc) = false ∧
    (accA.acqsc || accA.acqpc || accA.relsc) = false ∧
    RamRead r cR accR va n ∧ RamRead a cA accA va n ∧
    (∀ value fin valueR r',
      ReadPost a (translate cA (memOf a) (accessOf accA (IsAligned__1 va n)) va) cA.ee n value
        fin →
      ReadPost r (translate cR (memOf r) (accessOf accR (IsAligned__1 va n)) va) cR.ee n valueR
        r' → value = valueR ∧ M r'.mem fin.mem)

/-- What a scalar store needs of a related pair of states. -/
structure StoreOk (M : Memory → Memory → Prop) (accR accA : AccessDescriptor) (va : BitVec 64)
    (n : Nat) (v : BitVec (n * 8)) (r a : State) : Prop where
  cfg : ∃ cR cA, Profile r va n accR cR ∧ Profile a va n accA cA ∧
    StoreAcc accR ∧ StoreAcc accA ∧ Ram r cR accR va n ∧ Ram a cA accA va n ∧
    (∀ fin r',
      StorePost a (translate cA (memOf a) (accessOf accA (IsAligned__1 va n)) va) cA.ee n
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth v : BitVec (n * 8))) fin →
      StorePost r (translate cR (memOf r) (accessOf accR (IsAligned__1 va n)) va) cR.ee n
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth v : BitVec (n * 8))) r' →
      M r'.mem fin.mem)

variable {rm am : Memory} {ar : Regs}
variable {obs W : List Loc} {r₀ a₀ : Regs} {M : Memory → Memory → Prop}
  {Stop : State → State → State → exception → State → Prop} {G : Regs → Prop}
  {ref act : AccessDescriptor} {va : BitVec 64} {n : Nat}

theorem Related.regs {r a r' a' : State} (h : Related obs W r₀ a₀ M r a)
    (er : r'.regs = r.regs) (ea : a'.regs = a.regs) (m : M r'.mem a'.mem) :
    Related obs W r₀ a₀ M r' a' :=
  ⟨⟨by rw [er, ea]; exact h.1.agree, by rw [er]; exact h.1.left, by rw [ea]; exact h.1.right,
    by rw [er, ea]; exact h.1.written⟩, m⟩

variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

/-- A scalar load under two descriptors. -/
theorem pairedRead
    (ok : ∀ r a, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a → LoadOk M ref act va n r a)
    (stop : ∀ r r' a t cA, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a →
      AbortedAt a cA act (IsAligned__1 va n) va t → Stop r r' a (.Error_ExceptionTaken ()) t) :
    Replay.PairedAt (Related obs W r₀ a₀ M) Stop G rm am ar ref act
      (fun acc => Mem.Call.read va n acc) := by
  intro r a v r' g inp rel run
  obtain ⟨cR, cA, pr, pa, dR, dA, uR, uA, ramR, ramA, same⟩ := (ok r a g inp rel).cfg
  rcases read_pair pr pa dR dA uR uA ramR ramA run
      (fun value fin valueR hA hR => (same value fin valueR r' hA hR).1) with
    ⟨value, fin, eq, postA, postR⟩ | ⟨t, eq, wit, proj⟩
  · refine .inl ⟨fin, eq, rel.regs ?_ ?_ (same value fin value r' postA postR).2⟩
    · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postR
      exact regs
    · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postA
      exact regs
  · exact .inr ⟨_, t, eq, stop r r' a t cA g inp rel ⟨pa.scope, pa.gpr, pa.ready, pa.frame, wit, proj⟩⟩

/-- A scalar store under two descriptors. -/
theorem pairedWrite {v : BitVec (n * 8)}
    (ok : ∀ r a, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a → StoreOk M ref act va n v r a)
    (stop : ∀ r r' a t cA, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a →
      AbortedAt a cA act (IsAligned__1 va n) va t → Stop r r' a (.Error_ExceptionTaken ()) t) :
    Replay.PairedAt (Related obs W r₀ a₀ M) Stop G rm am ar ref act
      (fun acc => Mem.Call.write va n acc v) := by
  intro r a u r' g inp rel run
  obtain ⟨cR, cA, pr, pa, sR, sA, ramR, ramA, kept⟩ := (ok r a g inp rel).cfg
  rcases write_node pr sR v ramR with ⟨finR, eqR, postR⟩ | ⟨t, eqR, _⟩
  · rw [run] at eqR
    injection eqR with _ es
    subst es
    rcases write_node pa sA v ramA with ⟨fin, eq, postA⟩ | ⟨t, eq, wit, proj⟩
    · refine .inl ⟨fin, eq, rel.regs ?_ ?_ (kept fin r' postA postR)⟩
      · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postR
        exact regs
      · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postA
        exact regs
    · exact .inr ⟨_, t, eq, stop r r' a t cA g inp rel ⟨pa.scope, pa.gpr, pa.ready, pa.frame, wit, proj⟩⟩
  · rw [run] at eqR
    cases eqR

/-- The same for a pair call that stays inside one 16-byte quantity. -/
def RamP (s : State) (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56

def RamReadP (s : State) (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}

/-- What a load pair inside one quantity needs of a related pair of states. -/
structure LoadPairOk (M : Memory → Memory → Prop) (accR accA : AccessDescriptor)
    (va : BitVec 64) (n : Nat) (r a : State) : Prop where
  cfg : ∃ cR cA, Profile r va n accR cR ∧ Profile a va n accA cA ∧ (n = 8 ∨ n = 16) ∧
    DataLoadAcc accR ∧ DataLoadAcc accA ∧
    (accR.acqsc || accR.acqpc || accR.relsc) = false ∧
    (accA.acqsc || accA.acqpc || accA.relsc) = false ∧
    RamReadP r cR accR va n ∧ RamReadP a cA accA va n ∧
    (∀ value fin valueR r',
      ReadPost a (translate cA (memOf a) (accessOf accA (isAligned va (n / 2))) va) cA.ee n value
        fin →
      ReadPost r (translate cR (memOf r) (accessOf accR (isAligned va (n / 2))) va) cR.ee n
        valueR r' → value = valueR ∧ M r'.mem fin.mem)

/-- What a store pair inside one quantity needs of a related pair of states. -/
structure StorePairOk (M : Memory → Memory → Prop) (accR accA : AccessDescriptor)
    (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) (r a : State) : Prop where
  cfg : ∃ cR cA, Profile r va n accR cR ∧ Profile a va n accA cA ∧ (n = 8 ∨ n = 16) ∧
    StoreAcc accR ∧ StoreAcc accA ∧ RamP r cR accR va n ∧ RamP a cA accA va n ∧
    (∀ fin r',
      PairPost a (translate cA (memOf a) (accessOf accA (isAligned va (n / 2))) va) cA.ee n
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth v : BitVec (n * 8))) fin →
      PairPost r (translate cR (memOf r) (accessOf accR (isAligned va (n / 2))) va) cR.ee n
        (Sail.BitVec.castWidth (Sail.BitVec.castWidth v : BitVec (n * 8))) r' →
      M r'.mem fin.mem)

/-- A load pair inside one quantity under two descriptors. -/
theorem pairedReadP
    (ok : ∀ r a, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a → LoadPairOk M ref act va n r a)
    (stop : ∀ r r' a t cA, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a →
      AbortedAt a cA act (isAligned va (n / 2)) va t → Stop r r' a (.Error_ExceptionTaken ()) t) :
    Replay.PairedAt (Related obs W r₀ a₀ M) Stop G rm am ar ref act
      (fun acc => Mem.Call.readP va n acc true) := by
  intro r a v r' g inp rel run
  obtain ⟨cR, cA, pr, pa, width, dR, dA, uR, uA, ramR, ramA, same⟩ := (ok r a g inp rel).cfg
  rcases readP_pair pr pa dR dA uR uA width ramR ramA run
      (fun value fin valueR hA hR => (same value fin valueR r' hA hR).1) with
    ⟨value, fin, eq, postA, postR⟩ | ⟨t, eq, wit, proj⟩
  · refine .inl ⟨fin, eq, rel.regs ?_ ?_ (same value fin value r' postA postR).2⟩
    · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postR
      exact regs
    · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postA
      exact regs
  · exact .inr ⟨_, t, eq, stop r r' a t cA g inp rel ⟨pa.scope, pa.gpr, pa.ready, pa.frame, wit, proj⟩⟩

/-- A store pair inside one quantity under two descriptors. -/
theorem pairedWriteP {v : BitVec (n * 8)}
    (ok : ∀ r a, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a → StorePairOk M ref act va n v r a)
    (stop : ∀ r r' a t cA, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a →
      AbortedAt a cA act (isAligned va (n / 2)) va t → Stop r r' a (.Error_ExceptionTaken ()) t) :
    Replay.PairedAt (Related obs W r₀ a₀ M) Stop G rm am ar ref act
      (fun acc => Mem.Call.writeP va n acc true v) := by
  intro r a u r' g inp rel run
  obtain ⟨cR, cA, pr, pa, width, sR, sA, ramR, ramA, kept⟩ := (ok r a g inp rel).cfg
  rcases writeP_node pr sR v width ramR with ⟨finR, eqR, postR⟩ | ⟨t, eqR, _⟩
  · rw [run] at eqR
    injection eqR with _ es
    subst es
    rcases writeP_node pa sA v width ramA with ⟨fin, eq, postA⟩ | ⟨t, eq, wit, proj⟩
    · refine .inl ⟨fin, eq, rel.regs ?_ ?_ (kept fin r' postA postR)⟩
      · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postR
        exact regs
      · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postA
        exact regs
    · exact .inr ⟨_, t, eq, stop r r' a t cA g inp rel ⟨pa.scope, pa.gpr, pa.ready, pa.frame, wit, proj⟩⟩
  · rw [run] at eqR
    cases eqR

/-! Pair calls that cross a 16-byte quantity at an address aligned to half the pair. -/

/-- The low half reaches RAM, and after it the high half is in scope, ready and reaches RAM. -/
def CrossRam (s : State) (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat) : Prop :=
  (∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56) ∧
  ∀ (low : BitVec (8 * readHalf n)) t,
    StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
    InScope t (BitVec.addInt va (readHalf n)) acc c ∧ CycleExecReady t ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56

def CrossRamRead (s : State) (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat) :
    Prop :=
  (∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
        ReadBacked (readHalf n) pa {s with mem := applyUpdate c.ee s.mem alt.update}) ∧
  ∀ (low : BitVec (readHalf n * 8)) t,
    ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
    InScope t (BitVec.addInt va (readHalf n)) acc c ∧ CycleExecReady t ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
            ReadBacked (readHalf n) pa {t with mem := applyUpdate c.ee t.mem alt.update}

/-- What a crossing store pair needs of a related pair of states. -/
structure StoreCrossOk (M : Memory → Memory → Prop) (accR accA : AccessDescriptor)
    (va : BitVec 64) (n : Nat) (r a : State) : Prop where
  cfg : ∃ cR cA, Cross r va n accR cR ∧ Cross a va n accA cA ∧
    StoreAcc accR ∧ StoreAcc accA ∧ CrossRam r cR accR va n ∧ CrossRam a cA accA va n ∧
    (∀ (lowA highA lowR highR : BitVec (8 * readHalf n)) midA fin midR r',
      StorePost a (translate cA (memOf a) (accessOf accA true) va) cA.ee (readHalf n) lowA midA →
      StorePost midA (translate cA (memOf midA) (accessOf accA true)
        (BitVec.addInt va (readHalf n))) cA.ee (readHalf n) highA fin →
      StorePost r (translate cR (memOf r) (accessOf accR true) va) cR.ee (readHalf n) lowR midR →
      StorePost midR (translate cR (memOf midR) (accessOf accR true)
        (BitVec.addInt va (readHalf n))) cR.ee (readHalf n) highR r' →
      (∀ j < readHalf n, lowA.extractLsb' (8 * j) 8 = lowR.extractLsb' (8 * j) 8) →
      (∀ j < readHalf n, highA.extractLsb' (8 * j) 8 = highR.extractLsb' (8 * j) 8) →
      M r'.mem fin.mem)

/-- What a crossing load pair needs of a related pair of states. -/
structure LoadCrossOk (M : Memory → Memory → Prop) (accR accA : AccessDescriptor)
    (va : BitVec 64) (n : Nat) (r a : State) : Prop where
  cfg : ∃ cR cA, Cross r va n accR cR ∧ Cross a va n accA cA ∧
    DataLoadAcc accR ∧ DataLoadAcc accA ∧
    CrossRamRead r cR accR va n ∧ CrossRamRead a cA accA va n ∧
    (∀ (lowA highA lowR highR : BitVec (readHalf n * 8)) midA fin midR r',
      ReadPost a (translate cA (memOf a) (accessOf accA true) va) cA.ee (readHalf n) lowA midA →
      ReadPost midA (translate cA (memOf midA) (accessOf accA true)
        (BitVec.addInt va (readHalf n))) cA.ee (readHalf n) highA fin →
      ReadPost r (translate cR (memOf r) (accessOf accR true) va) cR.ee (readHalf n) lowR midR →
      ReadPost midR (translate cR (memOf midR) (accessOf accR true)
        (BitVec.addInt va (readHalf n))) cR.ee (readHalf n) highR r' →
      lowA = lowR ∧ highA = highR ∧ M r'.mem fin.mem)

/-- A crossing store pair under two descriptors. -/
theorem pairedWriteX {v : BitVec (n * 8)}
    (ok : ∀ r a, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a → StoreCrossOk M ref act va n r a)
    (stop : ∀ r r' a t cA, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a →
      AbortedAt a cA act (true) va t → Stop r r' a (.Error_ExceptionTaken ()) t)
    (stopHigh : ∀ r r' a t cR cA (lowR highR lowA : BitVec (8 * readHalf n)) midR midA,
      G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a → Cross r va n ref cR → Cross a va n act cA →
      (∀ j < readHalf n, lowR.extractLsb' (8 * j) 8 =
        (Sail.BitVec.castWidth v : BitVec (n * 8)).extractLsb' (8 * j) 8) →
      (∀ j < readHalf n, highR.extractLsb' (8 * j) 8 =
        (Sail.BitVec.castWidth v : BitVec (n * 8)).extractLsb' (8 * (readHalf n + j)) 8) →
      (∀ j < readHalf n, lowA.extractLsb' (8 * j) 8 =
        (Sail.BitVec.castWidth v : BitVec (n * 8)).extractLsb' (8 * j) 8) →
      StorePost r (translate cR (memOf r) (accessOf ref true) va) cR.ee (readHalf n) lowR midR →
      StorePost midR (translate cR (memOf midR) (accessOf ref true)
        (BitVec.addInt va (readHalf n))) cR.ee (readHalf n) highR r' →
      StorePost a (translate cA (memOf a) (accessOf act true) va) cA.ee (readHalf n) lowA midA →
      AbortedAt midA cA act true (BitVec.addInt va (readHalf n)) t →
      Stop r r' a (.Error_ExceptionTaken ()) t) :
    Replay.PairedAt (Related obs W r₀ a₀ M) Stop G rm am ar ref act
      (fun acc => Mem.Call.writeP va n acc true v) := by
  intro r a u r' g inp rel run
  obtain ⟨cR, cA, pr, pa, sR, sA, ramR, ramA, kept⟩ := (ok r a g inp rel).cfg
  rcases writeX_node pr sR v ramR.1 ramR.2 with
    ⟨finR, midR, lowR, highR, eqR, lR, hR, p1R, p2R⟩ | ⟨t, eqR, _⟩
  · rw [run] at eqR
    injection eqR with _ es
    subst es
    rcases writeX_node pa sA v ramA.1 ramA.2 with
      ⟨fin, midA, lowA, highA, eq, lA, hA, p1A, p2A⟩ | ⟨t, eq, low | high⟩
    · refine .inl ⟨fin, eq, rel.regs ?_ ?_ (kept lowA highA lowR highR midA fin midR r'
        p1A p2A p1R p2R (fun j hj => (lA j hj).trans (lR j hj).symm)
        (fun j hj => (hA j hj).trans (hR j hj).symm))⟩
      · obtain ⟨_, _, _, _, _, _, _, regs1, _⟩ := p1R
        obtain ⟨_, _, _, _, _, _, _, regs2, _⟩ := p2R
        rw [regs2, regs1]
      · obtain ⟨_, _, _, _, _, _, _, regs1, _⟩ := p1A
        obtain ⟨_, _, _, _, _, _, _, regs2, _⟩ := p2A
        rw [regs2, regs1]
    · exact .inr ⟨_, t, eq, stop r r' a t cA g inp rel ⟨pa.scope, pa.gpr, pa.ready, pa.frame, low.1, low.2⟩⟩
    · obtain ⟨low, mid, bytes, post, wit, proj⟩ := high
      obtain ⟨scope2, ready2, _⟩ := ramA.2 low mid post
      have regs : mid.regs = a.regs := by
        obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
        exact regs
      exact .inr ⟨_, t, eq, stopHigh r r' a t cR cA lowR highR low midR mid g inp rel pr pa lR hR
        bytes p1R p2R post ⟨scope2, pa.gpr, ready2, regs ▸ pa.frame, wit, proj⟩⟩
  · rw [run] at eqR
    cases eqR

/-- A crossing load pair under two descriptors. -/
theorem pairedReadX
    (ok : ∀ r a, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a → LoadCrossOk M ref act va n r a)
    (stop : ∀ r r' a t cA, G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a →
      AbortedAt a cA act (true) va t → Stop r r' a (.Error_ExceptionTaken ()) t)
    (stopHigh : ∀ r r' a t cR cA (lowR highR lowA : BitVec (readHalf n * 8)) midR midA,
      G r.regs → Replay.Inputs rm am ar r a → Related obs W r₀ a₀ M r a → Cross r va n ref cR → Cross a va n act cA →
      ReadPost r (translate cR (memOf r) (accessOf ref true) va) cR.ee (readHalf n) lowR midR →
      ReadPost midR (translate cR (memOf midR) (accessOf ref true)
        (BitVec.addInt va (readHalf n))) cR.ee (readHalf n) highR r' →
      ReadPost a (translate cA (memOf a) (accessOf act true) va) cA.ee (readHalf n) lowA midA →
      AbortedAt midA cA act true (BitVec.addInt va (readHalf n)) t →
      Stop r r' a (.Error_ExceptionTaken ()) t) :
    Replay.PairedAt (Related obs W r₀ a₀ M) Stop G rm am ar ref act
      (fun acc => Mem.Call.readP va n acc true) := by
  intro r a v r' g inp rel run
  obtain ⟨cR, cA, pr, pa, dR, dA, ramR, ramA, same⟩ := (ok r a g inp rel).cfg
  rcases readX_node pr dR ramR.1 ramR.2 with
    ⟨finR, midR, lowR, highR, eqR, regsR, p1R, p2R⟩ | ⟨t, eqR, _⟩
  · rw [run] at eqR
    injection eqR with ev es
    subst es
    rcases readX_node pa dA ramA.1 ramA.2 with
      ⟨fin, midA, lowA, highA, eq, regsA, p1A, p2A⟩ | ⟨t, eq, low | high⟩
    · obtain ⟨el, eh, m⟩ := same lowA highA lowR highR midA fin midR r' p1A p2A p1R p2R
      subst el
      subst eh
      exact .inl ⟨fin, by rw [eq, ev], rel.regs regsR regsA m⟩
    · exact .inr ⟨_, t, eq, stop r r' a t cA g inp rel ⟨pa.scope, pa.gpr, pa.ready, pa.frame, low.1, low.2⟩⟩
    · obtain ⟨low, mid, post, wit, proj⟩ := high
      obtain ⟨scope2, ready2, _⟩ := ramA.2 low mid post
      have regs : mid.regs = a.regs := by
        obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
        exact regs
      exact .inr ⟨_, t, eq, stopHigh r r' a t cR cA lowR highR low midR mid g inp rel pr pa
        p1R p2R post ⟨scope2, pa.gpr, ready2, regs ▸ pa.frame, wit, proj⟩⟩
  · rw [run] at eqR
    cases eqR

/-! A data abort of a memory call leaves EL0. One state only: nothing relates it to another
run, so it applies to a reference run as well. -/

omit [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts] in
theorem abortedLate {s t : State} {c : Cfg} {acc : AccessDescriptor} {al : Bool}
    {va : BitVec 64} (h : AbortUserProjectionReady s c acc al va t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨⟨el, _, hel, _, _, eq, _⟩, _⟩ := h
  rw [eq]
  rcases hel with h | h <;> rw [h] <;> decide

section Late
variable {s t : State} {acc : AccessDescriptor} {c : Cfg}

theorem lateRead (p : Profile s va n acc c) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (ram : RamRead s c acc va n)
    (run : (Mem.Call.read va n acc).run s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  rcases read_node p data unordered ram with ⟨_, _, eq, _⟩ | ⟨x, eq, _, proj⟩
  · rw [run] at eq; cases eq
  · rw [run] at eq; cases eq; exact abortedLate proj

theorem lateWrite (p : Profile s va n acc c) (store : StoreAcc acc) (v : BitVec (n * 8))
    (ram : Ram s c acc va n)
    (run : (Mem.Call.write va n acc v).run s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  rcases write_node p store v ram with ⟨_, eq, _⟩ | ⟨x, eq, _, proj⟩
  · rw [run] at eq; cases eq
  · rw [run] at eq; cases eq; exact abortedLate proj

theorem lateReadP (p : Profile s va n acc c) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (width : n = 8 ∨ n = 16)
    (ram : RamReadP s c acc va n)
    (run : (Mem.Call.readP va n acc true).run s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  rcases readP_node p data unordered width ram with ⟨_, _, eq, _⟩ | ⟨x, eq, _, proj⟩
  · rw [run] at eq; cases eq
  · rw [run] at eq; cases eq; exact abortedLate proj

theorem lateWriteP (p : Profile s va n acc c) (store : StoreAcc acc) (v : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (ram : RamP s c acc va n)
    (run : (Mem.Call.writeP va n acc true v).run s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  rcases writeP_node p store v width ram with ⟨_, eq, _⟩ | ⟨x, eq, _, proj⟩
  · rw [run] at eq; cases eq
  · rw [run] at eq; cases eq; exact abortedLate proj

theorem lateReadX (p : Cross s va n acc c) (data : DataLoadAcc acc)
    (ram : CrossRamRead s c acc va n)
    (run : (Mem.Call.readP va n acc true).run s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  rcases readX_node p data ram.1 ram.2 with ⟨_, _, _, _, eq, _⟩ | ⟨x, eq, low | high⟩
  · rw [run] at eq; cases eq
  · rw [run] at eq; cases eq; exact abortedLate low.2
  · rw [run] at eq; cases eq
    obtain ⟨_, _, _, _, proj⟩ := high
    exact abortedLate proj

theorem lateWriteX (p : Cross s va n acc c) (store : StoreAcc acc) (v : BitVec (n * 8))
    (ram : CrossRam s c acc va n)
    (run : (Mem.Call.writeP va n acc true v).run s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  rcases writeX_node p store v ram.1 ram.2 with ⟨_, _, _, _, eq, _⟩ | ⟨x, eq, low | high⟩
  · rw [run] at eq; cases eq
  · rw [run] at eq; cases eq; exact abortedLate low.2
  · rw [run] at eq; cases eq
    obtain ⟨_, _, _, _, _, proj⟩ := high
    exact abortedLate proj

end Late

end CertiFFI.Card.Interrupt
end
