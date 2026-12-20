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
set_option autoImplicit false

/-- The actual call took a data abort from `a`, before any data byte was written. -/
def Aborted (a : State) (e : exception) (t : State) : Prop :=
  e = .Error_ExceptionTaken () ∧ ∃ c acc al va,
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

variable {obs W : List Loc} {r₀ a₀ : Regs} {M : Memory → Memory → Prop}
  {Stop : State → State → State → exception → State → Prop} {G : Regs → Prop}
  {ref act : AccessDescriptor} {va : BitVec 64} {n : Nat}

theorem Related.regs {r a r' a' : State} (h : Related obs W r₀ a₀ M r a)
    (er : r'.regs = r.regs) (ea : a'.regs = a.regs) (m : M r'.mem a'.mem) :
    Related obs W r₀ a₀ M r' a' :=
  ⟨⟨by rw [er, ea]; exact h.1.agree, by rw [er]; exact h.1.left, by rw [ea]; exact h.1.right⟩, m⟩

variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

/-- A scalar load under two descriptors. -/
theorem pairedRead
    (ok : ∀ r a, G r.regs → Related obs W r₀ a₀ M r a → LoadOk M ref act va n r a)
    (stop : ∀ r r' a e t, Aborted a e t → Stop r r' a e t) :
    Replay.Paired (Related obs W r₀ a₀ M) Stop G ref act
      (fun acc => Mem.Call.read va n acc) := by
  intro r a v r' g rel run
  obtain ⟨cR, cA, pr, pa, dR, dA, uR, uA, ramR, ramA, same⟩ := (ok r a g rel).cfg
  rcases read_pair pr pa dR dA uR uA ramR ramA run
      (fun value fin valueR hA hR => (same value fin valueR r' hA hR).1) with
    ⟨value, fin, eq, postA, postR⟩ | ⟨t, eq, wit, proj⟩
  · refine .inl ⟨fin, eq, rel.regs ?_ ?_ (same value fin value r' postA postR).2⟩
    · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postR
      exact regs
    · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postA
      exact regs
  · exact .inr ⟨_, t, eq, stop r r' a _ t ⟨rfl, cA, act, _, va, wit, proj⟩⟩

/-- A scalar store under two descriptors. -/
theorem pairedWrite {v : BitVec (n * 8)}
    (ok : ∀ r a, G r.regs → Related obs W r₀ a₀ M r a → StoreOk M ref act va n v r a)
    (stop : ∀ r r' a e t, Aborted a e t → Stop r r' a e t) :
    Replay.Paired (Related obs W r₀ a₀ M) Stop G ref act
      (fun acc => Mem.Call.write va n acc v) := by
  intro r a u r' g rel run
  obtain ⟨cR, cA, pr, pa, sR, sA, ramR, ramA, kept⟩ := (ok r a g rel).cfg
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
    · exact .inr ⟨_, t, eq, stop r r' a _ t ⟨rfl, cA, act, _, va, wit, proj⟩⟩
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
    (ok : ∀ r a, G r.regs → Related obs W r₀ a₀ M r a → LoadPairOk M ref act va n r a)
    (stop : ∀ r r' a e t, Aborted a e t → Stop r r' a e t) :
    Replay.Paired (Related obs W r₀ a₀ M) Stop G ref act
      (fun acc => Mem.Call.readP va n acc true) := by
  intro r a v r' g rel run
  obtain ⟨cR, cA, pr, pa, width, dR, dA, uR, uA, ramR, ramA, same⟩ := (ok r a g rel).cfg
  rcases readP_pair pr pa dR dA uR uA width ramR ramA run
      (fun value fin valueR hA hR => (same value fin valueR r' hA hR).1) with
    ⟨value, fin, eq, postA, postR⟩ | ⟨t, eq, wit, proj⟩
  · refine .inl ⟨fin, eq, rel.regs ?_ ?_ (same value fin value r' postA postR).2⟩
    · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postR
      exact regs
    · obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := postA
      exact regs
  · exact .inr ⟨_, t, eq, stop r r' a _ t ⟨rfl, cA, act, _, va, wit, proj⟩⟩

/-- A store pair inside one quantity under two descriptors. -/
theorem pairedWriteP {v : BitVec (n * 8)}
    (ok : ∀ r a, G r.regs → Related obs W r₀ a₀ M r a → StorePairOk M ref act va n v r a)
    (stop : ∀ r r' a e t, Aborted a e t → Stop r r' a e t) :
    Replay.Paired (Related obs W r₀ a₀ M) Stop G ref act
      (fun acc => Mem.Call.writeP va n acc true v) := by
  intro r a u r' g rel run
  obtain ⟨cR, cA, pr, pa, width, sR, sA, ramR, ramA, kept⟩ := (ok r a g rel).cfg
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
    · exact .inr ⟨_, t, eq, stop r r' a _ t ⟨rfl, cA, act, _, va, wit, proj⟩⟩
  · rw [run] at eqR
    cases eqR

end CertiFFI.Card.Interrupt
end
