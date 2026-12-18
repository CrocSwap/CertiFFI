/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import CertiFFI.Card.Rules.Release.Export.LineCert.Next
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
public import CertiFFI.Card.Rules.Release.Export.KitMem
public import IsaWitness.Cycle.Interface.UserMemFetch
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
/-!
# `Release.Export.CalleeSummary.Defs`: the Ph3 callee-summary interface (D2309)

What pipeline's run certifier consumes for a call into a runtime function (lean_byte_array_push,
allocation and reference-counting helpers). A `Summary` fixes the callee's entry, its
words and sites, the PCs the call may visit (`Region`, which includes fast-path callees such as
mi_free), a pre that EXCLUDES every slow path, the exact cycle count (`fuel`), a post, and the
EL0 virtual bytes the call may change (`Footprint`).

`Holds C` is the contract: `run` (some `fuel s`-run returns to `X30` with `Returns`) and `all`
(every run of at most `fuel s` cycles stays in `Region`, and at `fuel s` it satisfies `Returns`).
The ABI, system-register and memory frames are part of `Returns`; `Resumes` gives the caller's
cycle-start bundle at the return word (`Start`, `NextWordFacts`, `BTypeNext = 0`), so the caller
rebuilds its own line invariant at the return site with `LineCert.ready_of_start`.

Slow paths are never hypotheses here. Each one is a named `Prop` with fixed content, OPEN until
proved (`Open`), listed next to the callee's summary.

Imports: besides the kit, `Defs` imports one library module,
`Release.TwoRun.CalleeSummary.Step.CodeImage`, for the def `Step.FetchBacked` used in `Resumes`.
No library theorem is re-exported.
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.ModelIface.Arch.Export.QuietPoll
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart

namespace CertiFFI.Card.Rules.Release.Export.CalleeSummary
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- A callee summary: entry, code, visited PCs, pre (fast path only), exact fuel, post and
footprint. -/
structure Summary where
  /-- The callee's first PC (the BL target). -/
  entry : BitVec 64
  /-- The word at `entry + 4 * k`. -/
  words : Nat → BitVec 32
  /-- Per-index site facts, as `LineCert.Ready`'s `Site`. -/
  Site : Nat → State → Prop
  /-- The PCs a call may visit before it returns (own code and fast-path callees). -/
  Region : BitVec 64 → Prop
  /-- Arguments, heap relation and code in place; excludes every slow path. -/
  Pre : State → Prop
  /-- The exact number of user cycles from the entry state to the return. -/
  fuel : State → Nat
  /-- Return value and heap relation after the call. -/
  Post : State → State → Prop
  /-- The low EL0 virtual addresses whose bytes the call may change, given the entry state. -/
  Footprint : State → BitVec 64 → Prop

/-- The ABI frame: callee-saved `x19`-`x29` and the return address `x30` (`19 ≤ i < 31`) and
`SP_EL0` kept, still at EL0. -/
def AbiFrame (s t : State) : Prop :=
  (∀ (i : Nat) (h : i < 31), 19 ≤ i → t.regs.gpr[i] = s.regs.gpr[i]) ∧
    t.regs.SP_EL0 = s.regs.SP_EL0 ∧ t.regs.PSTATE.EL = 0#2

/-- The system locations every in-scope user cycle keeps (`S3Rebuild.next_agree`'s
`rebuildLocs`: configuration, translation control, EL, SS, IL) and the thread pointers. -/
def sysLocs : List Loc :=
  CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildLocs ++
    [.bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDRRO_EL0]

/-- The system frame: the cycle-start views agree on `sysLocs`. (Draft v1 asked for every
register outside `gpr`/`SP_EL0`/`_PC`/flags; every cycle writes model-internal registers
(`InGuardedPage`, `__InstructionStep`, `BTypeCompatible`, `SEE`, ...), so that was unprovable.) -/
def SysFrame (s t : State) : Prop := Agree sysLocs (seeReset s).regs (seeReset t).regs

/-- The memory frame, in the kit's EL0 view (`KitMem.OwnWritesView`): every low EL0-readable byte
that is no tagged twin of a footprint byte (`KitMem.TagClosed`, D2473: under `TBI0 = 1` a twin
reads the written PA) reads the same at `t` as at `s`. -/
def MemFrame (C : Summary) (s t : State) : Prop :=
  KitMem.OwnWritesView s t (KitMem.TagClosed (C.Footprint s))

/-- What a call entered at `s` promises at its return state `t`. -/
def Returns (C : Summary) (s t : State) : Prop :=
  t.regs._PC = s.regs.gpr[30] ∧ C.Post s t ∧ AbiFrame s t ∧ SysFrame s t ∧ MemFrame C s t ∧
    t.regs.PSTATE.BTYPE = 0#2 ∧ QuietPend t.regs

section Hold
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **Resuming the caller** (pipeline 17:12Z): `BTypeNext = 0` at the return, and for any caller
word at the return address `X30` (bytes and fetch facts in the EL0 views at entry, the word
statically in scope), the return state is a rebuild `Start` for that word with its
`NextWordFacts`. -/
def Resumes (s t : State) : Prop :=
  Register.BTypeNext.get (seeReset t).regs = 0#2 ∧
  ∀ e0 e1 e2 e3 : BitVec 8, LineCert.WordStatic (codeWord e0 e1 e2 e3) →
    CodeAtPC (seeReset s) s.regs.gpr[30] e0 e1 e2 e3 →
    (∀ j < 4, Step.FetchBacked (seeReset s) (s.regs.gpr[30] + BitVec.ofNat 64 j)) →
    (∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real inv t c acc (codeWord e0 e1 e2 e3) sF) ∧
    NextWordFacts inv (seeReset t) e0 e1 e2 e3

/-- The entry hypotheses: at `entry`, the pre, the cycle-start bundle for word 0, no pending
interrupt, and a return address outside the callee. -/
def Hyp (C : Summary) (s : State) : Prop :=
  s.regs._PC = C.entry ∧ C.Pre s ∧
    LineCert.Ready I hI (real := real) inv C.words C.Site 0 (seeReset s) ∧
    QuietPend s.regs ∧ ¬ C.Region s.regs.gpr[30]

/-- What the caller's BL line needs to build `Hyp`'s cycle-start bundle at the entry with
`rebuild_of_next` (pipeline amendment (a)): under the pre at `entry`, the entry word's bytes and
fetch facts (`NextWordFacts`), and `Site 0` at every cycle start with `BTYPE = 0`. -/
def EntryFacts (C : Summary) : Prop :=
  ∀ s, s.regs._PC = C.entry → C.Pre s →
    (∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = C.words 0 ∧
      NextWordFacts inv (seeReset s) e0 e1 e2 e3) ∧
    (∀ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real inv s c acc (C.words 0) sF → (seeReset s).regs.PSTATE.BTYPE = 0#2 →
        C.Site 0 (seeReset s))

/-- Every footprint address is EL0-writable at the entry (pipeline amendment (a)): code (RX/RO)
and translation-table pages (not EL0-mapped) are then outside every footprint, so `MemFrame` keeps
them. -/
def FootprintWritable (C : Summary) : Prop :=
  ∀ s x, Hyp I hI real inv C s → C.Footprint s x →
    ∃ pa, IsaWitness.Std.Leak.el0WritePA? s x = some pa

/-- **The callee contract**: a `fuel s`-run returns (`run`), every run of at most `fuel s`
cycles stays in `Region` and returns exactly at `fuel s` (`all`), the entry is in `Region`, and
the caller can establish the entry facts (`EntryFacts`), and the footprint is EL0-writable. -/
def Holds (C : Summary) : Prop :=
  (∀ s, Hyp I hI real inv C s →
    ∃ t, RunG (UserCycle real inv) (C.fuel s) s t ∧ Returns C s t ∧
      Resumes real inv s t) ∧
  (∀ s m t, Hyp I hI real inv C s → m ≤ C.fuel s → RunG (UserCycle real inv) m s t →
    (m < C.fuel s → C.Region t.regs._PC) ∧
      (m = C.fuel s → Returns C s t ∧ Resumes real inv s t)) ∧
  C.Region C.entry ∧ EntryFacts real inv C ∧ FootprintWritable I hI real inv C

/-- A slow path as a named OPEN obligation: from the entry hypotheses with the fast-path pre
replaced by `Slow`, some run returns with `Post'` and, as `Returns` and `Resumes`, the ABI and
system frames, `BTYPE = 0`, no pending interrupt and the caller's cycle-start bundle, so a proved
slow path is resumable. Its memory effect is `Post'`'s (no `MemFrame`: a slow path may write
outside the fast path's `Footprint`). Never a hypothesis of `Holds`. -/
def Open (C : Summary) (Slow : State → Prop) (Post' : State → State → Prop) : Prop :=
  ∀ s, s.regs._PC = C.entry → Slow s →
    LineCert.Ready I hI (real := real) inv C.words C.Site 0 (seeReset s) →
    QuietPend s.regs → ∃ n t, RunG (UserCycle real inv) n s t ∧ t.regs._PC = s.regs.gpr[30] ∧
      Post' s t ∧ AbiFrame s t ∧ SysFrame s t ∧ t.regs.PSTATE.BTYPE = 0#2 ∧ QuietPend t.regs ∧
      Resumes real inv s t

end Hold
end CertiFFI.Card.Rules.Release.Export.CalleeSummary
