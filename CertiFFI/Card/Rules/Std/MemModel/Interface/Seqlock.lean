/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Export.InstructionData.Cat.AArch64

/-!
# Thin Foundational Interface for the Seqlock Reader (Lane CO, stage C3 consumer)

This file stays in CertiFFI although it names only the Arm model: it describes how a program reads
data over a whole run, not a fact about one step of the processor.

Definitions ONLY (zero proofs, zero tactics, chip-agnostic per D1629; Rule 7).

Cat-level vocabulary for reader-side seqlock consistency (vDSO `clock_gettime` snapshot of the
`[vvar]` time data; `docs/memmodel/VDSO-SEQLOCK-LIVENESS.md`):

* Reader side (one user thread): `ReadOrderedBefore ex a b` is the ordering the vDSO reader uses
  between its sequence-counter loads and its data loads: a `DMB LD` or `DMB` (full) between them
  in `po`, or `a` an acquire load (`LDAR`/`LDAPR`). Each disjunct is a `bob` clause
  (`aarch64.cat` lines 132-135), hence in `Cat.ob`.
* Writer side (the kernel, which on the run model appears as `.env` atomic steps that follow
  the kernel's write granularity: seq-odd, data, seq-even; falsifier 5b): the writer's order
  `WO` is ABSTRACT. A consumer supplies it with a proof that `Cat.ob ∪ WO` is acyclic; on runs,
  `WO` is the step order between atomic steps, which `BlocksAtBoundaries(Outside)` keeps.
* `ExtToWrites ex x`: every write that the reader event `x` reads from (`rf`) or reads before
  (`fr`) is external to `x`, i.e. no write of the reader thread to the location `x` reads. The
  reader's other writes (its stack, its result struct) are unconstrained.
-/

namespace CertiFFI.Card.Rules.Std.MemModel.Seqlock
open IsaWitness.Std.MemModel

set_option autoImplicit false
@[expose] public section

variable {E : Type}

/-- Reader-side ordering between two reader events: a `DMB LD` or full `DMB` between them in
`po`, or `a` an acquire / acquire-PC load before `b` in `po`. -/
def ReadOrderedBefore (ex : CandidateExec E) (a b : E) : Prop :=
  (∃ d, ex.po a d ∧ ex.DMBLd d ∧ ex.po d b) ∨
  (∃ d, ex.po a d ∧ ex.DMBFull d ∧ ex.po d b) ∨
  ((ex.A a ∨ ex.Q a) ∧ ex.po a b)

/-- The writes `x` reads from, and the writes `x` reads before, are external to `x` (only
writes `rf`/`fr`-related to `x` are constrained, so writes elsewhere are allowed). -/
def ExtToWrites (ex : CandidateExec E) (x : E) : Prop :=
  (∀ w, ex.rf w x → ex.extRel w x) ∧ (∀ w, ex.fr x w → ex.extRel x w)

/-- One seqlock read pass: first sequence load `rs1`, a data load `rd`, second sequence load
`rs2`, with reader ordering `rs1 → rd → rs2`, all explicit value-returning reads, each external to
the writes it is `rf`/`fr`-related to. -/
structure ReadPass (ex : CandidateExec E) (rs1 rd rs2 : E) : Prop where
  rs1_exp : ex.Exp rs1 ∧ ex.R rs1
  rd_exp : ex.Exp rd ∧ ex.R rd
  rs2_exp : ex.Exp rs2 ∧ ex.R rs2
  /-- The ordering loads return a value (`DMB LD` orders only non-`NoRet` reads). -/
  rs1_ret : ¬ ex.NoRet rs1
  rd_ret : ¬ ex.NoRet rd
  ord1 : ReadOrderedBefore ex rs1 rd
  ord2 : ReadOrderedBefore ex rd rs2
  ext1 : ExtToWrites ex rs1
  extd : ExtToWrites ex rd
  ext2 : ExtToWrites ex rs2

end
end CertiFFI.Card.Rules.Std.MemModel.Seqlock
