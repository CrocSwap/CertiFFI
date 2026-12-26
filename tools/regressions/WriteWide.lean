/- SPDX-License-Identifier: Apache-2.0 -/
/-
This regression file has no module header, and nothing imports it.

What it checks: for a struct with 16 fields the tactic `write_gen_cell` of `WorksWrite.lean` proves what is true, and for a wrong model it shows the goal
that stays open. The function exchanges the fields `a3` and `a12` and adds `x1` to one of them; the wrong model forgets the store into `a12`.
Before D4396 the first `simp only` of the tactic used `eq_self`. For the fields that agree under a wrong model the kernel then compared the whole structs,
and the author waited 13 minutes for the goal, now 90 seconds. With that `simp only` this file needs more than the 120 seconds that C-regress allows.
The definitions `value0`, `value4` and `value5` are copied from a generated proof.
-/
import CertiFFI.Card.Entry.CallSafety.WorksWrite
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option linter.unusedVariables false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
noncomputable section
namespace WriteWide

abbrev Wide.parts : List CertiFFI.Card.Entry.CallSafety.Claim.Memory.Part := [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩, ⟨24, 8, 1, []⟩, ⟨32, 8, 1, []⟩, ⟨40, 8, 1, []⟩, ⟨48, 8, 1, []⟩, ⟨56, 8, 1, []⟩, ⟨64, 8, 1, []⟩, ⟨72, 8, 1, []⟩, ⟨80, 8, 1, []⟩, ⟨88, 8, 1, []⟩, ⟨96, 8, 1, []⟩, ⟨104, 8, 1, []⟩, ⟨112, 8, 1, []⟩, ⟨120, 8, 1, []⟩]
abbrev Wide := CertiFFI.Card.Entry.CallSafety.Claim.Memory.Contents Wide.parts
abbrev Wide.a0 (x : Wide) : BitVec 64 := x.1[0]
abbrev Wide.with_a0 (x : Wide) (v : BitVec 64) : Wide := (#v[v], x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a1 (x : Wide) : BitVec 64 := x.2.1[0]
abbrev Wide.with_a1 (x : Wide) (v : BitVec 64) : Wide := (x.1, #v[v], x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a2 (x : Wide) : BitVec 64 := x.2.2.1[0]
abbrev Wide.with_a2 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, #v[v], x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a3 (x : Wide) : BitVec 64 := x.2.2.2.1[0]
abbrev Wide.with_a3 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, #v[v], x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a4 (x : Wide) : BitVec 64 := x.2.2.2.2.1[0]
abbrev Wide.with_a4 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, #v[v], x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a5 (x : Wide) : BitVec 64 := x.2.2.2.2.2.1[0]
abbrev Wide.with_a5 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a6 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.1[0]
abbrev Wide.with_a6 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a7 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.2.1[0]
abbrev Wide.with_a7 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a8 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.2.2.1[0]
abbrev Wide.with_a8 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a9 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.2.2.2.1[0]
abbrev Wide.with_a9 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a10 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.2.2.2.2.1[0]
abbrev Wide.with_a10 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a11 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.2.2.2.2.2.1[0]
abbrev Wide.with_a11 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a12 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.2.2.2.2.2.2.1[0]
abbrev Wide.with_a12 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a13 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.2.2.2.2.2.2.2.1[0]
abbrev Wide.with_a13 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a14 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1[0]
abbrev Wide.with_a14 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, #v[v], x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ())
abbrev Wide.a15 (x : Wide) : BitVec 64 := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1[0]
abbrev Wide.with_a15 (x : Wide) (v : BitVec 64) : Wide := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, #v[v], ())
abbrev Wide.of (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) (a3 : BitVec 64) (a4 : BitVec 64) (a5 : BitVec 64) (a6 : BitVec 64) (a7 : BitVec 64) (a8 : BitVec 64) (a9 : BitVec 64) (a10 : BitVec 64) (a11 : BitVec 64) (a12 : BitVec 64) (a13 : BitVec 64) (a14 : BitVec 64) (a15 : BitVec 64) : Wide := (#v[a0], #v[a1], #v[a2], #v[a3], #v[a4], #v[a5], #v[a6], #v[a7], #v[a8], #v[a9], #v[a10], #v[a11], #v[a12], #v[a13], #v[a14], #v[a15], ())

/-- What the code leaves in the struct, in the same steps as the generator writes it: the tactic is slow only behind such steps. -/
def value5 (t0 : BitVec 64) (t1 : BitVec 64) (t2 : BitVec 64) (t3 : BitVec 64) (t4 : BitVec 64) (t5 : BitVec 64) (t6 : BitVec 64) (t7 : BitVec 64) (t8 : BitVec 64) (t9 : BitVec 64) (t10 : BitVec 64) (t11 : BitVec 64) (t13 : BitVec 64) (t14 : BitVec 64) (t15 : BitVec 64) (v2 : BitVec 64) : Contents Wide.parts :=
  Wide.of (t0) (t1) (t2) (v2) (t4) (t5) (t6) (t7) (t8) (t9) (t10) (t11) (t3) (t13) (t14) (t15)
def value4 (t0 : BitVec 64) (t1 : BitVec 64) (t2 : BitVec 64) (t3 : BitVec 64) (t4 : BitVec 64) (t5 : BitVec 64) (t6 : BitVec 64) (t7 : BitVec 64) (t8 : BitVec 64) (t9 : BitVec 64) (t10 : BitVec 64) (t11 : BitVec 64) (t13 : BitVec 64) (t14 : BitVec 64) (t15 : BitVec 64) (v2 : BitVec 64) : Contents Wide.parts :=
  (value5 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t13 t14 t15 v2)
def value0 (t0 : BitVec 64) (t1 : BitVec 64) (t2 : BitVec 64) (t3 : BitVec 64) (t4 : BitVec 64) (t5 : BitVec 64) (t6 : BitVec 64) (t7 : BitVec 64) (t8 : BitVec 64) (t9 : BitVec 64) (t10 : BitVec 64) (t11 : BitVec 64) (t12 : BitVec 64) (t13 : BitVec 64) (t14 : BitVec 64) (t15 : BitVec 64) (x1 : BitVec 64) : Contents Wide.parts :=
  let v2 : BitVec 64 := t12 + x1
  (value4 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t13 t14 t15 v2)
def right (w : Wide) (x : BitVec 64) : Wide := (w.with_a3 (w.a12 + x)).with_a12 w.a3
def wrong (w : Wide) (x : BitVec 64) : Wide := w.with_a3 (w.a12 + x)

theorem right_a3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : BitVec 64) : Wide.a3 (value0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x) = Wide.a3 (right (Wide.of a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) x) := by
  write_gen_cell [value0, value4, value5, right] [Wide.a0, Wide.with_a0, Wide.a1, Wide.with_a1, Wide.a2, Wide.with_a2, Wide.a3, Wide.with_a3, Wide.a4, Wide.with_a4, Wide.a5, Wide.with_a5, Wide.a6, Wide.with_a6, Wide.a7, Wide.with_a7, Wide.a8, Wide.with_a8, Wide.a9, Wide.with_a9, Wide.a10, Wide.with_a10, Wide.a11, Wide.with_a11, Wide.a12, Wide.with_a12, Wide.a13, Wide.with_a13, Wide.a14, Wide.with_a14, Wide.a15, Wide.with_a15, Wide.of]
theorem right_a12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : BitVec 64) : Wide.a12 (value0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x) = Wide.a12 (right (Wide.of a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) x) := by
  write_gen_cell [value0, value4, value5, right] [Wide.a0, Wide.with_a0, Wide.a1, Wide.with_a1, Wide.a2, Wide.with_a2, Wide.a3, Wide.with_a3, Wide.a4, Wide.with_a4, Wide.a5, Wide.with_a5, Wide.a6, Wide.with_a6, Wide.a7, Wide.with_a7, Wide.a8, Wide.with_a8, Wide.a9, Wide.with_a9, Wide.a10, Wide.with_a10, Wide.a11, Wide.with_a11, Wide.a12, Wide.with_a12, Wide.a13, Wide.with_a13, Wide.a14, Wide.with_a14, Wide.a15, Wide.with_a15, Wide.of]
/-- The other fields of the wrong model are right. Here the old tactic was slow: the fields agree, the whole structs do not. -/
theorem other_a0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : BitVec 64) : Wide.a0 (value0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x) = Wide.a0 (wrong (Wide.of a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) x) := by
  write_gen_cell [value0, value4, value5, wrong] [Wide.a0, Wide.with_a0, Wide.a1, Wide.with_a1, Wide.a2, Wide.with_a2, Wide.a3, Wide.with_a3, Wide.a4, Wide.with_a4, Wide.a5, Wide.with_a5, Wide.a6, Wide.with_a6, Wide.a7, Wide.with_a7, Wide.a8, Wide.with_a8, Wide.a9, Wide.with_a9, Wide.a10, Wide.with_a10, Wide.a11, Wide.with_a11, Wide.a12, Wide.with_a12, Wide.a13, Wide.with_a13, Wide.a14, Wide.with_a14, Wide.a15, Wide.with_a15, Wide.of]
theorem other_a9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : BitVec 64) : Wide.a9 (value0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x) = Wide.a9 (wrong (Wide.of a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) x) := by
  write_gen_cell [value0, value4, value5, wrong] [Wide.a0, Wide.with_a0, Wide.a1, Wide.with_a1, Wide.a2, Wide.with_a2, Wide.a3, Wide.with_a3, Wide.a4, Wide.with_a4, Wide.a5, Wide.with_a5, Wide.a6, Wide.with_a6, Wide.a7, Wide.with_a7, Wide.a8, Wide.with_a8, Wide.a9, Wide.with_a9, Wide.a10, Wide.with_a10, Wide.a11, Wide.with_a11, Wide.a12, Wide.with_a12, Wide.a13, Wide.with_a13, Wide.a14, Wide.with_a14, Wide.a15, Wide.with_a15, Wide.of]
theorem other_a15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : BitVec 64) : Wide.a15 (value0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x) = Wide.a15 (wrong (Wide.of a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) x) := by
  write_gen_cell [value0, value4, value5, wrong] [Wide.a0, Wide.with_a0, Wide.a1, Wide.with_a1, Wide.a2, Wide.with_a2, Wide.a3, Wide.with_a3, Wide.a4, Wide.with_a4, Wide.a5, Wide.with_a5, Wide.a6, Wide.with_a6, Wide.a7, Wide.with_a7, Wide.a8, Wide.with_a8, Wide.a9, Wide.with_a9, Wide.a10, Wide.with_a10, Wide.a11, Wide.with_a11, Wide.a12, Wide.with_a12, Wide.a13, Wide.with_a13, Wide.a14, Wide.with_a14, Wide.a15, Wide.with_a15, Wide.of]
/-- The field that the wrong model forgets differs for some call, so the goal below has no proof. -/
theorem wrong_differs : ¬∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : BitVec 64, Wide.a12 (value0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x) = Wide.a12 (wrong (Wide.of a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) x) := by
  intro h; exact absurd (h 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) (by decide)

/--
error: unsolved goals
a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : BitVec 64
⊢ a3 = a12
-/
#guard_msgs in
example (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : BitVec 64) : Wide.a12 (value0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x) = Wide.a12 (wrong (Wide.of a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) x) := by
  write_gen_cell [value0, value4, value5, wrong] [Wide.a0, Wide.with_a0, Wide.a1, Wide.with_a1, Wide.a2, Wide.with_a2, Wide.a3, Wide.with_a3, Wide.a4, Wide.with_a4, Wide.a5, Wide.with_a5, Wide.a6, Wide.with_a6, Wide.a7, Wide.with_a7, Wide.a8, Wide.with_a8, Wide.a9, Wide.with_a9, Wide.a10, Wide.with_a10, Wide.a11, Wide.with_a11, Wide.a12, Wide.with_a12, Wide.a13, Wide.with_a13, Wide.a14, Wide.with_a14, Wide.a15, Wide.with_a15, Wide.of]

/-- info: 'WriteWide.right_a12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms right_a12
end WriteWide
