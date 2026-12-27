/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerV2Filter
/-!
# CertiFFI.Programs.Signer.Runtime.SignerV2FilterProofs

The v2 filter's words decide as `v2Act` (D2174 re-pin): one step lemma per instruction
(`t0` .. `t58`), then the whole run rewrites to `v2Act`'s tree.
-/
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace CertiFFI.Programs.Signer.Runtime.SignerV1Filter
open OSWitness.Contract

private theorem t0 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 0 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 1 3221225655 := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t1 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 1 acc =
      if acc = 3221225655 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 2 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t2 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 2 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 3 (nr % 2 ^ 32) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t3 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 3 acc =
      if acc = 94 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 8 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 4 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t4 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 4 acc =
      if acc = 64 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 12 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 5 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t5 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 5 acc =
      if acc = 98 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 21 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 6 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t6 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 6 acc =
      if acc = 22 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 40 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 7 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t7 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 7 acc =
      2147483648 := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t8 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 8 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 9 (hi args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t9 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 9 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 10 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t10 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 10 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 11 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t11 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 11 acc =
      if acc > 255 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 57 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t12 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 12 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 13 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t13 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 13 acc =
      if acc = 1 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 14 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t14 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 14 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 15 (hi args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t15 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 15 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 16 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t16 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 16 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 17 (hi args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t17 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 17 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 18 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t18 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 18 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 19 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t19 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 19 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 20 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t20 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 20 acc =
      if acc > 64 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 57 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t21 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 21 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 22 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t22 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 22 acc =
      if acc &&& 3 ≠ 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 23 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t23 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 23 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 24 (hi args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t24 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 24 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 25 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t25 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 25 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 26 (lo args 3) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t26 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 26 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 27 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t27 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 27 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 28 (hi args 3) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t28 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 28 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 29 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t29 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 29 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 30 (lo args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t30 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 30 acc =
      if acc = 128 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 34 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 31 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t31 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 31 acc =
      if acc = 129 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 36 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 32 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t32 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 32 acc =
      if acc = 137 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 38 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 33 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t33 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 33 acc =
      if acc = 393 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 38 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t34 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 34 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 35 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t35 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 35 acc =
      if acc = 2 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 57 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t36 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 36 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 37 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t37 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 37 acc =
      if acc = 1 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 57 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t38 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 38 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 39 (lo args 5) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t39 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 39 acc =
      if acc = 4294967295 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 57 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t40 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 40 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 41 (hi args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t41 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 41 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 42 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t42 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 42 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 43 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t43 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 43 acc =
      if acc &&& 2147483648 ≠ 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 44 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t44 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 44 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 45 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t45 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 45 acc =
      if acc = 1024 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 46 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t46 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 46 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 47 (hi args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t47 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 47 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 48 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t48 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 48 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 49 (lo args 4) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t49 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 49 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 50 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t50 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 50 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 51 (hi args 4) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t51 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 51 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 52 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t52 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 52 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 53 (lo args 5) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t53 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 53 acc =
      if acc = 8 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 54 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t54 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 54 acc =
      OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 55 (hi args 5) := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t55 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 55 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 56 acc
      else OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t56 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 56 acc =
      2147418112 := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t57 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 57 acc =
      2147418112 := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem t58 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 58 acc =
      2147483648 := by
  simp [OSWitness.Linux.Seccomp.run, v2Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

/-- `SECCOMP_RET_ALLOW`. -/
private theorem allow2 : OSWitness.Linux.Seccomp.retAction 2147418112 = .allow := by
  simp [OSWitness.Linux.Seccomp.retAction, OSWitness.Linux.Seccomp.actionOf]

/-- `SECCOMP_RET_KILL_PROCESS`. -/
private theorem kill2 : OSWitness.Linux.Seccomp.retAction 2147483648 = .killProcess := by
  simp [OSWitness.Linux.Seccomp.retAction, OSWitness.Linux.Seccomp.actionOf]

set_option maxRecDepth 20000 in
/-- The v2 program's decision is `v2Act`, for every syscall and argument. -/
theorem v2Prog_eval (nr : Nat) (args : Fin 6 → BitVec 64) :
    OSWitness.Linux.Seccomp.eval v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args = v2Act nr args := by
  show OSWitness.Linux.Seccomp.retAction (OSWitness.Linux.Seccomp.run v2Prog OSWitness.Linux.Seccomp.archAarch64 nr args (58 + 1) 0 0) = _
  simp only [
    t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
    t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37,
    t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55,
    t56, t57, t58]
  simp only [v2Act, apply_ite OSWitness.Linux.Seccomp.retAction, allow2, kill2, ↓reduceIte]

/-- With the v2 filter installed (alone), the decision is `v2Act`. -/
theorem seccompFa_v2 (nr : Nat) (args : Fin 6 → BitVec 64) :
    OSWitness.Linux.Seccomp.seccompFa [v2Prog] nr args = v2Act nr args := by
  rw [OSWitness.Linux.Seccomp.seccompFa_one, v2Prog_eval]

end CertiFFI.Programs.Signer.Runtime.SignerV1Filter
