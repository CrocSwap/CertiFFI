/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerV1Filter
/-!
# CertiFFI.Programs.Signer.Runtime.SignerV1FilterProofs

The v1 filter's words decide as `v1Act` (W4, reviewer-2 06:06Z (3)): one step lemma per
instruction (`s0` .. `s101`, by evaluation), then the whole run rewrites to `v1Act`'s tree.
`seccompFa_v1` / `seccompFa_nil`: the launcher's decision with the sealed filter list / none.
-/
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace CertiFFI.Programs.Signer.Runtime.SignerV1Filter
open OSWitness.Contract

private theorem s0 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 0 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 1 3221225655 := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s1 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 1 acc =
      if acc = 3221225655 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 2 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s2 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 2 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 3 (nr % 2 ^ 32) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s3 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 3 acc =
      if acc = 94 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 11 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 4 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s4 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 4 acc =
      if acc = 64 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 15 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 5 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s5 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 5 acc =
      if acc = 98 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 24 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 6 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s6 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 6 acc =
      if acc = 22 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 43 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 7 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s7 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 7 acc =
      if acc = 222 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 56 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 8 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s8 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 8 acc =
      if acc = 215 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 82 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 9 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s9 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 9 acc =
      if acc = 226 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 89 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 10 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s10 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 10 acc =
      2147483648 := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s11 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 11 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 12 (hi args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s12 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 12 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 13 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s13 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 13 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 14 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s14 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 14 acc =
      if acc > 255 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 100 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s15 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 15 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 16 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s16 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 16 acc =
      if acc = 1 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 17 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s17 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 17 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 18 (hi args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s18 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 18 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 19 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s19 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 19 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 20 (hi args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s20 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 20 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 21 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s21 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 21 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 22 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s22 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 22 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 23 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s23 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 23 acc =
      if acc > 64 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 100 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s24 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 24 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 25 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s25 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 25 acc =
      if acc &&& 3 ≠ 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 26 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s26 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 26 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 27 (hi args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s27 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 27 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 28 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s28 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 28 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 29 (lo args 3) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s29 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 29 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 30 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s30 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 30 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 31 (hi args 3) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s31 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 31 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 32 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s32 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 32 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 33 (lo args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s33 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 33 acc =
      if acc = 128 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 37 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 34 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s34 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 34 acc =
      if acc = 129 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 39 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 35 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s35 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 35 acc =
      if acc = 137 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 41 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 36 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s36 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 36 acc =
      if acc = 393 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 41 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s37 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 37 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 38 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s38 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 38 acc =
      if acc = 2 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 100 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s39 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 39 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 40 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s40 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 40 acc =
      if acc = 1 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 100 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s41 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 41 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 42 (lo args 5) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s42 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 42 acc =
      if acc = 4294967295 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 100 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s43 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 43 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 44 (hi args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s44 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 44 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 45 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s45 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 45 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 46 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s46 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 46 acc =
      if acc &&& 2147483648 ≠ 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 47 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s47 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 47 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 48 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s48 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 48 acc =
      if acc = 1024 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 49 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s49 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 49 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 50 (hi args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s50 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 50 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 51 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s51 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 51 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 52 (lo args 5) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s52 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 52 acc =
      if acc = 8 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 53 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s53 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 53 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 54 (hi args 5) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s54 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 54 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 55 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s55 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 55 acc =
      2147418112 := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s56 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 56 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 57 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s57 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 57 acc =
      if acc &&& 4095 ≠ 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 58 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s58 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 58 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 59 (hi args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s59 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 59 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 60 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 62 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s60 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 60 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 61 (lo args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s61 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 61 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 62 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s62 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 62 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 63 (hi args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s63 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 63 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 64 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s64 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 64 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 65 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s65 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 65 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 67 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 66 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s66 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 66 acc =
      if acc = 3 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 67 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s67 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 67 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 68 (hi args 3) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s68 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 68 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 69 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s69 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 69 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 70 (lo args 3) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s70 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 70 acc =
      if acc = 34 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 72 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 71 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s71 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 71 acc =
      if acc = 16418 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 72 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s72 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 72 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 73 (lo args 4) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s73 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 73 acc =
      if acc = 4294967295 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 74 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s74 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 74 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 75 (hi args 4) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s75 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 75 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 77 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 76 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s76 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 76 acc =
      if acc = 4294967295 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 77 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s77 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 77 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 78 (lo args 5) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s78 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 78 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 79 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s79 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 79 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 80 (hi args 5) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s80 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 80 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 81 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s81 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 81 acc =
      2147418112 := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s82 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 82 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 83 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s83 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 83 acc =
      if acc &&& 4095 ≠ 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 84 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s84 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 84 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 85 (hi args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s85 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 85 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 86 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 88 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s86 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 86 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 87 (lo args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s87 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 87 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 88 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s88 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 88 acc =
      2147418112 := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s89 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 89 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 90 (lo args 0) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s90 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 90 acc =
      if acc &&& 4095 ≠ 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 91 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s91 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 91 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 92 (hi args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s92 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 92 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 93 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 95 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s93 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 93 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 94 (lo args 1) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s94 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 94 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 95 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s95 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 95 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 96 (lo args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s96 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 96 acc =
      if acc = 3 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 97 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s97 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 97 acc =
      OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 98 (hi args 2) := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s98 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 98 acc =
      if acc = 0 then OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 99 acc
      else OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args f 101 acc := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s99 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 99 acc =
      2147418112 := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s100 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 100 acc =
      2147418112 := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

private theorem s101 (nr : Nat) (args : Fin 6 → BitVec 64) (f acc : Nat) :
    OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (f + 1) 101 acc =
      2147483648 := by
  simp [OSWitness.Linux.Seccomp.run, v1Prog, OSWitness.Linux.Seccomp.loadAbs, OSWitness.Linux.Seccomp.retAction, lo, hi, OSWitness.Linux.Seccomp.archAarch64]

/-- `SECCOMP_RET_ALLOW`. -/
private theorem allow1 : OSWitness.Linux.Seccomp.retAction 2147418112 = .allow := by
  simp [OSWitness.Linux.Seccomp.retAction, OSWitness.Linux.Seccomp.actionOf]

/-- `SECCOMP_RET_KILL_PROCESS`. -/
private theorem kill1 : OSWitness.Linux.Seccomp.retAction 2147483648 = .killProcess := by
  simp [OSWitness.Linux.Seccomp.retAction, OSWitness.Linux.Seccomp.actionOf]

set_option maxRecDepth 20000 in
/-- The v1 program's decision is `v1Act`, for every syscall and argument. -/
theorem v1Prog_eval (nr : Nat) (args : Fin 6 → BitVec 64) :
    OSWitness.Linux.Seccomp.eval v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args = v1Act nr args := by
  show OSWitness.Linux.Seccomp.retAction (OSWitness.Linux.Seccomp.run v1Prog OSWitness.Linux.Seccomp.archAarch64 nr args (101 + 1) 0 0) = _
  simp only [
    s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37,
    s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55,
    s56, s57, s58, s59, s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73,
    s74, s75, s76, s77, s78, s79, s80, s81, s82, s83, s84, s85, s86, s87, s88, s89, s90, s91,
    s92, s93, s94, s95, s96, s97, s98, s99, s100, s101]
  simp only [v1Act, apply_ite OSWitness.Linux.Seccomp.retAction, allow1, kill1, ↓reduceIte]

/-- With the v1 filter installed (alone), the decision is `v1Act`. -/
theorem seccompFa_v1 (nr : Nat) (args : Fin 6 → BitVec 64) :
    OSWitness.Linux.Seccomp.seccompFa [v1Prog] nr args = v1Act nr args := by
  rw [OSWitness.Linux.Seccomp.seccompFa_one, v1Prog_eval]

/-- With no filter installed, every call is allowed. -/
theorem seccompFa_nil (nr : Nat) (args : Fin 6 → BitVec 64) :
    OSWitness.Linux.Seccomp.seccompFa [] nr args = .allow := by
  simp [OSWitness.Linux.Seccomp.seccompFa, OSWitness.Linux.Seccomp.answer, OSWitness.Linux.Seccomp.retAction, OSWitness.Linux.Seccomp.actionOf, OSWitness.Linux.Seccomp.allowWord]

end CertiFFI.Programs.Signer.Runtime.SignerV1Filter
