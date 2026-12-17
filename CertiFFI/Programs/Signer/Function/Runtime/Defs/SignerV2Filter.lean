/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerV1Filter
/-!
# CertiFFI.Programs.Signer.Runtime.SignerV2Filter

The signer's v2 seccomp filter as Lean data (Doug D2174 re-pin to the v2 image of record
d69f2a75, D2170 `v2-nomap-epollnull`):
* `v2Prog`: the 59 `sock_filter` words, equal to the recipe's generated `SignerV2Filter.words`
  (runtime-arch, gb10 `~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/recipe-v2/`).
* `v2Act`: the filter's decision, transliterated test by test from that dir's `bpfdec.txt`:
  exit_group (94), write (64), futex (98) as v1; epoll_pwait (22) now also needs sigmask NULL
  (a4); no mmap / munmap / mprotect; everything else kills the process. `v2Prog_eval` (Proofs)
  proves `eval v2Prog archAarch64 = v2Act`.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime.SignerV1Filter
open OSWitness.Contract

/-- The v2 filter program (one word per `struct sock_filter`). -/
def v2Prog : List Nat := [
    17179869216, 13835058842200702997, 32, 403727187989, 274878365717, 420907778069, 94491443221,
    9223372036854775814, 85899345952, 805306389, 68719476768, 1095974649893, 68719476768,
    5033164821, 85899345952, 704643093, 154618822688, 671088661, 137438953504, 2490389,
    275484311589, 68719476768, 12887195717, 120259084320, 553648149, 171798691872, 520093717,
    188978561056, 486539285, 103079215136, 549756010517, 554051043349, 588410847253,
    1688325062677, 137438953504, 8960409621, 137438953504, 4631756821, 240518168608,
    18446744069717688341, 85899345952, 268435477, 68719476768, 9223372036855693381, 137438953504,
    4398247837717, 154618822688, 167772181, 206158430240, 134217749, 223338299424, 100663317,
    240518168608, 34426847253, 257698037792, 33554453, 9223090561878065158, 9223090561878065158,
    9223372036854775814]

/-- The v2 filter's decision on syscall `nr` with arguments `args` (aarch64): the decoded
listing's tree (`bpfdec.txt` line numbers in comments). -/
def v2Act (nr : Nat) (args : Fin 6 → BitVec 64) : SeccompAction :=
  let n := nr % 2 ^ 32
  if n = 0x5e then  -- 8 exit_group: code <= 0xff
    if hi args 0 = 0x0 then (if lo args 0 > 0xff then .killProcess else .allow)
    else .killProcess
  else if n = 0x40 then  -- 12 write: fd 1, 1 <= len <= 64
    if lo args 0 = 0x1 then
      if hi args 0 = 0x0 then
        if hi args 2 = 0x0 then
          if lo args 2 = 0x0 then .killProcess
          else if lo args 2 > 0x40 then .killProcess else .allow
        else .killProcess
      else .killProcess
    else .killProcess
  else if n = 0x62 then  -- 21 futex: aligned, timeout NULL, 4 ops
    if lo args 0 &&& 0x3 ≠ 0 then .killProcess
    else if hi args 1 = 0x0 then
      if lo args 3 = 0x0 then
        if hi args 3 = 0x0 then
          if lo args 1 = 0x80 then (if lo args 2 = 0x2 then .allow else .killProcess)
          else if lo args 1 = 0x81 then (if lo args 2 = 0x1 then .allow else .killProcess)
          else if lo args 1 = 0x89 then
            (if lo args 5 = 0xffffffff then .allow else .killProcess)
          else if lo args 1 = 0x189 then
            (if lo args 5 = 0xffffffff then .allow else .killProcess)
          else .killProcess
        else .killProcess
      else .killProcess
    else .killProcess
  else if n = 0x16 then  -- 40 epoll_pwait: epfd >= 0, maxevents 1024, sigmask NULL, size 8
    if hi args 0 = 0x0 then
      if lo args 0 &&& 0x80000000 ≠ 0 then .killProcess
      else if lo args 2 = 0x400 then
        if hi args 2 = 0x0 then
          if lo args 4 = 0x0 then
            if hi args 4 = 0x0 then
              if lo args 5 = 0x8 then (if hi args 5 = 0x0 then .allow else .killProcess)
              else .killProcess
            else .killProcess
          else .killProcess
        else .killProcess
      else .killProcess
    else .killProcess
  else .killProcess  -- 7 every other nr

end CertiFFI.Programs.Signer.Runtime.SignerV1Filter
