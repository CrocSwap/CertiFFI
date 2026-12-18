/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Deploy.Seccomp
/-!
# CertiFFI.Programs.Signer.Runtime.SignerV1Filter

The signer's v1 seccomp filter as Lean data (W4, reviewer-2 HIGH-1 / 06:06Z):
* `v1Prog`: historical: the 102 `sock_filter` words the v1 signer installed at the seal, read from the v1 ELF
  (07fea54d, `v1_filter` at va 0x545b0, 816 B); equal to the registered recipe's generated
  `SignerV1Filter.words` (runtime-arch, gb10 `~/fleet/rw/rta-trustv/v1-filter-lean-2026-12-17/`).
* `v1Act`: the filter's decision, transliterated test by test from the decoded listing
  (`bpfdec-v1.txt`), on `nr` and the 32-bit halves `lo i` / `hi i` of each argument: exit_group
  (94), write (64), futex (98), epoll_pwait (22), mmap (222), munmap (215), mprotect (226) with
  their argument checks; everything else kills the process (the arch test passes at aarch64).
  `v1Prog_eval` (Proofs) proves `eval v1Prog archAarch64 = v1Act`.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime.SignerV1Filter
open OSWitness.Contract

/-- The v1 filter program (one word per `struct sock_filter`). -/
def v1Prog : List Nat := [
    17179869216, 13835058842922123285, 32, 403727384597, 274878562325, 420907974677, 94491639829,
    953485885461, 923422752789, 970667786261, 9223372036854775814, 85899345952, 1476395029,
    68719476768, 1096648359973, 68719476768, 5704253461, 85899345952, 1375731733, 154618822688,
    1342177301, 137438953504, 5111829, 276158021669, 68719476768, 12889817157, 120259084320,
    1224736789, 171798691872, 1191182357, 188978561056, 1157627925, 103079215136, 549756010517,
    554051043349, 588410847253, 1688996151317, 137438953504, 9634119701, 137438953504, 5305466901,
    240518168608, 18446744070391398421, 85899345952, 939524117, 68719476768, 9223372036858314821,
    137438953504, 4398918926357, 154618822688, 838860821, 240518168608, 35165044757, 257698037792,
    771751957, 9223090561878065158, 68719476768, 17587893895237, 120259084320, 33554453,
    103079215136, 2555925, 154618822688, 620757013, 137438953504, 65557, 13455327253,
    188978561056, 536870933, 171798691872, 146028953621, 70515259605013, 206158430240,
    18446744069867569173, 223338299424, 65557, 18446744069817237525, 240518168608, 369098773,
    257698037792, 335544341, 9223090561878065158, 68719476768, 17587892191301, 120259084320,
    33554453, 103079215136, 851989, 9223090561878065158, 68719476768, 17587891732549,
    120259084320, 33554453, 103079215136, 393237, 137438953504, 12952010773, 154618822688,
    33554453, 9223090561878065158, 9223090561878065158, 9223372036854775814]

/-- The low 32 bits of argument `i`. -/
def lo (args : Fin 6 → BitVec 64) (i : Fin 6) : Nat := (args i).toNat % 2 ^ 32

/-- The high 32 bits of argument `i`. -/
def hi (args : Fin 6 → BitVec 64) (i : Fin 6) : Nat := (args i).toNat / 2 ^ 32

/-- The v1 filter's decision on syscall `nr` with arguments `args` (aarch64): the decoded
listing's tree, test by test in listing order (`bpfdec-v1.txt` line numbers in comments); the
mmap tails the listing shares are named (`t77`, `t72`, `t67`, `t62`). -/
def v1Act (nr : Nat) (args : Fin 6 → BitVec 64) : SeccompAction :=
  let n := nr % 2 ^ 32
  -- mmap tails: 77 off = 0; 72 fd = -1 (hi 0 or 0xffffffff); 67 flags 0x22 / 0x4022;
  -- 62 prot 0 / 3
  let t77 := if lo args 5 = 0x0 then (if hi args 5 = 0x0 then .allow else .killProcess)
    else .killProcess
  let t72 := if lo args 4 = 0xffffffff then
      (if hi args 4 = 0x0 then t77 else if hi args 4 = 0xffffffff then t77 else .killProcess)
    else .killProcess
  let t67 := if hi args 3 = 0x0 then
      (if lo args 3 = 0x22 then t72 else if lo args 3 = 0x4022 then t72 else .killProcess)
    else .killProcess
  let t62 := if hi args 2 = 0x0 then
      (if lo args 2 = 0x0 then t67 else if lo args 2 = 0x3 then t67 else .killProcess)
    else .killProcess
  if n = 0x5e then  -- 11 exit_group: code <= 0xff
    if hi args 0 = 0x0 then (if lo args 0 > 0xff then .killProcess else .allow)
    else .killProcess
  else if n = 0x40 then  -- 15 write: fd 1, 1 <= len <= 64
    if lo args 0 = 0x1 then
      if hi args 0 = 0x0 then
        if hi args 2 = 0x0 then
          if lo args 2 = 0x0 then .killProcess
          else if lo args 2 > 0x40 then .killProcess else .allow
        else .killProcess
      else .killProcess
    else .killProcess
  else if n = 0x62 then  -- 24 futex: aligned, timeout NULL, 4 ops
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
  else if n = 0x16 then  -- 43 epoll_pwait: epfd >= 0, maxevents 1024, sigsetsize 8
    if hi args 0 = 0x0 then
      if lo args 0 &&& 0x80000000 ≠ 0 then .killProcess
      else if lo args 2 = 0x400 then
        if hi args 2 = 0x0 then
          if lo args 5 = 0x8 then (if hi args 5 = 0x0 then .allow else .killProcess)
          else .killProcess
        else .killProcess
      else .killProcess
    else .killProcess
  else if n = 0xde then  -- 56 mmap: aligned, len != 0, then the tails
    if lo args 0 &&& 0xfff ≠ 0 then .killProcess
    else if hi args 1 = 0x0 then (if lo args 1 = 0x0 then .killProcess else t62)
    else t62
  else if n = 0xd7 then  -- 82 munmap: aligned, len != 0
    if lo args 0 &&& 0xfff ≠ 0 then .killProcess
    else if hi args 1 = 0x0 then (if lo args 1 = 0x0 then .killProcess else .allow)
    else .allow
  else if n = 0xe2 then  -- 89 mprotect: aligned, len != 0, prot 3
    if lo args 0 &&& 0xfff ≠ 0 then .killProcess
    else if hi args 1 = 0x0 then
      if lo args 1 = 0x0 then .killProcess
      else if lo args 2 = 0x3 then (if hi args 2 = 0x0 then .allow else .killProcess)
      else .killProcess
    else if lo args 2 = 0x3 then (if hi args 2 = 0x0 then .allow else .killProcess)
    else .killProcess
  else .killProcess  -- 10 every other nr

end CertiFFI.Programs.Signer.Runtime.SignerV1Filter
