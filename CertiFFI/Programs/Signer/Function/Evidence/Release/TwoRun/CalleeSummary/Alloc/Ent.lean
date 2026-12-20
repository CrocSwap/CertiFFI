/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceInv
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle
/-!
# `Alloc.Ent`: entry data of the warm allocation path (D2712)

The 27-step path of `lean_alloc_small_object_core` with a nonempty free list on the selected page,
in the style of `FreeObj.Ent`:
- 0-2 the frame (`stp x29, x30, [sp, #-32]!`; `str x19, [sp, #16]`; `mov x29, sp`);
- 3-9 `tpidr_el0`, the request (`w0`, zero-extended) and its rounding to words;
- 10-14 the thread's (counter, heap) pair at `tls + 32`, the counter store, the page slot
  `heap + rounded + 280`;
- 15-16 the free list head `[pg + 8]`, nonzero;
- 17-23 the pop: `[blk] := 0`, `[pg + 8] := next`, `[pg + 16] := used + 1`, `[blk + 4] := w0` (16 bit);
- 24-26 the frame restored and `ret`.
`Ent.Ok` holds the guard and side conditions, `Entry e s` the machine facts of the entry state.
Nothing here inspects a later state.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.KitMem
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- The warm path's entry data. -/
structure Ent where
  /-- The load base (4K-aligned). -/
  b : BitVec 64
  /-- The entry GPRs (`W0` the request, `X30` the caller's return address). -/
  g0 : Vector (BitVec 64) 31
  /-- The entry `SP_EL0`. -/
  sp : BitVec 64
  /-- `TPIDR_EL0`. -/
  tls : BitVec 64
  /-- The thread's counter `[tls + 32]` and heap `[tls + 40]`. -/
  cnt : BitVec 64
  heap : BitVec 64
  /-- The selected page `[heap + rounded + 280]`. -/
  pg : BitVec 64
  /-- The page's free list head `[pg + 8]` (the returned block), its link `[blk]`, and the page's
  `used` count `[pg + 16]`. -/
  blk : BitVec 64
  nxt : BitVec 64
  used : BitVec 32
  /-- The entry EL0 byte view. -/
  V : BitVec 64 → Option (BitVec 8)

namespace Ent
variable (e : Ent)

/-- The request `W0`, zero-extended. -/
abbrev req : BitVec 64 := (e.g0[0].setWidth 32).setWidth 64
/-- The request rounded up to words. -/
abbrev rs : BitVec 64 := (e.req + 7#64) &&& 0x1fffffff8#64
/-- The page slot. -/
abbrev slot : BitVec 64 := e.heap + e.rs + 280#64
/-- The frame record's base. -/
abbrev fp : BitVec 64 := e.sp - 32#64

/-- The GPR write of trace step `k`. -/
def stepG (k : Nat) (g : Vector (BitVec 64) 31) : Vector (BitVec 64) 31 :=
  match k with
  | 2 => g.setIfInBounds 29 e.fp
  | 3 => g.setIfInBounds 8 e.tls
  | 4 => g.setIfInBounds 1 e.req
  | 5 => g.setIfInBounds 19 e.req
  | 6 => g.setIfInBounds 8 e.tls
  | 7 => g.setIfInBounds 9 (e.req + 7#64)
  | 8 => g.setIfInBounds 10 (e.tls + 32#64)
  | 9 => g.setIfInBounds 9 e.rs
  | 10 => (g.setIfInBounds 11 e.cnt).setIfInBounds 8 e.heap
  | 11 => g.setIfInBounds 9 (e.heap + e.rs)
  | 12 => g.setIfInBounds 11 (e.cnt + 1#64)
  | 13 => g.setIfInBounds 9 e.pg
  | 15 => g.setIfInBounds 0 e.blk
  | 17 => g.setIfInBounds 8 e.nxt
  | 18 => g.setIfInBounds 10 (e.used.setWidth 64)
  | 21 => g.setIfInBounds 8 ((e.used + 1#32).setWidth 64)
  | 24 => g.setIfInBounds 19 e.g0[19]
  | 25 => (g.setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30]
  | _ => g

/-- The GPRs at the start of trace step `k`. -/
def gAt : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt k)

/-- `SP_EL0` at the start of trace step `k`: the frame is open over steps 1-25. -/
def spAt (k : Nat) : BitVec 64 := if 1 ≤ k ∧ k ≤ 25 then e.fp else e.sp

/-- The PC at the start of trace step `k` (the caller's return address after the `ret`). -/
def pcAt (k : Nat) : BitVec 64 :=
  if k < warmLen then e.b + entryV2 + BitVec.ofNat 64 (4 * k) else e.g0[30]

/-- The memory write of trace step `k`. -/
def stepV (k : Nat) (W : BitVec 64 → Option (BitVec 8)) : BitVec 64 → Option (BitVec 8) :=
  match k with
  | 0 => Push.Ent.wr W e.fp 16 (Push.Ent.le (e.g0[30] ++ e.g0[29]))
  | 1 => Push.Ent.wr W (e.fp + 16#64) 8 (Push.Ent.le e.g0[19])
  | 14 => Push.Ent.wr W (e.tls + 32#64) 8 (Push.Ent.le (e.cnt + 1#64))
  | 19 => Push.Ent.wr W e.blk 8 (Push.Ent.le 0#64)
  | 20 => Push.Ent.wr W (e.pg + 8#64) 8 (Push.Ent.le e.nxt)
  | 22 => Push.Ent.wr W (e.pg + 16#64) 4 (Push.Ent.le (e.used + 1#32))
  | 23 => Push.Ent.wr W (e.blk + 4#64) 2 (Push.Ent.le (e.req.setWidth 16))
  | _ => W

/-- The EL0 byte view at the start of trace step `k`. -/
def viewAt : Nat → BitVec 64 → Option (BitVec 8)
  | 0 => e.V
  | k + 1 => e.stepV k (viewAt k)

/-- The store targets (steps 0, 1, 14, 19, 20, 22, 23), as (VA, bytes): the frame record and the
saved `X19`, the thread counter, the blocks header word, the pages free head and `used`, and
the size halfword inside the header word. -/
def stores : List (BitVec 64 × Nat) :=
  [(e.fp, 16), (e.fp + 16#64, 8), (e.tls + 32#64, 8), (e.blk, 8), (e.pg + 8#64, 8),
    (e.pg + 16#64, 4), (e.blk + 4#64, 2)]

/-- The load sources (steps 10, 13, 15, 17, 18, 24, 25). -/
def loads : List (BitVec 64 × Nat) :=
  [(e.tls + 32#64, 16), (e.slot, 8), (e.pg + 8#64, 8), (e.blk, 8), (e.pg + 16#64, 4),
    (e.fp + 16#64, 8), (e.fp, 16)]

/-- `x` is in a store target. -/
def foot (x : BitVec 64) : Prop := ∃ r ∈ e.stores, InFootX r.1 r.2 x

/-- The PCs of the path. -/
def Region (pc : BitVec 64) : Prop := ∃ k < warmLen, pc = e.b + entryV2 + BitVec.ofNat 64 (4 * k)

/-- The view at step `k` holds `val` little-endian at `a`. -/
def Reads {n : Nat} (k : Nat) (a : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.viewAt k (a + BitVec.ofNat 64 j) = some (Push.Ent.le val j)

/-- The entry data's side conditions. -/
structure Ok : Prop where
  /-- The guard: the selected page's free list is nonempty. -/
  warm : e.blk ≠ 0#64
  /-- The load base: 4K-aligned, the path's words low. -/
  bAl : e.b.toNat % 4096 = 0
  bLo : e.b.toNat + entryV2.toNat + warmBytes ≤ 2 ^ 55
  /-- The stack: 16-aligned, the frame `[sp - 32, sp)` low without wrap. -/
  spAl : e.sp.toNat % 16 = 0
  spLo : 32 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  /-- The thread pair, the page slot, the page metadata and the block header: 8-aligned, low. -/
  tlsAl : e.tls.toNat % 8 = 0
  tlsLo : e.tls.toNat + 48 ≤ 2 ^ 55
  slotAl : e.slot.toNat % 8 = 0
  slotLo : e.slot.toNat + 8 ≤ 2 ^ 55
  pgAl : e.pg.toNat % 8 = 0
  pgLo : e.pg.toNat + 20 ≤ 2 ^ 55
  blkAl : e.blk.toNat % 8 = 0
  blkLo : e.blk.toNat + 8 ≤ 2 ^ 55
  /-- The code image is not written. -/
  code : ∀ i < warmBytes, ¬ e.foot (e.b + entryV2 + BitVec.ofNat 64 i)
  /-- Each load reads its value at its step. -/
  cntR : e.Reads 10 (e.tls + 32#64) e.cnt
  heapR : e.Reads 10 (e.tls + 40#64) e.heap
  slotR : e.Reads 13 e.slot e.pg
  blkR : e.Reads 15 (e.pg + 8#64) e.blk
  nxtR : e.Reads 17 e.blk e.nxt
  usedR : e.Reads 18 (e.pg + 16#64) e.used
  x19R : e.Reads 24 (e.fp + 16#64) e.g0[19]
  fpR : e.Reads 25 e.fp (e.g0[30] ++ e.g0[29])

/-- The caller's return address `X30`: 4-aligned, low, outside the path and its writes. -/
def RetOk : Prop :=
  e.g0[30].toNat % 4 = 0 ∧ e.g0[30].toNat + 4 ≤ 2 ^ 55 ∧ ¬ e.Region e.g0[30] ∧
    ∀ j < 4, ¬ e.foot (e.g0[30] + BitVec.ofNat 64 j)

end Ent

/-- **The machine facts of the entry state** for entry data `e`: registers, the byte view, the
code image in place, and the translation facts of each store and load. -/
structure Entry (e : Ent) (s : State) : Prop where
  pc : s.regs._PC = e.b + entryV2
  gpr : s.regs.gpr = e.g0
  sp : s.regs.SP_EL0 = e.sp
  tls : ArmFull.Register.TPIDR_EL0.get (seeReset s).regs = e.tls
  /-- The entry view, on untagged addresses (D2473). -/
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.V q
  code : Step.CodeImg (seeReset s) (e.b + entryV2) warmBytes warmImg
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2, (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  fgt : Step.FgtTpidrOff (seeReset s).regs

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
