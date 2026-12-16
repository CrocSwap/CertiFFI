module
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.S3Rebuild
public import IsaWitness.Release.Export.SvebSiteFrame
public import IsaWitness.Release.Export.CodeFetchView
/-!
# CertiFFI.Generic.Card.LessThanBit.Defs

The 35-instruction EL0 body of the card (`words`), its register semantics (`Rs`, `step`, `run`,
`flow`) and the per-index cycle-start bundle (`Site`, `Ready`, `Inv`).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b

namespace CertiFFI.Generic.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

structure Rs where
  x0 : BitVec 64
  x1 : BitVec 64
  x8 : BitVec 64
  x9 : BitVec 64
  x10 : BitVec 64
  x11 : BitVec 64
  x12 : BitVec 64
  x13 : BitVec 64
  x14 : BitVec 64
  x30 : BitVec 64

def step (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (g : Rs) : Rs :=
  match k with
  | 0 => { g with x8 := b0, x11 := b1 }
  | 1 => { g with x9 := a0, x10 := a1 }
  | 2 => { g with x12 := g.x8 ||| ~~~g.x9 }
  | 3 => { g with x13 := g.x9 - g.x8 }
  | 4 => { g with x8 := g.x8 &&& ~~~g.x9 }
  | 5 => { g with x9 := g.x13 &&& g.x12 }
  | 6 => { g with x13 := g.x11 ||| ~~~g.x10 }
  | 7 => { g with x8 := g.x9 ||| g.x8 }
  | 8 => { g with x9 := g.x10 - g.x11 }
  | 9 => { g with x10 := g.x11 &&& ~~~g.x10 }
  | 10 => { g with x8 := g.x9 + g.x8.sshiftRight 63 }
  | 11 => { g with x11 := g.x9 &&& g.x13 }
  | 12 => { g with x13 := a2, x14 := a3 }
  | 13 => { g with x10 := g.x11 ||| g.x10 }
  | 14 => { g with x8 := g.x8 &&& ~~~g.x9 }
  | 15 => { g with x12 := b2, x9 := b3 }
  | 16 => { g with x8 := g.x10 ||| g.x8 }
  | 17 => { g with x10 := g.x13 - g.x12 }
  | 18 => { g with x11 := g.x12 ||| ~~~g.x13 }
  | 19 => { g with x12 := g.x12 &&& ~~~g.x13 }
  | 20 => { g with x8 := g.x10 + g.x8.sshiftRight 63 }
  | 21 => { g with x11 := g.x10 &&& g.x11 }
  | 22 => { g with x11 := g.x11 ||| g.x12 }
  | 23 => { g with x8 := g.x8 &&& ~~~g.x10 }
  | 24 => { g with x10 := g.x14 - g.x9 }
  | 25 => { g with x8 := g.x11 ||| g.x8 }
  | 26 => { g with x11 := g.x9 ||| ~~~g.x14 }
  | 27 => { g with x9 := g.x9 &&& ~~~g.x14 }
  | 28 => { g with x8 := g.x10 + g.x8.sshiftRight 63 }
  | 29 => { g with x11 := g.x10 &&& g.x11 }
  | 30 => { g with x9 := g.x11 ||| g.x9 }
  | 31 => { g with x8 := g.x8 &&& ~~~g.x10 }
  | 32 => { g with x8 := g.x9 ||| g.x8 }
  | 33 => { g with x0 := g.x8 >>> 63 }
  | 34 => g
  | _ => g

def run (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) : Nat → Rs
  | 0 => g0
  | k + 1 => step a0 a1 a2 a3 b0 b1 b2 b3 k (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k)

/-- The body's result as a formula of the limbs, instruction by instruction. -/
def flow (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : BitVec 64 :=
  -- ldp x8, x11, [x1, #8]; ldp x9, x10, [x0, #8]
  let x8 := b0; let x11 := b1; let x9 := a0; let x10 := a1
  let x12 := x8 ||| ~~~x9            -- orn x12, x8, x9
  let x13 := x9 - x8                 -- sub x13, x9, x8
  let x8 := x8 &&& ~~~x9             -- bic x8, x8, x9
  let x9 := x13 &&& x12              -- and x9, x13, x12
  let x13 := x11 ||| ~~~x10          -- orn x13, x11, x10
  let x8 := x9 ||| x8                -- orr x8, x9, x8
  let x9 := x10 - x11                -- sub x9, x10, x11
  let x10 := x11 &&& ~~~x10          -- bic x10, x11, x10
  let x8 := x9 + x8.sshiftRight 63   -- add x8, x9, x8, asr #63
  let x11 := x9 &&& x13              -- and x11, x9, x13
  let x13 := a2; let x14 := a3       -- ldp x13, x14, [x0, #24]
  let x10 := x11 ||| x10             -- orr x10, x11, x10
  let x8 := x8 &&& ~~~x9             -- bic x8, x8, x9
  let x12 := b2; let x9 := b3        -- ldp x12, x9, [x1, #24]
  let x8 := x10 ||| x8               -- orr x8, x10, x8
  let x10 := x13 - x12               -- sub x10, x13, x12
  let x11 := x12 ||| ~~~x13          -- orn x11, x12, x13
  let x12 := x12 &&& ~~~x13          -- bic x12, x12, x13
  let x8 := x10 + x8.sshiftRight 63  -- add x8, x10, x8, asr #63
  let x11 := x10 &&& x11             -- and x11, x10, x11
  let x11 := x11 ||| x12             -- orr x11, x11, x12
  let x8 := x8 &&& ~~~x10            -- bic x8, x8, x10
  let x10 := x14 - x9                -- sub x10, x14, x9
  let x8 := x11 ||| x8               -- orr x8, x11, x8
  let x11 := x9 ||| ~~~x14           -- orn x11, x9, x14
  let x9 := x9 &&& ~~~x14            -- bic x9, x9, x14
  let x8 := x10 + x8.sshiftRight 63  -- add x8, x10, x8, asr #63
  let x11 := x10 &&& x11             -- and x11, x10, x11
  let x9 := x11 ||| x9               -- orr x9, x11, x9
  let x8 := x8 &&& ~~~x10            -- bic x8, x8, x10
  let x8 := x9 ||| x8                -- orr x8, x9, x8
  x8 >>> 63                          -- lsr x0, x8, #63; ret

def track (g : Vector (BitVec 64) 31) : Rs := ⟨g[0], g[1], g[8], g[9], g[10], g[11], g[12], g[13], g[14], g[30]⟩

def words : Nat → BitVec 32
  | 0 => 0xa940ac28#32
  | 1 => 0xa940a809#32
  | 2 => 0xaa29010c#32
  | 3 => 0xcb08012d#32
  | 4 => 0x8a290108#32
  | 5 => 0x8a0c01a9#32
  | 6 => 0xaa2a016d#32
  | 7 => 0xaa080128#32
  | 8 => 0xcb0b0149#32
  | 9 => 0x8a2a016a#32
  | 10 => 0x8b88fd28#32
  | 11 => 0x8a0d012b#32
  | 12 => 0xa941b80d#32
  | 13 => 0xaa0a016a#32
  | 14 => 0x8a290108#32
  | 15 => 0xa941a42c#32
  | 16 => 0xaa080148#32
  | 17 => 0xcb0c01aa#32
  | 18 => 0xaa2d018b#32
  | 19 => 0x8a2d018c#32
  | 20 => 0x8b88fd48#32
  | 21 => 0x8a0b014b#32
  | 22 => 0xaa0c016b#32
  | 23 => 0x8a2a0108#32
  | 24 => 0xcb0901ca#32
  | 25 => 0xaa080168#32
  | 26 => 0xaa2e012b#32
  | 27 => 0x8a2e0129#32
  | 28 => 0x8b88fd48#32
  | 29 => 0x8a0b014b#32
  | 30 => 0xaa090169#32
  | 31 => 0x8a2a0108#32
  | 32 => 0xaa080128#32
  | 33 => 0xd37ffd00#32
  | 34 => 0xd65f03c0#32
  | _ => 0#32

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- Byte `i` of the card's word `j`. -/
def cb (j i : Nat) : BitVec 8 := (words j).extractLsb' (8 * i) 8

/-- The card's 140 code bytes at `base`, readable with the image's values and fetchable. -/
def CodeImage (base : BitVec 64) (s : State) : Prop :=
  ∀ j, j < 35 → IsaWitness.Release.Export.CodeFetchView.CodeAtPC s
    (base + BitVec.ofNat 64 (4 * j)) (cb j 0) (cb j 1) (cb j 2) (cb j 3)

/-- Byte `i` (little-endian) of the four limbs `w0 … w3`. -/
def limbByte (w0 w1 w2 w3 : BitVec 64) (i : Nat) : BitVec 8 :=
  (w3 ++ w2 ++ w1 ++ w0).extractLsb' (8 * i) 8

/-- The fetch walk of every line word is backed: each descriptor byte it reads is present and not
MMIO (`SvebM1b.hcfg_next`'s `hdesc` at the next word). -/
def FetchBacked (base : BitVec 64) (u : State) : Prop :=
  ∀ j, j < 35 → ∀ c, Translate.cfgAt u (base + BitVec.ofNat 64 (4 * j)) = some c →
    ∀ a ∈ (Translate.translate c (Translate.memOf u) fetchAccess
      (base + BitVec.ofNat 64 (4 * j))).reads, ∀ i, i < 8 →
        (u.mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false

/-- **The card's image `X`** (burn-3 F2, boss 120042Z: one definition), at the cycle start
`seeReset s`: the 35 code words readable and fetchable; walk descriptors disjoint from every
EL0-readable PA (global, so both objects and the code); both 32-byte objects `[pa + 8, pa + 40)`,
`[pb + 8, pb + 40)` readable with the limb values over non-Device leaves; no wrap below `2^55`
(`LdpView`'s Nat form); the line's fetch walks backed; the line below `2^55` (one VA half, so the
PC's bit 55 is constant). With `pa = x0`, `pb = x1` at entry it covers the four LDP sites at every
index. No AF clause: a hardware AF update writes only descriptor flags, which the cycle frames
(`TakenInv`, `normalLeaf_of_taken`, `read_map_taken`) tolerate (Linux page aging clears AF on
resident pages, so AF = 1 would not hold). -/
def XView (base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (s : State) : Prop :=
  CodeImage base (seeReset s) ∧ IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s) ∧
  (∀ i, i < 32 → Translate.el0ReadByte? (seeReset s) (pa + 8 + BitVec.ofNat 64 i) =
      some (limbByte a0 a1 a2 a3 i) ∧
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s)
      (pa + 8 + BitVec.ofNat 64 i)) ∧
  (∀ i, i < 32 → Translate.el0ReadByte? (seeReset s) (pb + 8 + BitVec.ofNat 64 i) =
      some (limbByte b0 b1 b2 b3 i) ∧
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s)
      (pb + 8 + BitVec.ofNat 64 i)) ∧
  pa.toNat + 40 ≤ 2 ^ 55 ∧ pb.toNat + 40 ≤ 2 ^ 55 ∧
  FetchBacked base (seeReset s) ∧ base.toNat + 140 ≤ 2 ^ 55

/-- **The view facts of an LDP site** at the cycle start `u`, for the 16 bytes at `va` holding
`lo`, `hi` (little-endian): read/descriptor separation (D-READDESCDISJ), the bytes EL0-readable
with those values, a Normal leaf per byte (D-NORMALLEAF), and no wrap below bit 55. -/
def LdpView (va lo hi : BitVec 64) (u : State) : Prop :=
  IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u ∧
  (∀ i < 16, Translate.el0ReadByte? u (va + BitVec.ofNat 64 i) =
    some ((pair16 lo hi).extractLsb' (8 * i) 8)) ∧
  (∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (va + BitVec.ofNat 64 i)) ∧
  va.toNat + 16 ≤ 2 ^ 55

/-- The LDP view facts at word `k` (the LDPs at 0, 1, 12, 15; `True` elsewhere). The address is
the base register at `u` plus the offset. -/
def LdpSite (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (u : State) : Prop :=
  match k with
  | 0 => LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 (⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn u.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩) b0 b1 u
  | 1 => LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 (⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn u.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩) a0 a1 u
  | 12 => LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 (⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn u.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩) a2 a3 u
  | 15 => LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 (⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn u.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩) b2 b3 u
  | _ => True

/-- Per-site facts at the cycle-start state `u` of word `k` (D6; OPEN, reachable-state form). -/
def Site (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (u : State) : Prop :=
  match k with
  | 0 => ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xa940ac28#32) →
      btiFault { s0 with regs := (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 (⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = b0 ∧ v.extractLsb' 64 64 = b1) ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
            (⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true
  | 1 => ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xa940a809#32) →
      btiFault { s0 with regs := (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 (⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = a0 ∧ v.extractLsb' 64 64 = a1) ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
            (⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true
  | 2 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa29010c#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 3 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xcb08012d#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 4 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a290108#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 5 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a0c01a9#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 6 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa2a016d#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 7 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa080128#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 8 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xcb0b0149#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 9 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a2a016a#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 10 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8b88fd28#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 11 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a0d012b#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 12 => ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xa941b80d#32) →
      btiFault { s0 with regs := (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 (⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = a2 ∧ v.extractLsb' 64 64 = a3) ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
            (⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true
  | 13 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa0a016a#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 14 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a290108#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 15 => ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xa941a42c#32) →
      btiFault { s0 with regs := (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 (⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = b2 ∧ v.extractLsb' 64 64 = b3) ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
            (⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true
  | 16 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa080148#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 17 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xcb0c01aa#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 18 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa2d018b#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 19 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a2d018c#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 20 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8b88fd48#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 21 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a0b014b#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 22 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa0c016b#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 23 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a2a0108#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 24 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xcb0901ca#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 25 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa080168#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 26 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa2e012b#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 27 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a2e0129#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 28 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8b88fd48#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 29 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a0b014b#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 30 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa090169#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 31 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0x8a2a0108#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 32 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xaa080128#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 33 => ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xd37ffd00#32) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false
  | 34 => (∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn 0xd65f03c0#32) →
      ∀ s' : State, s'.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.Branch.RET.form.seeIndex s0.regs → btiFault s' = false) ∧
      (u.regs.gpr[30]).toNat < 2 ^ 55
  | _ => True

/-- The rebuild's remaining start facts for word `k` at `u` (with `Ready`'s S3 fields, exactly
`S3Rebuild.Start` at `u`): retry scope, kept readiness, user state, the fetch of `words k`, the EL0
fetch word in the code view (`fetchWord_of_code`), PC alignment, `BTypeNext = 0` (every
instruction end resets it; the BTYPE carry needs it), and the fetch configuration output size
below 56 bits (the next word's `hcfg`, `SvebM1b.hcfg_next`), and `PSTATE.BTYPE = 0` (the site
facts need it; a card cycle ends with it, env steps and resumes keep the registers). -/
def StartX (k : Nat) (u : State) : Prop :=
  S3RetryScope real @LandScopeQ357S inv u ∧ CycleReadyKept u ∧
    IsaWitness.Release.Export.CycleKeepsUserOk.userP u ∧
    (∃ sF, __FetchInstr u.regs._PC u = .ok (.__A64, words k) sF) ∧
    fetchWord? u u.regs._PC = some (words k) ∧ u.regs._PC.toNat % 4 = 0 ∧
    Register.BTypeNext.get u.regs = 0#2 ∧
    (∀ c, Translate.cfgAt u u.regs._PC = some c → c.oaBits < 56) ∧
    u.regs.PSTATE.BTYPE = 0#2

/-- The cycle-start bundle for word `k` at `u`: the S3 hypotheses, the fetched word (any fetch at
the PC returns `words k`: `hfw_of_codeAt` gives it from the code bytes in the view), EL0, the site
facts. -/
def Ready (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (u : State) : Prop :=
  ∃ (c0 : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧ CfgScope u ∧
    WitnessedRetry inv u c0 acc ∧ S3RunScope real @LandScopeQ357S inv u ∧
    (∀ w' sF, __FetchInstr u.regs._PC u = .ok (.__A64, w') sF → w' = words k) ∧
    u.regs.PSTATE.EL = 0#2 ∧
    Site a0 a1 a2 a3 b0 b1 b2 b3 k u ∧ StartX (real := real) inv k u

/-- The body invariant at index `k`. -/
def Inv (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (s : State) : Prop :=
  track s.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 k ∧ Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset s)

/-! ## Join statement material (moved from LessThanBitJoin, l6-prove; definitions only) -/

/-- The host configuration at a body state (burn-3/reviewer-2 shape (b): in J, not a ∀ over
model states): the EL0 regime is EL2&0 and `HCR_EL2.TGE = 1` (D-VHE), and physical IRQs are not
routed to EL3 (`SCR_EL3.IRQ = 0`; the firmware NS-IRQ-routing item). -/
def HostCfg (s : State) : Prop :=
  Translate.runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s =
      some .Regime_EL20 ∧
    ArmFull.Functions._get_HCR_EL2_Type_TGE (ArmFull.Register.HCR_EL2.get s.regs) = 1#1 ∧
    ArmFull.Functions._get_SCR_EL3_Type_IRQ (ArmFull.Register.SCR_EL3.get s.regs) = 0#1

/-- The body with a kept predicate `X` (the join's code/data image, burn-3 F2): at a body word,
`Inv` and `X`. -/
def BodyX (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (s : State) : Prop :=
  ∃ k, k < 35 ∧ s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧ X s

/-- The join's invariant: `BodyX` and the host configuration at the cycle start. -/
def BodyXV (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (s : State) : Prop :=
  BodyX I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s ∧ HostCfg (seeReset s)

end CertiFFI.Generic.Card.LessThanBit
