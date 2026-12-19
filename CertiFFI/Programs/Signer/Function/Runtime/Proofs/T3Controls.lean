/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.Interface
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Joint
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerV2Filter

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Card.OS.MemLink
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

namespace Control
open CertiFFI.Card.OS.Standard.Call
open OSWitness.Standard.Call
open IsaWitness.Std.UserView.Abi (read64 addr)

variable {r : LaunchRecord} {x : RealRun} {s : State} {k : LinuxK} {u : UserSide}
  {P : CycleProj} {cs : List CycleObs} {ys : List State} {i : Nat} {c : CycleObs}

/-- The generated image and filter agree with both existing deployment definitions. -/
theorem pins :
    SignerImage.entryOff = Facts.entryOff ∧ SealFacts.filterWords = SignerV1Filter.v2Prog ∧
    SealFacts.filterWords.length = Facts.filterInsns ∧
    Facts.entryOff ≠ Facts.postSealRootOff ∧ Facts.sealOff ≠ Facts.postSealRootOff := by
  decide +kernel

/-- A launcher at the return rather than e_entry cannot pass the positive launch check. -/
theorem offEntry
    (bad : (callProj r.os (.running k s)).pc = r.base + BitVec.ofNat 64 Facts.postSealRootOff) :
    ¬ ImageAtLaunch r k s := by
  intro h
  have eq := bad.symm.trans h.2.2
  have sub := congrArg (fun z => z - r.base) eq
  simp only [BitVec.add_comm r.base, BitVec.add_sub_cancel] at sub
  exact (by decide : BitVec.ofNat 64 Facts.postSealRootOff ≠ BitVec.ofNat 64 SignerImage.entryOff)
    sub

theorem fileByte (bad : callContent r.os (.running k s)
    (r.base + BitVec.ofNat 64 (Facts.load1Vaddr + 0)) ≠ hexByteAt SignerImage.seg1 0) :
    ¬ ImageAtLaunch r k s := by
  intro h
  exact bad (h.1 (Facts.load1Vaddr, Facts.load1Filesz, Facts.load1Memsz, SignerImage.seg1)
    (.tail _ (.head _)) 0 (by decide))

theorem tailByte (bad : callContent r.os (.running k s)
    (r.base + BitVec.ofNat 64 (Facts.load3Vaddr + Facts.load3Filesz)) = some 1) :
    ¬ ImageAtLaunch r k s := by
  intro h
  have eq := h.2.1 (Facts.load3Vaddr, Facts.load3Filesz, Facts.load3Memsz, SignerImage.seg3)
    (.tail _ (.tail _ (.tail _ (.head _)))) Facts.load3Filesz (by decide) (by decide)
  exact (by decide : (1#8 : BitVec 8) ≠ 0) (Option.some.inj (bad.symm.trans eq))

theorem kernelBits (r : LaunchRecord) (k : LinuxK) :
    (¬ sealedK r {k with threads := []}) ∧ (¬ sealedK r {k with dumpable := true}) ∧
    (¬ sealedK r {k with mlockedAll := false}) ∧
    (¬ sealedK r {k with sig := {k.sig with blocked := fun _ => 0}}) ∧
    (¬ sealedK r {k with seccompFilters := [[]]}) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases h.1
  · cases h.2.1
  · cases h.2.2.1
  · have bad : ¬ AllBlockableBlocked {k with sig := {k.sig with blocked := fun _ => 0}}
        (r.tidOf r.main) := by
      unfold AllBlockableBlocked
      change ¬ (0#64 : BitVec 64) = _
      decide
    exact bad h.2.2.2.1
  · exact (by decide : ([[]] : List (List Nat)) ≠ [SealFacts.filterWords]) h.2.2.2.2

theorem bounds (r : LaunchRecord) (s : State) :
    ¬ dimensions r (SealFacts.maxBits + 1) s :=
  fun h => (by decide : ¬ SealFacts.maxBits + 1 ≤ SealFacts.maxBits) h.2.1

theorem counter {bits : Nat} (bad : read64 (CertiFFI.Card.OS.Standard.abiView u)
    (r.base + BitVec.ofNat 64 (Facts.mi.processHeapMain + SealFacts.counterOff +
      SealFacts.stride * SealFacts.lastBin)) = some 1) : ¬ SealAlloc (layout r bits) u := by
  intro h
  have eq := h.2.2 _ (List.mem_map.mpr ⟨SealFacts.lastBin, List.mem_range.mpr
    (Nat.lt_succ_self _), rfl⟩)
  exact (by decide : (1#64 : BitVec 64) ≠ 0) (Option.some.inj (bad.symm.trans eq))

theorem owner {L : AllocLayout} {l1 l2 pg : BitVec 64}
    (root : read64 (CertiFFI.Card.OS.Standard.abiView u) L.pageMap = some l1)
    (a : read64 (CertiFFI.Card.OS.Standard.abiView u) (addr l1 (8 * 0)) = some l2) (ha : l2 ≠ 0)
    (b : read64 (CertiFFI.Card.OS.Standard.abiView u) (addr l2 (8 * 0)) = some pg) (hb : pg ≠ 0)
    (bad : read64 (CertiFFI.Card.OS.Standard.abiView u) pg ≠ some u.regs.tlsRW) : ¬ SealAlloc L u := by
  rintro ⟨wf, ⟨_, hr, _, ha'⟩, _⟩
  cases Option.some.inj (hr.symm.trans root)
  obtain ⟨_, h, h'⟩ := ha' 0 wf.1
  cases Option.some.inj (h.symm.trans a)
  obtain ⟨_, e, e'⟩ := h' ha 0 wf.2.1
  cases Option.some.inj (e.symm.trans b)
  exact bad (e' hb)

theorem earlier {j : Nat} {pc : BitVec 64} (lt : i < j) (obs : P.obs x i = some c)
    (hit : c.pc = pc) : ¬ FirstAt P pc x j := fun h => h.2 i lt c obs hit

theorem marker (hc : c ∈ cs) (hit : c.pc = r.base + BitVec.ofNat 64 Facts.postSealRootOff) :
    ¬ Miss r s ys cs := by
  rintro ⟨_, _, _, _, _, miss, _⟩
  exact miss c hc hit

theorem noCycle : ¬ Miss r s ys [] := by
  rintro ⟨⟨_, eq, _⟩, _⟩
  cases eq

theorem wrongPost (bad : cs.map CycleObs.post ≠ ys) : ¬ Miss r s ys cs :=
  fun h => bad h.2.1

theorem badFrame (bad : (CertiFFI.Card.OS.Standard.abiView (userSide s)).gpr 29 = 1) : ¬ Miss r s ys cs := by
  rintro ⟨_, _, _, _, _, _, _, bare⟩
  exact (by decide : (1#64 : BitVec 64) ≠ 0) (bad.symm.trans (bare s (.head _)).1)

end Control

end CertiFFI.Programs.Signer.Runtime.T3
