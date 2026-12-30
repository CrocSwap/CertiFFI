/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.soft.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call in which everything holds together: `soft(3)` with `errno` 0, loaded at address 0. The two RET words only keep room for the assumed functions: how these behave is assumed. -/
noncomputable section
namespace OpenDoor.soft.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged TagEq untag)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 :=
  (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def page (i : Nat) : BitVec 8 :=
  if 0x840 ≤ i ∧ i < 0x888 then wordByte ((List.range listing.count).map listing.words) (i - 0x840)
  else if 0x7e0 ≤ i ∧ i < 0x7e4 then wordByte [0xd65f03c0#32] (i - 0x7e0)
  else if 0x7f0 ≤ i ∧ i < 0x7f4 then wordByte [0xd65f03c0#32] (i - 0x7f0)
  else 0#8

def sites : List Nat := (List.range 18).map (0x840 + 4 * ·) ++ [0x7e0,0x7f0]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4096 [1]
def own : Own :=
  { bytes := fun _ => Claim.bytes 4096#64 4
    errno := 4096#64
    given := fun _ _ _ => False
    comes := fun _ _ _ _ => False
    whole := Claim.bytes 4096#64 4 }
abbrev machine : Env := Platform.Linked.outputEnv page sites home 4096 4096
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 3).setIfInBounds 30 home, 8192, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x840#64
theorem fd : start.regs.gpr[0] = 3#64 := by decide +kernel
theorem sp : start.regs.SP_EL0 = 8192#64 := rfl
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)

theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4096 ∨ 4096 + 4096 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc (code 0).pc (code 0).text i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code 0).pc (code 0).text)
    (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem called (i : Nat) (h : i ∈ sites) : ∃ w, machine.code (0 + BitVec.ofNat 64 i) w :=
  ⟨_, i, h, BitVec.zero_add _, rfl⟩
theorem entered : At machine (Layout.pc (code 0).pc (code 0).text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x840) rfl checked (by decide +kernel)
  exact (show Layout.pc (code 0).pc (code 0).text 0 = BitVec.ofNat 64 0x840 by decide +kernel) ▸ h

theorem pageBudget : ByteBudget machine start 4096#64 4096 :=
  Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x840#64
    writable 4096 4096 (by decide) (by decide) (by decide +kernel) rfl
theorem stack : StackGiven 64 machine start :=
  ⟨pageBudget.slice 252 64 (by decide), by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩

theorem read : ReadOK start (memory start) 4096#64 4 0#32 :=
  Platform.Linked.readElement (d := args) mapping 0x840#64 4096 4 0#32 rfl
    (by decide +kernel) (by decide +kernel)
theorem errno : ErrnoGiven own [] machine start true 0#32 := by
  refine ⟨by decide, by decide, by decide, fun i hi => ⟨i,hi,rfl⟩, ⟨⟨read.low, read.normal⟩, ?_⟩,
    ?_, read.bytes⟩
  · intro i hi
    change (memory start (4096#64 + BitVec.ofNat 64 i)).isSome = true
    rw [read.bytes i hi]
    rfl
  · refine ⟨⟨read.low, read.normal⟩, fun i hi => pageBudget.byte i (by omega), ?_⟩
    rintro q ⟨i,hi,e⟩
    exact pageBudget.inW q ⟨i,by omega,e⟩

def held : header.Held := ⟨(), (), (), 0#32, (), (), ()⟩

theorem apart (meet : List (Nat × Nat × Meet)) : ApartAll meet (areasOf start own) := by
  intro i j _ hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine .inr (.inl ?_)
  change Versions.Apart 8128#64 64 4096#64 4
  intro k hk
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem away (n : Nat) (small : n ≤ 64) : ∀ q, Library.Stack n start q → ¬ own.whole q := by
  change ∀ q, InFootX (8192#64 - BitVec.ofNat 64 n) n q → ¬ Claim.bytes 4096#64 4 q
  rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
  have eq := congrArg BitVec.toNat e
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at eq
  omega

theorem space (d : Nat) (mem : d ∈ sites) (low : d < 0x840) :
    (∃ w, machine.code (0#64 + BitVec.ofNat 64 d) w) ∧ 0#64 + BitVec.ofNat 64 d ≠ home ∧
    ∀ c ∈ areasOf start own, ∀ i < 4, ¬ Claim.bytes c.start c.size
      (0#64 + BitVec.ofNat 64 d + BitVec.ofNat 64 i) := by
  refine ⟨called d mem, ?_, ?_⟩
  · intro h
    have eq := congrArg BitVec.toNat h
    simp only [BitVec.zero_add, home, BitVec.toNat_ofNat] at eq
    omega
  · change ∀ c ∈ [⟨true,8128#64,64⟩, ⟨true,4096#64,4⟩] , ∀ i < 4,
      ¬ Claim.bytes (Area.start c) c.size (0#64 + BitVec.ofNat 64 d + BitVec.ofNat 64 i)
    intro c mc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl <;> rintro ⟨j,hj,e⟩ <;>
      have eq := congrArg BitVec.toNat e <;>
      simp only [BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega

theorem possible : step.says.Possible step.room header.library models.1 :=
  ⟨0, own, [], machine, start, ⟨rfl, by decide⟩, stepDue 0 held errno (away 32 (by decide))⟩

theorem fair : step.says.Fair models.1 := by
  refine ⟨nofun, ?_, ?_⟩
  · intro c m _
    refine ⟨⟨⟨0#32, (), ⟨(), (), (), m.errno, (), ()⟩, []⟩, rfl, .inl ⟨rfl,rfl⟩⟩, ?_⟩
    exact fun _ _ => ⟨trivial,trivial,trivial⟩
  · intro c c' m m' _ _ _ _ _ same _
    have eq : m = m' := by
      cases m
      cases m'
      congr
    rw [eq]
    exact ⟨rfl,rfl⟩

theorem call : Joint.Example header .anywhere true none none models (fun _ _ => True)
    (fun _ _ => 64) 64 (exactly value) := by
  refine ⟨0, accessPlan 0, machine, start, own, (), held, ⟨rfl, by decide⟩,
    loaded (by decide) (by decide) fn_code, safe, Platform.Linked.det checked, entered,
    by decide, by decide +kernel,
    ⟨[⟨0,0#64,0#64,0#64,some 0#32,.none,[]⟩], answer 0#32 0#32, nofun, rfl, trivial⟩,
    nofun, nofun, nofun, ⟨nofun, nofun, trivial⟩, nofun, ?_, ?_, trivial, by rw [sp]; decide,
    fun _ => stack, rfl, apart _, ?_, nofun, apart _, ?_, ?_, nofun, ?_, nofun, ?_⟩
  · intro a mem _
    change a ∈ [step,location] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact space 0x7f0 (by decide +kernel) (by decide)
    · exact space 0x7e0 (by decide +kernel) (by decide)
  · refine ⟨nofun, nofun, trivial, trivial, ?_, trivial, trivial, trivial, trivial, errno, trivial, trivial⟩
    intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact Or.inl rfl
  · intro _
    unfold Header.Small
    decide +kernel
  · exact fun _ => ⟨fun _ _ _ => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
  · intro _
    refine ⟨?_, fun i hi => ⟨i,hi,rfl⟩⟩
    intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact away 64 (by decide)
  · exact fun _ => ⟨nofun, ⟨nofun, by decide, trivial⟩, trivial, trivial, nofun⟩
  · unfold Header.Distinct
    decide +kernel
end OpenDoor.soft.Example

namespace OpenDoor.soft
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The certificate: this is `Statement` of Proof.lean, written out. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] (fun _ _ => True) (fun _ _ => 64) 64 none (fun _ => exactly value) where
  sound := sound
  settled := nofun
  fair _ := ⟨⟨Example.fair, Example.possible⟩, ⟨trivial,trivial⟩, trivial⟩
  outside := by
    intro b _ low
    refine ⟨⟨nofun,nofun⟩, ?_, ?_⟩
    · intro a ma d e f mf
      cases List.mem_singleton.mp mf
      change a ∈ [step,location] at ma
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      have lt : d < 0x800 := by
        rcases ma with rfl | rfl <;> cases e <;> decide
      left
      change (b + BitVec.ofNat 64 d).toNat + 4 ≤ (Steps.soft.site (image b) 0).toNat
      rw [pcEq]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro a ma d md
      change a ∈ [step,location] at ma
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      rcases ma with rfl | rfl
      · obtain rfl := List.mem_singleton.mp md
        exact ⟨code b, List.mem_cons_self, 3, show 3 + 1 < 18 by decide, (pcEq b 3).symm⟩
      · change d ∈ [0x868,0x878] at md
        simp only [List.mem_cons, List.not_mem_nil, or_false] at md
        rcases md with rfl | rfl
        · exact ⟨code b, List.mem_cons_self, 10, show 10 + 1 < 18 by decide, (pcEq b 10).symm⟩
        · exact ⟨code b, List.mem_cons_self, 14, show 14 + 1 < 18 by decide, (pcEq b 14).symm⟩
  aligned := by
    intro b _ _
    exact aligned b
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.call⟩
  leaves i := i.elim0
  pointers k a h p := by
    match k, h with
    | 0, h => cases h; cases p
    | 1, h => cases h; cases p
    | k + 2, h => cases h
  works _ := works
/-- What `check` prints as the example: the certificate itself. -/
theorem Example.runs : Statement := result
end OpenDoor.soft
end
