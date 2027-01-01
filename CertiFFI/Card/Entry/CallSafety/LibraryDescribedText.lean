/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! Descriptions of ten C library functions for texts and bytes: `strncmp`, `strncpy`, `__strcpy_chk`, `__strcat_chk`, `__strncpy_chk`, `__memset_chk`, `memchr`, `strrchr`, `strstr` and `strcspn`, each with the proof that its model is `Fair` and that some call meets it. They were read against the C standard, the four checked ones also against the LSB, and tried on 1,200 different real calls each of glibc 2.39 for AArch64, each made twice. Nobody has read the machine code of glibc for this.
A theorem that uses them is CONDITIONAL: nothing here says that a real library keeps them. `check` calls one reviewed only with the model of this file. -/
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def strncmpOrder : List (BitVec 8) → List (BitVec 8) → Ordering
  | x :: xs, y :: ys => if x == y then strncmpOrder xs ys else compare x.toNat y.toNat
  | _, _ => .eq

/-- int strncmp(const char *a, const char *b, size_t n)
C11 §§7.24.4p1,7.24.4.4. From x0 and x1 give bytes up to and including
the first zero, stopping at x2 bytes on each side if earlier. Both arrays are only read. They may overlap (Works.ApartAll).
w0 has the sign of the first differing unsigned bytes, or is zero if equal.
No particular magnitude is promised. Both complete bounded prefixes are required
even if a difference is found earlier (conservative caller condition).

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 0 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def strncmpSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .upTo [(0, 0)] (some (.reg 2)), .read⟩, ⟨1, .reg 1, .upTo [(0, 0)] (some (.reg 2)), .read⟩],
    inputs := [], answer := .bits 0 0 32,
    allowed := fun c _ => c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 }

def strncmpModel : strncmpSays.Model := fun _ m out =>
  out.fresh = [] ∧ (compare (BitVec.toInt (n := 32) out.result) 0 = strncmpOrder m.arrays.1 m.arrays.2.1)

private def strncmpCode (xs ys : List (BitVec 8)) : BitVec 32 :=
  match strncmpOrder xs ys with
  | .lt => -1
  | .eq => 0
  | .gt => 1

private theorem strncmpSign (xs ys : List (BitVec 8)) :
    compare (strncmpCode xs ys).toInt 0 = strncmpOrder xs ys := by
  unfold strncmpCode
  cases strncmpOrder xs ys <;> decide

theorem strncmp_fair : Says.Fair (.described strncmpSays) strncmpModel := by
  refine ⟨nofun, fun _ m _ =>
    ⟨⟨⟨strncmpCode m.arrays.1 m.arrays.2.1, (), ⟨(), ((), ((), ())), (), (), (), ()⟩, []⟩, rfl, strncmpSign _ _⟩,
      fun _ _ => ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩⟩⟩, ?_⟩
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1 = m'.arrays.1 := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have row1 : m.arrays.2.1 = m'.arrays.2.1 := sized.2.1
  have arg1 : c.x 1 = c'.x 1 := same.2.2.2 1 (by decide)
  constructor
  · funext out
    show (out.fresh = [] ∧ (compare (BitVec.toInt (n := 32) out.result) 0 = strncmpOrder m.arrays.1 m.arrays.2.1)) = (out.fresh = [] ∧ (compare (BitVec.toInt (n := 32) out.result) 0 = strncmpOrder m'.arrays.1 m'.arrays.2.1))
    rw [row0, row1]
  · show (c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64) = (c'.x 0 ≠ 0#64 ∧ c'.x 1 ≠ 0#64)
    rw [arg0, arg1]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described strncmpSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace StrncmpWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

private theorem zeroByte {addr : BitVec 64} (h : ReadOK v (memory v) addr 1 0) :
    Access.ReadGrant v addr 1 ∧ StoreLoop.Words (memory v) addr 1 [0] := by
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩, ?_⟩
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  rw [BitVec.add_zero]
  exact h.bytes 0 (by decide)

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described strncmpSays) strncmpModel := by
  have h0 : ReadOK v (memory v) 0x100000000#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000000 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  have h1 : ReadOK v (memory v) 0x100000010#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000010 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ([0], ())), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, ?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · nofun
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h0, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has, Limit.of] <;> decide +kernel
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h1, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has, Limit.of] <;> decide +kernel
  · simp only [strncmpSays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 3 := hj
    have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine .inr (.inl ?_) <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> unfold Versions.Apart <;> decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end StrncmpWitness

/-- 256 is an example, not what the function needs. -/
theorem strncmp_possible : Says.Possible 256 true (.described strncmpSays) strncmpModel :=
  StrncmpWitness.possible

def strncpyBytes (count : Nat) (src : List (BitVec 8)) : List (BitVec 8) :=
  (src ++ List.replicate count 0).take count

/-- char *strncpy(char *restrict d, const char *restrict s, size_t n)
C11 §7.24.2.4. x0 points to n writable bytes, x1 to bytes read through
the first zero or n bytes, whichever comes first. n is x2. No overlap.
Copy the nonzero prefix, pad with zeros through n bytes, and return the
original x0. With n nonzero source bytes there is no terminating zero.

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 48 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def strncpySays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .reg 2, .fill⟩, ⟨1, .reg 1, .upTo [(0, 0)] (some (.reg 2)), .read⟩],
    inputs := [], answer := .bits 0 0 64,
    allowed := fun c _ => c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 }

def strncpyModel : strncpySays.Model := fun c m out =>
  out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = strncpyBytes m.arrays.1.length m.arrays.2.1)

theorem strncpy_fair : Says.Fair (.described strncpySays) strncpyModel := by
  refine ⟨nofun, fun c m _ =>
    ⟨⟨⟨c.x 0, (), ⟨(), (strncpyBytes m.arrays.1.length m.arrays.2.1, ((), ())), (), (), (), ()⟩, []⟩, rfl, ⟨rfl, rfl⟩⟩,
      fun out h => ⟨trivial, trivial, ?_⟩⟩, ?_⟩
  · refine ⟨?_, ⟨trivial, trivial⟩⟩
    have eq : out.left.arrays.1 = strncpyBytes m.arrays.1.length m.arrays.2.1 := h.2.2
    show List.length (α := BitVec 8) out.left.arrays.1 = m.arrays.1.length
    rw [eq]
    simp [strncpyBytes]
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1.length = m'.arrays.1.length := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have row1 : m.arrays.2.1 = m'.arrays.2.1 := sized.2.1
  have arg1 : c.x 1 = c'.x 1 := same.2.2.2 1 (by decide)
  constructor
  · funext out
    show (out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = strncpyBytes m.arrays.1.length m.arrays.2.1)) = (out.fresh = [] ∧ (out.result = c'.x 0 ∧ out.left.arrays.1 = strncpyBytes m'.arrays.1.length m'.arrays.2.1))
    rw [row0, arg0, row1]
  · show (c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64) = (c'.x 0 ≠ 0#64 ∧ c'.x 1 ≠ 0#64)
    rw [arg0, arg1]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described strncpySays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace StrncpyWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

private theorem zeroByte {addr : BitVec 64} (h : ReadOK v (memory v) addr 1 0) :
    Access.ReadGrant v addr 1 ∧ StoreLoop.Words (memory v) addr 1 [0] := by
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩, ?_⟩
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  rw [BitVec.add_zero]
  exact h.bytes 0 (by decide)

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described strncpySays) strncpyModel := by
  have writable : mapping.outputOK 0x100000000 1024 = true :=
    Platform.Linked.Mapping.output_of_pages (by decide +kernel)
  have budget : ByteBudget machine v 0x100000000#64 1024 :=
    Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := 0x5000#64)
      0x1000ba00#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
  have grant : Access.WriteGrant machine v 0x100000000#64 1 := by
    have h := (Access.WriteGrant.ofByteBudget budget).sub 0 1 (by decide)
    rwa [BitVec.add_zero] at h
  have h1 : ReadOK v (memory v) 0x100000010#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000010 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ([0], ())), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, ?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · nofun
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, (by rintro (h | h) <;> cases h), fun _ => grant⟩
    rfl
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h1, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has, Limit.of] <;> decide +kernel
  · simp only [strncpySays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 3 := hj
    have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine .inr (.inl ?_) <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> unfold Versions.Apart <;> decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end StrncpyWitness

/-- 256 is an example, not what the function needs. -/
theorem strncpy_possible : Says.Possible 256 true (.described strncpySays) strncpyModel :=
  StrncpyWitness.possible

def strcpyChkBytes (old src : List (BitVec 8)) : List (BitVec 8) :=
  let written := src
  written ++ old.drop written.length

/-- char *__strcpy_chk(char *d, const char *s, size_t room)
LSB Core 5.0, __strcpy_chk and C11 §7.24.2.3 (strcpy).
x1 points to a read-only string through its first zero. x2 gives capacity.
Copy the source including its zero to x0. Require its length including
the zero ≤ room, to exclude termination.
Return the original x0 and leave all bytes after the copied zero alone.
Caller restriction for this form (Works.ArrayGiven with update). Require
all room bytes at x0 present, readable and writable, and apart from the
source. What stands in them doesn't matter, the program need not have written them. This omits unknown capacities and some otherwise valid calls.

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 48 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def strcpyChkSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .reg 2, .update⟩, ⟨1, .reg 1, .upTo [(0, 0)] none, .read⟩],
    inputs := [], answer := .bits 0 0 64,
    allowed := fun c m => c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 ∧ m.arrays.2.1.length ≤ m.arrays.1.length }

def strcpyChkModel : strcpyChkSays.Model := fun c m out =>
  out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = strcpyChkBytes m.arrays.1 m.arrays.2.1)

theorem strcpyChk_fair : Says.Fair (.described strcpyChkSays) strcpyChkModel := by
  refine ⟨nofun, fun c m ok =>
    ⟨⟨⟨c.x 0, (), ⟨(), (strcpyChkBytes m.arrays.1 m.arrays.2.1, ((), ())), (), (), (), ()⟩, []⟩, rfl, ⟨rfl, rfl⟩⟩,
      fun out h => ⟨trivial, trivial, ?_⟩⟩, ?_⟩
  · refine ⟨?_, ⟨trivial, trivial⟩⟩
    have eq : out.left.arrays.1 = strcpyChkBytes m.arrays.1 m.arrays.2.1 := h.2.2
    show List.length (α := BitVec 8) out.left.arrays.1 = m.arrays.1.length
    rw [eq]
    have fit : m.arrays.2.1.length ≤ m.arrays.1.length := ok.2.2
    simp only [strcpyChkBytes, List.length_append, List.length_drop]
    exact Nat.add_sub_of_le fit
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1 = m'.arrays.1 := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have row1 : m.arrays.2.1 = m'.arrays.2.1 := sized.2.1
  have arg1 : c.x 1 = c'.x 1 := same.2.2.2 1 (by decide)
  constructor
  · funext out
    show (out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = strcpyChkBytes m.arrays.1 m.arrays.2.1)) = (out.fresh = [] ∧ (out.result = c'.x 0 ∧ out.left.arrays.1 = strcpyChkBytes m'.arrays.1 m'.arrays.2.1))
    rw [row0, arg0, row1]
  · show (c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 ∧ m.arrays.2.1.length ≤ m.arrays.1.length) = (c'.x 0 ≠ 0#64 ∧ c'.x 1 ≠ 0#64 ∧ m'.arrays.2.1.length ≤ m'.arrays.1.length)
    rw [row0, arg0, row1, arg1]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described strcpyChkSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace StrcpychkWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

private theorem zeroByte {addr : BitVec 64} (h : ReadOK v (memory v) addr 1 0) :
    Access.ReadGrant v addr 1 ∧ StoreLoop.Words (memory v) addr 1 [0] := by
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩, ?_⟩
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  rw [BitVec.add_zero]
  exact h.bytes 0 (by decide)

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described strcpyChkSays) strcpyChkModel := by
  have writable : mapping.outputOK 0x100000000 1024 = true :=
    Platform.Linked.Mapping.output_of_pages (by decide +kernel)
  have budget : ByteBudget machine v 0x100000000#64 1024 :=
    Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := 0x5000#64)
      0x1000ba00#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
  have grant : Access.WriteGrant machine v 0x100000000#64 1 := by
    have h := (Access.WriteGrant.ofByteBudget budget).sub 0 1 (by decide)
    rwa [BitVec.add_zero] at h
  have h0 : ReadOK v (memory v) 0x100000000#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000000 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  have h1 : ReadOK v (memory v) 0x100000010#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000010 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ([0], ())), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, ?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · nofun
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h0, fun _ => grant⟩
    rfl
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h1, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has]
  · simp only [strcpyChkSays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 3 := hj
    have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine .inr (.inl ?_) <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> unfold Versions.Apart <;> decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end StrcpychkWitness

/-- 256 is an example, not what the function needs. -/
theorem strcpyChk_possible : Says.Possible 256 true (.described strcpyChkSays) strcpyChkModel :=
  StrcpychkWitness.possible

def strcatChkBytes (old src : List (BitVec 8)) : List (BitVec 8) :=
  let written := (old.takeWhile (· != 0)) ++ src
  written ++ old.drop written.length

/-- char *__strcat_chk(char *d, const char *s, size_t room)
LSB Core 5.0, __strcat_chk and C11 §7.24.3.1 (strcat).
x1 points to a read-only string through its first zero. x2 gives capacity.
x0 must already contain a zero within room. Keep the prefix before it and
append the source including its zero. Require prefix length plus source
length including its zero ≤ room, to exclude termination.
Return the original x0 and leave all bytes after the copied zero alone.
Caller restriction for this form (Works.ArrayGiven with update). Require
all room bytes at x0 present, readable and writable, and apart from the
source. What stands in them doesn't matter, the program need not have written them,
but for the zero that ends the old text. This omits unknown capacities and some otherwise valid calls.

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 0 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def strcatChkSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .reg 2, .update⟩, ⟨1, .reg 1, .upTo [(0, 0)] none, .read⟩],
    inputs := [], answer := .bits 0 0 64,
    allowed := fun c m => c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 ∧ 0#8 ∈ m.arrays.1 ∧ (m.arrays.1.takeWhile (· != 0)).length + m.arrays.2.1.length ≤ m.arrays.1.length }

def strcatChkModel : strcatChkSays.Model := fun c m out =>
  out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = strcatChkBytes m.arrays.1 m.arrays.2.1)

theorem strcatChk_fair : Says.Fair (.described strcatChkSays) strcatChkModel := by
  refine ⟨nofun, fun c m ok =>
    ⟨⟨⟨c.x 0, (), ⟨(), (strcatChkBytes m.arrays.1 m.arrays.2.1, ((), ())), (), (), (), ()⟩, []⟩, rfl, ⟨rfl, rfl⟩⟩,
      fun out h => ⟨trivial, trivial, ?_⟩⟩, ?_⟩
  · refine ⟨?_, ⟨trivial, trivial⟩⟩
    have eq : out.left.arrays.1 = strcatChkBytes m.arrays.1 m.arrays.2.1 := h.2.2
    show List.length (α := BitVec 8) out.left.arrays.1 = m.arrays.1.length
    rw [eq]
    have fit : (m.arrays.1.takeWhile (· != 0)).length + m.arrays.2.1.length ≤ m.arrays.1.length := ok.2.2.2
    simp only [strcatChkBytes, List.length_append, List.length_drop]
    exact Nat.add_sub_of_le fit
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1 = m'.arrays.1 := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have row1 : m.arrays.2.1 = m'.arrays.2.1 := sized.2.1
  have arg1 : c.x 1 = c'.x 1 := same.2.2.2 1 (by decide)
  constructor
  · funext out
    show (out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = strcatChkBytes m.arrays.1 m.arrays.2.1)) = (out.fresh = [] ∧ (out.result = c'.x 0 ∧ out.left.arrays.1 = strcatChkBytes m'.arrays.1 m'.arrays.2.1))
    rw [row0, arg0, row1]
  · show (c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 ∧ 0#8 ∈ m.arrays.1 ∧ (m.arrays.1.takeWhile (· != 0)).length + m.arrays.2.1.length ≤ m.arrays.1.length) = (c'.x 0 ≠ 0#64 ∧ c'.x 1 ≠ 0#64 ∧ 0#8 ∈ m'.arrays.1 ∧ (m'.arrays.1.takeWhile (· != 0)).length + m'.arrays.2.1.length ≤ m'.arrays.1.length)
    rw [row0, arg0, row1, arg1]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described strcatChkSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace StrcatchkWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

private theorem zeroByte {addr : BitVec 64} (h : ReadOK v (memory v) addr 1 0) :
    Access.ReadGrant v addr 1 ∧ StoreLoop.Words (memory v) addr 1 [0] := by
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩, ?_⟩
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  rw [BitVec.add_zero]
  exact h.bytes 0 (by decide)

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described strcatChkSays) strcatChkModel := by
  have writable : mapping.outputOK 0x100000000 1024 = true :=
    Platform.Linked.Mapping.output_of_pages (by decide +kernel)
  have budget : ByteBudget machine v 0x100000000#64 1024 :=
    Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := 0x5000#64)
      0x1000ba00#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
  have grant : Access.WriteGrant machine v 0x100000000#64 1 := by
    have h := (Access.WriteGrant.ofByteBudget budget).sub 0 1 (by decide)
    rwa [BitVec.add_zero] at h
  have h0 : ReadOK v (memory v) 0x100000000#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000000 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  have h1 : ReadOK v (memory v) 0x100000010#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000010 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ([0], ())), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, ?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · nofun
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h0, fun _ => grant⟩
    rfl
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h1, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has]
  · simp only [strcatChkSays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 3 := hj
    have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine .inr (.inl ?_) <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> unfold Versions.Apart <;> decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end StrcatchkWitness

/-- 256 is an example, not what the function needs. -/
theorem strcatChk_possible : Says.Possible 256 true (.described strcatChkSays) strcatChkModel :=
  StrcatchkWitness.possible

def strncpyChkBytes (count : Nat) (src : List (BitVec 8)) : List (BitVec 8) :=
  (src ++ List.replicate count 0).take count

/-- char *__strncpy_chk(char *d, const char *s, size_t n, size_t room)
LSB Core 5.0, __strncpy_chk. x3 is destination capacity. Require n ≤ room
to exclude termination. The successful copy follows strncpy.
C11 §7.24.2.4. x0 points to n writable bytes, x1 to bytes read through
the first zero or n bytes, whichever comes first. n is x2. No overlap.
Copy the nonzero prefix, pad with zeros through n bytes, and return the
original x0. With n nonzero source bytes there is no terminating zero.

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 48 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def strncpyChkSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .reg 2, .fill⟩, ⟨1, .reg 1, .upTo [(0, 0)] (some (.reg 2)), .read⟩],
    inputs := [⟨3, 0, 64, []⟩], answer := .bits 0 0 64,
    allowed := fun c _ => c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 ∧ (c.x 2).toNat ≤ (c.x 3).toNat }

def strncpyChkModel : strncpyChkSays.Model := fun c m out =>
  out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = strncpyChkBytes m.arrays.1.length m.arrays.2.1)

theorem strncpyChk_fair : Says.Fair (.described strncpyChkSays) strncpyChkModel := by
  refine ⟨nofun, fun c m _ =>
    ⟨⟨⟨c.x 0, (), ⟨(), (strncpyChkBytes m.arrays.1.length m.arrays.2.1, ((), ())), (), (), (), ()⟩, []⟩, rfl, ⟨rfl, rfl⟩⟩,
      fun out h => ⟨trivial, trivial, ?_⟩⟩, ?_⟩
  · refine ⟨?_, ⟨trivial, trivial⟩⟩
    have eq : out.left.arrays.1 = strncpyChkBytes m.arrays.1.length m.arrays.2.1 := h.2.2
    show List.length (α := BitVec 8) out.left.arrays.1 = m.arrays.1.length
    rw [eq]
    simp [strncpyChkBytes]
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1.length = m'.arrays.1.length := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have row1 : m.arrays.2.1 = m'.arrays.2.1 := sized.2.1
  have arg1 : c.x 1 = c'.x 1 := same.2.2.2 1 (by decide)
  have arg2 : c.x 2 = c'.x 2 := same.2.2.2 2 (by decide)
  have arg3 : c.x 3 = c'.x 3 := by
    have e : (c.x 3).extractLsb' 0 64 = (c'.x 3).extractLsb' 0 64 := same.1 ⟨3, 0, 64, []⟩ (by simp [strncpyChkSays])
    simpa using e
  constructor
  · funext out
    show (out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = strncpyChkBytes m.arrays.1.length m.arrays.2.1)) = (out.fresh = [] ∧ (out.result = c'.x 0 ∧ out.left.arrays.1 = strncpyChkBytes m'.arrays.1.length m'.arrays.2.1))
    rw [row0, arg0, row1]
  · show (c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 ∧ (c.x 2).toNat ≤ (c.x 3).toNat) = (c'.x 0 ≠ 0#64 ∧ c'.x 1 ≠ 0#64 ∧ (c'.x 2).toNat ≤ (c'.x 3).toNat)
    rw [arg0, arg1, arg2, arg3]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described strncpyChkSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace StrncpychkWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

private theorem zeroByte {addr : BitVec 64} (h : ReadOK v (memory v) addr 1 0) :
    Access.ReadGrant v addr 1 ∧ StoreLoop.Words (memory v) addr 1 [0] := by
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩, ?_⟩
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  rw [BitVec.add_zero]
  exact h.bytes 0 (by decide)

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described strncpyChkSays) strncpyChkModel := by
  have writable : mapping.outputOK 0x100000000 1024 = true :=
    Platform.Linked.Mapping.output_of_pages (by decide +kernel)
  have budget : ByteBudget machine v 0x100000000#64 1024 :=
    Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := 0x5000#64)
      0x1000ba00#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
  have grant : Access.WriteGrant machine v 0x100000000#64 1 := by
    have h := (Access.WriteGrant.ofByteBudget budget).sub 0 1 (by decide)
    rwa [BitVec.add_zero] at h
  have h1 : ReadOK v (memory v) 0x100000010#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000010 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ([0], ())), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, ?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · intro z hz
    simp only [strncpyChkSays, List.mem_cons, List.not_mem_nil, or_false] at hz
    cases hz <;> simp [RegBits.ok, Ranges.has]
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, (by rintro (h | h) <;> cases h), fun _ => grant⟩
    rfl
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h1, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has, Limit.of] <;> decide +kernel
  · simp only [strncpyChkSays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 3 := hj
    have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine .inr (.inl ?_) <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> unfold Versions.Apart <;> decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end StrncpychkWitness

/-- 256 is an example, not what the function needs. -/
theorem strncpyChk_possible : Says.Possible 256 true (.described strncpyChkSays) strncpyChkModel :=
  StrncpychkWitness.possible

/-- void *__memset_chk(void *d, int c, size_t n, size_t room)
LSB Core 5.0, __memset_chk and C11 §7.24.6.1 (memset). x0 gives n
writable bytes, w1 the value converted to unsigned char, x2 the count
and x3 the destination size. Require n ≤ room to exclude termination.
No old bytes needed. Fill all n with that byte and return the original x0.

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 0 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def memsetChkSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .reg 2, .fill⟩],
    inputs := [⟨1, 0, 32, []⟩, ⟨3, 0, 64, []⟩], answer := .bits 0 0 64,
    allowed := fun c _ => c.x 0 ≠ 0#64 ∧ (c.x 2).toNat ≤ (c.x 3).toNat }

def memsetChkModel : memsetChkSays.Model := fun c m out =>
  out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = List.replicate m.arrays.1.length (BitVec.setWidth 8 ((c.x 1).extractLsb' 0 32)))

theorem memsetChk_fair : Says.Fair (.described memsetChkSays) memsetChkModel := by
  refine ⟨nofun, fun c m _ =>
    ⟨⟨⟨c.x 0, (), ⟨(), (List.replicate m.arrays.1.length (BitVec.setWidth 8 ((c.x 1).extractLsb' 0 32)), ()), (), (), (), ()⟩, []⟩, rfl, ⟨rfl, rfl⟩⟩,
      fun out h => ⟨trivial, trivial, ?_⟩⟩, ?_⟩
  · refine ⟨?_, trivial⟩
    have eq : out.left.arrays.1 = List.replicate m.arrays.1.length (BitVec.setWidth 8 ((c.x 1).extractLsb' 0 32)) := h.2.2
    show List.length (α := BitVec 8) out.left.arrays.1 = m.arrays.1.length
    rw [eq]
    exact List.length_replicate
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1.length = m'.arrays.1.length := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have arg2 : c.x 2 = c'.x 2 := same.2.2.2 2 (by decide)
  have int1 : (c.x 1).extractLsb' 0 32 = (c'.x 1).extractLsb' 0 32 := same.1 ⟨1, 0, 32, []⟩ (by simp [memsetChkSays])
  have arg3 : c.x 3 = c'.x 3 := by
    have e : (c.x 3).extractLsb' 0 64 = (c'.x 3).extractLsb' 0 64 := same.1 ⟨3, 0, 64, []⟩ (by simp [memsetChkSays])
    simpa using e
  constructor
  · funext out
    show (out.fresh = [] ∧ (out.result = c.x 0 ∧ out.left.arrays.1 = List.replicate m.arrays.1.length (BitVec.setWidth 8 ((c.x 1).extractLsb' 0 32)))) = (out.fresh = [] ∧ (out.result = c'.x 0 ∧ out.left.arrays.1 = List.replicate m'.arrays.1.length (BitVec.setWidth 8 ((c'.x 1).extractLsb' 0 32))))
    rw [row0, arg0, int1]
  · show (c.x 0 ≠ 0#64 ∧ (c.x 2).toNat ≤ (c.x 3).toNat) = (c'.x 0 ≠ 0#64 ∧ (c'.x 2).toNat ≤ (c'.x 3).toNat)
    rw [arg0, arg2, arg3]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described memsetChkSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace MemsetchkWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described memsetChkSays) memsetChkModel := by
  have writable : mapping.outputOK 0x100000000 1024 = true :=
    Platform.Linked.Mapping.output_of_pages (by decide +kernel)
  have budget : ByteBudget machine v 0x100000000#64 1024 :=
    Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := 0x5000#64)
      0x1000ba00#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
  have grant : Access.WriteGrant machine v 0x100000000#64 1 := by
    have h := (Access.WriteGrant.ofByteBudget budget).sub 0 1 (by decide)
    rwa [BitVec.add_zero] at h
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ()), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · intro z hz
    simp only [memsetChkSays, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp [RegBits.ok, Ranges.has]
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, (by rintro (h | h) <;> cases h), fun _ => grant⟩
    rfl
  · simp only [memsetChkSays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    refine .inr (.inl ?_)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    unfold Versions.Apart
    decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end MemsetchkWitness

/-- 256 is an example, not what the function needs. -/
theorem memsetChk_possible : Says.Possible 256 true (.described memsetChkSays) memsetChkModel :=
  MemsetchkWitness.possible

def memchrAddress (base : BitVec 64) (xs : List (BitVec 8)) (ch : BitVec 32) : BitVec 64 :=
  match xs.findIdx? (· == ch.setWidth 8) with
  | none => 0
  | some i => base + BitVec.ofNat 64 i

/-- void *memchr(const void *s, int c, size_t n)
C11 §7.24.5.1. Return in x0 the first occurrence of w1 converted to
unsigned char in the n bytes at x0, or NULL. n is x2. Zero is ordinary
data. Require all n bytes readable even when a match comes earlier
(conservative caller condition). None is written.

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 0 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def memchrSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .reg 2, .read⟩],
    inputs := [⟨1, 0, 32, []⟩], answer := .bits 0 0 64,
    allowed := fun c _ => c.x 0 ≠ 0#64 }

def memchrModel : memchrSays.Model := fun c m out =>
  out.fresh = [] ∧ (out.result = memchrAddress (c.x 0) m.arrays.1 ((c.x 1).extractLsb' 0 32))

theorem memchr_fair : Says.Fair (.described memchrSays) memchrModel := by
  refine ⟨nofun, fun c m _ =>
    ⟨⟨⟨memchrAddress (c.x 0) m.arrays.1 ((c.x 1).extractLsb' 0 32), (), ⟨(), ((), ()), (), (), (), ()⟩, []⟩, rfl, rfl⟩,
      fun _ _ => ⟨trivial, trivial, ⟨trivial, trivial⟩⟩⟩, ?_⟩
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1 = m'.arrays.1 := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have int1 : (c.x 1).extractLsb' 0 32 = (c'.x 1).extractLsb' 0 32 := same.1 ⟨1, 0, 32, []⟩ (by simp [memchrSays])
  constructor
  · funext out
    show (out.fresh = [] ∧ (out.result = memchrAddress (c.x 0) m.arrays.1 ((c.x 1).extractLsb' 0 32))) = (out.fresh = [] ∧ (out.result = memchrAddress (c'.x 0) m'.arrays.1 ((c'.x 1).extractLsb' 0 32)))
    rw [row0, arg0, int1]
  · show (c.x 0 ≠ 0#64) = (c'.x 0 ≠ 0#64)
    rw [arg0]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described memchrSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace MemchrWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

private theorem zeroByte {addr : BitVec 64} (h : ReadOK v (memory v) addr 1 0) :
    Access.ReadGrant v addr 1 ∧ StoreLoop.Words (memory v) addr 1 [0] := by
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩, ?_⟩
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  rw [BitVec.add_zero]
  exact h.bytes 0 (by decide)

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described memchrSays) memchrModel := by
  have h0 : ReadOK v (memory v) 0x100000000#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000000 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ()), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · intro z hz
    simp only [memchrSays, List.mem_cons, List.not_mem_nil, or_false] at hz
    cases hz <;> simp [RegBits.ok, Ranges.has]
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h0, fun h => absurd rfl h⟩
    rfl
  · simp only [memchrSays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    refine .inr (.inl ?_)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    unfold Versions.Apart
    decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end MemchrWitness

/-- 256 is an example, not what the function needs. -/
theorem memchr_possible : Says.Possible 256 true (.described memchrSays) memchrModel :=
  MemchrWitness.possible

def strrchrAddress (base : BitVec 64) (xs : List (BitVec 8)) (ch : BitVec 32) : BitVec 64 :=
  match xs.reverse.findIdx? (· == ch.setWidth 8) with
  | none => 0
  | some i => base + BitVec.ofNat 64 (xs.length - 1 - i)

/-- char *strrchr(const char *s, int c)
C11 §§7.24.5.5,6.3.1.3. x0 leads to a string read through its first zero.
Return in x0 the last occurrence of w1 converted to char, counting that
zero, or NULL. Here plain char is unsigned (AArch64 GNU/Linux default),
so only the low byte matters.

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 0 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def strrchrSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩],
    inputs := [⟨1, 0, 32, []⟩], answer := .bits 0 0 64,
    allowed := fun c _ => c.x 0 ≠ 0#64 }

def strrchrModel : strrchrSays.Model := fun c m out =>
  out.fresh = [] ∧ (out.result = strrchrAddress (c.x 0) m.arrays.1 ((c.x 1).extractLsb' 0 32))

theorem strrchr_fair : Says.Fair (.described strrchrSays) strrchrModel := by
  refine ⟨nofun, fun c m _ =>
    ⟨⟨⟨strrchrAddress (c.x 0) m.arrays.1 ((c.x 1).extractLsb' 0 32), (), ⟨(), ((), ()), (), (), (), ()⟩, []⟩, rfl, rfl⟩,
      fun _ _ => ⟨trivial, trivial, ⟨trivial, trivial⟩⟩⟩, ?_⟩
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1 = m'.arrays.1 := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have int1 : (c.x 1).extractLsb' 0 32 = (c'.x 1).extractLsb' 0 32 := same.1 ⟨1, 0, 32, []⟩ (by simp [strrchrSays])
  constructor
  · funext out
    show (out.fresh = [] ∧ (out.result = strrchrAddress (c.x 0) m.arrays.1 ((c.x 1).extractLsb' 0 32))) = (out.fresh = [] ∧ (out.result = strrchrAddress (c'.x 0) m'.arrays.1 ((c'.x 1).extractLsb' 0 32)))
    rw [row0, arg0, int1]
  · show (c.x 0 ≠ 0#64) = (c'.x 0 ≠ 0#64)
    rw [arg0]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described strrchrSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace StrrchrWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

private theorem zeroByte {addr : BitVec 64} (h : ReadOK v (memory v) addr 1 0) :
    Access.ReadGrant v addr 1 ∧ StoreLoop.Words (memory v) addr 1 [0] := by
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩, ?_⟩
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  rw [BitVec.add_zero]
  exact h.bytes 0 (by decide)

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described strrchrSays) strrchrModel := by
  have h0 : ReadOK v (memory v) 0x100000000#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000000 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ()), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · intro z hz
    simp only [strrchrSays, List.mem_cons, List.not_mem_nil, or_false] at hz
    cases hz <;> simp [RegBits.ok, Ranges.has]
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h0, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has]
  · simp only [strrchrSays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    refine .inr (.inl ?_)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    unfold Versions.Apart
    decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end StrrchrWitness

/-- 256 is an example, not what the function needs. -/
theorem strrchr_possible : Says.Possible 256 true (.described strrchrSays) strrchrModel :=
  StrrchrWitness.possible

def strstrAddress (base : BitVec 64) (xs ys : List (BitVec 8)) : BitVec 64 :=
  let needle := ys.dropLast
  match (List.range xs.length).find? (fun i => (xs.drop i).take needle.length == needle) with
  | none => 0
  | some i => base + BitVec.ofNat 64 i

/-- char *strstr(const char *haystack, const char *needle)
C11 §7.24.5.7. x0 and x1 lead to strings through their first zeros.
Both arrays are only read. They may overlap (Works.ApartAll).
Return in x0 the start of the first match of x1 excluding its terminator,
NULL if absent, and the original x0 for an empty needle. Requiring the
whole haystack even then is a caller restriction.

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 2,192 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def strstrSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩, ⟨1, .reg 1, .upTo [(0, 0)] none, .read⟩],
    inputs := [], answer := .bits 0 0 64,
    allowed := fun c _ => c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 }

def strstrModel : strstrSays.Model := fun c m out =>
  out.fresh = [] ∧ (out.result = strstrAddress (c.x 0) m.arrays.1 m.arrays.2.1)

theorem strstr_fair : Says.Fair (.described strstrSays) strstrModel := by
  refine ⟨nofun, fun c m _ =>
    ⟨⟨⟨strstrAddress (c.x 0) m.arrays.1 m.arrays.2.1, (), ⟨(), ((), ((), ())), (), (), (), ()⟩, []⟩, rfl, rfl⟩,
      fun _ _ => ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩⟩⟩, ?_⟩
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1 = m'.arrays.1 := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have row1 : m.arrays.2.1 = m'.arrays.2.1 := sized.2.1
  have arg1 : c.x 1 = c'.x 1 := same.2.2.2 1 (by decide)
  constructor
  · funext out
    show (out.fresh = [] ∧ (out.result = strstrAddress (c.x 0) m.arrays.1 m.arrays.2.1)) = (out.fresh = [] ∧ (out.result = strstrAddress (c'.x 0) m'.arrays.1 m'.arrays.2.1))
    rw [row0, arg0, row1]
  · show (c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64) = (c'.x 0 ≠ 0#64 ∧ c'.x 1 ≠ 0#64)
    rw [arg0, arg1]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described strstrSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace StrstrWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

private theorem zeroByte {addr : BitVec 64} (h : ReadOK v (memory v) addr 1 0) :
    Access.ReadGrant v addr 1 ∧ StoreLoop.Words (memory v) addr 1 [0] := by
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩, ?_⟩
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  rw [BitVec.add_zero]
  exact h.bytes 0 (by decide)

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described strstrSays) strstrModel := by
  have h0 : ReadOK v (memory v) 0x100000000#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000000 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  have h1 : ReadOK v (memory v) 0x100000010#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000010 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ([0], ())), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, ?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · nofun
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h0, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has]
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h1, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has]
  · simp only [strstrSays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 3 := hj
    have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine .inr (.inl ?_) <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> unfold Versions.Apart <;> decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end StrstrWitness

/-- 256 is an example, not what the function needs. -/
theorem strstr_possible : Says.Possible 256 true (.described strstrSays) strstrModel :=
  StrstrWitness.possible

def strcspnCount (xs ys : List (BitVec 8)) : BitVec 64 :=
  BitVec.ofNat 64 (xs.takeWhile (fun x => !ys.contains x)).length

/-- size_t strcspn(const char *s, const char *reject)
C11 §7.24.5.3. x0 and x1 lead to strings through their first zeros.
Both arrays are only read. They may overlap (Works.ApartAll).
Return in x0 the length of the initial segment of s containing no
byte of reject. Its final zero also stops the count at the end of s.

NOT SAID. Locale, other threads, signals, first touch of a page, exact loads,
stack bound or a call that does not come back.
AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .quiet,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 296 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
C11 §§7.1.4,7.24.1 and the corresponding base function require valid non-null
pointers even at zero count. Validity beyond non-null there is a caller premise.
The library's own bytes including errno are left open (C11 §7.5p3, LibraryC).
No new allocation is returned. The frame and quiet call are library assumptions.
-/
def strcspnSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩, ⟨1, .reg 1, .upTo [(0, 0)] none, .read⟩],
    inputs := [], answer := .bits 0 0 64,
    allowed := fun c _ => c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 }

def strcspnModel : strcspnSays.Model := fun _ m out =>
  out.fresh = [] ∧ (out.result = strcspnCount m.arrays.1 m.arrays.2.1)

theorem strcspn_fair : Says.Fair (.described strcspnSays) strcspnModel := by
  refine ⟨nofun, fun _ m _ =>
    ⟨⟨⟨strcspnCount m.arrays.1 m.arrays.2.1, (), ⟨(), ((), ((), ())), (), (), (), ()⟩, []⟩, rfl, rfl⟩,
      fun _ _ => ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩⟩⟩, ?_⟩
  intro c c' m m' same _ _ sized _ _ _
  have row0 : m.arrays.1 = m'.arrays.1 := sized.1
  have arg0 : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
  have row1 : m.arrays.2.1 = m'.arrays.2.1 := sized.2.1
  have arg1 : c.x 1 = c'.x 1 := same.2.2.2 1 (by decide)
  constructor
  · funext out
    show (out.fresh = [] ∧ (out.result = strcspnCount m.arrays.1 m.arrays.2.1)) = (out.fresh = [] ∧ (out.result = strcspnCount m'.arrays.1 m'.arrays.2.1))
    rw [row0, row1]
  · show (c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64) = (c'.x 0 ≠ 0#64 ∧ c'.x 1 ≠ 0#64)
    rw [arg0, arg1]

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := false }
      { entry := .at_ 4, calls := [0], room := 256, outside := .quiet,
        says := .described strcspnSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace StrcspnWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x1000#64 4, comes := fun _ _ _ _ => False }

private theorem zeroByte {addr : BitVec 64} (h : ReadOK v (memory v) addr 1 0) :
    Access.ReadGrant v addr 1 ∧ StoreLoop.Words (memory v) addr 1 [0] := by
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩, ?_⟩
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  rw [BitVec.add_zero]
  exact h.bytes 0 (by decide)

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described strcspnSays) strcspnModel := by
  have h0 : ReadOK v (memory v) 0x100000000#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000000 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  have h1 : ReadOK v (memory v) 0x100000010#64 1 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000010 1 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), ([0], ([0], ())), (), (), (), (), ()⟩,
    ⟨trivial, ⟨?_, ?_, trivial⟩, trivial, trivial, trivial, ?_⟩, ?_, ?_⟩
  · nofun
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h0, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has]
  · refine ⟨?_, by decide +kernel, Nat.mod_one _, fun _ => zeroByte h1, fun h => absurd rfl h⟩
    refine ⟨[], some 0, rfl, nofun, ?_⟩
    simp [Ranges.has]
  · simp only [strcspnSays, seen] <;> decide +kernel
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩]
    intro i j hi hj lt
    have bound : j < 3 := hj
    have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine .inr (.inl ?_) <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> unfold Versions.Apart <;> decide +kernel
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩, ⟨false, 0x100000000#64, 1⟩, ⟨false, 0x100000010#64, 1⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end StrcspnWitness

/-- 256 is an example, not what the function needs. -/
theorem strcspn_possible : Says.Possible 256 true (.described strcspnSays) strcspnModel :=
  StrcspnWitness.possible
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
