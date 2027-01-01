/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! A description of `close`, with the proof that its model is `Fair` and that some call meets it. It was read against POSIX and Linux's manual, and tried on 1,200 different real calls of glibc 2.39 for AArch64, each made twice. Nobody has read the machine code of glibc for this.
A theorem that uses it is CONDITIONAL: nothing here says that a real library keeps it. `check` calls it reviewed only with the model of this file. -/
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

/-- int close(int fd)
POSIX.1-2017 close(), RETURN VALUE and ERRORS, and Linux close(2).
Only w0 (low 32 bits of x0) specifies fd. Return 0 in w0 with errno
open, or -1 with a positive errno (POSIX §2.3 Error Numbers). The model
uses the library's readable and writable four-byte errno (Joint.ErrnoGiven).
No new block, no caller memory written apart from lent stack. A file
mapping survives closing the descriptor (POSIX mmap(), Linux mmap(2)).
THREE CONDITIONS THAT NO FIELD SAYS. The call must come back. It doesn't if it waits
for ever (a socket with SO_LINGER, Linux socket(7); a network file system, nfs(5), hard mounts),
if the thread is cancelled in it, or if a signal ends or stops the program. close itself can cause
one: SIGHUP to the controlling process at the last close of the master side of a pseudo-terminal (POSIX).
No asynchronous read or other transfer on this descriptor still writes into memory that the statement
names: POSIX lets an operation that isn't cancelled complete as if close had not yet occurred.
Ordinary descriptors with no side effects into program memory and
no interference with the return or error by tracers or system call filters.

NOT SAID. Which descriptor numbers are open afterwards. On EINTR POSIX.1-2017
leaves this unspecified, Linux closes the descriptor (close(2), NOTES).
No model of pending writes, locks, reuse, cancellation, other threads,
locale, other signals or first touch of a page. How long the call takes.
0 or -1 says nothing about whether data reached the file (EIO).

AAPCS64 §§6.1,6.8,6.9 (LP64) gives the register order, with 64-bit pointers and sizes,
32-bit int in w registers and the answer in x0 or w0. Assume outside := .system .none,
keeps := [].
`room` is the author's number, and the assumption is false if it is too small. SEEN on glibc 2.39,
no bound: 32 bytes; 944 at the first call, if the program binds it lazily through the loader.
256, used below in `possible`, is an example.
-/
def closeSays : Described :=
  { library := true, errno := true, arrays := [],
    inputs := [⟨0, 0, 32, []⟩], answer := .bits 0 0 32,
    allowed := fun _ _ => True }

def closeModel : closeSays.Model := fun _ _ out =>
  out.fresh = [] ∧ (out.result = 0#32 ∨ (out.result = -1#32 ∧ 0 < BitVec.toInt (n := 32) out.left.errno))

theorem close_fair : Says.Fair (.described closeSays) closeModel := by
  refine ⟨nofun, fun _ _ _ =>
    ⟨⟨⟨0#32, (), ⟨(), (), (), 0#32, (), ()⟩, []⟩, rfl, Or.inl rfl⟩,
      fun _ _ => ⟨trivial, trivial, trivial⟩⟩, ?_⟩
  exact fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-- Structural check for this single assumption in an illustrative header. -/
example (code : BitVec 64 → Code) :
    Assumption.sound { code, kept := 18, answer := .void, errno := true }
      { entry := .at_ 4, calls := [0], room := 256, outside := .system .none,
        says := .described closeSays } = true := by rfl

/- One mapped page of zeros as in docs/by-hand/examples/read_code.
The 256 bytes below SP are for this witness only. -/
namespace CloseWitness
private def page (_ : Nat) := 0#8
private def sites : List Nat := [0x1000ba00]
private def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
private abbrev machine := Platform.Linked.outputEnv page sites 0x5000#64 0x100000000 1024
private abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0xffffffff).setIfInBounds 1 0).setIfInBounds 2 1).setIfInBounds 3 1, 0x100000400, false, 0#2⟩
private noncomputable abbrev v : State := @Platform.Linked.state args mapping 0x1000ba00#64
private def own : Own :=
  { bytes := fun _ => Claim.bytes 0x100000000#64 4, errno := 0x100000000#64,
    given := fun _ _ _ => False, whole := Claim.bytes 0x100000000#64 4, comes := fun _ _ _ _ => False }

/-- 256 is an example, not what the function needs. -/
theorem possible : Says.Possible 256 true (.described closeSays) closeModel := by
  have writable : mapping.outputOK 0x100000000 1024 = true :=
    Platform.Linked.Mapping.output_of_pages (by decide +kernel)
  have budget : ByteBudget machine v 0x100000000#64 1024 :=
    Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := 0x5000#64)
      0x1000ba00#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
  have grant : Access.WriteGrant machine v 0x100000000#64 4 := by
    have h := (Access.WriteGrant.ofByteBudget budget).sub 0 4 (by decide)
    rwa [BitVec.add_zero] at h
  have h0 : ReadOK v (memory v) 0x100000000#64 4 0 :=
    Platform.Linked.readElement (d := args) mapping 0x1000ba00#64 0x100000000 4 0 rfl
      (by decide +kernel) (by decide +kernel)
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun,
    ⟨(), (), (), 0#32, (), (), ()⟩,
    ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    simp only [closeSays, List.mem_cons, List.not_mem_nil, or_false] at hz
    cases hz <;> simp [RegBits.ok, Ranges.has]
  · exact ⟨by decide, by decide, by decide, fun i hi => ⟨i, hi, rfl⟩,
      ⟨⟨h0.low, h0.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h0.bytes j hj⟩⟩, grant, h0.bytes⟩
  · trivial
  · change ApartAll [] [⟨true, 0x100000300#64, 256⟩]
    intro i j hi hj lt
    have bound : j < 1 := hj
    omega
  · intro _
    change ∀ z ∈ ([⟨true, 0x100000300#64, 256⟩] : List Memory.Area), ∀ q, Claim.bytes z.start z.size q → ¬ own.bytes [] q
    intro z hz q ⟨j, hj, e⟩ ⟨i, hi, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
end CloseWitness

/-- 256 is an example, not what the function needs. -/
theorem close_possible : Says.Possible 256 true (.described closeSays) closeModel :=
  CloseWitness.possible
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
