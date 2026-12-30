/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Tests.JointClaim.CopyUnchecked.Paths
import CertiFFI.Card.Tests.JointClaim.CopyUnchecked.Code
/-! A WRONG PROGRAM: `char *copy_text(const char *s) { size_t n = strlen(s) + 1; char *p = malloc(n); memcpy(p, s, n); return p; }`. Nobody looks whether malloc gave NULL (unchecked.c).
The honest statement of CopyText can't be proved for it, and this file shows where a proof stops: after NULL from malloc the function comes to its call of memcpy with NULL in x0 (`comes_with_null`), and there `Works` asks for what memcpy asks of its caller. That is false (`refused`).
It is no proof that the whole statement is false: for that, one must also show a call in which malloc is reached. -/
noncomputable section
namespace CertiFFI.Card.Tests.CopyUnchecked
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open Steps.copy_text
set_option autoImplicit false
set_option maxRecDepth 16000

def strlen : Assumption := { entry := .at_ 0x100001b0, room := 4608, calls := [0x10000150], says := .library .strlen }
def malloc : Assumption := { entry := .at_ 0x10000200, room := 4608, calls := [0x1000015c], outside := .system (.gives (.reg 0)), says := .library .malloc }
def memcpy : Assumption := { entry := .at_ 0x100001e0, room := 4608, calls := [0x1000016c], says := .library .memcpy }
/-- As in CopyText, with the addresses of this program. -/
abbrev header : Header :=
  { code := fun _ => code, arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩], assumed := [strlen, malloc, memcpy], free18 := true, kept := 18, answer := .bits 0 0 64 }
/-- The header is right: the claim can be written for this program. -/
theorem header_sound : header.sound 4640 = true := by decide +kernel

/-- From the return of malloc to the call of memcpy: x0 stays as it is. No instruction looks at it. -/
theorem same_x0 (w : StateSnap) : (path2.out image w).g[0] = w.g[0] := by
  change (((w.g.setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 19 _)[0] = w.g[0]
  simp

/-- After NULL from malloc, three instructions later, our function stands at its `bl memcpy` with NULL in x0. -/
theorem comes_with_null {plan : AccessPlan} {E : Env} (l : Steps.copy_text.Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) {s u : State} {w : StateSnap}
    (here : At E (site image 8) u) (snap : atSnap s w u) (null : w.g[0] = 0#64) :
    ∃ v, Run E 3 u v ∧ At E (site image 11) v ∧ v.regs.gpr[0] = 0#64 := by
  obtain ⟨v, r, at_, now, _⟩ := path2.body l good det s (fun _ => True) w u here snap
  refine ⟨v, r, at_, ?_⟩
  rw [now.2.1]
  exact (same_x0 w).trans null

/-- What `Works` asks at this call is false: memcpy may not be called with NULL, whatever the size, the text and the library's memory. -/
theorem refused {own : Own} {h : History} {E : Env} {v : State} (null : v.regs.gpr[0] = 0#64) : ¬ (memcpy.contract () header.caller 0 own h).Owes memcpy.room E v :=
  fun owes => owes.1.1.2.some null
end CertiFFI.Card.Tests.CopyUnchecked
end
