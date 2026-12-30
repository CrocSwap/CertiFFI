/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Works
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformConstants

/-! Concrete machine for the example. Two writable pages start at 2^32. The first 112 bytes contain the list, nodes and errno. The stack occupies the next 4624 bytes. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety.Versions
open Fields
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Tests.Forget CertiFFI.Card.Tests.Forget.Steps.forget
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open OSWitness.Machine
namespace Example
abbrev home := 0x5000#64
abbrev base := 0x100000000#64
abbrev a := 0x100000010#64
abbrev b := 0x100000028#64
abbrev c := 0x100000040#64
abbrev err := 0x100000060#64
abbrev top := 0x100001280#64
def cells : List (BitVec 64) := [a,c,0,b,7,a,c,8,b,0,8]
def page (i : Nat) : BitVec 8 :=
  if 0x400af0 ≤ i ∧ i < 0x400b64 then
    (Steps.forget.listing.words ((i-0x400af0)/4)).extractLsb' (8*(i%4)) 8
  else if 0x100000000 ≤ i ∧ i < 0x100000058 then
    (cells[(i-0x100000000)/8]?.getD 0).extractLsb' (8*(i%8)) 8
  else 0
def sites := (List.range 29).map (0x400af0 + 4 * ·) ++ [0x407590]
def mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000,0x100001]
abbrev machine := Platform.Linked.outputEnv page sites home 0x100000000 4736
abbrev input : SynCore.Input :=
  ⟨page,(((Vector.replicate 31 0).setIfInBounds 0 base).setIfInBounds 1 8).setIfInBounds 30 home,top,false,0#2⟩
abbrev s0 := @Platform.Linked.state input mapping 0x400af0#64

theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 0x100000000 4736 = true :=
  Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 0x100000000 ∨ 0x100000000 + 4736 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using ok
theorem codeHere : ∀ i < Steps.forget.listing.count, machine.code (site image i) (Steps.forget.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := site image) (words := Steps.forget.listing.words)
    (count := 29) (ret := home) (by decide +kernel)
theorem freeHere : machine.code target 0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => target) (words := fun _ => 0#32)
    (count := 1) (ret := home) (by decide +kernel) 0 (by decide)
theorem here : At machine (site image 0) s0 :=
  Platform.Linked.initialAt (d := input) (i := 0x400af0) rfl checked (by decide +kernel)
theorem onlyThese : OnlyThese Steps.forget.accessPlan [CertiFFI.Card.Tests.Forget.code] := by
  intro p x eq
  unfold Steps.forget.accessPlan at eq
  rw [Layout.plan.eq_2] at eq
  dsimp only at eq
  split at eq
  · rename_i h
    exact ⟨_,List.mem_cons_self ..,_,h.1,h.2⟩
  · contradiction

theorem budget : ByteBudget machine s0 base 4736 :=
  Platform.Linked.byteBudget (d := input) (bytes := page) (sites := sites) (ret := home) 0x400af0#64
    writable 0x100000000 4736 (by decide) (by decide) (by decide +kernel) rfl
theorem stack : StackGiven 4624 machine s0 :=
  ⟨budget.slice 7 4624 (by decide),show 4624 ≤ top.toNat by decide,
    show top.toNat ≤ 2^55 by decide,show top.toNat % 16 = 0 by decide⟩
theorem allRead : ReadOK s0 (memory s0) base 88 (Versions.pack (fun j => page (0x100000000 + j)) 88) :=
  Platform.Linked.readElement (d := input) mapping 0x400af0#64 0x100000000 88 _ rfl
    (Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel))
    fun j => (Versions.pack_byte (fun j => page (0x100000000 + j)) j.isLt).symm
theorem byte (j : Nat) (h : j < 88) : memory s0 (base + BitVec.ofNat 64 j) = some (page (0x100000000 + j)) :=
  (allRead.bytes j h).trans (congrArg some (Versions.pack_byte _ h))
theorem grant : Access.ReadGrant s0 base 88 :=
  ⟨⟨allRead.low,allRead.normal⟩,fun j h => by
    show (memory s0 _).isSome
    rw [byte j h]; rfl⟩
theorem writeGrant : Access.WriteGrant machine s0 base 4736 := Access.WriteGrant.ofByteBudget budget
theorem view (off : Nat) (d : BitVec 64) (fit : off + 8 ≤ 88)
    (eq : ∀ j : Fin 8, page (0x100000000 + (off + j.val)) = d.extractLsb' (8 * j.val) 8) :
    wordView (memory s0) (base + BitVec.ofNat 64 off) 8 d := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, byte _ (by omega)]
  exact congrArg some (eq ⟨j,hj⟩)

theorem x0 : ends.base s0 = base := by
  change arg 64 s0 0 = base
  rw [arg_64 s0 0 (by decide)]
  decide +kernel
theorem x1 : key s0 = 8 := by
  change arg 64 s0 1 = 8
  rw [arg_64 s0 1 (by decide)]
  decide +kernel

theorem firstPtr : ptr s0 0 = a := by
  have e : ends.base s0 ≠ 0 := by rw [x0]; decide
  have h : ptr s0 0 = number (memory s0) (ends.base s0 + 0#64) 8 := ite_eq_right e
  rw [h,x0]
  exact number_of_view (view 0 a (by decide) (by decide +kernel))

theorem stepPtr {i : Nat} {p q : BitVec 64} (old : ptr s0 i = p) (ne : p ≠ 0)
    (v : wordView (memory s0) (p + 8#64) 8 q) : ptr s0 (i+1) = q := by
  have e : ptr s0 i ≠ 0 := old ▸ ne
  have h : ptr s0 (i+1) = number (memory s0) (ptr s0 i + 8#64) 8 := ite_eq_right e
  rw [h,old]
  exact number_of_view v

theorem middlePtr : ptr s0 1 = b := stepPtr firstPtr (by decide) (view 24 b (by decide) (by decide +kernel))
theorem lastPtr : ptr s0 2 = c := stepPtr middlePtr (by decide) (view 48 c (by decide) (by decide +kernel))
theorem nullPtr : ptr s0 3 = 0 := stepPtr lastPtr (by decide) (view 72 0 (by decide) (by decide +kernel))
