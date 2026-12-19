/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Runtime.Defs.Premise

/-!
# A joint witness for the called heap premise

A finite execution with two decoded BLs, one allocation and one free. A private
byte records ownership of the fresh block. An independent argument stays live.
This exercises the generic contract, without asserting a specific deployment.
-/
@[expose] public section
namespace CertiFFI.Card.Runtime.CalledWitness
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Std.Cycle.Call
open CertiFFI.Card.Rules.Release.Export.CallRule
set_option autoImplicit false

def arg : VA × Nat := (512, 72)
def obj : VA × Nat := (256, 40)
def before : Heap := ⟨[arg]⟩
def during : Heap := ⟨[obj, arg]⟩

def model : HeapModel where
  Rep v h := h = if v.mem 16 = some 1 then during else before
  region _ a := InBlock obj a ∨ InBlock arg a
  private_ v a := a = 16 ∨ (v.mem 16 ≠ some 1 ∧ InBlock obj a)

def layout : Layout := ⟨fun a => 8192 ≤ a.toNat ∧ a.toNat < 16384,
  fun a => 64 ≤ a.toNat ∧ a.toNat < 144, fun _ => False⟩
def kw (_ : VA) : Prop := False

inductive St where
  | start | callA | enterA | retA | callF | enterF | retF
open St

inductive Step : St → St → Prop where
  | setup : Step start callA
  | blA : Step callA enterA
  | alloc : Step enterA retA
  | prepare : Step retA callF
  | blF : Step callF enterF
  | free : Step enterF retF

def mem (live : Bool) (a : VA) : Option (BitVec 8) :=
  if a = 16 then some (if live then 1 else 0)
  else if a = 64 ∨ a = 128 then some 2
  else if a = 67 ∨ a = 131 then some 0x94
  else if a = 260 then some 40 else some 0

def view (pc x lr : VA) (live : Bool) : CallViewW where
  pc := pc
  sp := 16384
  gpr := fun i => if i.val = 0 then x else if i.val = 30 then lr else 0
  vlow := fun _ => 0
  fpcr := 0
  dit := 0
  ssbs := 0
  tpidr := 0
  mem := mem live
  readable := fun _ => true
  writable := fun _ => true
  exec := fun _ => true

def proj : St → CallViewW
  | start => view 60 512 0 false
  | callA => view 64 40 0 false
  | enterA => view 72 40 68 false
  | retA => view 68 256 68 true
  | callF => view 128 256 68 true
  | enterF => view 136 256 132 true
  | retF => view 132 256 132 false

def reach (s : St) : Prop := ∃ n, RunS Step n start s
def terminal (_ : St) : Prop := False
def content (s : St) := (proj s).mem
def resv (v : CallViewW) (n : Nat) : Prop := 8192 + n ≤ v.sp.toNat ∧ v.sp.toNat ≤ 16384
def entries (s : St) (bs : List (VA × Nat)) : Prop := s = start ∧ bs = [arg]

abbrev allocC := AllocSmall model 40 8192
abbrev freeC := FreeSmallCtor model 8192

/-- All guards hold together with a positive first return and no terminal escape. -/
def Fires (s u t : St) (pc : VA) (C : CallContractW Heap) (h : Heap) : Prop :=
  reach s ∧ blTarget (proj s).toCallView = some pc ∧ Step s u ∧ (proj u).sp = (proj s).sp ∧
  CallEntryW proj resv pc C u ((proj s).pc + 4) h ∧ (proj s).pc + 4 ≠ pc ∧
  RunUntil Step (CallStopW proj terminal u ((proj s).pc + 4)) 1 u t ∧
  ¬ terminal t ∧ ReturnedW proj u t ((proj s).pc + 4)

end CertiFFI.Card.Runtime.CalledWitness
end
