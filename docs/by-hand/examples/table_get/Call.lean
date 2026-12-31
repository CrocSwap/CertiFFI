/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.table_get.Proof
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.CompareValue
import CertiFFI.Card.Entry.CallSafety.KnownCall
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput

noncomputable section
namespace OpenDoor.table_get
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
namespace Example
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def stored0 : BitVec (24 * 8) := 0x10000001800000000000000000000000000000002#(24 * 8)
def stored1 : BitVec (24 * 8) := 0x3200000000000000050000000100000030#(24 * 8)
def stored2 : BitVec (24 * 8) := 0x5a00000000000000090000000000000000#(24 * 8)
def page (i : Nat) : BitVec 8 :=
  if 268437552 ≤ i ∧ i < 268437616 then wordByte [0xaa0003e4, 0xaa0203e0, 0xf9400082, 0x9ac20823, 0x9b028463, 0x8b030c83, 0xf9400463, 0xb5000083, 0x14000007, 0xf9400063, 0xb40000a3, 0xf9400464, 0xeb01009f, 0x54ffff81, 0xf9400860, 0xd65f03c0] (i - 268437552) else
  if 4294967296 ≤ i ∧ i < 4294967320 then stored0.extractLsb' (8 * (i - 4294967296)) 8 else
  if 4294967320 ≤ i ∧ i < 4294967344 then stored1.extractLsb' (8 * (i - 4294967320)) 8 else
  if 4294967344 ≤ i ∧ i < 4294967368 then stored2.extractLsb' (8 * (i - 4294967344)) 8 else
  0
def sites : List Nat := [268437552, 268437556, 268437560, 268437564, 268437568, 268437572, 268437576, 268437580, 268437584, 268437588, 268437592, 268437596, 268437600, 268437604, 268437608, 268437612]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 9).setIfInBounds 2 77).setIfInBounds 30 stopPC, 0x100000000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 268437552#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 72
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputOK 4294967296 72) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 4294967296 72 = true := (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 4294967296 ≤ a) (high : a + n ≤ 4294967296 + 72) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 72 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.table_get.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 268437552 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 268437552) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 9).setIfInBounds 2 77).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem view {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 268437552#64 a n x rfl ok eq

theorem readWhole0 : ReadOK start (memory start) 4294967296#64 24 stored0 :=
  view (a := 4294967296) (inside (by decide) (by decide)) (by decide +kernel)
theorem grant0 : Access.ReadGrant start 4294967296#64 24 :=
  ⟨⟨readWhole0.low,readWhole0.normal⟩,fun j hj => Option.isSome_iff_exists.mpr ⟨_,readWhole0.bytes j hj⟩⟩
theorem w00 : Versions.wordView (memory start) (4294967296#64 + BitVec.ofNat 64 0) 8 2#64 :=
  (view (a := 4294967296) (n := 8) (x := 2#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem w01 : Versions.wordView (memory start) (4294967296#64 + BitVec.ofNat 64 8) 8 0#64 :=
  (view (a := 4294967304) (n := 8) (x := 0#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem w02 : Versions.wordView (memory start) (4294967296#64 + BitVec.ofNat 64 16) 8 4294967320#64 :=
  (view (a := 4294967312) (n := 8) (x := 4294967320#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem readWhole1 : ReadOK start (memory start) 4294967320#64 24 stored1 :=
  view (a := 4294967320) (inside (by decide) (by decide)) (by decide +kernel)
theorem grant1 : Access.ReadGrant start 4294967320#64 24 :=
  ⟨⟨readWhole1.low,readWhole1.normal⟩,fun j hj => Option.isSome_iff_exists.mpr ⟨_,readWhole1.bytes j hj⟩⟩
theorem w10 : Versions.wordView (memory start) (4294967320#64 + BitVec.ofNat 64 0) 8 4294967344#64 :=
  (view (a := 4294967320) (n := 8) (x := 4294967344#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem w11 : Versions.wordView (memory start) (4294967320#64 + BitVec.ofNat 64 8) 8 5#64 :=
  (view (a := 4294967328) (n := 8) (x := 5#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem w12 : Versions.wordView (memory start) (4294967320#64 + BitVec.ofNat 64 16) 8 50#64 :=
  (view (a := 4294967336) (n := 8) (x := 50#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem readWhole2 : ReadOK start (memory start) 4294967344#64 24 stored2 :=
  view (a := 4294967344) (inside (by decide) (by decide)) (by decide +kernel)
theorem grant2 : Access.ReadGrant start 4294967344#64 24 :=
  ⟨⟨readWhole2.low,readWhole2.normal⟩,fun j hj => Option.isSome_iff_exists.mpr ⟨_,readWhole2.bytes j hj⟩⟩
theorem w20 : Versions.wordView (memory start) (4294967344#64 + BitVec.ofNat 64 0) 8 0#64 :=
  (view (a := 4294967344) (n := 8) (x := 0#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem w21 : Versions.wordView (memory start) (4294967344#64 + BitVec.ofNat 64 8) 8 9#64 :=
  (view (a := 4294967352) (n := 8) (x := 9#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem w22 : Versions.wordView (memory start) (4294967344#64 + BitVec.ofNat 64 16) 8 90#64 :=
  (view (a := 4294967360) (n := 8) (x := 90#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes

def ad : Table := ([4294967296#64],[4294967320#64,4294967344#64],())
def slot (i : Option Nat) : RecordContent T := ⟨(),(⟨i,0⟩,())⟩
def tab : NodeContent K := ⟨(),(),[slot none,slot (some 0)]⟩
def node (i : Option Nat) (k v : W) : Row := ⟨(#v[k],#v[v],()),(⟨i,0⟩,()),()⟩
def c : ShapeContents D :=
  ⟨(⟨some 0,0⟩,()),([tab],[node (some 1) 5 50,node none 9 90],())⟩

theorem node0 : NodeHolds D.kinds (memory start) ad K 4294967296#64 tab := by
  refine ⟨trivial,trivial,⟨by decide,w00⟩,?_⟩
  intro j hj
  change j < 2 at hj
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl|rfl
  · exact ⟨trivial,⟨0#64,rfl,w01⟩,trivial⟩
  · exact ⟨trivial,⟨4294967320#64,show LinkVal.encode? D.kinds ad 1 0 0 ⟨some 0,0⟩ = some 4294967320#64 by decide +kernel,w02⟩,trivial⟩

theorem node1 : NodeHolds D.kinds (memory start) ad Entry 4294967320#64 (node (some 1) 5 50) := by
  refine ⟨⟨?_,?_,trivial⟩,⟨⟨4294967344#64,rfl,w10⟩,trivial⟩,trivial⟩
  all_goals intro i hi; change i < 1 at hi; obtain rfl : i = 0 := by omega
  · exact w11
  · exact w12

theorem node2 : NodeHolds D.kinds (memory start) ad Entry 4294967344#64 (node none 9 90) := by
  refine ⟨⟨?_,?_,trivial⟩,⟨⟨0#64,rfl,w20⟩,trivial⟩,trivial⟩
  all_goals intro i hi; change i < 1 at hi; obtain rfl : i = 0 := by omega
  · exact w21
  · exact w22

theorem reachable : c.Reachable := by
  have h0 : Reaches c 0 0 := .first (.inl ⟨rfl,rfl⟩)
  have h1 : Reaches c 1 0 := .step h0 ⟨by decide,.inr
    ⟨slot (some 0),List.mem_cons_of_mem _ List.mem_cons_self,.inl ⟨rfl,rfl⟩⟩⟩
  have h2 : Reaches c 1 1 := .step h1 ⟨by decide,.inl (.inl ⟨rfl,rfl⟩)⟩
  intro j i hi
  match j with
  | 0 =>
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact h0
  | 1 =>
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact h1
    · exact h2
  | _+2 => change i < 0 at hi; omega

theorem given : ShapeGivenAt D start c ad := by
  refine ⟨⟨rfl,?_,?_,rfl,?_,?_,trivial⟩,⟨?_,?_,trivial⟩,⟨?_,?_,trivial⟩,
    reachable,⟨⟨4294967296#64,rfl,rfl⟩,trivial⟩⟩
  · change List.Nodup [4294967296#64]; decide
  · intro i hi hn
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact ⟨show 4294967296#64 ≠ 0 by decide,show 4294967296+24 ≤ 2^55 by decide,
      show 4294967296%8 = 0 by decide,node0⟩
  · change List.Nodup [4294967320#64,4294967344#64]
    decide
  · intro i hi hn
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact ⟨show 4294967320#64 ≠ 0 by decide,show 4294967320+24 ≤ 2^55 by decide,
        show 4294967320%8 = 0 by decide,node1⟩
    · exact ⟨show 4294967344#64 ≠ 0 by decide,show 4294967344+24 ≤ 2^55 by decide,
        show 4294967344%8 = 0 by decide,node2⟩
  · intro i hi hn
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact grant0
  · intro i hi hn
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact grant1
    · exact grant2
  · intro t ht
    change t ∈ [tab] at ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨trivial,.inr ⟨(1,2^64-1),List.mem_cons_self,by decide,by decide⟩,fun _ _ => trivial⟩
  · intro x _
    exact ⟨⟨fun _ _ => .inl rfl,fun _ _ => .inl rfl,trivial⟩,trivial⟩

theorem apart : ApartAll [] (shapeAreas D c ad) := by
  intro i j hi hj lt
  change j < 3 at hj
  have pair : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact .inl ⟨rfl,rfl⟩

theorem forward : allowed c := by
  refine ⟨by change some 0 ≠ (none : Option Nat); decide,?_⟩
  intro i hi j h
  change i < 2 at hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · change some 1 = some j at h
    cases h
    decide
  · change none = some j at h
    contradiction

theorem argsOK : ∀ w ∈ inputs, w.ok start.regs.gpr := by
  intro w h
  simp [inputs] at h
  rcases h with rfl|rfl <;> exact .inl rfl
theorem model : search start c = (90,18) := by
  unfold search
  rw [registers]
  decide +kernel

theorem one_call : ∃ t g V, Run machine 18 start t ∧ t.regs._PC = machine.ret ∧
    atState start g start.regs.SP_EL0 none V t ∧ reg 64 g 0 = 90#64 := by
  obtain ⟨t,go,_,stop,g,V,last,_,res,_⟩ := table_get accessPlan machine start loaded safe
    (Platform.Linked.det checked) entered argsOK () trivial c ad given forward apart stopLow link
  change Run machine (search start c).2 start t at go
  change reg 64 g 0 = (search start c).1 at res
  rw [model] at go res
  exact ⟨t,g,V,go,stop,last,res⟩
end Example
end OpenDoor.table_get
end
