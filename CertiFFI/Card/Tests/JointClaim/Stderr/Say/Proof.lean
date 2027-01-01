/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Stderr.Say.Code
import CertiFFI.Card.Tests.JointClaim.Stderr.Say.Paths
import CertiFFI.Card.Entry.CallSafety.StartFacts
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
import CertiFFI.Card.Entry.CallSafety.JointSystemRules
import CertiFFI.Card.Entry.CallSafety.JointHeapTail
import CertiFFI.Card.Entry.CallSafety.JointClaimExitMoved
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedPrint
noncomputable section
namespace CertiFFI.Card.Tests.Stderr.Say
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
open Steps.say

abbrev cell (p : Place) (n : Nat) : Memory.Block := ⟨p,n,n,[⟨0,n,1,[]⟩],.read,false,false⟩
abbrev slot (d : Nat) := cell (.start d) 8
abbrev object (d n : Nat) := cell (.stored (.start d) 0) n

/-- The stream itself is library memory. The named stderr variable is
outside that memory. This assumes the reviewed stream conditions and a
return from __fprintf_chk within the stated stack allowance. -/
def fmt : List (BitVec 8) := [98,97,100,32,110,117,109,98,101,114,32,37,100,10]
abbrev text : Constant := ⟨0x958, fmt ++ [0]⟩
abbrev room : Nat := 16384
abbrev printCall : Assumption :=
  {entry := .at_ 0x760, calls := [], jumps := [0x88c], room, outside := .system .none,
   says := .described (Library.C.fprintfChkSays fmt)}
abbrev header : Header :=
  {code, blocks := [slot 0x1f760, object 0x1f760 8], data := [text],
   inputs := [⟨0,0,32,[]⟩], free18 := true, kept := 18, answer := .bits 0 0 32,
   assumed := [printCall], listed := [0]}
def models : Models header.assumed := (Library.C.fprintfChkModel fmt, ())
def allowed (_ : header.Seen) (_ : header.Held) : Prop := True
def address (m : header.Held) : BitVec 64 := m.blocks.1.1[0]
def stream (m : header.Held) : BitVec 64 := m.blocks.2.1.1[0]
abbrev desc := Library.C.fprintfChkSays fmt
def supplied : Held desc.blocks desc.arrays desc.vars desc.errno desc.coded :=
  ⟨(), (text.bytes, ()), (), (), (), (), ()⟩
def answer (r : BitVec 32) : End header := .returns ⟨r, (), ⟨((), (), ()), (), (), (), (), ()⟩, []⟩
def request (x : header.Seen) (m : header.Held) : printCall.says.Words :=
  ([(stream m).toNat, 2, ((x.x 0).setWidth 32).toNat], (), supplied)
def value (x : header.Seen) (m : header.Held) : End header :=
  match x.replies with
  | [] => .asks ⟨0, by decide⟩ (request x m)
  | r :: _ => answer (r.x0.setWidth 32)

theorem sound : header.sound room = true := by decide +kernel
theorem named : alignedBoth [] [] [] [] (code 0) [] = true := by decide +kernel

/-- Two reads at entry. The first supplies the base of the second. -/
theorem reads {s : State} {E : Env} {d n : Nat} {all : List Memory.Area}
    {x : Contents (slot d).parts} {y : Contents (object d n).parts}
    (a : BlockGiven (slot d) E s x) (b : BlockGiven (object d n) E s y)
    (ma : (⟨false,(slot d).base s,8⟩ : Memory.Area) ∈ all)
    (mb : (⟨false,(object d n).base s,n⟩ : Memory.Area) ∈ all) :
    SpanAt (InAreas all) ((slot d).base s) 8 8 ∧ ReadOK s (memory s) ((slot d).base s) 8 x.1[0] ∧
    SpanAt (InAreas all) x.1[0] n n ∧ ReadOK s (memory s) x.1[0] n y.1[0] := by
  have src : Versions.wordView (memory s) ((slot d).base s) 8 x.1[0] := by
    have v := (a.holds (.inl rfl)).1 0 (by decide)
    change Versions.wordView _ ((slot d).base s + 0#64) 8 _ at v
    rwa [BitVec.add_zero] at v
  have dst : Versions.wordView (memory s) ((object d n).base s) n y.1[0] := by
    have v := (b.holds (.inl rfl)).1 0 Nat.one_pos
    change Versions.wordView _ ((object d n).base s + 0#64) n _ at v
    rwa [BitVec.add_zero] at v
  have eq : (object d n).base s = x.1[0] := by
    change (Place.stored (.start d) 0).address s = _
    conv => lhs; rw [Place.address]
    rw [ite_eq_right (show (Place.start d).address s ≠ 0 from a.some)]
    rw [BitVec.add_zero]
    exact number_of_view src
  refine ⟨⟨a.low, a.aligned, fun i hi => ⟨_, ma, i, hi, rfl⟩⟩, (a.read (.inl rfl)).1.readOK src, ?_⟩
  rw [← eq]
  exact ⟨⟨b.low, b.aligned, fun i hi => ⟨_, mb, i, hi, rfl⟩⟩, (b.read (.inl rfl)).1.readOK dst⟩

theorem location0 {base : BitVec 64} {s : State} (page : base.toNat % 4096 = 0)
    (entry : s.regs._PC = base + BitVec.ofNat 64 0x870) :
    baseOf (path0.after0 (image base) (initial s)).g (path0.after0 (image base) (initial s)).sp 4 +
      BitVec.ofInt 64 4048 = (slot 0x1f760).base s := by
  have step : site (image base) 0 = base + BitVec.ofNat 64 0x870 :=
    pc_moved (addr := 0x870) (i := 0) rfl
  have eq : (path0.after0 (image base) (initial s)).g[4] =
      KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3,7,4⟩)
        (snapRegs (site (image base) 0) s.regs.gpr s.regs.SP_EL0 0#4) :=
    Vector.getElem_setIfInBounds_self (by decide)
  change (path0.after0 (image base) (initial s)).g[4] + _ = (Place.start 0x1f760).address s
  rw [eq, step, start_address _ entry]
  exact adrp_off_moved page _ _ 0x870 _ 4048 (dist := 0x1ffd0) (by decide +kernel)

abbrev out (base : BitVec 64) (s : State) (m : header.Held) :=
  path0.out (image base) (initial s) (address m) (stream m)
variable {base : BitVec 64} {s v t : State} {E : Env} {own : Own} {m : header.Held}

theorem dest (base : BitVec 64) (s : State) (p : BitVec 64) :
    baseOf (path0.after5 (image base) (initial s) p).g (path0.after5 (image base) (initial s) p).sp 4 +
      BitVec.ofInt 64 0 = p := by
  show ((((((s.regs.gpr.setIfInBounds 4 _).setIfInBounds 4 _).setIfInBounds 3 _).setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 2 _)[4] + 0#64 = _
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, BitVec.add_zero]
  exact Transfer.loadX p

theorem preserved (j : Nat) (hj : j < 31) (ge : 18 ≤ j) : (out base s m).g[j] = s.regs.gpr[j] := by
  show (((((((s.regs.gpr.setIfInBounds 4 _).setIfInBounds 4 _).setIfInBounds 3 _).setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 2 _).setIfInBounds 0 _)[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem copyW (g : Vector (BitVec 64) 31) :
    (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands ⟨0,0,0,0,31,3⟩) (KitL1.onGpr g)).1 =
      (g[0].setWidth 32).setWidth 64 := by
  change BitVec.setWidth 64 (0#32 ||| (KitL1.rd32G 0 g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or, WordResult.read g 0 (by decide)]
  rfl

theorem flag (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z ⟨0,0,2,1⟩ g = 2#64 := by
  change KitL1.moveWideG .MoveWideOp_Z ⟨0,0,2,1⟩ (Vector.replicate 31 0) = 2#64
  decide +kernel

theorem regs (page : base.toNat % 4096 = 0) (atV : First s (out base s m) v) :
    v.regs.gpr[0] = stream m ∧ v.regs.gpr[1] = 2#64 ∧
    arg 64 v 2 = text.start base ∧ v.regs.gpr[3].setWidth 32 = s.regs.gpr[0].setWidth 32 := by
  rw [arg_64 v 2 (by decide), atV.regs]
  have step : site (image base) 3 = base + BitVec.ofNat 64 0x87c :=
    pc_moved (addr := 0x870) (i := 3) rfl
  have x2 : (out base s m).g[2] = text.start base := by
    let t := path0.after2 (image base) (initial s) (address m)
    change (((path0.after4 (image base) (initial s) (address m)).g.setIfInBounds 2
      (KitL1.addSubImmU false ⟨1,2,2,2392,0⟩ (snapRegs (site (image base) 5)
        (path0.after4 (image base) (initial s) (address m)).g s.regs.SP_EL0 0#4)).1).setIfInBounds 0 _)[2] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self,
      Transfer.addImm _ _ _ _ _ _ (by decide)]
    change (((t.g.setIfInBounds 2 (KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨0,0,2⟩)
      (snapRegs (site (image base) 3) t.g t.sp 0#4))).setIfInBounds 1 _)[2] + _) = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self, step]
    exact adrp_off_moved page _ _ 0x87c _ 2392 (dist := 0x958) (by decide +kernel)
  refine ⟨?_, ?_, x2, ?_⟩
  · change ((path0.after5 (image base) (initial s) (address m)).g.setIfInBounds 0 _)[0] = _
    rw [Vector.getElem_setIfInBounds_self, Transfer.loadX]
  · show ((((s.regs.gpr.setIfInBounds 4 _).setIfInBounds 4 _).setIfInBounds 3 _).setIfInBounds 2 _ |>.setIfInBounds 1 _ |>.setIfInBounds 2 _ |>.setIfInBounds 0 _)[1] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    exact flag _
  · show (((((((s.regs.gpr.setIfInBounds 4 _).setIfInBounds 4 _).setIfInBounds 3 _).setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 2 _).setIfInBounds 0 _)[3].setWidth 32 = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    rw [copyW, narrow32]
    change (((s.regs.gpr.setIfInBounds 4 _).setIfInBounds 4 _)[0]).setWidth 32 = _
    simp

theorem fileAt (atV : First s (out base s m) v) (file : FileData s base [text]) :
    FileData v base [text] := by
  intro c mc
  obtain ⟨nz,low,g,word⟩ := file c mc
  refine ⟨nz,low,⟨⟨g.low, fun j hj => atV.walk.normal (g.normal j hj)⟩, ?_⟩, ?_⟩
  · intro i hi
    change (memory v _).isSome
    rw [atV.mem _ (heap_low g.low hi)]
    exact g.present i hi
  · intro i hi j hj
    obtain rfl : j = 0 := by omega
    have old := word i hi 0 (by decide)
    rw [Nat.one_mul, BitVec.add_zero] at old ⊢
    rw [atV.mem _ (heap_low g.low hi)]
    exact old

theorem finds (E : Env) (own : Own) (file : FileData v base [text]) (arg2 : arg 64 v 2 = text.start base) :
    desc.Finds base own [] E v supplied := by
  obtain ⟨_,_,g,w⟩ := file text List.mem_cons_self
  have arr : ArrayGiven ⟨1,.reg 2,.upTo [(0,0)] none,.read⟩ E v text.bytes := by
    refine ⟨⟨fmt, some 0, rfl, ?_, ?_⟩, ?_, Nat.mod_one _, fun _ => ?_, nofun⟩
    · have pos : ∀ x ∈ fmt, x.toNat ≠ 0 := by decide
      intro x hx h
      rcases h with h | ⟨a,ha,_,high⟩
      · cases h
      · cases List.mem_singleton.mp ha
        exact pos x hx (Nat.eq_zero_of_le_zero high)
    · exact .inr ⟨(0,0),List.mem_cons_self,Nat.le_refl _,Nat.le_refl _⟩
    · change (arg 64 v 2).toNat + 1 * text.bytes.length ≤ _
      rw [arg2,Nat.one_mul]; exact g.low
    · change Access.ReadGrant v (arg 64 v 2) (1 * text.bytes.length) ∧ StoreLoop.Words (memory v) (arg 64 v 2) 1 text.bytes
      rw [arg2,Nat.one_mul]; exact ⟨g,w⟩
  exact ⟨trivial, ⟨arr, trivial⟩, trivial, trivial, trivial, rfl, by decide +kernel, by decide +kernel⟩

abbrev contract (base : BitVec 64) (own : Own) := printCall.contract models.1 header.caller base own []

theorem due (arg2 : arg 64 v 2 = text.start base) (file : FileData v base [text])
    (sep : Versions.Apart (below v room) room (text.start base) text.bytes.length)
    (clear : ∀ q, bytes (below v room) room q → ¬ own.bytes [] q)
    (far : ∀ q, bytes (text.start base) text.bytes.length q → ¬ own.bytes [] q) :
    (contract base own).Owes room E v := by
  refine ⟨⟨?_, nofun, supplied, finds E own file arg2, ?_, ?_⟩, trivial⟩
  · intro w hw
    have free : ∀ w ∈ desc.inputs, w.valid = [] := by decide +kernel
    exact .inl (free w hw)
  · change ApartAll [] [⟨true,below v room,room⟩,⟨false,arg 64 v 2,text.bytes.length⟩]
    rw [arg2]
    intro i j _ hj lt
    have h : j < 2 := hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact .inr (.inl sep)
  · intro _ a ha
    change a ∈ ([⟨true,below v room,room⟩,⟨false,arg 64 v 2,text.bytes.length⟩] : List Memory.Area) at ha
    rw [arg2] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact clear
    · cases List.mem_singleton.mp ha
      exact far

theorem changes {q : BitVec 64} (h : (contract base own).Changes v q) : own.bytes [] q := by
  rcases h with h | h
  · exact described_changes_readOnly (d := desc) (model := Library.C.fprintfChkModel fmt)
      (lib := true) (base := base) (v := v) nofun (by decide +kernel) nofun h
  · cases h

def areasOf (base : BitVec 64) (s : State) (m : header.Held) :=
  header.allAreas base s () room m
def doneAt (base : BitVec 64) (own : Own) (E : Env) (s : State) (m : header.Held)
    (full : Bool) (h : History) (t : State) : Prop :=
  (full = true → header.Follows base own E (exactly value) s m h) ∧
  ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧
    (full = true → header.Arrives base E s t e) ∧ header.Holds base s own m room (areasOf base s m) [] h t e

theorem asked (page : base.toNat % 4096 = 0) (atV : First s (out base s m) v)
    (file : FileData s base [text]) (rec : Dealt) :
    header.Follows base own E (exactly value) s m [⟨0,v,t,rec⟩] := by
  obtain ⟨r0,r1,r2,r3⟩ := regs page atV
  refine ⟨trivial, fun _ => ⟨⟨0, by decide⟩, request (header.seen s) m, rfl, rfl, ?_, rfl,
    supplied, finds E own (fileAt atV file) r2, trivial, ⟨rfl,trivial⟩, rfl, rfl, rfl⟩⟩
  change [(stream m).toNat,2,(s.regs.gpr[0].setWidth 32).toNat] =
    [(v.regs.gpr[0].extractLsb' 0 64).toNat,(v.regs.gpr[1].extractLsb' 0 32).toNat,(v.regs.gpr[3].extractLsb' 0 32).toNat]
  rw [r0,r1,BitVec.extractLsb'_eq_self, low32, low32, r3]
  rfl

theorem finish (page : base.toNat % 4096 = 0) (atV : First s (out base s m) v)
    (file : FileData s base [text]) (starts : own.Starts []) (rec : Dealt)
    (after : AfterHeap room (out base s m) ((contract base own).Changes v)
      ⟨t.regs.gpr,(out base s m).sp,none,memory t⟩)
    (stop : t.regs._PC = E.ret) (sp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (floats : Library.LowFloats s t) (stays : StaysFor own.leaves s t) :
    doneAt base own E s m true [⟨0,v,t,rec⟩] t := by
  classical
  let V : Bytes := fun q => if KitMem.Untagged q then memory t q else memory s q
  refine ⟨fun _ => asked page atV file rec, answer (t.regs.gpr[0].setWidth 32), rfl, fun _ => ⟨stop,floats⟩,
    t.regs.gpr, V, rfl, ⟨stays,rfl,sp,trivial,fun q h => (ite_eq_left h).symm⟩, ?_,
    by simp [AllPoint], rfl, nofun, trivial, trivial, ?_,
    ⟨.inl rfl, .inl rfl, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  · intro j hj ge ne h18
    have ge : 18 ≤ j := ge
    have ne18 := h18 rfl
    exact (after.saved j hj (by omega) ne).trans (preserved j hj ge)
  · intro q has outside no
    by_cases lo : KitMem.Untagged q
    · rw [show V q = memory t q from ite_eq_left lo]
      exact after.same q lo has (fun c => by
        obtain ⟨_, mem, _⟩ := no rfl ((starts q).mpr (changes c))
        cases mem) (outside _ List.mem_cons_self rfl)
    · exact ite_eq_right lo

theorem sep {s : State} {base : BitVec 64} {m : header.Held}
    (apart : ApartAll [] (areasOf base s m)) :
    Versions.Apart (below s room) room (text.start base) text.bytes.length := by
  rcases apart 0 3 (by exact Nat.zero_lt_succ _) (show 3 < 4 by decide) (by decide) with h | h | h | h
  · cases h.1
  · exact h
  · cases h.1
  · cases h

theorem works : ∀ _ : Unit, Load.All .anywhere fun base =>
    WorksJoint header models base allowed (fun _ _ => room) none (exactly value) := by
  intro _ base page low
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have entry : s.regs._PC = base + BitVec.ofNat 64 0x870 := start.1.trans (pc_moved (addr := 0x870) (i := 0) rfl)
  have l : Loaded (image base) plan E := l
  obtain ⟨_, ⟨assume, _⟩, _, ⟨file, _, _, _, _, blocks, _⟩, _, lent, apart, library, away, _⟩ := prem
  have stack : StackGiven room E s := lent (show room ≠ 0 by decide)
  have starts : own.Starts [] := (library rfl).2
  have within : own.Within [] := fun q => (starts q).mpr
  have far : AwayFrom own (areasOf base s m) := away rfl
  have a : BlockGiven (slot 0x1f760) E s m.blocks.1 := blocks.1
  have b : BlockGiven (object 0x1f760 8) E s m.blocks.2.1 := blocks.2.1
  obtain ⟨spanA, readA, spanB, readB⟩ := reads (all := areasOf base s m) a b
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
  have loc := location0 page entry
  have jump : site (image base) 7 = base + BitVec.ofNat 64 0x88c := pc_moved (addr := 0x870) (i := 7) rfl
  have nz : base + 0x760#64 ≠ 0#64 := by
    intro h
    have z := congrArg BitVec.toNat h
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_zero] at z
    omega
  obtain ⟨there,_,assumed⟩ := assume nz
  intro n ours all
  refine heapRest_ends (all := areasOf base s m) (Good := doneAt base own E s m)
    (far := printCall.far base own s) (more := []) own start (startSnap s) ?_
  intro ret link
  refine heapRest_own rfl (path0.body l good det s (InAreas (areasOf base s m)) (initial s) (address m) (stream m)
    (by rw [loc]; exact spanA) (by rw [loc]; exact readA)
    (by rw [dest]; exact spanB) (by rw [dest]; exact readB)) ?_
  refine HeapRest.tail (k := 0) (f := printCall.far base own s) (c := contract base own)
    (signs := false) (room := room) (distance := 0x760) (target := base + 0x760#64) (i := 7)
    good det l there ?_ ((preserved 30 (by decide) (by decide)).trans link) rfl stack.bytes stack.aligned
    rfl rfl rfl rfl ?_ (far _ List.mem_cons_self) nofun within ?_ ?_ ?_
  · rw [show (image base).sayPC = base + 0x870#64 by rfl, tailOK_shift]
    decide +kernel
  · exact List.mem_singleton.mpr jump
  · intro v came owed due_ _
    have reached := assumed .last 0x88c List.mem_cons_self [] v (jump ▸ came) owed due_ nofun
    exact ⟨reached.1,fun t z r => (reached.2 t z r).1⟩
  · intro v first
    have sp : below v room = below s room := by unfold below; rw [first.sp]; rfl
    refine ⟨due (regs page first).2.2.1 (fileAt first file) ?_ ?_ ?_, trivial, fun q h => .inl (changes h)⟩
    · rw [sp]; exact sep (m := m) apart
    · rw [sp]; exact fun q hit h => far _ List.mem_cons_self q hit (within q h)
    · exact fun q hit h => far _ (.tail _ (.tail _ (.tail _ (.head _)))) q hit (within q h)
  · intro v t rec first _ _ after stop sp floats stays
    exact finish page first file starts rec after stop sp floats stays

#print axioms sound
#print axioms named
#print axioms reads
#print axioms location0
#print axioms dest
#print axioms preserved
#print axioms copyW
#print axioms flag
#print axioms regs
#print axioms fileAt
#print axioms finds
#print axioms due
#print axioms changes
#print axioms asked
#print axioms finish
#print axioms sep
#print axioms works
end CertiFFI.Card.Tests.Stderr.Say
end
