/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Stderr.Which.Code
import CertiFFI.Card.Tests.JointClaim.Stderr.Which.Paths
import CertiFFI.Card.Entry.CallSafety.StartFacts
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants

noncomputable section
namespace CertiFFI.Card.Tests.Stderr.Which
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
open Steps.which

abbrev cell (p : Place) (n : Nat) : Block := ⟨p,n,n,[⟨0,n,1,[]⟩],.read,false,false⟩
abbrev slot (d : Nat) := cell (.start d) 8
abbrev object (d n : Nat) := cell (.stored (.start d) 0) n

abbrev header : Header :=
  {code, blocks := [slot 0x1f740, object 0x1f740 8, slot 0x1f750, object 0x1f750 8], inputs := [⟨0,0,32,[]⟩], free18 := true, kept := 18, answer := .bits 0 0 64}
def allowed (_ : header.Seen) (_ : header.Held) : Prop := True
def resultWord (x : header.Seen) (m : header.Held) : BitVec 64 :=
  if decide ((x.x 0).setWidth 32 = 0#32) then m.blocks.2.2.2.1.1[0] else m.blocks.2.1.1[0]
def value (x : header.Seen) (m : header.Held) : End header :=
  .returns ⟨resultWord x m, (), ⟨((), (), (), (), ()), (), (), (), (), ()⟩, []⟩
theorem sound : header.sound 0 = true := by decide +kernel
theorem named : alignedBoth [] [] [] [] (code 0) [] = true := by decide +kernel

/-- Two reads at entry. The first supplies the base of the second. -/
theorem reads {s : State} {E : Env} {d n : Nat} {all : List Area}
    {x : Contents (slot d).parts} {y : Contents (object d n).parts}
    (a : BlockGiven (slot d) E s x) (b : BlockGiven (object d n) E s y)
    (ma : (⟨false,(slot d).base s,8⟩ : Area) ∈ all)
    (mb : (⟨false,(object d n).base s,n⟩ : Area) ∈ all) :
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
    (entry : s.regs._PC = base + BitVec.ofNat 64 0x890) :
    baseOf (path0.after5 (image base) (initial s)).g (path0.after5 (image base) (initial s)).sp 0 +
      BitVec.ofInt 64 4064 = (slot 0x1f750).base s := by
  have step : site (image base) 5 = base + BitVec.ofNat 64 0x8a4 :=
    pc_moved (addr := 0x890) (i := 5) rfl
  have eq : (path0.after5 (image base) (initial s)).g[0] =
      KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3,7,0⟩)
        (snapRegs (site (image base) 5) s.regs.gpr s.regs.SP_EL0 0#4) :=
    Vector.getElem_setIfInBounds_self (by decide)
  change (path0.after5 (image base) (initial s)).g[0] + _ = (Place.start 0x1f750).address s
  rw [eq, step, start_address _ entry]
  exact adrp_off_moved page _ _ 0x8a4 _ 4064 (dist := 0x1ffe0) (by decide +kernel)

theorem location1 {base : BitVec 64} {s : State} (page : base.toNat % 4096 = 0)
    (entry : s.regs._PC = base + BitVec.ofNat 64 0x890) :
    baseOf (path1.after1 (image base) (initial s)).g (path1.after1 (image base) (initial s)).sp 0 +
      BitVec.ofInt 64 4048 = (slot 0x1f740).base s := by
  have step : site (image base) 1 = base + BitVec.ofNat 64 0x894 :=
    pc_moved (addr := 0x890) (i := 1) rfl
  have eq : (path1.after1 (image base) (initial s)).g[0] =
      KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3,7,0⟩)
        (snapRegs (site (image base) 1) s.regs.gpr s.regs.SP_EL0 0#4) :=
    Vector.getElem_setIfInBounds_self (by decide)
  change (path1.after1 (image base) (initial s)).g[0] + _ = (Place.start 0x1f740).address s
  rw [eq, step, start_address _ entry]
  exact adrp_off_moved page _ _ 0x894 _ 4048 (dist := 0x1ffd0) (by decide +kernel)

theorem works : ∀ _ : Unit, Load.All .anywhere fun base => WorksJoint header () base allowed (fun _ _ => 0) none (exactly value) := by
  intro _ base page _
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  have entry : s.regs._PC = base + BitVec.ofNat 64 0x890 := start.1.trans (pc_moved (addr := 0x890) (i := 0) rfl)
  have blocks := prem.2.2.2.1.2.2.2.2.2.1
  let all := header.allAreas base s hid 0 m ++ header.errnoArea own
  have g : cbzIsZero 0 0 (initial s).g = decide (s.regs.gpr[0].setWidth 32 = 0#32) :=
    CompareValue.cbzW _ _ (by decide) rfl
  cases test : decide (s.regs.gpr[0].setWidth 32 = 0#32) with
  | true =>
    have guard := g.trans test
    let p := m.blocks.2.2.1.1[0]
    let v := m.blocks.2.2.2.1.1[0]
    have a : BlockGiven (slot 0x1f750) E s m.blocks.2.2.1 := blocks.2.2.1
    have b : BlockGiven (object 0x1f750 8) E s m.blocks.2.2.2.1 := blocks.2.2.2.1
    obtain ⟨spanA, readA, spanB, readB⟩ := reads (all := all) a b
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
    have loc := location0 page entry
    have dest : baseOf (path0.after6 (image base) (initial s) p).g (path0.after6 (image base) (initial s) p).sp 0 + BitVec.ofInt 64 0 = p := by
      change ((path0.after5 (image base) (initial s)).g.setIfInBounds 0 _)[0] + 0#64 = _
      rw [Vector.getElem_setIfInBounds_self, Transfer.loadX]
      exact BitVec.add_zero p
    have kept : Kept 18 s (path0.out (image base) (initial s) p v).g := by
      intro j hj ge
      show (((s.regs.gpr.setIfInBounds 0 _).setIfInBounds 0 _).setIfInBounds 0 _)[j] = _
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    have result0 : (path0.out (image base) (initial s) p v).g[0] = v := by
      change ((path0.after6 (image base) (initial s) p).g.setIfInBounds 0 _)[0] = _
      rw [Vector.getElem_setIfInBounds_self, Transfer.loadX]
    obtain ⟨u, moved, cur, snap, log⟩ := path0.body l good det s (InAreas all) (initial s) p v guard
      (by rw [loc]; exact spanA) (by rw [loc]; exact readA)
      (by rw [dest]; exact spanB) (by rw [dest]; exact readB) s start (startSnap s)
    refine ofRun l good det (i := 8) moved cur (by decide +kernel) snap log kept fun t back => ?_
    refine ⟨nofun, _, rfl, nofun, _, _, rfl, back, fun j hj ge _ => kept j hj ge, by simp [AllPoint],
      ?_, nofun, trivial, trivial, fun _ _ => rfl, ?_, trivial, trivial, trivial, trivial, trivial⟩
    · show reg 64 (path0.out (image base) (initial s) p v).g 0 = if decide ((s.regs.gpr[0]).setWidth 32 = 0#32) then m.blocks.2.2.2.1.1[0] else m.blocks.2.1.1[0]
      change (path0.out (image base) (initial s) p v).g[0] = _
      rw [result0, test]
      rfl
    · exact ⟨.inl rfl, ⟨.inl rfl, ⟨.inl rfl, ⟨.inl rfl, trivial⟩⟩⟩⟩
  | false =>
    have guard := g.trans test
    let p := m.blocks.1.1[0]
    let v := m.blocks.2.1.1[0]
    have a : BlockGiven (slot 0x1f740) E s m.blocks.1 := blocks.1
    have b : BlockGiven (object 0x1f740 8) E s m.blocks.2.1 := blocks.2.1
    obtain ⟨spanA, readA, spanB, readB⟩ := reads (all := all) a b
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
    have loc := location1 page entry
    have dest : baseOf (path1.after2 (image base) (initial s) p).g (path1.after2 (image base) (initial s) p).sp 0 + BitVec.ofInt 64 0 = p := by
      change ((path1.after1 (image base) (initial s)).g.setIfInBounds 0 _)[0] + 0#64 = _
      rw [Vector.getElem_setIfInBounds_self, Transfer.loadX]
      exact BitVec.add_zero p
    have kept : Kept 18 s (path1.out (image base) (initial s) p v).g := by
      intro j hj ge
      show (((s.regs.gpr.setIfInBounds 0 _).setIfInBounds 0 _).setIfInBounds 0 _)[j] = _
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    have result0 : (path1.out (image base) (initial s) p v).g[0] = v := by
      change ((path1.after2 (image base) (initial s) p).g.setIfInBounds 0 _)[0] = _
      rw [Vector.getElem_setIfInBounds_self, Transfer.loadX]
    obtain ⟨u, moved, cur, snap, log⟩ := path1.body l good det s (InAreas all) (initial s) p v guard
      (by rw [loc]; exact spanA) (by rw [loc]; exact readA)
      (by rw [dest]; exact spanB) (by rw [dest]; exact readB) s start (startSnap s)
    refine ofRun l good det (i := 4) moved cur (by decide +kernel) snap log kept fun t back => ?_
    refine ⟨nofun, _, rfl, nofun, _, _, rfl, back, fun j hj ge _ => kept j hj ge, by simp [AllPoint],
      ?_, nofun, trivial, trivial, fun _ _ => rfl, ?_, trivial, trivial, trivial, trivial, trivial⟩
    · show reg 64 (path1.out (image base) (initial s) p v).g 0 = if decide ((s.regs.gpr[0]).setWidth 32 = 0#32) then m.blocks.2.2.2.1.1[0] else m.blocks.2.1.1[0]
      change (path1.out (image base) (initial s) p v).g[0] = _
      rw [result0, test]
      rfl
    · exact ⟨.inl rfl, ⟨.inl rfl, ⟨.inl rfl, ⟨.inl rfl, trivial⟩⟩⟩⟩

#print axioms sound
#print axioms named
#print axioms reads
#print axioms location0
#print axioms location1
#print axioms works
end CertiFFI.Card.Tests.Stderr.Which
end
