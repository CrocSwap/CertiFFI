module
public import OpenDoor.pick
public import OpenDoor.pick.Paths
public import CertiFFI.Card.Entry.CallSafety.StructRead
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Entry.CallSafety.Constants
public import CertiFFI.Card.Entry.CallSafety.PlatformStruct
public import CertiFFI.Card.Entry.CallSafety.PlatformTable

@[expose] public noncomputable section
namespace OpenDoor.pick
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.pick

open CertiFFI.Card.Entry.CallSafety.Claim.Memory

/-! ## 1. The claim. `return tab[x & 15];` with a table in the program file. -/

/-- `tab` in the program file: 16 entries of 4 bytes, the lowest byte first. `check` compares these bytes with the file. -/
def table : Constant := ⟨0x10000270, [3, 0, 0, 0, 255, 255, 255, 255, 4, 0, 0, 0, 1, 0, 0, 0, 251, 255, 255, 255, 9, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 251, 255, 255, 255, 8, 0, 0, 0, 9, 0, 0, 0, 249, 255, 255, 255, 9, 0, 0, 0, 3, 0, 0, 0]⟩
abbrev place : BitVec 64 := 0x10000270#64
/-- Entry `x & 15`. -/
def model (x : BitVec 64) : BitVec 32 := table.word (4 * (x &&& 15#64).toNat) 4
def value (s : State) (_ : Ins []) (_ : Rows []) : BitVec 32 × Outs [] × Results [] := (model s.regs.gpr[0], (), ())

/-! ## 2. From instructions to registers -/

/-- and x0, x0, #15 -/
theorem maskValue (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 0#5
      ((LogicalImm.masks (⟨1, 1, 0, 3, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 = g[0] &&& 15#64 := by
  rw [show Eq (α := BitVec 64) ((LogicalImm.masks (⟨1, 1, 0, 3, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 15#64 by
    apply BitVec.eq_of_toNat_eq; decide +kernel] <;> rfl

/-- adrp x1: the page of the table. Neither the registers nor SP matter. -/
theorem pageValue (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨0, 0, 1⟩) (snapRegs (site image 1) g sp 0#4) = 0x10000000#64 :=
  (show _ = Sail.BitVec.updateSubrange (site image 1) 11 0 0#12 + 0#64 from rfl).trans (by decide +kernel)

theorem before (t : StateSnap) :
    (path0.after2 image t).g = ((t.g.setIfInBounds 0 (t.g[0] &&& 15#64)).setIfInBounds 1 0x10000000#64).setIfInBounds 1 place := by
  have w0 : (path0.after0 image t).g = t.g.setIfInBounds 0 (t.g[0] &&& 15#64) :=
    congrArg (fun z => t.g.setIfInBounds 0 z) (maskValue t.g)
  have w1 : (path0.after1 image t).g = (path0.after0 image t).g.setIfInBounds 1 0x10000000#64 :=
    congrArg (fun z => (path0.after0 image t).g.setIfInBounds 1 z) (pageValue _ _)
  have w2 : (path0.after2 image t).g = (path0.after1 image t).g.setIfInBounds 1 ((path0.after1 image t).g[1] + 624#64) :=
    congrArg (fun z => (path0.after1 image t).g.setIfInBounds 1 z) (Transfer.addImm _ _ _ 1 1 624 (by decide))
  rw [w2, w1, w0, Scalar.written _ (by decide) rfl]
  rfl

/-! ## 3. The run -/

theorem atPlace : table.start 0#64 = place := by decide +kernel

theorem works : WorksWith [] 0#64 [table] code [] [] [] [] [] false 2 (.bits 0 0 32) [] (fun _ _ _ => True) (fun _ _ _ => 0) (some fun _ _ _ => 5) value := by
  intro plan E s l good det start _ given _ xs _ ys _ _ n all _ _
  show Claim.Returns plan E s (InAreas all) 5 _
  intro low lr
  let x : BitVec 64 := s.regs.gpr[0]
  have small : (x &&& 15#64).toNat < 16 := Table.mask_lt x 15#64 (by decide)
  have r1 : (path0.after2 image (initial s)).g[1] = place := by rw [before, Scalar.written _ (by decide) rfl]
  have r0 : (path0.after2 image (initial s)).g[0] = x &&& 15#64 := by
    rw [before, Scalar.kept _ (by decide) (by decide), Scalar.kept _ (by decide) (by decide), Scalar.written _ (by decide) rfl]
    rfl
  have addr : baseOf (path0.after2 image (initial s)).g (path0.after2 image (initial s)).sp 1 +
      regOffsetG 0 3 2 (path0.after2 image (initial s)).g = Table.addr place 4 (x &&& 15#64).toNat := by
    change (path0.after2 image (initial s)).g[1] +
      AddSubExtend.regValue (AddSubExtend.kind 3#3) 2 (path0.after2 image (initial s)).g[0] = _
    rw [r1, r0]
    exact Table.uxtx_addr place (x &&& 15#64) 2 (by decide)
  have mine : (⟨false, table.start 0#64, table.bytes.length⟩ : Area) ∈ all := List.Mem.tail _ (List.Mem.head _)
  have whole : SpanAt (InAreas all) place 64 4 :=
    ⟨by decide, by decide, fun j hj => ⟨_, mine, j, hj, by rw [atPlace]⟩⟩
  have span : SpanAt (InAreas all) (baseOf (path0.after2 image (initial s)).g (path0.after2 image (initial s)).sp 1 +
      regOffsetG 0 3 2 (path0.after2 image (initial s)).g) 4 4 := by
    rw [addr]
    refine whole.narrow (4 * (x &&& 15#64).toNat) (by omega) rfl ?_
    show (place + BitVec.ofNat 64 (4 * (x &&& 15#64).toNat)).toNat % 4 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    show (268436080 + 4 * (x &&& 15#64).toNat % 2^64) % 2^64 % 4 = 0
    omega
  have grant : ReadOK s (path0.after2 image (initial s)).V (baseOf (path0.after2 image (initial s)).g
      (path0.after2 image (initial s)).sp 1 + regOffsetG 0 3 2 (path0.after2 image (initial s)).g) 4 (model x) := by
    rw [addr]
    have there := given.entry (c := table) (List.Mem.head _) (k := 4) (n := 16) (i := (x &&& 15#64).toNat) (by decide +kernel) small
      (V := Claim.memory s) (fun _ _ => rfl)
    rw [atPlace] at there
    exact there
  obtain ⟨u, path, here, snap, log⟩ :=
    path0.body l good det s _ (initial s) (model x) span grant s start (startSnap s)
  have last : (path0.out image (initial s) (model x)).g = (path0.after2 image (initial s)).g.setIfInBounds 0 ((model x).setWidth 64) :=
    congrArg (fun z => (path0.after2 image (initial s)).g.setIfInBounds 0 z) (Transfer.loadW _ (by decide))
  have kept : Claim.Kept 2 s (path0.out image (initial s) (model x)).g := by
    intro j hj hi
    rw [last, before]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    rfl
  refine Finish.atRet (i := 4) (out := path0.out image (initial s) (model x)) l good det (by decide +kernel)
    path here snap log low lr (kept 30 (by decide) (by decide)) (fun t h => ?_) rfl
  refine ⟨_, Claim.memory s, ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept, ?_, nofun, fun _ _ => rfl, trivial, trivial⟩
  have got : (path0.out image (initial s) (model x)).g[0] = (model x).setWidth 64 := by
    rw [last, Scalar.written _ (by decide) rfl]
  change ((path0.out image (initial s) (model x)).g[0]).extractLsb' 0 32 = model x
  rw [got]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  have := (model x).isLt
  omega

/-! ## 4. One start state that meets every condition. x0 = 18, so entry 18 & 15 = 2 comes out. -/
namespace Start
/-- Byte `j` of a list of 32-bit words. -/
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, the table at 0x10000270 = 268436080, 0 elsewhere. -/
def page (i : Nat) : BitVec 8 :=
  if 268435840 ≤ i ∧ i < 268435860 then part [0x92400c00, 0x90000001, 0x9109c021, 0xb8607820, 0xd65f03c0] (i - 268435840) else
  if 268436080 ≤ i ∧ i < 268436144 then table.bytes[i - 268436080]?.getD 0 else 0

def sites : List Nat := [268435840, 268435844, 268435848, 268435852, 268435856]
def mapping := Platform.Linked.mapping sites 268436080
abbrev back := 0x3000#64
abbrev machine := Platform.Linked.imageEnv page sites back
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 18).setIfInBounds 30 back, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 268435840#64

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel

theorem placed : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := 268435840) rfl checked (by decide +kernel)


theorem bytesThere : Table.InputAt start place 1 64 1 table.bytes := by
  have there := Platform.Linked.tableInputAt (d := args) mapping 268435840#64 268436080 1 64 1 rfl (by decide +kernel) (by decide)
  have same : Platform.Linked.tableValues page 268436080 1 64 = table.bytes := by decide +kernel
  rw [← same]
  exact there

theorem given : FileData start 0#64 [table] := by
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  rw [atPlace]
  have long : table.bytes.length = 64 := by decide +kernel
  have near (j : Nat) (hj : j < 64) : ReadOK start (Claim.memory start) (place + BitVec.ofNat 64 j) 1 (table.bytes[j]'(by omega)) := by
    have r := bytesThere.read j (by omega)
    rwa [Table.addr, Nat.one_mul] at r
  refine ⟨by decide, by decide +kernel, ⟨⟨by rw [long]; decide, fun j hj => ?_⟩, fun j hj => ?_⟩, fun i hi => ?_⟩
  · simpa using (near j (by omega)).normal 0 (by decide)
  · have b := (near j (by omega)).bytes 0 (by decide)
    rw [BitVec.add_zero] at b
    exact Option.isSome_iff_exists.mpr ⟨_, b⟩
  · rw [List.getElem?_eq_getElem hi]
    exact (bytesThere.read i hi).bytes

theorem apart : ApartAll [] [(⟨true, below start 0, 0⟩ : Area), ⟨false, table.start 0#64, table.bytes.length⟩] := by
  intro i j hi hj lt
  have small : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine Or.inr (Or.inl ?_)
  show Versions.Apart (below start 0) 0 (table.start 0#64) table.bytes.length
  rw [atPlace, show below start 0 = 0x2000#64 from rfl, show table.bytes.length = 64 by decide +kernel]
  intro i hi
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem satisfiable : SatisfiableWith [] 0#64 [table] code [] [] [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 :=
  ⟨accessPlan, machine, start, (), (), placed, Platform.Linked.safe checked, Platform.Linked.det checked, entered, by decide +kernel, rfl, given, nofun,
    trivial, trivial, trivial, by decide +kernel, fun h => absurd rfl h, rfl, nofun, apart, apart, ⟨nofun, by decide, trivial⟩, nofun⟩
end Start

/-! ## 5. The certificate -/
theorem result : CertifiedWith [] 0#64 [table] code [] [] [] [] [] false 2 (.bits 0 0 32) [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0
    (some fun _ _ _ => 5) value where
  sound := by decide +kernel
  placed := ⟨rfl, by decide⟩
  constantsSound := by decide +kernel
  assumedSound := rfl
  assumedFair := nofun
  assumedOnce := List.nodup_nil
  assumedUnknown := nofun
  assumedOutside := rfl
  assumedReturns := rfl
  assumedSites := nofun
  outsideCode := by
    intro c hc f hf
    obtain rfl := List.mem_singleton.mp hc
    obtain rfl := List.mem_singleton.mp hf
    exact Or.inr (by decide +kernel)
  aligned := by decide +kernel
  dataAligned := rfl
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun s t h => ⟨by have h0 := h 0 (by decide); funext _ _; show (model s.regs.gpr[0], (), ()) = (model t.regs.gpr[0], (), ()); rw [h0], rfl, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Start.satisfiable
  works := works

end OpenDoor.pick
end
