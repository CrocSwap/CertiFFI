/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.pick_next.Proof
import OpenDoor.twice.Paths
import CertiFFI.Card.Entry.CallSafety.JointStack
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
import CertiFFI.Card.Entry.CallSafety.AnywhereCalls
import CertiFFI.Card.Entry.CallSafety.WorksVarsRules
import CertiFFI.Card.Entry.CallSafety.FrameSlots
import CertiFFI.Card.Entry.CallSafety.JointOfVars
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Walk.Pac.Machine
noncomputable section
namespace OpenDoor.pick_next
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.Entry.CallSafety
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 120000
set_option maxHeartbeats 3000000

/- One actual call with signing on, index 6 and last initially zero.
   The stack starts just above the four writable bytes of last. -/
namespace Example
abbrev base := 0x10000000#64
abbrev back := 0x3000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 :=
  (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def page (i : Nat) : BitVec 8 :=
  if 0x10000590 ≤ i ∧ i < 0x100005d4 then
    wordByte ((List.range listing.count).map listing.words) (i - 0x10000590)
  else if 0x10000580 ≤ i ∧ i < 0x10000588 then
    wordByte ((List.range twice.listing.count).map twice.listing.words) (i - 0x10000580)
  else if 0x100005f8 ≤ i then table.bytes[i - 0x100005f8]?.getD 0 else 0
def sites := [0x10000580, 0x10000584] ++ (List.range 17).map (0x10000590 + 4 * ·)
def mapping := Pac.On.mappingFor sites 0x100005f8 [0x10020]
abbrev machine := Pac.On.outputEnv page sites back 0x1002000c 20
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 6).setIfInBounds 30 back, 0x10020020, false, 0#2⟩
abbrev start := @Pac.On.state args mapping 0x10000590#64
theorem checked : Pac.On.valid mapping page sites back = true := by decide +kernel
theorem writable : mapping.outputOK 0x1002000c 20 = true := by decide +kernel
theorem still : seeReset start = start := @Pac.On.Mapping.reset args mapping 0x10000590#64
theorem safe : machine.Safe := Pac.On.outputSafe checked (by decide) (by decide +kernel)
theorem entered : At machine (Layout.pc (code base).pc listing 0) start :=
  Pac.On.initialAt (d := args) (i := 0x10000590) rfl checked (by decide +kernel)
theorem signing : Pac.Signing (seeReset start).regs := by
  rw [still]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold IsaWitness.ModelIface.Step.Pac.NotTrapped; decide +kernel

/-- The kernel's switch for signing is on. -/
theorem on : IsaWitness.ModelIface.Step.Pac.switchedOn (seeReset start).regs = true := by
  rw [still]; unfold IsaWitness.ModelIface.Step.Pac.switchedOn; decide +kernel

theorem top : Pac.topBit start = 48 := by
  unfold Pac.topBit
  rw [still, @Pac.On.Mapping.cfg args mapping 0x10000590#64]
  decide +kernel

/-- The return address has no bits from 48 on. -/
theorem ordinary : ∀ i, Pac.topBit start ≤ i → (start.regs.gpr[30]).getLsbD i = false := by
  intro i hi
  rw [top] at hi
  change (0x3000#64).getLsbD i = false
  by_cases q : i < 64
  · have : ∀ j : Fin 64, 48 ≤ j.val → (0x3000#64).getLsbD j.val = false := by decide
    exact this ⟨i, q⟩ hi
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem pick_code : ∀ i < listing.count, machine.code (Layout.pc (code base).pc listing i) (listing.words i) :=
  Pac.On.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel)
theorem twice_code : ∀ i < twice.listing.count, machine.code (Layout.pc (twice.code base).pc twice.listing i) (twice.listing.words i) :=
  Pac.On.links (bytes := page) (sites := sites) (pc := Layout.pc (twice.code base).pc twice.listing) (words := twice.listing.words) (count := twice.listing.count) (ret := back) (by decide +kernel)
/-- Two codes: which one a text is, is read off its number of instructions. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 17 then (code base).pc else (twice.code base).pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 17 then (code base).width else (twice.code base).width
def plan : AccessPlan := Layout.plan place widths [listing, twice.listing]
theorem fits : Layout.fits place [listing, twice.listing] = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code base :: header.reaches base) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := [listing, twice.listing]) (t := listing) fits (List.Mem.head _) pick_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := [listing, twice.listing]) (t := twice.listing) fits (List.Mem.tail _ (List.Mem.head _)) twice_code (by decide +kernel)⟩
theorem stack : StackGiven 16 machine start := by
  have b := Pac.On.byteBudget (d := args) (bytes := page) (sites := sites) (ret := back)
    0x10000590#64 writable 0x10020010 16 (by decide) (by decide) (by decide +kernel) rfl
  have w := Pac.On.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := back)
    0x10000590#64 writable 0x10020010 16 (by decide) (by decide)
  exact ⟨⟨⟨b.alignBot, b.alignBits, b.normal, b.w16, b.low, w.inW⟩, b.byte⟩, by decide, by decide, by decide⟩

theorem tableData : FileData start base [table] := by
  intro c hc
  cases List.mem_singleton.mp hc
  have r := Pac.On.readElement (d := args) mapping 0x10000590#64 0x100005f8 16
    (0x0000000b000000070000000500000003#128) rfl (by decide +kernel) (by decide +kernel)
  refine ⟨by decide, by decide, ⟨⟨r.low, r.normal⟩, fun i hi => Option.isSome_iff_exists.mpr ⟨_, r.bytes i hi⟩⟩, ?_⟩
  intro i hi j hj
  obtain rfl : j = 0 := by omega
  rw [Nat.one_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine (r.bytes i hi).trans ?_
  have e : ∀ k : Fin 16, some ((0x0000000b000000070000000500000003#128).extractLsb' (8*k.val) 8) =
      some ((table.bytes[k.val]?.getD 0).extractLsb' 0 8) := by decide +kernel
  exact e ⟨i, hi⟩

def held : header.Held := ⟨(), (), ((#v[0#32], ()), ()), (), (), (), ()⟩
theorem lastGiven : VariableGiven base last machine start held.vars.1 := by
  have r := Pac.On.readElement (d := args) mapping 0x10000590#64 0x1002000c 4 0#32 rfl
    (by decide +kernel) (by decide +kernel)
  have w := Pac.On.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := back)
    0x10000590#64 writable 0x1002000c 4 (by decide) (by decide)
  refine ⟨by decide, by decide, ⟨⟨⟨r.low, r.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, r.bytes j hj⟩⟩,
    ⟨?_, trivial⟩⟩, fun _ => ⟨⟨r.low, r.normal⟩, ?_, w.inW⟩⟩
  · intro i hi
    have : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact r.bytes
  · intro j hj
    have : j < 4 := hj
    change StoreAccess start (BitVec.ofNat 64 0x1002000c + BitVec.ofNat 64 j) 1
    rw [← BitVec.ofNat_add]
    exact (Pac.On.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := back)
      0x10000590#64 writable (0x1002000c+j) 1 (by omega) (by omega)).access

abbrev regions : List Memory.Area :=
  [⟨true, 0x10020010, 16⟩, ⟨false, 0x100005f8, 16⟩, ⟨true, 0x1002000c, 4⟩]
theorem apart : ApartAll [] regions := by
  intro i j hi hj lt
  have : j < 3 := hj
  have pairs : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by omega
  rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    exact .inr (.inl (by unfold Versions.Apart; decide +kernel +revert))

theorem call : Joint.Example header .anywhere true none none () (fun _ _ => True)
    (fun _ _ => 16) 16 (exactly value) := by
  refine ⟨base, plan, machine, start, nobody, (), held, ⟨by decide, by decide⟩, loaded, safe, Pac.On.det checked, entered,
    by decide, rfl, ⟨[], _, fun _ => rfl, rfl, trivial⟩, fun _ => ⟨signing, ordinary⟩, nofun, nofun,
    trivial, nofun, nofun, ⟨tableData, nofun, trivial, trivial, nofun, trivial, trivial, trivial, ⟨lastGiven, trivial⟩,
      trivial, trivial, trivial⟩, trivial, by decide, fun _ => stack, rfl, apart, fun _ => ?_, nofun, apart,
    nofun, nofun, nofun, fun _ => ⟨nofun, ⟨nofun, by decide, trivial⟩, trivial, trivial, nofun⟩, nofun,
    by unfold Header.Distinct; decide⟩
  unfold Header.Small
  decide +kernel
end Example
set_option maxHeartbeats 120000

/- Register calculations. The masked index has only four possibilities. -/
open Steps.pick_next
abbrev ix (x : BitVec 64) := x.extractLsb' 0 2

theorem table_word (x : BitVec 64) : table.word (4 * (ix x).toNat) 4 = entry x := by
  unfold entry ix
  generalize x.extractLsb' 0 2 = i
  exact (by decide +kernel : ∀ j : BitVec 2, table.word (4 * j.toNat) 4 =
    if j = 0#2 then 3 else if j = 1#2 then 5 else if j = 2#2 then 7 else 11) i

theorem masked (img : Image) (t : StateSnap) :
    (path0.after1 img t).g[0] = (ix t.g[0]).setWidth 64 := by
  unfold path0.after1
  rw [Vector.getElem_setIfInBounds_self]
  change KitL1.logicalImmG .LogicalOp_AND 0#5 (_ : BitVec 64) t.g = _
  have mask : (show BitVec 64 from ((LogicalImm.masks (⟨1,1,0,1,0,0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1) = 3#64 := by decide +kernel
  refine (congrArg (fun m : BitVec 64 => KitL1.logicalImmG .LogicalOp_AND 0#5 m t.g) mask).trans ?_
  simp [KitL1.logicalImmG, KitL1.logicalOperandG, LogicalImm.applyOp, Sail.BitVec.castWidth, KitL1.rd64G]
  unfold ix
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  change t.g[0].toNat &&& (2^2 - 1) = (t.g[0].toNat >>> 0 % 2^2) % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_zero]
  omega

theorem offset (g : Vector (BitVec 64) 31) (i : BitVec 2) (h : g[0] = i.setWidth 64) :
    regOffsetG 0 3 2 g = BitVec.ofNat 64 (4 * i.toNat) := by
  have r : KitL1.rd64G 0 g = g[0] := by simp [KitL1.rd64G]
  rw [regOffsetG, r, h]
  exact (by decide +kernel : ∀ j : BitVec 2,
    AddSubExtend.regValue (AddSubExtend.kind 3) 2 (j.setWidth 64) = BitVec.ofNat 64 (4 * j.toNat)) i

theorem load32 (x : BitVec 32) :
    IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth x) = x.setWidth 64 := by
  simp [IsaWitness.Forms.Impl.LdstKit.loadVal, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]

theorem shifted (g : Vector (BitVec 64) 31) (x y : BitVec 32)
    (hx : g[1] = x.setWidth 64) (hy : g[0] = y.setWidth 64) :
    (AddSubShift.result false false ⟨0,0,0,0,1,1⟩ (KitL1.onGpr g)).1 = (x+y).setWidth 64 := by
  have a : AddSubShift.rd32 1 (KitL1.onGpr g) = x := by
    simp [AddSubShift.rd32, KitL1.onGpr, hx, BitVec.extractLsb, low32]
  have b : AddSubShift.rd32 0 (KitL1.onGpr g) = y := by
    simp [AddSubShift.rd32, KitL1.onGpr, hy, BitVec.extractLsb, low32]
  change (ArmFull.Functions.AddWithCarry (AddSubShift.rd32 1 (KitL1.onGpr g))
    (AddSubShift.rd32 0 (KitL1.onGpr g) <<< (0 : Nat)) 0#1).1.setWidth 64 = _
  rw [a, b, IsaWitness.ModelIface.KitL1BitsM.awc32]
  simp

theorem store32 (g : Vector (BitVec 64) 31) (x : BitVec 32) (h : g[1] = x.setWidth 64) :
    Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 1 (KitL1.onGpr g)) = x := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData, KitL1.onGpr, Sail.BitVec.castWidth, h, BitVec.extractLsb, low32]

theorem twice_reg (img : twice.Image) (t : StateSnap) (x : BitVec 64)
    (h : t.g[0] = (entry x).setWidth 64) :
    (twice.Steps.twice.path0.out img t).g[0] = (entry x + entry x).setWidth 64 := by
  unfold twice.Steps.twice.path0.out twice.Steps.twice.path0.after0
  rw [Vector.getElem_setIfInBounds_self, KitL1.bitfieldG]
  have r : KitL1.operandG 32 0 t.g = entry x := by
    simp [KitL1.operandG, LogicalImm.operand, AddSubShift.rd32, KitL1.onGpr, h, Sail.BitVec.castWidth, BitVec.extractLsb, low32]
  change (Bitfield.result false true (KitL1.operandG 32 0 t.g) (KitL1.operandG 32 0 t.g)
    31 30 _ _).setWidth 64 = _
  rw [r]
  unfold entry
  split <;> first | decide +kernel | split <;> first | decide +kernel | split <;> decide +kernel

/- The actual two instructions of twice. Its argument here comes from the table. -/
def twiceValue (x : BitVec 64) : State → Memory.Ins [] → Rows [] →
    (.bits 0 0 64 : Answer).Value × Outs [] × Results [] :=
  fun _ _ _ => ((entry x + entry x).setWidth 64, (), ())

theorem twice_works (base x : BitVec 64) :
    Works (twice.code base) [] [] [] [] [] false 1 (.bits 0 0 64) []
      (fun s _ _ => s.regs.gpr[0] = (entry x).setWidth 64) (fun _ _ _ => 0) none (twiceValue x) := by
  intro plan E s l good det start _ xs _ ys _ arg _ _ _ _ low lr
  let o := twice.Steps.twice.path0.out (twice.image base) (twice.initial s)
  have keeps : Claim.Kept 1 s o.g := by
    intro j hj hj'
    exact Vector.getElem_setIfInBounds_ne hj (show 0 ≠ j by omega)
  obtain ⟨u, ran, here, snap, log⟩ := twice.Steps.twice.path0.body (img := twice.image base)
    l good det s (Memory.InAreas [⟨true, below s 0, 0⟩]) (twice.initial s) s start (twice.startSnap s)
  refine ⟨2, Finish.atRet (i := 1) (out := o) l good det (show Layout.retOK twice.listing 1 = true by decide +kernel)
    ran here snap log low lr (keeps 30 (by decide) (by decide)) (fun t h => ?_) rfl⟩
  refine ⟨o.g, o.V, h, keeps, ?_, nofun, fun _ _ => rfl, trivial, trivial⟩
  change reg 64 o.g 0 = (entry x + entry x).setWidth 64
  simpa [reg] using twice_reg (twice.image base) (twice.initial s) x arg

theorem call_site (base : BitVec 64) :
    Layout.callOK (code base).pc listing 12 ((twice.code base).pc + twice.listing.entry) = true := by
  change Layout.callOK (base + 0x590#64) listing 12 (base + 0x580#64 + 0#64) = true
  rw [BitVec.add_zero, SignedCall.callOK_shift]
  decide +kernel

theorem resumes (base : BitVec 64) :
    ∀ c ∈ [twice.code base], SignedCall.returnsToSigned c (Layout.pc (code base).pc listing 12 + 4#64) = true := by
  intro c hc
  cases List.mem_singleton.mp hc
  unfold code twice.code
  rw [SignedCall.pc_shift, BitVec.add_assoc, SignedCall.returnsToSigned_shift]
  decide +kernel
theorem argument (t : StateSnap) (mark : BitVec 64) (v old : BitVec 32) (img : Image) :
    (path0.out img t mark v old).g[0] = v.setWidth 64 := by
  change (((path0.after8 img t mark v).g.setIfInBounds 1 _).setIfInBounds 1 _)[0] = _
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, path0.after8, Vector.getElem_setIfInBounds_self, load32]

theorem increment (t : StateSnap) (mark : BitVec 64) (v old : BitVec 32) (img : Image) :
    (path0.after10 img t mark v old).g[1] = (old + v).setWidth 64 := by
  unfold path0.after10
  rw [Vector.getElem_setIfInBounds_self]
  apply shifted <;>
    simp (disch := decide) only [path0.after9, path0.after8, Vector.getElem_setIfInBounds_self,
      Vector.getElem_setIfInBounds_ne, load32]


/- The two addresses are relative to the image, even after the frame store. -/
section
variable {base : BitVec 64} (page : base.toNat % 4096 = 0)
variable (t : StateSnap)
  (mark : BitVec 64) (v old : BitVec 32)

theorem link_before (img : Image) (t : StateSnap) (j : Nat) (hj : j < 31) (hi : 2 ≤ j) :
    (path0.after3 img t).g[j] = t.g[j] := by
  change (((t.g.setIfInBounds 0 _).setIfInBounds 1 _).setIfInBounds 1 _)[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

include page in
theorem table_addr :
    let a := path0.after7 (image base) t mark
    baseOf a.g a.sp 1 + regOffsetG 0 3 2 a.g = table.start base + BitVec.ofNat 64 (4 * (ix t.g[0]).toNat) := by
  intro a
  have ind : a.g[0] = (ix t.g[0]).setWidth 64 := by
    change ((((((path0.after1 (image base) t).g.setIfInBounds 1 _).setIfInBounds 1 _).setIfInBounds 30 _).setIfInBounds 2 _).setIfInBounds 29 _)[0] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    exact masked _ _
  rw [offset _ _ ind]
  apply congrArg (fun z => z + BitVec.ofNat 64 (4 * (ix t.g[0]).toNat))
  change ((((path0.after3 (image base) t).g.setIfInBounds 30 _).setIfInBounds 2 _).setIfInBounds 29 _)[1] = _
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
  unfold path0.after3
  rw [Vector.getElem_setIfInBounds_self]
  unfold path0.after2
  rw [show site (image base) 2 = base + BitVec.ofNat 64 0x598 from pc_moved (i := 2) (addr := 0x590) (t := Steps.pick_next.listing) rfl]
  exact adrp_add_moved page _ ⟨0,0,1⟩ 0x598 _ _ _ 1 1 1528 (dist := 0x5f8) rfl (by decide) (by decide +kernel)

include page in
theorem last_addr :
    let a := path0.after8 (image base) t mark v
    baseOf a.g a.sp 2 + BitVec.ofInt 64 12 = last.start base := by
  intro a
  change (((path0.after6 (image base) t mark).g.setIfInBounds 29 _).setIfInBounds 0 _)[2] + _ = _
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
  unfold path0.after6
  change ((path0.after5 (image base) t mark).g.setIfInBounds 2 _)[2] + BitVec.ofInt 64 12 = _
  rw [Vector.getElem_setIfInBounds_self,
    show site (image base) 6 = base + BitVec.ofNat 64 0x5a8 from pc_moved (i := 6) (addr := 0x590) (t := Steps.pick_next.listing) rfl]
  exact adrp_off_moved page _ ⟨0,8,2⟩ 0x5a8 _ 12 (dist := 0x2000c) (by decide +kernel)

include page in
theorem store_addr :
    let a := path0.after10 (image base) t mark v old
    baseOf a.g a.sp 2 + BitVec.ofInt 64 12 = last.start base := by
  intro a
  change (((path0.after8 (image base) t mark v).g.setIfInBounds 1 _).setIfInBounds 1 _)[2] + _ = _
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
  exact last_addr page t mark v

include page in
theorem updated :
    (path0.out (image base) t mark v old).V =
    patch (path0.after7 (image base) t mark).V (last.start base) 4
      (fun i => (old + v).extractLsb' (8 * i) 8) := by
  unfold path0.out path0.after11
  dsimp only
  rw [store_addr page t mark v old, store32 (path0.after10 (image base) t mark v old).g (old + v) (increment t mark v old (image base))]
  rfl

theorem before_call_keeps (img : Image) (j : Nat) (hj : j < 31) (hi : 18 ≤ j) (n29 : j ≠ 29) (n30 : j ≠ 30) :
    (path0.out img t mark v old).g[j] = t.g[j] := by
  change ((((((((path0.after3 img t).g.setIfInBounds 30 _).setIfInBounds 2 _).setIfInBounds 29 _).setIfInBounds 0 _).setIfInBounds 1 _).setIfInBounds 1 _))[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact link_before img t j hj (by omega)
end
set_option maxHeartbeats 700000

abbrev touched (base : BitVec 64) (s : State) : List Memory.Area :=
  [⟨true, below s 16, 16⟩, ⟨false, table.start base, 16⟩, ⟨true, last.start base, 4⟩]

theorem outside_store {V U : Bytes} {p q : BitVec 64} {n : Nat}
    (h : Versions.Effect V U p n) (far : ¬ Claim.bytes p n q) : U q = V q :=
  h q (Nat.le_of_not_lt fun near => far ⟨(q-p).toNat, near, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact (BitVec.sub_add_cancel _ _).symm⟩)

def outcome (x : Args) (_ : Memory.Ins []) (_ : Rows []) (zs : Before [last]) :
    (.bits 0 0 32 : Answer).Value × Outs [] × Results [] × After [last] :=
  (entry (x 0) + entry (x 0) + 1, (), (), ((#v[zs.1.1[0] + entry (x 0)], ()), ()))

theorem works (base : BitVec 64) (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) :
    WorksVars true base [table] [last] (code base) [twice.code base] [] [] [] [] true 18 (.bits 0 0 32) []
      (fun _ _ _ _ => True) (fun _ _ _ _ => 16) none outcome := by
  intro plan E s loaded good det start signs file _ xs _ ys _ zs given _ _ _ _ lent apart retLow lr
  obtain ⟨sign, user⟩ := signs rfl
  obtain ⟨placed, known⟩ := loaded
  have l : Steps.pick_next.Loaded (image base) plan E := placed
  have var : VariableGiven base last E s zs.1 := given.1
  have stack : StackGiven 16 E s := lent (show 16 ≠ 0 by decide)
  have grant := stack.bytes
  let t := initial s
  let mark := Pac.linkAt s t.g[30] t.sp
  let x := t.g[0]
  let v := entry x
  let old : BitVec 32 := zs.1.1[0]
  let b := below s 16
  let a := path0.after7 (image base) t mark
  let out := path0.out (image base) t mark v old
  have all : ApartAll [] (touched base s) := apart
  have stackArea : (⟨true, b, 16⟩ : Memory.Area) ∈ touched base s := List.mem_cons_self ..
  have tableArea : (⟨false, table.start base, table.bytes.length⟩ : Memory.Area) ∈ touched base s :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have lastArea : (⟨true, last.start base, 4⟩ : Memory.Area) ∈ touched base s :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have stackTable : ∀ q, Claim.bytes b 16 q → ¬ Claim.bytes (table.start base) 16 q :=
    fun _ p q => PathCall.apart_bytes all (i := 0) (j := 1) (show 0 < 3 by decide) (show 1 < 3 by decide) (by decide) (.inl rfl) p q
  have stackLast : ∀ q, Claim.bytes b 16 q → ¬ Claim.bytes (last.start base) 4 q :=
    fun _ p q => PathCall.apart_bytes all (i := 0) (j := 2) (show 0 < 3 by decide) (show 2 < 3 by decide) (by decide) (.inl rfl) p q
  have wide {p : BitVec 64} {n al : Nat} (h : SpanAt (KitMem.InFootX b 16) p n al) :
      SpanAt (Memory.InAreas (touched base s)) p n al :=
    ⟨h.low, h.aligned, fun i hi => ⟨_, stackArea, h.covers i hi⟩⟩

  -- PACIASP and STP save the signed link and x29.
  let f := path0.after4 (image base) t mark
  have top : f.sp = b + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc : f.sp + LoadStore.StpPre.offset ⟨1,126,30,31,29⟩ = b + BitVec.ofNat 64 0 :=
    FrameSlots.move top (by decide +kernel)
  have acc := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc
  have frame : Versions.Effect (memory s) a.V b 16 :=
    FrameSlots.effect (V := t.V) (U := t.V) (j := 0) (size := 16) (n := 16) (fun _ _ => rfl)
      (by decide) (by decide) loc
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr f.g))
        (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr f.g))).extractLsb' (8 * j) 8)
  have fp : f.g[29] = t.g[29] := by
    unfold f path0.after4
    rw [Vector.getElem_setIfInBounds_ne _ (by decide)]
    exact link_before _ _ _ _ (by decide)
  have signed : f.g[30] = mark := Vector.getElem_setIfInBounds_self ..
  have slots := FrameSlots.storePair (V := t.V)
    ((Versions.storeReg f.g 29 (by decide)).trans fp)
    ((Versions.storeReg f.g 30 (by decide)).trans signed) loc
  have pair : Saved.Spill a.V (b + BitVec.ofNat 64 0) 8 t.g[29] ∧
      Saved.Spill a.V (b + BitVec.ofNat 64 8) 8 mark := slots

  -- Both reads still see the entry values, since the frame is separate.
  have tab := file.at_entry (V := a.V) (List.mem_singleton_self table) tableArea page low
    (by decide) (k := 4) (n := 4) (by decide) (by decide) rfl (ix x).isLt
    (fun q h => outside_store frame (fun p => stackTable q p h))
  rw [table_word x] at tab
  have addr8 := table_addr page t mark
  have addr9 := last_addr page t mark v
  have addr11 := store_addr page t mark v old
  have aligned : (last.start base).toNat % 4 = 0 := by
    rw [Variable.start_toNat var.low]
    change (base.toNat + 0x2000c) % 4 = 0
    omega
  have span : SpanAt (Memory.InAreas (touched base s)) (last.start base) 4 4 :=
    ⟨var.read.1.low, aligned, fun i hi => ⟨_, lastArea, i, hi, rfl⟩⟩
  have original : Versions.wordView (memory s) (last.start base + BitVec.ofNat 64 0) 4 old :=
    var.read.2.1 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at original
  have read : ReadOK s a.V (last.start base) 4 old :=
    ⟨fun i hi => (outside_store frame (fun p => stackLast _ p ⟨i, hi, rfl⟩)).trans (original i hi),
     var.read.1.normal, var.read.1.low⟩
  have link3 := link_before (image base) t 30 (by decide) (by decide)
  obtain ⟨u, path, here, ⟨snap, key⟩, log⟩ := path0.body l good det s (Memory.InAreas (touched base s)) sign t mark v old
    (by rw [link3]; rfl) (by rw [link3]; exact user) (wide acc.1) (FrameSlots.aligned grant 1 (by decide) top) acc.2
    (by rw [addr8]; exact tab.1) (by rw [addr8]; exact tab.2)
    (by rw [addr9]; exact span) (by rw [addr9]; exact read)
    (by rw [addr11]; exact span) (by rw [addr11]; exact (var.write rfl).writeNormalOK)
    s start ⟨startSnap s, Pac.SameKey.refl s⟩

  -- The store writes the sum modulo 2^32 and leaves the signed pair intact.
  have changed : Versions.Effect a.V out.V (last.start base) 4 := by
    unfold out
    rw [updated page t mark v old]
    exact Versions.Effect.ofPatch _ _ _ _
  have newLast : Saved.Spill out.V (last.start base) 4 (old + v) := by
    unfold out
    rw [updated page t mark v old]
    exact Saved.Spill.store _ _ _ _ (by decide)

  -- BL, twice's two instructions, and the same signing key on return.
  have fits : allFit [twice.code base] = true :=
    SignedCall.allFit_moved (fcs := [⟨0x580, twice.listing, twice.width⟩]) (by decide +kernel) page low
  have keys : SignedCall.allKeysOk [twice.code base] = true :=
    (by decide +kernel : SignedCall.allKeysOk [twice.code 0] = true)
  obtain ⟨called, d, w, n, enter, _, _, ran, log1, atD, snapW, keyW, left⟩ :=
    SignedCall.callWorksKeepKey (scope := Memory.InAreas (touched base s)) (i := 12) (out := out)
      (f := twice.code base) (reaches := []) placed good det known (show 0 < 2 by decide) (call_site base)
      (resumes base) fits keys (word_key 12 (by decide)) sign here snap key (twice_works base x)
      (by decide) () ()
      (fun _ e => ⟨nofun, trivial, trivial, (e.regs.regs 0 (by decide) (by decide)).trans (argument t mark v old (image base)),
        nofun, by intro i j hi hj lt; have : j < 1 := hj; omega⟩)
      (by
        rintro _ _ q ⟨area, m, i, hi, _⟩
        cases List.mem_singleton.mp m
        exact absurd (show i < 0 from hi) (Nat.not_lt_zero _))
  have same : w.V = out.V := by
    apply funext
    intro q
    apply left.others
    rintro area m _ ⟨i, hi, _⟩
    cases List.mem_singleton.mp m
    exact absurd (show i < 0 from hi) (Nat.not_lt_zero _)
  have doubled : w.g[0] = (v + v).setWidth 64 := by
    have res : reg 64 w.g 0 = (v + v).setWidth 64 := left.result
    simpa [reg] using res
  have at13 : At E (site (image base) 13) d := by
    have next : Layout.pc (code base).pc listing 12 + 4#64 = site (image base) 13 := by
      change Layout.pc (code base).pc listing 12 + 4#64 = Layout.pc (code base).pc listing 13
      simp [Layout.pc, BitVec.add_assoc]
    exact next ▸ atD

  -- LDP retrieves the saved pair. AUTIASP uses the original SP.
  have frameSame : ∀ i < 16, w.V (b + BitVec.ofNat 64 i) = a.V (b + BitVec.ofNat 64 i) :=
    fun i hi => (congrFun same _).trans (outside_store changed (stackLast _ ⟨i, hi, rfl⟩))
  have lo : Saved.Spill w.V (b + BitVec.ofNat 64 0) 8 t.g[29] := pair.1.carry fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frameSame _ (by omega)
  have high : Saved.Spill w.V (b + BitVec.ofNat 64 (0+8)) 8 mark := pair.2.carry fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frameSame _ (by omega)
  have spW : (path1.after13 (image base) w).sp = b + BitVec.ofNat 64 0 := left.sp.trans loc
  have acc14 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) spW
  have restored : (path1.after14 (image base) w t.g[29] mark).sp = t.sp :=
    (FrameSlots.move spW (by decide +kernel)).trans top.symm
  obtain ⟨z, path2, atZ, ⟨snapZ, _⟩, log2⟩ := path1.body l good det s (Memory.InAreas (touched base s)) sign w
    t.g[29] mark t.g[30] (wide acc14.1) (FrameSlots.aligned grant 0 (by decide) spW)
    (FrameSlots.readPair grant (by decide) spW lo high)
    (by rw [restored]; exact Vector.getElem_setIfInBounds_self ..) user d at13 ⟨snapW, keyW⟩
  let o := path1.out (image base) w t.g[29] mark t.g[30]
  have keeps : KeptAbi true 18 s o.g := by
    intro j hj ge n18
    change ((((w.g.setIfInBounds 0 _).setIfInBounds 29 t.g[29]).setIfInBounds 30 mark).setIfInBounds 30 t.g[30])[j] = t.g[j]
    by_cases n30 : j = 30
    · subst j; simp
    by_cases n29 : j = 29
    · subst j; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (left.saved j hj (by omega) n30 nofun).trans (before_call_keeps t mark v old (image base) j hj ge n29 n30)
  have answer : o.g[0] = (v + v + 1).setWidth 64 := by
    unfold o path1.out path1.after15 path1.after14 path1.after13
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    exact addImmW w.g _ _ 0 0 1 (by decide) doubled
  refine ⟨_, Finish.atRet (i := 16) (out := o) l good det (by decide +kernel)
    ((path.append ran).append path2) atZ snapZ ((log.append log1).append log2) retLow lr
    (keeps 30 (by decide) (by decide) (by decide)) (fun dst h => ?_) rfl⟩
  refine ⟨o.g, o.V, ⟨h.1, h.2.1, h.2.2.1.trans restored, trivial, h.2.2.2.2⟩, keeps, ?_, nofun,
    ?_, trivial, trivial, ⟨⟨⟨?_, trivial⟩, ?_⟩, trivial⟩⟩
  · change slice o.g 0 32 0 = v + v + 1
    rw [slice_reg _ 0 32 (.inr (.inl rfl))]
    simp [reg, answer, low32]
  · change Memory.OthersUnchanged s (touched base s) w.V
    intro q far
    exact (congrFun same q).trans ((outside_store (q := q) changed (far ⟨true, last.start base, 4⟩ lastArea rfl)).trans
      (outside_store (q := q) frame (far ⟨true, b, 16⟩ stackArea rfl)))
  · intro i hi
    have : i < 1 := hi
    obtain rfl : i = 0 := by omega
    change Versions.wordView w.V (last.start base + BitVec.ofNat 64 0) 4 (old+v)
    rw [same, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact newLast
  · intro j hj no
    exact absurd ⟨_, List.mem_cons_self .., Nat.zero_le _, hj⟩ no

theorem joint (base : BitVec 64) (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) :
    WorksJoint header () base (fun _ _ => True) (fun _ _ => 16) none (exactly value) :=
  Joint.ofVars (code := code) (reaches := fun b => [twice.code b]) (works base page low)

theorem places (base : BitVec 64) (_page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) :
    MemoryOutside header base ∧ AssumedOutside header base ∧ PlacesInside header base := by
  have bound (f : Code) (mf : f ∈ [code base, twice.code base]) :
      (Layout.pc f.pc f.text 0).toNat + 4 * f.text.count ≤ base.toNat + 0x5f8 := by
    rcases List.mem_cons.mp mf with rfl | m
    · change (Layout.pc (base + 0x590#64) listing 0).toNat + 4 * 17 ≤ _
      rw [SignedCall.pc_shift, show Layout.pc 0x590#64 listing 0 = 0x590#64 by decide +kernel, BitVec.toNat_add]
      change (base.toNat + 0x590) % 2^64 + 4 * 17 ≤ _
      omega
    · cases List.mem_singleton.mp m
      change (Layout.pc (base + 0x580#64) twice.listing 0).toNat + 4 * 2 ≤ _
      rw [SignedCall.pc_shift, show Layout.pc 0x580#64 twice.listing 0 = 0x580#64 by decide +kernel, BitVec.toNat_add]
      change (base.toNat + 0x580) % 2^64 + 4 * 2 ≤ _
      omega
  refine ⟨⟨?_, ?_⟩, nofun, nofun⟩
  · intro c mc f mf
    have e : c = table := List.mem_singleton.mp mc
    subst c
    right
    rw [Constant.start_toNat (by decide) low]
    exact bound f mf
  · intro v mv f mf
    cases List.mem_singleton.mp mv
    right
    have hi : base.toNat + last.at_ + last.size ≤ 2^55 := by change base.toNat + 0x2000c + 4 ≤ _; omega
    rw [Variable.start_toNat hi]
    exact Nat.le_trans (bound f mf) (Nat.add_le_add_left (by decide) _)

theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) := by
  exact {
    sound := by decide +kernel
    settled := nofun
    fair := fun _ => trivial
    outside := places
    aligned := fun _ _ _ => (by decide +kernel : alignedIn [] [] (code 0) [twice.code 0] = true)
    byArguments := by decide +kernel
    dataAligned := rfl
    bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl _, rfl⟩
    told := rfl
    shiftsTold := rfl
    returns := ⟨(), Example.call⟩
    leaves := fun i => i.elim0
    pointers := fun k a h _ => by cases h
    works := fun _ base page low => joint base page low
  }
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) := result
end OpenDoor.pick_next
end
#print axioms OpenDoor.pick_next.result
