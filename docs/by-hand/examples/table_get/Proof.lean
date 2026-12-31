/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.table_get
import OpenDoor.table_get.Paths
import CertiFFI.Card.Entry.CallSafety.ShapeTail
import CertiFFI.Card.Entry.CallSafety.ListMemory
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.DivideValue
noncomputable section
namespace OpenDoor.table_get
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false
open Steps.table_get
open IsaWitness.Release.Export
abbrev W := BitVec 64
abbrev G := Vector W 31
abbrev rng : Ranges := [(1,2^64-1)]
abbrev T : TailSpec := { offset := 8, elemSize := 8, elemAlign := 8, len := .inField 0 8 rng,
                          links := [{offset := 0,target := 1}] }
abbrev K : NodeKind := {size := 8, align := 8, tail := some T}
abbrev Entry : NodeKind := {size := 24, align := 8, links := [{offset := 0,target := 1}],
                            parts := [⟨8,8,1,[]⟩,⟨16,8,1,[]⟩]}
abbrev D : ShapeDesc := ⟨[K,Entry],[{place := .reg 0,target := 0}]⟩
abbrev Row := NodeContent Entry
abbrev Table := AddrTable D.kinds
abbrev slots (t : NodeContent K) : List (RecordContent T) := t.tail
abbrev label (x : Row) : W := x.parts.1[0]
abbrev data (x : Row) : W := x.parts.2.1[0]
abbrev entries (c : ShapeContents D) : List Row := c.nodes.2.1
def inputs : List RegBits := [⟨1,0,64,[]⟩,⟨2,0,64,[]⟩]

/-- The table is non-null and next links go forward. Entries need not
be in the right slot. Keys may repeat and two slots may share an entry. -/
def allowed (c : ShapeContents D) := c.firsts.1.to ≠ none ∧
  ∀ i (hi : i < (entries c).length) j, (entries c)[i].links.1.to = some j → i < j

/-- Compare before following next, so the first match wins. The row count
bounds the number of visits and the null case returns the caller's default. -/
def walk (xs : List Row) (key fallback : W) : Nat → Option Nat → W × Nat
  | 0, _ => (fallback,0)
  | _+1, none => (fallback,0)
  | n+1, some i =>
    match xs[i]? with
    | none => (fallback,0)
    | some x =>
      if label x = key then (data x,4)
      else
        let z := walk xs key fallback n x.links.1.to
        (z.1,5 + z.2)

def bucket (c : ShapeContents D) (key : W) : Option Nat :=
  match c.firsts.1.to with
  | none => none
  | some i =>
    match c.nodes.1[i]? with
    | none => none
    | some t =>
      let rs := slots t
      (rs[key.toNat % rs.length]?).bind (fun r => r.links.1.to)

def search (s : State) (c : ShapeContents D) : W × Nat :=
  let root := bucket c s.regs.gpr[1]
  let z := walk (entries c) s.regs.gpr[1] s.regs.gpr[2] (entries c).length root
  (z.1, ((if root = none then 9 else 8) + z.2) + 1)

theorem sound : shapeSound [] D = true := by decide +kernel
abbrev scope (c : ShapeContents D) (ad : Table) := InAreas (shapeAreas D c ad)

theorem quotient (g : G) :
    CertiFFI.Card.Walk.Divide.value true (Divide.Udiv.operands ⟨1,2,1,3⟩) g = g[1] / g[2] := by
  change KitL1.rd64G 1 g / KitL1.rd64G 2 g = _
  rw [WordResult.read64 g 1 (by decide),WordResult.read64 g 2 (by decide)]
  rfl

theorem subtract (g : G) :
    mulVal (Multiply.Msub.op ⟨1,2,1,3,3⟩) (Multiply.Msub.operands ⟨1,2,1,3,3⟩) g =
      g[1] - g[3]*g[2] := by
  refine (DivideValue.msub64 (KitL1.rd64G 1 g) (KitL1.rd64G 3 g) (KitL1.rd64G 2 g)).trans ?_
  rw [WordResult.read64 g 1 (by decide),WordResult.read64 g 3 (by decide),WordResult.read64 g 2 (by decide)]
  rfl

abbrev copies (g : G) := (g.setIfInBounds 4 g[0]).setIfInBounds 0 g[2]
abbrev divided (g : G) (v : W) :=
  (((copies g).setIfInBounds 2 v).setIfInBounds 3 (g[1] / v)).setIfInBounds 3 (g[1] % v)

theorem copyRegs (z : StateSnap) : (path0.after1 image z).g = copies z.g := by
  dsimp only [path0.after1,path0.after0]
  rw [Transfer.copyX _ _ _ (by decide),Transfer.copyX _ _ _ (by decide)]
  change (z.g.setIfInBounds 4 z.g[0]).setIfInBounds 0 ((z.g.setIfInBounds 4 z.g[0])[2]) = _
  simp [copies]

theorem remRegs (z : StateSnap) (v : W) : (path0.after4 image z v).g = divided z.g v := by
  dsimp only [path0.after4,path0.after3,path0.after2]
  rw [subtract,quotient,copyRegs,Transfer.loadX]
  simp [copies,divided,DivideValue.foldRemainder]

abbrev shifted (g : G) (v : W) :=
  (divided g v).setIfInBounds 3 (g[0] + ((g[1] % v) <<< (3 : Nat)))

theorem addressRegs (z : StateSnap) (v : W) : (path0.after5 image z v).g = shifted z.g v := by
  dsimp only [path0.after5]
  rw [Scalar.addLslX _ _ _ _ _ (by decide) (by decide),remRegs]
  change (divided z.g v).setIfInBounds 3 ((divided z.g v)[4] + ((divided z.g v)[3] <<< (3 : Nat))) = _
  simp [shifted,divided,copies]

theorem address (z : StateSnap) (n : Nat) (hn : n < 2^64) :
    (path0.after5 image z (BitVec.ofNat 64 n)).g[3] + 8 =
    z.g[0] + BitVec.ofNat 64 (8 + 8*(z.g[1].toNat % n)) := by
  rw [addressRegs]
  have rem : z.g[1] % BitVec.ofNat 64 n = BitVec.ofNat 64 (z.g[1].toNat % n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) z.g[1].isLt)).symm
  have sh (j : Nat) : BitVec.ofNat 64 j <<< (3 : Nat) = BitVec.ofNat 64 (8*j) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow,Nat.mul_comm,BitVec.ofNat_mul]
    rfl
  simp only [shifted,Vector.getElem_setIfInBounds_self,rem,sh,BitVec.add_assoc]
  rw [Nat.add_comm,BitVec.ofNat_add]
  rfl

theorem slotRegs (z : StateSnap) (v w : W) :
    (path0.after6 image z v w).g = (shifted z.g v).setIfInBounds 3 w := by
  dsimp only [path0.after6]
  rw [Transfer.loadX,addressRegs]

variable {s : State} {c : ShapeContents D} {ad : Table} {P : W → Prop} {b : W}
abbrev Enc (ad : Table) (v : LinkVal 0) (w : W) :=
  v.encode? D.kinds ad 1 0 0 = some w

theorem plain {ks : List NodeKind} {a : AddrTable ks} {target : Nat} {v : LinkVal 0} {w : W}
    (e : v.encode? ks a target 0 0 = some w) :
    match v.to with
    | none => w = 0
    | some i => AddrTable.lookup ks a target i = some w := by
  rcases v with ⟨v,z⟩
  have ez : z = 0 := Linear.zeroTag
  subst z
  cases v with
  | none => exact (Option.some.inj e).symm
  | some i =>
    change (AddrTable.lookup ks a target i).map (fun a => encodeLink (some a) 0 0 0) = some w at e
    change AddrTable.lookup ks a target i = some w
    cases h : AddrTable.lookup ks a target i <;> simp [h,encodeLink] at e ⊢
    exact e

theorem decode {v : LinkVal 0} {w : W} (e : Enc ad v w) :
    match v.to with
    | none => w = 0
    | some i => ad.2.1[i]? = some w := by
  have pos := plain e
  cases q : v.to <;> rw [q] at pos <;> exact pos

theorem isNull (hg : ShapeGivenAt D s c ad) {v : LinkVal 0} {w : W}
    (e : Enc ad v w) : w = 0 ↔ v.to = none := by
  have pos := decode e
  cases q : v.to with
  | none => rw [q] at pos; exact iff_of_true pos rfl
  | some i =>
    rw [q] at pos
    obtain ⟨ha,eq⟩ := List.getElem?_eq_some_iff.mp pos
    have le : ad.2.1.length = (entries c).length := hg.nodes.2.2.2.1
    have hi : i < (entries c).length := by omega
    have nz := (hg.nodes.2.2.2.2.2.1 i ha hi).1
    exact iff_of_false (fun z => nz (eq.trans z)) (by simp)

theorem reads (hg : ShapeGivenAt D s c ad) (ok : allowed c) :
    ∃ (n : Nat) (v : LinkVal 0) (w : W), n < 2^64 ∧ v.to = bucket c s.regs.gpr[1] ∧
      Enc ad v w ∧
      TailRead.Load s (scope c ad) (s.regs.gpr[0]+0) 8 (BitVec.ofNat 64 n) ∧
      TailRead.Load s (scope c ad)
        (s.regs.gpr[0] + BitVec.ofNat 64 (8+8*(s.regs.gpr[1].toNat % n))) 8 w := by
  obtain ⟨w,e,h⟩ := hg.firsts.1
  have ptr : s.regs.gpr[0] = w := h
  have pos := plain (ks := D.kinds) (a := ad) (target := 0) (v := c.firsts.1) e
  cases q : c.firsts.1.to with
  | none => exact (ok.1 q).elim
  | some i =>
    rw [q] at pos
    change ad.1[i]? = some w at pos
    obtain ⟨ha,eq⟩ := List.getElem?_eq_some_iff.mp pos
    have le : ad.1.length = c.nodes.1.length := hg.nodes.1
    have hi : i < c.nodes.1.length := by omega
    let t := c.nodes.1[i]
    let rs := slots t
    have valid : rng.has rs.length := (hg.valid.1 t (List.getElem_mem hi)).2.1
    have positive : 0 < rs.length := by
      rcases valid with h | ⟨r,hr,lo,_⟩
      · contradiction
      · simp only [rng,List.mem_singleton] at hr
        subst r
        exact lo
    have ht : TailRead.Here s D ad (scope c ad) 8 8 [] [] T w t.parts t.links rs :=
      TailRead.cell hg sound (k := K) (i := i) (x := t) (b := w) (.here ha hi eq rfl)
    obtain ⟨bound,rd⟩ := TailRead.count ht (o := 0) (n := 8) (r := rng) rfl rfl
    let j := s.regs.gpr[1].toNat % rs.length
    have hj : j < rs.length := Nat.mod_lt _ positive
    obtain ⟨_,a,enc,slot⟩ := TailRead.link ht j hj (l := {offset := 0,target := 1})
      (v := rs[j].links.1) .head
    refine ⟨rs.length,rs[j].links.1,a,bound,?_,enc,by rw [ptr]; exact rd,by rw [ptr]; exact slot⟩
    simp only [bucket,q,List.getElem?_eq_getElem hi]
    change _ = (rs[j]?).bind (fun r => r.links.1.to)
    rw [List.getElem?_eq_getElem hj]
    rfl

def Inv (s : State) (b : W) (u : State) : Prop :=
  ∃ z, atSnap s z u ∧ z.sp = s.regs.SP_EL0 ∧ z.V = memory s ∧ Kept 5 s z.g ∧
    z.g[0] = s.regs.gpr[2] ∧ z.g[1] = s.regs.gpr[1] ∧ z.g[3] = b
def Done (s : State) (ans : W) (u : State) : Prop :=
  ∃ z, atSnap s z u ∧ z.sp = s.regs.SP_EL0 ∧ z.V = memory s ∧ Kept 5 s z.g ∧ z.g[0] = ans

abbrev cursor (w : W) := site image (if w = 0 then 15 else 11)

theorem cmp (g : G) :
    (AddSubShift.result true true ⟨1,0,1,0,4,31⟩ (KitL1.onGpr g)).2 =
      FlagValue.arithmetic true g[4] g[1] := by
  change FlagValue.arithmetic true (KitL1.rd64G 4 g) (KitL1.rd64G 1 g <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero,WordResult.read64 g 4 (by decide),WordResult.read64 g 1 (by decide)]
  rfl

theorem comparison (z : StateSnap) (k : W) :
    (path2.after12 image z k).fl = some (FlagValue.arithmetic true k z.g[1]) := by
  dsimp only [path2.after12,path2.after11]
  rw [cmp,Transfer.loadX]
  simp

theorem afterCmp (z : StateSnap) (k : W) :
    (path2.after13 image z k).g = z.g.setIfInBounds 4 k := by
  dsimp only [path2.after13,path2.after12,path2.after11]
  rw [Transfer.loadX]
  ext i hi
  rw [Vector.getElem_setIfInBounds_ne hi (by omega)]

section
variable {plan : AccessPlan} {E : Env} (l : Steps.table_get.Loaded image plan E)
  (good : E.Safe) (det : CodeDet E.code)
include l good det

theorem enter {n : Nat} {w : W} (hn : n < 2^64)
    (count : TailRead.Load s P (s.regs.gpr[0]+0) 8 (BitVec.ofNat 64 n))
    (slot : TailRead.Load s P
      (s.regs.gpr[0] + BitVec.ofNat 64 (8+8*(s.regs.gpr[1].toNat % n))) 8 w) :
    RecordedContractN plan E P (if w = 0 then 9 else 8) (site image 0) (cursor w)
      (atSnap s (initial s)) (Inv s w) := by
  let z := initial s
  let v := BitVec.ofNat 64 n
  let y := path0.out image z v w
  have ptr : (path0.after1 image z).g[4] = s.regs.gpr[0] := by rw [copyRegs]; simp [copies,z,initial]
  have addr : (path0.after5 image z v).g[3] + 8 =
      s.regs.gpr[0] + BitVec.ofNat 64 (8+8*(s.regs.gpr[1].toNat % n)) := address z n hn
  rw [← ptr] at count
  rw [← addr] at slot
  have regs : y.g = (shifted z.g v).setIfInBounds 3 w := slotRegs z v w
  have cur : y.g[3] = w := by rw [regs]; simp
  have test : cbzIsZero 1 3 (path0.after6 image z v w).g = decide (w = 0) :=
    CompareValue.cbzX _ 3 (by decide) cur
  have body : RecordedContractN plan E P (if w = 0 then 9 else 8) (site image 0) (cursor w)
      (atSnap s z) (atSnap s y) := by
    unfold cursor
    split
    next eq =>
      refine path1.body (img := image) l good det s P z v w count.1 count.2 slot.1 slot.2 ?_
      change (!cbzIsZero 1 3 (path0.after6 image z v w).g) = false
      rw [test,decide_eq_true eq]; rfl
    next ne =>
      refine path0.body (img := image) l good det s P z v w count.1 count.2 slot.1 slot.2 ?_
      rw [test,decide_eq_false ne]; rfl
  intro u here snap
  obtain ⟨t,go,there,out,log⟩ := body u here snap
  refine ⟨t,go,there,⟨y,out,rfl,rfl,?_,?_,?_,cur⟩,log⟩
  · intro i hi h
    rw [regs]
    simp (disch := omega) only [shifted,divided,copies,Vector.getElem_setIfInBounds_ne]
    rfl
  all_goals rw [regs]; simp [shifted,divided,copies,z,initial]

theorem hit {k val : W} (key : TailRead.Load s P (b+8) 8 k)
    (value : TailRead.Load s P (b+16) 8 val) (eq : k = s.regs.gpr[1]) :
    RecordedContractN plan E P 4 (site image 11) (site image 15) (Inv s b) (Done s val) := by
  intro u here inv
  obtain ⟨z,snap,sp,mem,same,_,q,cur⟩ := inv
  have loc : (path2.after13 image z k).g[3] = b := by rw [afterCmp]; simp [cur]
  obtain ⟨sk,rk⟩ := key
  obtain ⟨sv,rv⟩ := value
  rw [← mem] at rk rv
  rw [← cur] at sk rk
  rw [← loc] at sv rv
  have guard : ∃ fl, (path2.after12 image z k).fl = some fl ∧ condHolds 1 fl = false :=
    ⟨_,comparison z _,(CompareValue.sub_ne (.inr rfl) k z.g[1]).trans
      (decide_eq_false (fun h => h (eq.trans q.symm)))⟩
  obtain ⟨v,go,there,out,log⟩ := path4.body (img := image) l good det s P z
    k val sk rk guard sv rv u here snap
  have regs : (path4.out image z k val).g =
      (z.g.setIfInBounds 4 k).setIfInBounds 0 val := by
    change (path2.after13 image z k).g.setIfInBounds 0
      (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth val)) = _
    rw [afterCmp,Transfer.loadX]
  refine ⟨v,go,there,⟨_,out,sp,mem,?_,?_⟩,log⟩
  · intro i hi h
    rw [regs]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact same i hi h
  · rw [regs]; simp

theorem miss {k w : W} (key : TailRead.Load s P (b+8) 8 k)
    (nx : TailRead.Load s P (b+0) 8 w) (ne : k ≠ s.regs.gpr[1]) :
    RecordedContractN plan E P 5 (site image 11) (cursor w) (Inv s b) (Inv s w) := by
  intro u here inv
  obtain ⟨z,snap,sp,mem,same,d,q,cur⟩ := inv
  have loc : (path2.after13 image z k).g[3] = b := by rw [afterCmp]; simp [cur]
  obtain ⟨sk,rk⟩ := key
  obtain ⟨sn,rn⟩ := nx
  rw [← mem] at rk rn
  rw [← cur] at sk rk
  rw [← loc] at sn rn
  have guard : ∃ fl, (path2.after12 image z k).fl = some fl ∧ condHolds 1 fl = true :=
    ⟨_,comparison z _,(CompareValue.sub_ne (.inr rfl) k z.g[1]).trans
      (decide_eq_true (fun h => ne (h.trans q)))⟩
  let y := path2.out image z k w
  have regs : y.g = (z.g.setIfInBounds 4 k).setIfInBounds 3 w := by
    dsimp only [y,path2.out,path2.after10,path2.after9]
    rw [afterCmp,Transfer.loadX]
  have ptr : y.g[3] = w := by rw [regs]; simp
  have test : cbzIsZero 1 3 (path2.after9 image z k w).g = decide (w = 0) :=
    CompareValue.cbzX _ 3 (by decide) ptr
  have body : RecordedContractN plan E P 5 (site image 11) (cursor w)
      (atSnap s z) (atSnap s y) := by
    unfold cursor
    split
    next eq =>
      exact path2.body l good det s P z k w sk rk guard sn rn (test.trans (decide_eq_true eq))
    next neq =>
      exact path3.body l good det s P z k w sk rk guard sn rn (test.trans (decide_eq_false neq))
  obtain ⟨v,go,there,out,log⟩ := body u here snap
  refine ⟨v,go,there,⟨y,out,sp,mem,?_,?_,?_,ptr⟩,log⟩
  · intro i hi h
    rw [regs]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact same i hi h
  all_goals rw [regs]; simp [d,q]

theorem loop (hg : ShapeGivenAt D s c ad) (ok : allowed c)
    (fuel : Nat) (v : LinkVal 0) (w : W) (e : Enc ad v w)
    (bound : ∀ i, v.to = some i → (entries c).length ≤ i + fuel) :
    let z := walk (entries c) s.regs.gpr[1] s.regs.gpr[2] fuel v.to
    RecordedContractN plan E (scope c ad) z.2 (cursor w) (site image 15)
      (Inv s w) (Done s z.1) := by
  dsimp only
  have le : ad.2.1.length = (entries c).length := hg.nodes.2.2.2.1
  induction fuel generalizing v w with
  | zero =>
    have pos := decode e
    cases q : v.to with
    | none =>
      rw [q] at pos
      subst w
      intro u here inv
      obtain ⟨z,snap,sp,mem,same,d,_⟩ := inv
      exact ⟨u,Run.refl E u,here,⟨z,snap,sp,mem,same,d⟩,
        ⟨SysRun.refl E u,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ m => by cases m⟩⟩⟩
    | some i =>
      rw [q] at pos
      obtain ⟨ha,_⟩ := List.getElem?_eq_some_iff.mp pos
      have := bound i q
      omega
  | succ fuel ih =>
    have pos := decode e
    cases q : v.to with
    | none =>
      rw [q] at pos
      subst w
      intro u here inv
      obtain ⟨z,snap,sp,mem,same,d,_⟩ := inv
      exact ⟨u,Run.refl E u,here,⟨z,snap,sp,mem,same,d⟩,
        ⟨SysRun.refl E u,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ m => by cases m⟩⟩⟩
    | some i =>
      rw [q] at pos
      obtain ⟨ha,eq⟩ := List.getElem?_eq_some_iff.mp pos
      have hi : i < (entries c).length := by omega
      let x := (entries c)[i]
      have cell := TailRead.cell hg sound (k := Entry) (i := i) (b := w) (x := x)
        (.next (.here ha hi eq rfl))
      have key := cell.load 8 8 (v := label x) (show 8+8 ≤ 24 by decide) (by decide) (by decide)
        (cell.holds.1.1 0 (by decide))
      unfold cursor
      rw [ite_eq_right cell.live,walk,List.getElem?_eq_getElem hi]
      dsimp only
      split
      next same =>
        have value := cell.load 16 8 (v := data x) (show 16+8 ≤ 24 by decide) (by decide) (by decide)
          (cell.holds.1.2.1 0 (by decide))
        exact hit l good det key value same
      next ne =>
        obtain ⟨next,en,vw⟩ := cell.holds.2.1.1
        have nx := cell.load 0 8 (v := next) (show 0+8 ≤ 24 by decide) (by decide) (by decide) vw
        have shorter (j : Nat) (hj : x.links.1.to = some j) : (entries c).length ≤ j + fuel := by
          have := bound i q
          have := ok.2 i hi j hj
          omega
        exact (miss l good det key nx ne).seq (ih _ next en shorter)
end

theorem table_get : Shaped code [] [] D inputs false 5 (.bits 0 0 64) none []
    (fun _ _ c => allowed c)
    (fun s _ c => (search s c).2) (fun s _ c => ⟨(search s c).1,none,()⟩) := by
  intro plan E s l good det start _ x _ c ad hg ok _ _ _ low lr
  replace l : Steps.table_get.Loaded image plan E := l
  obtain ⟨n,v,w,hn,root,e,count,slot⟩ := reads hg ok
  have body := (enter l good det hn count slot).seq
    (loop l good det hg ok (entries c).length v w e (by intros; omega))
  simp only [isNull hg e,root] at body
  obtain ⟨u,go,here,⟨z,snap,sp,mem,same,value⟩,log⟩ := body s start (startSnap s)
  refine Finish.atRet (i := 15) (out := z) l good det (by decide +kernel)
    go here snap log low lr (same 30 (by decide) (by decide)) (fun t hv => ?_) rfl
  have clean := Linked.finishSnap hv sp
  rw [mem] at clean
  exact ⟨z.g,memory s,clean,same,value,(fun _ h => nomatch h),rfl,OthersUnchanged.start s _,trivial⟩

end OpenDoor.table_get
end
