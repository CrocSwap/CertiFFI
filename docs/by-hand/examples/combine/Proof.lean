/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
import OpenDoor.combine.Paths
import OpenDoor.combine
/-! Our own example: `unsigned long combine(unsigned op, unsigned long a, unsigned long b)`, a `switch` with six cases. gcc makes a table of six bytes of it, and a jump to an address in a register. The file is a library that Linux loads at any address. The steps are those that `paths` writes with `--constant tab=0x56c:6`. -/
noncomputable section
namespace OpenDoor.combine
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.KitL1 (addSubImmU addrRelU)
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OpenDoor.combine.Steps.combine (site Loaded)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The statement -/
/-- The table in .rodata: for each case the distance from 0x528, in instructions. -/
def table : Constant := ⟨0x56c, [2, 4, 6, 8, 10, 0]⟩
/-- `lands`: the first instruction of each case, in the order of the table. Each must stand on a page that is not guarded. -/
abbrev header : Header :=
  { code := OpenDoor.combine.code, data := [table], lands := [0x530, 0x538, 0x540, 0x548, 0x550, 0x528],
    inputs := [⟨0, 0, 32, []⟩, ⟨1, 0, 64, []⟩, ⟨2, 0, 64, []⟩], answer := .bits 0 0 64, free18 := true, kept := 18 }
def combine (op : Nat) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | 0 => a + b
  | 1 => a - b
  | 2 => a &&& b
  | 3 => a ||| b
  | 4 => a ^^^ b
  | 5 => b
  | _ => a
/-- Of `op` only the lower 32 bits count. -/
def value (x : header.Seen) (_ : header.Held) : End header := .returns ⟨combine ((x.x 0).setWidth 32).toNat (x.x 1) (x.x 2), (), ⟨(), (), (), (), (), ()⟩, []⟩

/-! ## The way to the jump -/
namespace W
export OpenDoor.combine.Steps.combine (path0.after0 path0.after4 path0.after5 path0.after6 path0.after7 path0.after8 path0.out path0.body path1.after0 path1.out path1.body path2.out path2.body path3.out path3.body path4.out path4.body path5.out path5.body path6.out path6.body path7.out path7.body)
end W
def put (a : StateSnap) (v : BitVec 64) : StateSnap := { a with g := a.g.setIfInBounds 0 v }
def index (s : State) : Nat := (s.regs.gpr[0].setWidth 32).toNat
def slot (i : Nat) : Nat := if i = 5 then 10 else 12 + 2 * i
def entryByte (i : Nat) : BitVec 8 := table.word (1 * i) 1
def far (d : BitVec 8) : BitVec 64 := AddSubExtend.regValue (AddSubExtend.kind 4) 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth d))
theorem same_at {g g2 : Vector (BitVec 64) 31} (e : g = g2) (j : Nat) (h : j < 31) : g[j] = g2[j] := by subst e; rfl
theorem site_ (base : BitVec 64) (i : Nat) : site (image base) i = base + BitVec.ofNat 64 (0x500 + 4 * i) := pc_moved rfl
/-- The six entries of the table. Each leads to a place that `lands` names. -/
theorem destinations (i : Nat) (hi : i < 6) : (0x528#64 + far (entryByte i) = BitVec.ofNat 64 (0x500 + 4 * slot i)) ∧ (∃ d ∈ header.lands, d = 0x500 + 4 * slot i) ∧
    slot i < listing.count ∧ Layout.retOK listing (slot i + 1) = true := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel +revert

variable {base : BitVec 64} {plan : AccessPlan} {E : Env} {s : State} {t : StateSnap} {d : BitVec 8}
theorem table_at (page : base.toNat % 4096 = 0) : (W.path0.after5 (image base) t).g[3] = base + 0x56c#64 := by
  have p : site (image base) 4 = base + BitVec.ofNat 64 0x510 := site_ base 4
  unfold W.path0.after5 W.path0.after4
  rw [p]
  refine (Vector.getElem_setIfInBounds_self (by decide)).trans ?_
  exact adrp_add_moved page _ _ 0x510 _ _ _ 3#5 3#5 _ rfl (by decide) (by decide +kernel)
theorem op_at : (W.path0.after5 (image base) t).g[0] = t.g[0] := by
  have e : ∃ a b c, (W.path0.after5 (image base) t).g = ((t.g.setIfInBounds 31 a).setIfInBounds 3 b).setIfInBounds 3 c := ⟨_, _, _, rfl⟩
  obtain ⟨a, b, c, e⟩ := e
  rw [same_at e 0 (by decide)]; simp
theorem rest_at (j : Nat) (h : j < 31) (h0 : j ≠ 0) (h3 : j ≠ 3) : (W.path0.out (image base) t d).g[j] = t.g[j] := by
  have e : ∃ a b c u v w, (W.path0.out (image base) t d).g = (((((t.g.setIfInBounds 31 a).setIfInBounds 3 b).setIfInBounds 3 c).setIfInBounds 3 u).setIfInBounds 0 v).setIfInBounds 3 w := ⟨_, _, _, _, _, _, rfl⟩
  obtain ⟨a, b, c, u, v, w, e⟩ := e
  rw [same_at e j h]; simp (disch := omega)
theorem target_at : (W.path0.out (image base) t d).g[3] = base + (0x528#64 + far d) := by
  have p : site (image base) 7 = base + BitVec.ofNat 64 0x51c := site_ base 7
  have x0 : (W.path0.after7 (image base) t d).g[0] = base + 0x528#64 := by
    unfold W.path0.after7
    rw [p]
    exact (Vector.getElem_setIfInBounds_self (by decide)).trans (adr_moved _ _ 0x51c _ (by decide +kernel))
  have x3 : (W.path0.after7 (image base) t d).g[3] = IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth d) := by
    have e : ∃ (g : Vector (BitVec 64) 31) (v : BitVec 64), (W.path0.after7 (image base) t d).g = (g.setIfInBounds 3 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth d)) : Vector (BitVec 64) 31).setIfInBounds 0 v := ⟨_, _, rfl⟩
    obtain ⟨g, v, e⟩ := e
    rw [same_at e 3 (by decide)]; simp
  refine (Vector.getElem_setIfInBounds_self (by decide) : (W.path0.out (image base) t d).g[3] = _).trans ?_
  change (ArmFull.Functions.AddWithCarry (W.path0.after7 (image base) t d).g[0] (AddSubImm.opnd2 false (AddSubExtend.regValue (AddSubExtend.kind 4) 2 (W.path0.after7 (image base) t d).g[3])) (AddSubImm.cin false)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_add64, x0, x3, ← BitVec.add_assoc]
  rfl
theorem test (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) : condHolds 9 (addSubImmU true ⟨0, 31, 0, 5, 0⟩ (snapRegs pc g sp 0#4)).2 = decide (g[0].setWidth 32 ≤ 5#32) :=
  CompareValue.sub_ls (.inl rfl) (g[0].setWidth 32) 5#32

/-- The seven instructions before the jump. The byte that is read is entry number `op` of the table. -/
theorem to_jump (l : Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code) (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) (all : List Area) (file : FileData s base [table])
    (inAll : (⟨false, table.start base, table.bytes.length⟩ : Area) ∈ all) (hi : index s < 6) :
    RecordedContractN plan E (InAreas all) 7 (site (image base) 0) (site (image base) 9) (atSnap s (initial s)) (atSnap s (W.path0.out (image base) (initial s) (entryByte (index s)))) := by
  have small : s.regs.gpr[0].setWidth 32 ≤ 5#32 := by
    unfold index at hi
    rw [BitVec.le_def, show (5#32).toNat = 5 by decide]; omega
  obtain ⟨span, rd⟩ := FileData.at_entry (V := memory s) (k := 1) file (c := table) (List.mem_cons_self ..) inAll page low (by decide +kernel) (by decide) (by decide) rfl hi (fun _ _ => rfl)
  have there : baseOf (W.path0.after5 (image base) (initial s)).g (W.path0.after5 (image base) (initial s)).sp 3 + regOffsetG 0 2 0 (W.path0.after5 (image base) (initial s)).g = table.start base + BitVec.ofNat 64 (1 * index s) := by
    show (W.path0.after5 (image base) (initial s)).g[3] + AddSubExtend.regValue (AddSubExtend.kind 2) 0 (W.path0.after5 (image base) (initial s)).g[0] = _
    rw [table_at page, op_at, IsaWitness.Release.Export.Entry.CallSafety.CompareValue.uxtw (show 0 ≤ 4 by decide), BitVec.shiftLeft_zero, Nat.one_mul]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [index, initial]
  exact W.path0.body l good det s _ (initial s) (entryByte (index s)) ⟨_, rfl, (test _ _ _).trans (decide_eq_true small)⟩ (by rw [there]; exact span) (by rw [there]; exact rd)

/-! ## The six cases -/
theorem arm (l : Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code) (s : State) (P : BitVec 64 → Prop) (a : StateSnap) (i : Nat) (hi : i < 6) :
    RecordedContractN plan E P 1 (site (image base) (slot i)) (site (image base) (slot i + 1)) (atSnap s a) (atSnap s (put a (combine i a.g[1] a.g[2]))) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · have e : W.path3.out (image base) a = put a (a.g[1] + a.g[2]) := congrArg (put a) ((IsaWitness.Release.Export.Walk.sumX _ _ _ _ (by decide) (by decide)).trans (BitVec.add_comm _ _))
    exact e ▸ W.path3.body l good det s P a
  · have e : W.path4.out (image base) a = put a (a.g[1] - a.g[2]) := congrArg (put a) (Scalar.subRegX _ _ _ _ (by decide) (by decide))
    exact e ▸ W.path4.body l good det s P a
  · have e : W.path5.out (image base) a = put a (a.g[1] &&& a.g[2]) := congrArg (put a) ((Scalar.andX _ _ _ _ (by decide) (by decide)).trans (BitVec.and_comm _ _))
    exact e ▸ W.path5.body l good det s P a
  · have e : W.path6.out (image base) a = put a (a.g[1] ||| a.g[2]) := congrArg (put a) ((Scalar.orX _ _ _ _ (by decide) (by decide)).trans (BitVec.or_comm _ _))
    exact e ▸ W.path6.body l good det s P a
  · have e : W.path7.out (image base) a = put a (a.g[1] ^^^ a.g[2]) := congrArg (put a) ((Scalar.xorX _ _ _ _ (by decide) (by decide)).trans (BitVec.xor_comm _ _))
    exact e ▸ W.path7.body l good det s P a
  · have e : W.path2.out (image base) a = put a a.g[2] := congrArg (put a) (Transfer.copyX _ _ _ (by decide))
    exact e ▸ W.path2.body l good det s P a

/-! ## The whole function -/
theorem works : ∀ c : Unit, Load.All .anywhere fun base => WorksJoint header ((fun _ => ()) c) base (fun _ _ => True) (fun _ _ => 0) none ((fun _ => exactly value) c) := by
  intro _ base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  obtain ⟨_, _, _, ⟨file, _⟩, _, _, _, _, _, _, landing⟩ := prem
  let all := header.allAreas base s hid 0 m ++ header.errnoArea own
  have finish : ∀ (t : State) (g : Vector (BitVec 64) 31), t.regs._PC = E.ret → Library.LowFloats s t → atState s g s.regs.SP_EL0 none (memory s) t →
      g[0] = combine (index s) s.regs.gpr[1] s.regs.gpr[2] → (∀ j (hj : j < 31), 18 ≤ j → g[j] = s.regs.gpr[j]) →
      ((true = true → header.Follows base own E (exactly value) s m []) ∧ ∃ e, exactly value (header.seen s (header.replies own [])) m e ∧ (true = true → header.Arrives base E s t e) ∧ header.Holds base s own m 0 all [] [] t e) := by
    intro t g stop floats snap val kept
    exact ⟨fun _ => trivial, _, rfl, fun _ => ⟨stop, floats⟩, g, memory s, rfl, snap, (fun j hj ge _ => kept j hj ge), by simp [AllPoint], val, nofun, trivial, trivial, fun _ _ => rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
  refine Rest.ends_land (fars := []) (place := base + BitVec.ofNat 64 0x530) (more := header.lands.tail.map (base + BitVec.ofNat 64 ·)) start (startSnap s) fun low link => ?_
  by_cases hi : index s < 6
  · refine Rest.own (to_jump l good det page low54 all file (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hi) ?_
    obtain ⟨aim, eq, fit, ret⟩ := destinations (index s) hi
    have x3 : (W.path0.out (image base) (initial s) (entryByte (index s))).g[3] = site (image base) (slot (index s)) := by rw [target_at, aim, site_]
    obtain ⟨d, mem, eq⟩ := eq
    have named : site (image base) (slot (index s)) ∈ header.lands.map (base + BitVec.ofNat 64 ·) := by rw [site_, ← eq]; exact List.mem_map_of_mem mem
    have open_ := landing _ mem
    rw [eq, ← site_] at open_
    refine Rest.landBr (rn := 3#5) good det (l.code 9 (by decide)) (l.planAt 9 (by decide)) ⟨_, l.code _ fit⟩ (by decide) x3 named open_ ?_
    refine Rest.own (arm l good det s _ { W.path0.out (image base) (initial s) (entryByte (index s)) with fl := none } (index s) hi) ?_
    have rest := fun j h h0 h3 => rest_at (base := base) (t := initial s) (d := entryByte (index s)) j h h0 h3
    have kept : ∀ (v : BitVec 64) (j : Nat) (hj : j < 31), 18 ≤ j → (put { W.path0.out (image base) (initial s) (entryByte (index s)) with fl := none } v).g[j] = s.regs.gpr[j] := fun v j hj ge =>
      (Vector.getElem_setIfInBounds_ne _ (by omega)).trans (rest j hj (by omega) (by omega))
    refine Rest.finish good det (Layout.checkedRet l ret) low link (kept _ 30 (by decide) (by decide)) fun t stop floats snap => finish t _ stop floats snap ?_ (kept _)
    refine (Vector.getElem_setIfInBounds_self (by decide)).trans ?_
    exact congr (congrArg (combine (index s)) (rest 1 (by decide) (by decide) (by decide))) (rest 2 (by decide) (by decide) (by decide))
  · have big : ¬ s.regs.gpr[0].setWidth 32 ≤ 5#32 := by
      unfold index at hi
      rw [BitVec.le_def, show (5#32).toNat = 5 by decide]; omega
    refine Rest.own (W.path1.body l good det s _ (initial s) ⟨_, rfl, (test _ _ _).trans (decide_eq_false big)⟩) ?_
    have e : ∃ a, (W.path1.out (image base) (initial s)).g = ((s.regs.gpr.setIfInBounds 31 a).setIfInBounds 0 s.regs.gpr[1] : Vector (BitVec 64) 31) := by
      refine ⟨_, congrArg (Vector.setIfInBounds _ 0) ((Transfer.copyX _ _ _ (by decide)).trans ?_)⟩
      exact Vector.getElem_setIfInBounds_ne _ (by decide)
    obtain ⟨a, e⟩ := e
    have kept : ∀ (j : Nat) (hj : j < 31), 18 ≤ j → (W.path1.out (image base) (initial s)).g[j] = s.regs.gpr[j] := fun j hj ge => by
      rw [same_at e j hj]; simp (disch := omega)
    refine Rest.finish good det (Layout.checkedRet l (i := 3) (by decide +kernel)) low link (kept 30 (by decide) (by decide)) fun t stop floats snap => finish t _ stop floats ⟨snap.1, snap.2.1, snap.2.2.1, trivial, snap.2.2.2.2⟩ ?_ kept
    refine (same_at e 0 (by decide)).trans ?_
    have six : 6 ≤ index s := Nat.le_of_not_lt hi
    simp only [Vector.getElem_setIfInBounds_self]
    unfold combine
    split <;> first | rfl | omega
end OpenDoor.combine
end
