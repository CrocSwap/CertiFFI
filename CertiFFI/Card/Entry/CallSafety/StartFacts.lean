/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim

noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std
set_option autoImplicit false

/-- The state here is the call state used by Header.given, including when
reading the areas in Header.Holds. -/
theorem start_address {s : State} {base : BitVec 64} {f : Nat} (d : Nat)
    (pc : s.regs._PC = base + BitVec.ofNat 64 f) :
    (Place.start d).address s = base + BitVec.ofNat 64 (f + d) := by
  rw [Place.address, pc, BitVec.ofNat_add, BitVec.add_assoc]

theorem start_there {s : State} {base : BitVec 64} {f d : Nat}
    (pc : s.regs._PC = base + BitVec.ofNat 64 f) (low : base.toNat < 2^54)
    (pos : 0 < d) (fits : f + d < 2^54) :
    (Place.start d).address s ≠ 0 ∧ ¬ (Place.start d).absent s ∧
    (Place.stored (.start d) 0).address s = number (memory s) ((Place.start d).address s) 8 := by
  have nz : (Place.start d).address s ≠ 0 := by
    rw [start_address d pc]
    intro eq
    have z := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at z
    change _ = 0 at z
    omega
  refine ⟨nz, nz, ?_⟩
  conv => lhs; rw [Place.address]
  rw [ite_eq_right nz]
  simp

variable (H : Header)

theorem moving_old (base : BitVec 64) (old : ∀ b ∈ H.blocks, b.place.hasStart = false) :
    H.moving base = (H.code base :: H.reaches base).map (4 * ·.text.count) ++
      (H.tables base).map (·.bytes.length) ++ H.guard.toList.map (fun _ => 8) ++ H.vars.map (·.size) ++
      ((H.assumed.filter fun a => !a.entry.pointer).map fun _ => 4) ++ H.exits.map fun _ => 4 := by
  have h : H.blocks.filter (·.moves) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b mem
    have o := old b mem
    unfold Block.moves
    cases e : b.place <;> first | exact Bool.false_ne_true | rw [e] at o; cases o
  rw [Header.moving, h, List.map_nil, List.append_nil]

private theorem stayingAreas_old (s : State) : ∀ (bs : List Block) (x : Ins bs),
    (∀ b ∈ bs, b.place.hasStart = false) → stayingAreas s bs x = areas s bs x
  | [], _, _ => rfl
  | b :: bs, x, old => by
    have o := old b List.mem_cons_self
    have e : b.moves = false := by
      unfold Block.moves
      cases h : b.place <;> first | rfl | rw [h] at o; cases o
    rw [stayingAreas, e, ite_eq_right (by decide), areas,
      stayingAreas_old s bs x.2 (fun c hc => old c (List.mem_cons_of_mem _ hc))]

theorem staying_old (s : State) (n : Nat) (m : H.Held) (handed : List (BitVec 64 × Nat))
    (old : ∀ b ∈ H.blocks, b.place.hasStart = false) :
    H.staying s n m handed = n :: (H.argumentAreas s m ++ H.structAreas s m ++ listAreas s H.lists m.lists).map (·.size) ++
      [4] ++ H.guard.toList.map (fun _ => 8) ++ (if H.library || H.errno then [4] else []) ++
      ((H.assumed.filter fun a => a.entry.pointer).map fun _ => 4) ++ handed.map (·.2) := by
  unfold Header.staying Header.stayingArguments Header.argumentAreas
  rw [stayingAreas_old s _ _ old]

private theorem startOK_old : ∀ {p : Place}, p.hasStart = false → p.startOK = true
  | .start _, h => by cases h
  | .reg _, _ | .belowSP _, _ | .thread _, _ => rfl
  | .stored p _, h => by
    have below : p.startOK = true := startOK_old h
    cases p <;> first | exact below | cases h
  | .before _ _, h | .after _ _, h | .plus _ _ _ _, h => by
    unfold Place.startOK
    rw [h]
    rfl

private theorem startsSound_old {bs : List Block} {as_ : List ArrayArg}
    (hb : ∀ b ∈ bs, b.place.hasStart = false) (ha : ∀ a ∈ as_, a.place.hasStart = false) :
    startsSound bs as_ = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro b mem
    have h := hb b mem
    rw [startOK_old h, h]
    cases e : b.place <;> first | rfl | rw [e] at h; cases h
  · intro a mem
    have h := ha a mem
    rw [startOK_old h, h]
    cases e : a.place <;> first | rfl | rw [e] at h; cases h

private theorem meet_old (hb : ∀ b ∈ H.blocks, b.place.hasStart = false)
    (ha : ∀ a ∈ H.arrays, a.place.hasStart = false) : H.meetNoStart = true := by
  have each (i : Nat) : H.meetPlaces[i]?.all (fun p => !p.hasStart) = true := by
    cases e : H.meetPlaces[i]? with
    | none => rfl
    | some p =>
      have mem := List.mem_of_getElem? e
      simp only [Header.meetPlaces, List.mem_cons, List.mem_append, List.mem_map] at mem
      rcases mem with rfl | ⟨b, m, rfl⟩ | ⟨a, m, rfl⟩
      · rfl
      · simp [hb b m]
      · simp [ha a m]
  exact List.all_eq_true.mpr fun m _ => (Bool.and_eq_true _ _).mpr ⟨each _, each _⟩

/-- The three checks from 42a0fa0a, before the extra argument and guards. -/
def oldWorks (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet))
    (kept : Nat) (answer : Answer) (results : List RegBits) (maxStack : Nat) (chosen : Bool := false) : Bool :=
  let places := (blocks.map (·.place) ++ arrays.map (·.place)).filter (·.direct.isSome)
  let all := items maxStack blocks arrays
  arrays.all (fun a => a.usual || (chosen && a.movedSound)) &&
    decide (blocks.length ≤ 8) && blocks.all (Block.sound blocks) && arrays.all (fun a => a.sound blocks chosen && a.manySound arrays && a.anywhereSound blocks arrays maxStack) &&
    pairwise (· != ·) places && inputs.all (·.sound 7) &&
    pairwise (fun v w => Slice.apart (v.reg, v.low, v.bits) (w.reg, w.low, w.bits)) inputs &&
    meetSound meet all && apartSound meet all && sameSound meet all && rolesSound blocks arrays inputs meet all &&
    maxStack % 16 == 0 && decide (maxStack ≤ 2 ^ 23) && decide (kept ≤ 18) && answer.sound arrays && results.all (RegBits.sound 17)


def oldAssumption (a : Assumption) : Bool :=
  (match a.entry with | .at_ d => decide (0 < d) && decide (d < 2^54) && d % 4 == 0 | .behind p => pointerAt H.blocks H.arrays p | .behindVar d => pointerInVars H.vars d) &&
  !a.everywhere.isEmpty && a.keeps.all (fun r => decide (r < 19) && !a.says.results.contains r) && a.everywhere.all (fun d => decide (d < 2^54) && d % 4 == 0) &&
  ((a.outside == .quiet || a.says.library?) && (!a.says.mayEnd || a.outside != .quiet)) && match a.says with
  | .library f => f.sound && (a.entry.pointer == false || a.outside.allocates) && a.room % 16 == 0 && (match a.outside with | .quiet => f.blocks == .none | .system b => f.blocks == b)
  | .described d => (match a.outside with | .system (.takes r) => d.library && decide (r < 8) | .system (.gives ..) | .system (.moves ..) | .system (.told ..) => false | _ => true) && (!d.errno || (d.library && H.errno)) && oldWorks d.blocks d.arrays d.inputs [] 18 d.answer [] a.room && d.blocks.all (fun b => b.use != .scratch) &&
      d.arrays.all (fun b => decide (0 < b.size) && b.use != .scratch && b.length != .given && (b.use.reads || b.length.settled)) && (tellable d.answer && (answerRegisters d.answer).all fun r => decide (r ≤ 17)) && widths d.floats d.float &&
      nullableSound d.arrays d.nullable && codedSound false d.blocks d.arrays d.inputs d.coded && (!d.usesFloat || match H.vectors with | .float .. => true | _ => false) &&
      variablesSound [] d.vars && d.vars.all fun v => H.vars.any fun w => w.at_ == v.at_ && w.size == v.size && (!v.written || w.written)
  -- As for a description, and: the same places in both, each a whole argument register that the description names, or a pointer in a struct that it reads, none twice; an alignment that C knows; the function may change the library's memory.
  | .dealing d may => (match a.outside with | .system (.told more align) => d.library && more == may && [1, 2, 4, 8, 16].contains align | _ => false) &&
      may.all (fun p => match p with
        | .reg r => decide (r < 8) && (d.inputs.any (fun w => w.reg == r && w.low == 0 && w.bits == 64) || (registerRows d.blocks d.arrays []).any fun row => row.1 == r)
        | .stored base o => d.blocks.any (Block.points base o) | _ => false) && (may.eraseDups.length == may.length) && (!d.errno || (d.library && H.errno)) && oldWorks d.blocks d.arrays d.inputs [] 18 d.answer [] a.room && d.blocks.all (fun b => b.use != .scratch) &&
      d.arrays.all (fun b => decide (0 < b.size) && b.use != .scratch && b.length != .given && (b.use.reads || b.length.settled)) && (tellable d.answer && (answerRegisters d.answer).all fun r => decide (r ≤ 17)) && widths d.floats d.float &&
      nullableSound d.arrays d.nullable && codedSound false d.blocks d.arrays d.inputs d.coded && (!d.usesFloat || match H.vectors with | .float .. => true | _ => false) &&
      variablesSound [] d.vars && d.vars.all fun v => H.vars.any fun w => w.at_ == v.at_ && w.size == v.size && (!v.written || w.written)

def oldSound (maxStack : Nat) : Bool :=
  oldWorks H.blocks H.arrays H.inputs H.meet H.kept H.answer H.results maxStack true && constantsSound H.data && variablesSound (H.links.map (fun l => ⟨l.1, bytes8 0⟩) ++ H.data) H.vars &&
  pairwise (fun a b => decide (a.1 + 8 ≤ b.1) || decide (b.1 + 8 ≤ a.1)) H.links && H.links.all (fun l => decide (0 < l.1) && l.1 % 8 == 0 && decide (l.1 + 8 ≤ 2^54) && decide (l.2 < 2^54) &&
    H.data.all fun c => decide (c.at_ + c.bytes.length ≤ l.1) || decide (l.1 + 8 ≤ c.at_)) &&
  (match H.guard with | none => true | some slot => guardedSound slot H.data && H.vars.all (fun v => v.apart slot 8) && H.links.all fun l => decide (l.1 + 8 ≤ slot) || decide (slot + 8 ≤ l.1)) &&
  nullableSound H.arrays H.nullable && codedSound true H.blocks H.arrays H.inputs H.coded && H.points.all (fun p => pointerAt H.blocks H.arrays p.1 && decide (0 < p.2) && decide (p.2 < 2^54)) && ((H.points.map (·.1)).eraseDups.length == H.points.length) &&
  H.assumed.all (oldAssumption H) && H.oneFamily && (H.heapSaid && H.lendsListed && H.assumed.all Assumption.lendsSound) &&
  H.startsClear && entriesSound H.assumed &&
  ((H.assumed.flatMap fun a => a.everywhere).eraseDups.length == (H.assumed.flatMap fun a => a.everywhere).length) &&
  H.exitsTold && H.exits.all (fun e => decide (0 < e.distance) && decide (e.distance < 2^54) && e.distance % 4 == 0 && tellable e.said && e.said.sound []) && ((H.exits.map (·.distance)).eraseDups.length == H.exits.length) &&
  structsSound H.blocks H.arrays H.inputs (H.pointers ++ H.lists.map (·.chain.start)) H.structs && listsSound H.blocks H.arrays H.inputs H.pointers H.lists &&
  (H.nodes.isEmpty || (tellable H.answer && H.nodes.all (fun n => decide (n.1 < 8) && decide (n.2 < H.lists.length) && !(answerRegisters H.answer).contains n.1) && pairwise (fun a b => a.1 != b.1) H.nodes)) && widths H.vectors.args H.vectors.result && (H.landsSound && H.slotsSound) && H.listed.all fun k => decide (k < H.assumed.length)

private theorem assumption_old (a : Assumption) (h : a.noStart = true) (still : a.noThread = true) :
    Assumption.sound H a = oldAssumption H a := by
  unfold Assumption.sound oldAssumption
  have hs := (Bool.and_eq_true _ _ |>.mp h).2
  have ht := (Bool.and_eq_true _ _ |>.mp still).2
  cases e : a.says with
  | library f => rfl
  | described d =>
    rw [e] at hs ht
    have ok : noStarts d.blocks d.arrays = true := (Bool.and_eq_true _ _ |>.mp hs).1
    have quiet : noThreads d.blocks d.arrays = true := (Bool.and_eq_true _ _ |>.mp ht).1
    simp only [Works.headerSound, oldWorks, ok, quiet, Bool.and_self, Bool.or_true, Bool.true_and]
    rfl
  | dealing d may =>
    rw [e] at hs ht
    have ok : noStarts d.blocks d.arrays = true :=
      (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hs).1).1
    have quiet : noThreads d.blocks d.arrays = true :=
      (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ht).1).1
    simp only [Works.headerSound, oldWorks, ok, quiet, Bool.and_self, Bool.or_true, Bool.true_and]
    rfl

/-- `threads`, `traps`: what the check asks of variables of the thread and of traps. Both are true for a header that has neither. -/
theorem sound_old (maxStack : Nat) (main : noStarts H.blocks H.arrays = true)
    (other : H.otherNoStart = true) (threads : H.threadsSound = true) (traps : H.trapsSound = true) : H.sound maxStack = oldSound H maxStack := by
  simp only [noStarts, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at main
  have ha := fun a m => (main.2 a m).1
  have ass : H.assumed.all Assumption.noStart = true := by
    simp only [Header.otherNoStart, Bool.and_eq_true] at other
    exact other.1.1.1.1.1
  have still : H.assumed.all Assumption.noThread = true := (Bool.and_eq_true _ _ |>.mp threads).2
  have eq : H.assumed.all (Assumption.sound H) = H.assumed.all (oldAssumption H) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    exact forall_congr' fun a => forall_congr' fun mem => by
      rw [assumption_old H a (List.all_eq_true.mp ass a mem) (List.all_eq_true.mp still a mem)]
  simp only [Header.sound, threads, traps, startsSound_old main.1 ha, other, meet_old H main.1 ha,
    Works.headerSound, Bool.true_or, Bool.true_and, oldSound, oldWorks, eq]
  rfl

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
