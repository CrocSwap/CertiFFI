/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryCall
public import CertiFFI.Card.Entry.CallSafety.JointJump
public import CertiFFI.Card.Entry.CallSafety.SignedCall

/-! Calling a `WorksSigned` or `Works` function on structs from a signed `Memory.lean`
proof while carrying `Pac.SameKey` and preserving caller frame slots. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.MemorySignedCall
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Card.Entry.CallSafety.Claim (Code Loaded only)
open CertiFFI.Card.Entry.CallSafety.SignedCall
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Carry caller frame slots above `K` across a callee call via `blocksFrom`'s frame witness. -/
theorem frameSlots_carry {E : Env} {s : State} {N K : Nat} {fr : Slots} {V V' : Bytes}
    (room : StackGiven N E s) (slots : Saves s N fr V) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (hKN : K ≤ N)
    (frame_ : ∀ (ps : List Part) (y : Contents ps), Inside (N - K) ps →
      BlockHolds s (Joint.frame (N - K) ps) V y → BlockHolds s (Joint.frame (N - K) ps) V' y) :
    Saves s N fr V' := by
  have h1 := room.room
  have h2 := room.low
  intro p hp
  obtain ⟨fit, slot⟩ := slots p hp
  have far := of_decide_eq_true (List.all_eq_true.mp high p hp)
  have place : below s N + BitVec.ofNat 64 p.1 = (Joint.frame (N - K) []).base s + BitVec.ofNat 64 (p.1 - K) := by
    show s.regs.SP_EL0 - BitVec.ofNat 64 N + _ = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) + _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [place] at slot ⊢
  refine ⟨fit, ?_⟩
  have old : BlockHolds s (Joint.frame (N - K) [⟨p.1 - K, p.2.bytes, 1, []⟩]) V ((#v[p.2.value], ()) : Contents [⟨p.1 - K, p.2.bytes, 1, []⟩]) :=
    ⟨⟨fun i hi => by
        obtain rfl : i = 0 := by simpa using hi
        exact slot, trivial⟩, fun no => nomatch no⟩
  have new := frame_ [⟨p.1 - K, p.2.bytes, 1, []⟩] _ (fun q hq => by cases List.mem_singleton.mp hq; show p.1 - K + p.2.bytes * 1 ≤ N - K; omega) old
  exact new.parts.1 0 Nat.one_pos

private theorem nowCallKeepKey {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {blocks : List Block} {inputs : List RegBits} {free18 : Bool}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows [] → Prop} {stack : State → Ins blocks → Rows [] → Nat}
    {value : State → Ins blocks → Rows [] → answer.Value × Outs blocks × Results []}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cert : ∀ (plan' : AccessPlan) (v : State),
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Pac.SameKey s v →
      WorksAt [] f reaches blocks [] inputs [] free18 kept
        answer results allowed stack none value plan' (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs () ∧ stack v xs () ≤ most ∧ stack v xs () % 16 = 0)
    (ms : List Nat) (once : ms.Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (Layout.pc base t i + 4#64) v out w xs () (value v xs ()) ∧
      Returned plan E s T N fr os ms blocks xs out d v w := by
  obtain ⟨k, path⟩ := path
  have areas_ := now.areas
  subst areas_
  have h1 := room.room
  have h2 := room.low
  have spF : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) := by
    rw [sp, below]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have only_blocks (v : State) : calleeData blocks [] v xs () = Claim.Memory.areas v blocks xs := List.append_nil _
  obtain ⟨v, d, w, n, enter, ⟨run1, log, next, keyD⟩, seen, left, others, frame_, rest⟩ :=
    blocksFrom (E := E) (out := out) (target := Layout.pc f.pc f.text 0) (pc := Layout.pc base t i)
      (N := N) (F := N - K) (most := most) (more := []) (rest := os.map Obj.area) (fs := f :: reaches)
      (next := Layout.pc base t i + 4#64) (blocks := blocks) (arrays := []) (inputs := inputs)
      (free18 := free18) (kept := kept) (answer := answer) (results := results)
      (allowed := allowed) (stack := stack) (value := value)
      (Went := fun n d => Run E n u d ∧ Recorded plan E (InAreas (⟨true, below s N, N⟩ :: os.map Obj.area)) n u d ∧
        At E (Layout.pc base t i + 4#64) d ∧ Pac.SameKey s d)
      (fun _ h => nomatch h) now.rest now.apart (fun _ => room) (by omega) (by omega) sizes.2.2.2 spF xs () numbers
      (fun v enter => ⟨(given v enter).all, trivial⟩) (fun j => ms.getD j 0)
      (fun v enter j hj => by simp only [only_blocks v] at hj ⊢; exact (given v enter).owned j hj)
      (fun v enter a b ha hb lt same => by
        simp only [only_blocks v] at ha hb
        rw [(given v enter).length] at ha hb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at same
        exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt lt))
      (fun supplied inside => by
        obtain ⟨v, d, w, m, enter, _, _, run1, log, next, seen, keyD, left⟩ :=
          callWorksAtKeepKey (scope := InAreas (⟨true, below s N, N⟩ :: os.map Obj.area)) (more := [])
            caller good det loaded live ok back fits keys blKey sign cursor snap key cert saves
            (fun _ h => nomatch h) xs () supplied inside
        exact ⟨v, d, w, m + 1, enter, ⟨run1, log, next, keyD⟩, seen, left⟩)
  refine ⟨v, d, w, n, enter, run1, log, next, seen, keyD, left, ⟨_, path.append run1⟩,
    frameSlots_carry room slots high sizes.2.1 frame_, fun m o there quiet => ?_, fun os' same holds => ?_⟩
  · obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp there
    subst e
    refine (os[m]).carry (V := out.V) (fun j hj => ?_) (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
    refine rest m (by simpa using hm) _ ⟨j, by simpa using hj, by simp⟩ fun j' hj' own written => ?_
    simp only [only_blocks v] at hj' written
    obtain ⟨b, mem, e⟩ := areas_written (ms := ms) hj' (by rw [← (given v enter).length]; exact hj')
    have h := List.all_eq_true.mp quiet _ mem
    rw [e] at written
    simp only [own, written, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
    exact absurd h (by decide)
  · refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, others⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact holds o ho

/-- Call a `WorksSigned` callee from a `Memory.lean` proof while carrying `Pac.SameKey`. -/
theorem callSigned {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {blocks : List Block} {inputs : List RegBits} {free18 : Bool}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows [] → Prop} {stack : State → Ins blocks → Rows [] → Nat}
    {value : State → Ins blocks → Rows [] → answer.Value × Outs blocks × Results []}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cert : WorksSigned f reaches blocks [] inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs () ∧ stack v xs () ≤ most ∧ stack v xs () % 16 = 0)
    (ms : List Nat) (once : ms.Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (Layout.pc base t i + 4#64) v out w xs () (value v xs ()) ∧
      Returned plan E s T N fr os ms blocks xs out d v w :=
  nowCallKeepKey now room slots caller good det loaded live ok back fits keys blKey sign
    (worksSignedAt_call caller good ok sign cursor key cert)
    saves cursor path snap key sp high sizes xs numbers ms once given

/-- Call an unsigned `Works` callee from a signed `Memory.lean` proof while carrying `Pac.SameKey`. -/
theorem callKeepKey {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {blocks : List Block} {inputs : List RegBits} {free18 : Bool}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows [] → Prop} {stack : State → Ins blocks → Rows [] → Nat}
    {value : State → Ins blocks → Rows [] → answer.Value × Outs blocks × Results []}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cert : Works f reaches blocks [] inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs () ∧ stack v xs () ≤ most ∧ stack v xs () % 16 = 0)
    (ms : List Nat) (once : ms.Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (Layout.pc base t i + 4#64) v out w xs () (value v xs ()) ∧
      Returned plan E s T N fr os ms blocks xs out d v w :=
  nowCallKeepKey now room slots caller good det loaded live ok back fits keys blKey sign
    (fun _ _ _ _ => PathCall.worksAt cert) saves cursor path snap key sp high sizes xs numbers ms once given

end CertiFFI.Card.Entry.CallSafety.MemorySignedCall
end
