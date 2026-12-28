/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryJump
public import CertiFFI.Card.Entry.CallSafety.MemorySignedRows

/-! The jump at the end (`autiasp; b g`) from a signed function into a `WorksSigned` callee. -/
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

/-- Like `PathCall.jumpWorksAll`, for a tail jump (`B`) into a `WorksSigned` callee.
`x30` has already been authenticated (`autiasp`) back to `E.ret` before `B`, so `g` receives
`Claim.CanSign` from `key` + `bKey` + `canSign` (`sameKey_signing` / `sameKey_topBit`). -/
theorem jumpSignedWorksAll {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {s u : State} {out : StateSnap}
    {scope : BitVec 64 → Prop} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
    {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits} {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat} {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : KnownCall.tailOK base t i (Layout.pc f.pc f.text 0) = true)
    (bKey : Pac.KeyOk (t.words i)) (canSign : Claim.CanSign s)
    (cert : WorksSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (link : out.g[30] = E.ret) (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)
    (xs : Ins blocks) (ys : Rows arrays) {fs : List Code} {next : BitVec 64}
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v →
      Supplied blocks arrays inputs meet allowed stack (only E fs next) v xs ys)
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys) q → scope q) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v ∧
      (Run E n u d ∧ Recorded plan E scope n u d ∧ d.regs._PC = E.ret) ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (E.ret - 4#64 + 4#64) v (noFlags out) w xs ys (value v xs ys) := by
  have hi : i < t.count := by
    simp only [KnownCall.tailOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1.1
  obtain ⟨v, one, first, entry, after⟩ :=
    KnownCall.tail (scope := scope) caller (Claim.loaded_mem _ loaded f (List.mem_cons_self ..)) live good det ok cursor snap
  have enter := jumped entry after link
  have keyV : Pac.SameKey s v := key.step canSign.1 (caller.code i hi) bKey cursor one
  have canSignV : Claim.CanSign v :=
    ⟨sameKey_signing keyV canSign.1, fun j hj => by
      rw [enter.regs.link, back4, ← lr]
      exact canSign.2 j (sameKey_topBit keyV ▸ hj)⟩
  have h := given v enter
  obtain ⟨m, d, rest, log, stop, done⟩ := cert plan E v loaded good det entry canSignV h.numbers xs (all_of_only blocks xs h.structs) ys
    (supply_of_only arrays ys h.rows) h.permitted (fun n => stack_of_only (h.lent n)) h.apart low (enter.regs.link.trans (back4 _))
  obtain ⟨w, seen, left⟩ := Left.ofEnd enter rfl saves done
  exact ⟨v, d, w, _, enter, ⟨one.append rest, first.append (log.widen (inside v enter)), stop⟩, seen, left⟩

/-- Like `Now.jumpRows`, for a tail jump (`autiasp; b g`) into a `WorksSigned` callee. -/
theorem jumpSignedRows {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N most kept : Nat}
    {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : N ≠ 0 → StackGiven N E s)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : KnownCall.tailOK base t i (Layout.pc f.pc f.text 0) = true)
    (bKey : Pac.KeyOk (t.words i)) (canSign : Claim.CanSign s)
    (cert : WorksSigned f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = s.regs.SP_EL0) (link : out.g[30] = E.ret) (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)
    (sizes : most ≤ N ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ms ks : List Nat) (once : (ms ++ ks).Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v →
      Passed (only E (f :: reaches) E.ret) v os blocks xs ms ∧
      PassedRows (only E (f :: reaches) E.ret) v os arrays ys ks) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ d.regs._PC = E.ret ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (E.ret - 4#64 + 4#64) v (noFlags out) w xs ys (value v xs ys) ∧
      ReturnedRows plan E s T N [] os ms ks blocks arrays d w := by
  obtain ⟨k, path⟩ := path
  have areas_ := now.areas
  subst areas_
  have count (v) (enter : Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v) :
      (calleeData blocks arrays v xs ys).length = (ms ++ ks).length := by
    rw [List.length_append, List.length_append, ← (given v enter).1.length, ← (given v enter).2.length]
  obtain ⟨v, d, w, n, enter, ⟨run1, log, stop⟩, seen, left, others, _, rest⟩ :=
    blocksFrom (E := E) (out := noFlags out) (target := Layout.pc f.pc f.text 0) (pc := E.ret - 4#64)
      (N := N) (F := 0) (most := most) (more := []) (rest := os.map Obj.area) (fs := f :: reaches) (next := E.ret)
      (blocks := blocks) (arrays := arrays) (inputs := inputs) (free18 := free18) (kept := kept)
      (answer := answer) (results := results) (allowed := allowed) (stack := stack) (value := value)
      (Went := fun n d => Run E n u d ∧ Recorded plan E (InAreas (⟨true, below s N, N⟩ :: os.map Obj.area)) n u d ∧ d.regs._PC = E.ret)
      (fun _ h => nomatch h) now.rest now.apart room (by omega) (by decide) sizes.2 (sp.trans (BitVec.sub_zero _).symm)
      xs ys numbers (fun v enter => ⟨(given v enter).1.all, (given v enter).2.all⟩)
      (fun j => (ms ++ ks).getD j 0) (fun v enter => rows_owner (given v enter).1 (given v enter).2)
      (fun v enter a b ha hb lt same => by
        rw [count v enter] at ha hb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at same
        exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt lt))
      (fun supplied inside => by
        simp only [List.append_nil] at inside
        exact jumpSignedWorksAll caller good det loaded live ok bKey canSign cert saves cursor snap key link low lr xs ys
          (fs := f :: reaches) (next := E.ret) (fun v enter => (supplied v enter).1) inside)
  refine ⟨v, d, w, n, enter, run1, log, stop, seen, left, ⟨_, path.append run1⟩, Saves.none _ _ _,
    fun m o there quiet quiet' => rows_quiet now (given v enter).1 (given v enter).2 rest there quiet quiet',
    fun os' same holds => ?_⟩
  refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, others⟩
  rcases List.mem_cons.mp ho with rfl | ho
  · trivial
  · exact holds o ho

end CertiFFI.Card.Entry.CallSafety.MemorySignedCall
end
