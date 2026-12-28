/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryCallRows
public import CertiFFI.Card.Entry.CallSafety.MemorySignedCall

/-! Calls from a signed `Memory.lean` proof that hand on the address of a local variable: structs and arrays on the function's own stack.
The rules are those of `Now.callLocal` and `Now.callLocalRows`; here the signing key is carried along. -/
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

private theorem nowLocalKeepKey {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code}
    {blocks : List Block} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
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
    (cert : ∀ (plan' : AccessPlan) (v : State), Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → Pac.SameKey s v →
      WorksAt [] f reaches blocks [] inputs [] free18 kept answer results allowed stack none value plan' (only E (f :: reaches) (Layout.pc base t i + 4#64)) v) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs () ∧ stack v xs () ≤ most ∧ stack v xs () % 16 = 0)
    (ps : List Owner) (sep : OwnersApart K N blocks ps = true)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      PassedLocal (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os blocks xs ps) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (Layout.pc base t i + 4#64) v out w xs () (value v xs ()) ∧
      ReturnedLocal plan E s T N fr os ps blocks xs out d v w := by
  obtain ⟨k0, path⟩ := path
  obtain ⟨v, d, w, n, enter, ⟨run, log, after, keyD⟩, seen, left, rest⟩ :=
    now.callLocalFrom (fs := f :: reaches) (next := Layout.pc base t i + 4#64) (value := value) (results := results) (answer := answer) (free18 := free18) (kept := kept)
      (Went := fun n d => Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ Pac.SameKey s d)
      room slots (fun _ _ went => ⟨_, path.append went.1⟩) sp high sizes xs numbers ps sep given fun supplied inside => by
        obtain ⟨v, d, w, n, enter, _, _, run, log, after, seen, keyD, left⟩ :=
          callWorksAtKeepKey (more := []) (scope := InAreas T) caller good det loaded live ok back fits keys blKey sign cursor snap key cert saves
            (fun _ h => nomatch h) xs () supplied inside
        exact ⟨v, d, w, n + 1, enter, ⟨run, log, after, keyD⟩, seen, left⟩
  exact ⟨v, d, w, n, enter, run, log, after, seen, keyD, left, rest⟩

/-- Call a function that signs its return address and gets the address of a local variable. -/
theorem callSignedLocal {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code}
    {blocks : List Block} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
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
    (ps : List Owner) (sep : OwnersApart K N blocks ps = true)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      PassedLocal (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os blocks xs ps) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (Layout.pc base t i + 4#64) v out w xs () (value v xs ()) ∧
      ReturnedLocal plan E s T N fr os ps blocks xs out d v w :=
  nowLocalKeepKey now room slots caller good det loaded live ok back fits keys blKey sign
    (worksSignedAt_call caller good ok sign cursor key cert) saves cursor path snap key sp high sizes xs numbers ps sep given

/-- The same for a called function that doesn't sign. -/
theorem callKeepKeyLocal {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code}
    {blocks : List Block} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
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
    (ps : List Owner) (sep : OwnersApart K N blocks ps = true)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      PassedLocal (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os blocks xs ps) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (Layout.pc base t i + 4#64) v out w xs () (value v xs ()) ∧
      ReturnedLocal plan E s T N fr os ps blocks xs out d v w :=
  nowLocalKeepKey now room slots caller good det loaded live ok back fits keys blKey sign
    (fun _ _ _ _ => PathCall.worksAt cert) saves cursor path snap key sp high sizes xs numbers ps sep given

private theorem nowLocalRowsKeepKey {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code}
    {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cert : ∀ (plan' : AccessPlan) (v : State), Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → Pac.SameKey s v →
      WorksAt [] f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value plan' (only E (f :: reaches) (Layout.pc base t i + 4#64)) v) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ps qs : List Owner) (sep : OwnersApartRows K N blocks ps arrays qs = true)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      PassedLocal (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os blocks xs ps ∧
      PassedLocalRows (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os arrays ys qs) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      ReturnedLocalRows plan E s T N fr os ps qs blocks arrays d w := by
  obtain ⟨k0, path⟩ := path
  obtain ⟨v, d, w, n, enter, ⟨run, log, after, keyD⟩, seen, left, rest⟩ :=
    now.callLocalRowsFrom (fs := f :: reaches) (next := Layout.pc base t i + 4#64) (value := value) (results := results) (answer := answer) (free18 := free18) (kept := kept)
      (Went := fun n d => Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ Pac.SameKey s d)
      room slots (fun _ _ went => ⟨_, path.append went.1⟩) sp high sizes xs ys numbers ps qs sep given fun supplied inside => by
        obtain ⟨v, d, w, n, enter, _, _, run, log, after, seen, keyD, left⟩ :=
          callWorksAtKeepKey (more := []) (scope := InAreas T) caller good det loaded live ok back fits keys blKey sign cursor snap key cert saves
            (fun _ h => nomatch h) xs ys supplied inside
        exact ⟨v, d, w, n + 1, enter, ⟨run, log, after, keyD⟩, seen, left⟩
  exact ⟨v, d, w, n, enter, run, log, after, seen, keyD, left, rest⟩

/-- Call a function that signs its return address and gets the address of a local variable. -/
theorem callSignedLocalRows {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code}
    {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cert : WorksSigned f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ps qs : List Owner) (sep : OwnersApartRows K N blocks ps arrays qs = true)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      PassedLocal (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os blocks xs ps ∧
      PassedLocalRows (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os arrays ys qs) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      ReturnedLocalRows plan E s T N fr os ps qs blocks arrays d w :=
  nowLocalRowsKeepKey now room slots caller good det loaded live ok back fits keys blKey sign
    (worksSignedAt_call caller good ok sign cursor key cert) saves cursor path snap key sp high sizes xs ys numbers ps qs sep given

/-- The same for a called function that doesn't sign. -/
theorem callKeepKeyLocalRows {plan : AccessPlan} {E : Env} {s u : State} {T : List Area} {N K most kept : Nat}
    {fr : Slots} {os : List Obj} {out : StateSnap} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code}
    {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cert : Works f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ps qs : List Owner) (sep : OwnersApartRows K N blocks ps arrays qs = true)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      PassedLocal (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os blocks xs ps ∧
      PassedLocalRows (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os arrays ys qs) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      ReturnedLocalRows plan E s T N fr os ps qs blocks arrays d w :=
  nowLocalRowsKeepKey now room slots caller good det loaded live ok back fits keys blKey sign
    (fun _ _ _ _ => PathCall.worksAt cert) saves cursor path snap key sp high sizes xs ys numbers ps qs sep given

end CertiFFI.Card.Entry.CallSafety.MemorySignedCall
end
