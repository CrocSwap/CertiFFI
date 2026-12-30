/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimOwn
import CertiFFI.Card.Entry.CallSafety.JointClaimOwnLibrary
/-! # The assumptions about functions with system calls or with blocks can all hold together
`own_exists` proves `OwnExists` of `JointClaim`: for every header whose assumptions pass the check and are `Fair`, every call in which code stands at the assumed functions and no two assumed functions start at one address, and every start of the library's memory with the four bytes of `errno` in it, there is ONE memory of the library, going on as `Own.GoesOn` says, with which every assumption about a function with system calls holds: described functions and all twelve of the C library.
In this memory malloc, calloc and realloc always answer NULL; blocks are only taken back.
One premise, `Bounded`, says something only for a header with a function that deals with blocks as its description says (`.told`): see there.
WHAT IT DOES NOT SAY
1. That the real functions behave so, or that the machine comes to such a state.
2. That malloc can give a block: for that see `malloc_can_give` in `JointHeap`, one call.
3. Anything about functions WITHOUT system calls but `GoesOn`: for a header with both kinds nobody has shown that all assumptions fit together. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

namespace PossibleReturn

variable {H : Header} {start : Own} {a : Assumption} {v t : State} {h : History}
variable {k : Nat} {b : Blocks} {base : BitVec 64} {s : State}

abbrev Ledger := (BitVec 64 → Prop) × (BitVec 64 → Nat → Prop)

def reclaimList (old : Ledger) (gone : List (BitVec 64)) : Ledger :=
  (fun q => old.1 q ∨ ∃ p ∈ gone, ∃ m, old.2 p m ∧ Claim.bytes p m q,
   fun p m => old.2 p m ∧ p ∉ gone)

def update (v : State) (record : Dealt) (old : Ledger) : Outside → Ledger
  | .system (.takes r) =>
    let p := arg 64 v r
    if p = 0 then old else
      (fun q => old.1 q ∨ ∃ m, old.2 p m ∧ Claim.bytes p m q,
       fun x m => old.2 x m ∧ x ≠ p)
  | .system (.told ..) => reclaimList old record.gone
  | _ => old

def ledger (H : Header) (start : Own) : History → Ledger
  | [] => (start.bytes [], start.given [])
  | c :: h =>
    let old := ledger H start h
    match H.assumed[c.number]? with
    | some a => update c.first c.dealt old a.outside
    | none => old

def owner (H : Header) (start : Own) (comes : History → State → State → Dealt → Prop) : Own :=
  ⟨fun h => (ledger H start h).1, start.errno, fun h => (ledger H start h).2, start.whole, comes⟩

variable {rel : History → State → State → Dealt → Prop}

theorem steady (off : H.allocates = false) : (owner H start rel).Steady := by
  have fixed (h : History) : ledger H start h = ledger H start [] := by
    induction h with
    | nil => rfl
    | cons c h ih =>
      rw [ledger.eq_2, ih]
      split
      · next a e =>
        have no : a.outside.allocates = false :=
          by simpa using List.any_eq_false.mp off a (List.mem_of_getElem? e)
        cases eq : a.outside with
        | quiet => rfl
        | system b =>
          rw [eq] at no
          cases b <;> first | rfl | cases no
      · rfl
  intro h k
  unfold Own.Same owner
  simp only [fixed h, fixed k, iff_self, implies_true, and_self]

theorem grows {q : BitVec 64} (init : start.bytes [] q) : (owner H start rel).bytes h q := by
  change (ledger H start h).1 q
  induction h with
  | nil => exact init
  | cons c h ih =>
    rw [ledger]
    split
    · next a _ =>
      cases a.outside with
      | quiet => exact ih
      | system b =>
        cases b with
        | none | gives | moves => exact ih
        | told => exact Or.inl ih
        | takes r =>
          simp only [update]
          split
          · exact ih
          · exact Or.inl ih
    · exact ih

variable {r : Dealt}

theorem subset {p : BitVec 64} {m : Nat} (g : (owner H start rel).given h p m) : start.given [] p m := by
  change (ledger H start h).2 p m at g
  induction h with
  | nil => exact g
  | cons c h ih =>
    rw [ledger] at g
    apply ih
    split at g
    · next a _ =>
      generalize a.outside = o at g; cases o with
      | quiet => exact g
      | system b =>
        cases b with
        | told => exact g.1
        | takes i =>
          simp only [update] at g
          split at g
          · exact g
          · exact g.1
        | _ => exact g
    · exact g

theorem protect {a : Assumption} (mem : a ∈ H.assumed) (told : a.outside.isTold = true)
    (low : Bounded H start) (tidy : start.Tidy [])
    (err : ∀ i < 4, start.bytes [] (start.errno + BitVec.ofNat 64 i)) :
    Protected (owner H start rel) h := by
  rintro p due q ⟨m,g,x⟩
  have init := subset g
  rcases due with zero | ⟨n,gn,whole⟩
  · exact absurd zero (tidy.pos _ _ init).1
  have wp := whole p ⟨0,(tidy.pos _ _ (subset gn)).2,by simp⟩
  constructor
  · have bound := low a mem told p m init wp
    obtain ⟨i,hi,rfl⟩ := x
    unfold IsaWitness.Release.Export.KitMem.Untagged
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rintro ⟨i,hi,rfl⟩
    exact tidy.out _ _ init _ x (err i hi)

theorem after (hit : H.assumed[k]? = some a) :
    ledger H start (⟨k, v, t, r⟩ :: h) = update v r (ledger H start h) a.outside := by
  simp only [ledger, hit]

theorem same (eq : ledger H start (⟨k, v, t, r⟩ :: h) = ledger H start h) :
    (owner H start rel).Same h (⟨k, v, t, r⟩ :: h) := by
  unfold Own.Same owner
  simp only [eq, iff_self, implies_true, and_self]

theorem quiet (hit : H.assumed[k]? = some a) (eq : a.outside = .quiet) :
    (owner H start rel).GoesOn h ⟨k, v, t, r⟩ .quiet :=
  same (by rw [after hit, eq]; rfl)

theorem goes (hit : H.assumed[k]? = some a) (eq : a.outside = .system b)
    (ok : ReplyOK v t b) (record : RecordOK (owner H start rel) h v t r b)
    (safe : a.outside.isTold = true → Protected (owner H start rel) h) : (owner H start rel).GoesOn h ⟨k, v, t, r⟩ a.outside := by
  rw [eq] at safe
  have step := after (r := r) (h := h) (v := v) (t := t) (start := start) hit
  rw [eq] at step ⊢
  cases b with
  | told may align =>
    obtain ⟨e,nd,places,walk,preserved⟩ := record
    refine ⟨nd,places,⟨[],e.symm,?_,?_,?_,?_⟩,fun x mx _ =>
      ⟨.ofWalks walk,fun q b _ => preserved (safe rfl) x mx q b⟩⟩
    · simp
    · simp
    · simp [owner,step,update,reclaimList,Own.Block]
    · simp [owner,step,update,reclaimList]
  | none => exact same step
  | gives z => exact .inl ⟨ok, same step⟩
  | moves r z =>
    obtain ⟨zero, mem, walk⟩ := ok
    exact .inl ⟨zero, same step, .ofWalks walk, fun q _ _ => congrFun mem q⟩
  | takes r =>
    simp only [Own.GoesOn, update] at step ⊢
    constructor
    · intro zero
      rw [ite_eq_left zero] at step
      exact same step
    · intro nz
      rw [ite_eq_right nz] at step
      simp only [Own.Block, owner, step, iff_self, implies_true, and_self]

theorem different {l : List Assumption} {j : Nat} {d : Assumption}
    (uniq : ((l.map fun a => a.entry.start base s).filter fun p => decide (p ≠ 0#64)).Nodup)
    (ha : l[k]? = some a) (hd : l[j]? = some d)
    (nz : a.entry.start base s ≠ 0#64) (eq : a.entry.start base s = d.entry.start base s) : k = j := by
  induction l generalizing j k with
  | nil => simp at ha
  | cons x xs ih =>
    have dn : d.entry.start base s ≠ 0#64 := eq ▸ nz
    cases k <;> cases j
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst x
      simp only [List.map_cons, List.filter_cons, decide_eq_true nz, ite_true, List.nodup_cons] at uniq
      exact False.elim (uniq.1 (List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨d, List.mem_of_getElem? hd, eq.symm⟩, decide_eq_true nz⟩))
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst x
      simp only [List.map_cons, List.filter_cons, decide_eq_true dn, ite_true, List.nodup_cons] at uniq
      exact False.elim (uniq.1 (List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨a, List.mem_of_getElem? ha, eq⟩, decide_eq_true dn⟩))
    · apply congrArg Nat.succ
      refine ih ?_ ha hd
      simp only [List.map_cons, List.filter_cons] at uniq
      split at uniq
      · exact (List.nodup_cons.mp uniq).2
      · exact uniq


abbrev empty : History → State → State → Dealt → Prop := fun _ _ _ _ => False

theorem contract (a : Assumption) (x : a.says.Model) (us : Caller) (base : BitVec 64)
    (H : Header) (start : Own) (rel : History → State → State → Dealt → Prop) (h : History) :
    a.contract x us base (owner H start rel) h = a.contract x us base (owner H start empty) h := by
  obtain ⟨_, _, _, _, _, _, o, w⟩ := a
  cases w with
  | library f => cases f <;> cases o with | quiet => rfl | system b => cases b <;> rfl
  | described d | dealing d _ => cases o with | quiet => rfl | system b => cases b <;> rfl

theorem transfer {signs : Bool} {how : How} {c : Library.Contract} {E : Env} {room : Nat}
    (eq : a.outside = .system b)
    (kept : Kept a.outside signs how c E room v t (owner H start empty) h) :
    Kept a.outside signs how c E room v t (owner H start rel) h := by
  rw [eq] at kept ⊢
  have move : BackSystem c E room v t (owner H start empty) h (.system b) →
      BackSystem c E room v t (owner H start rel) h (.system b) :=
    fun u => ⟨u.stays, u.sp, u.saved, u.float, u.same, u.gives⟩
  cases how with
  | last => exact move kept
  | call | inner => exact ⟨kept.1, move kept.2.1, kept.2.2⟩

/-- Require the return to meet every applicable promise at this program counter. -/
def back (H : Header) (models : Models H.assumed) (base : BitVec 64)
    (start : Own) (E : Env) (s : State) (h : History) (v t : State) (r : Dealt) : Prop :=
  let own := owner H start empty
  ∀ k a x, Picks H.assumed models k a x → ∀ b, a.outside = .system b →
    v.regs._PC = a.entry.start base s → ∀ how,
    Owed E s a.entry how (a.entry.start base s) a.room v →
    (a.contract x H.caller base own h).Owes a.room E v →
    Kept a.outside H.signs how (a.contract x H.caller base own h) E a.room v t own h ∧ ReplyOK v t b

    ∧ RecordOK own h v t r b ∧ a.says.Fits base own h v t r x

theorem together (plans : Plans) : OwnExists := by
  intro H models base start E s sound fair _ safe code low distinct tidy err
  let rel := back H models base start E s
  let own := owner H start rel
  let raw := owner H start empty
  refine ⟨own, rfl, fun _ => .rfl, fun _ => .rfl, fun _ _ => .rfl, fun off => steady off,
    fun _ _ hit eq _ _ _ _ => quiet hit eq, fun touch => .of_picks _ _ _ ?_⟩
  intro k a x pick sys there
  have mem : a ∈ H.assumed := List.mem_of_getElem? pick.get
  obtain ⟨b, eq⟩ : ∃ b, a.outside = .system b := by
    cases e : a.outside with
    | quiet => exact absurd e sys
    | system b => exact ⟨b, rfl⟩
  refine ⟨(code a mem sys there).1, (code a mem sys there).2, ?_⟩
  intro how d _ h v _ owed owes _
  have ce : a.contract x H.caller base own h = a.contract x H.caller base raw h :=
    contract a x H.caller base H start rel h
  rw [ce] at owes ⊢
  have can : ∃ t r, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ ReplyOK v t b ∧ RecordOK raw h v t r b ∧ a.says.Fits base raw h v t r x ∧
      ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
        Kept a.outside H.signs how' (a.contract x H.caller base raw h) E a.room v t raw h := by
    have get := fun how' o => one_record (own := raw) (h := h) (s := s) (v := v)
      plans H a x base how' mem (sound a mem) (fair.pick pick) safe eq
      (fun i hi => grows (err i hi)) o owes
    by_cases call : ∃ how', how' ≠ .last ∧ Owed E s a.entry how' (a.entry.start base s) a.room v
    · obtain ⟨how', ne, o⟩ := call
      obtain ⟨t, r, ret, kept, ok, fit, recd⟩ := get how' o
      exact ⟨t, r, ret, ok, recd, fit, fun _ _ => kept.how sys ne⟩
    · have last : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v → how' = .last :=
        fun how' o => Classical.byContradiction fun ne => call ⟨how', ne, o⟩
      obtain ⟨t, r, ret, kept, ok, fit, recd⟩ := get how owed
      exact ⟨t, r, ret, ok, recd, fit, fun how' o => by rw [last how' o, ← last how owed]; exact kept⟩
  have each (t : State) (r : Dealt) (ret : Returns a.outside E v t r own h) :
      Kept a.outside H.signs how (a.contract x H.caller base raw h) E a.room v t raw h ∧ ReplyOK v t b ∧
      RecordOK raw h v t r b ∧ a.says.Fits base raw h v t r x := by
    rw [eq] at ret
    have came : rel h v t r := ret.2.1
    exact came k a x pick b eq owed.pc how owed owes
  refine ⟨⟨?_, fun t r ret => transfer eq (each t r ret).1⟩, ?_⟩
  · obtain ⟨t, r, ret, ok, recd, fit, kept⟩ := can
    refine ⟨t, r, ?_⟩
    rw [eq]
    refine ⟨ret, ?_, by cases b <;> first | trivial | exact recd⟩
    intro j a' y other b' eq' pc how' o _
    have e : k = j := different distinct pick.get other.get there (owed.pc.symm.trans pc)
    subst j
    cases pick.same other
    have eb := Outside.system.inj (eq.symm.trans eq')
    subst b'
    exact ⟨kept how' o, ok, recd, fit⟩
  · intro t r ret
    rw [Nat.zero_add]
    obtain ⟨_,ok,recd,fit⟩ := each t r ret
    constructor
    · apply goes pick.get eq ok
      · cases b <;> exact recd
      · intro told
        apply protect mem told low _ err
        apply tidy
        apply List.any_eq_true.mpr
        refine ⟨a, mem, ?_⟩
        rw [eq] at told ⊢
        cases b <;> first | rfl | cases told
    · clear ret
      obtain ⟨_,_,_,_,_,_,_,w⟩ := a
      cases w <;> exact fit

end PossibleReturn

theorem own_exists : OwnExists :=
  PossibleReturn.together PossibleReturn.plans

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
