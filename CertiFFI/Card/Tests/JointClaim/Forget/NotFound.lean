/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Loop

/-! The two ways to miss converge at the return at instruction 21. The conclusion uses the same Post as the successful search. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety.Versions
open Fields
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Tests.Forget CertiFFI.Card.Tests.Forget.Steps.forget
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
variable {plan : AccessPlan} {E : Env} {s : State} {own : Own} {m : H.Held} {i j k : Nat}
  {t : StateSnap} {a b : BitVec 64} {V : Bytes}

def Post (E : Env) (s : State) (own : Own) (m : H.Held) (h : History) (u : State) : Prop :=
  (false = true → Simd.Enabled u) ∧ (true = true → H.Follows 0 own E value s m h) ∧
  ∃ e, value (H.seen s (H.replies own h)) m e ∧ (true = true → H.Arrives 0 E s u e) ∧
    H.Holds 0 s own m 4624 (ours s m) (hs s m) h u e

def left (a b : BitVec 64) (ns : List Item) : Left H.blocks H.arrays H.vars H.errno H.structs H.lists :=
  ⟨(((#v[a], #v[b], ()) : Contents ends.parts), ()), (), (), (), (), (ns, ())⟩
def Described (s : State) (m : H.Held) (a b : BitVec 64) (ns : List Item) (V : Bytes) : Prop :=
  WrittenBlock s ends V (#v[a], #v[b], ()) ∧ ListAfter items s V (nodes m).length ns

theorem Described.holds {ns : List Item} (d : Described s m a b ns V) (own : Own) :
    (left a b ns).Holds 0 own.errno s V m :=
  ⟨⟨d.1,trivial⟩, trivial,trivial,trivial,trivial,⟨d.2,trivial⟩⟩

theorem oneVec {α : Type} (v : Vector α 1) : #v[v[0]] = v := by
  apply Vector.ext
  intro i hi
  have : i = 0 := by omega
  subst i
  rfl

theorem headContent (m : H.Held) :
    ((#v[firstOf m], #v[lastAt m], ()) : Contents ends.parts) = m.blocks.1 := by
  unfold firstOf lastAt
  rw [oneVec,oneVec]
  rfl

theorem Facts.start (c : Facts E s own m) :
    Described s m (firstOf m) (lastAt m) (nodes m) (memory s) := by
  constructor
  · rw [headContent]
    exact ⟨(c.head.read (.inr rfl)).2.1, (c.head.read (.inr rfl)).2.2, fun _ _ _ _ => rfl⟩
  · exact Linked.toWritten c.list.ends (given_listAt c.list (.inr rfl)) (fun _ _ => PaddingKept.start s _)

theorem postReturn {h : History} {u origin : State} {r : BitVec 32} {ns : List Item} {gone : List (BitVec 64)}
    (pc : u.regs._PC = E.ret) (floats : Library.LowFloats s u)
    (stay : StaysFor own.leaves s origin) (snap : atSnap origin t u)
    (sp : t.sp = s.regs.SP_EL0) (keeps : H.Keeps s t.g)
    (result : slice t.g 0 32 0 = r)
    (val : value (H.seen s) m (returned r a b ns gone))
    (news : H.news h = []) (still : H.still (hs s m) h = [])
    (back : (H.gone (hs s m) h).map Prod.fst = gone)
    (other : Others H.outside H.library own s (ours s m) t.V [])
    (mem : (left a b ns).HoldsBut 0 own.errno s t.V m (H.gone (hs s m) h)) :
    Post E s own m h u := by
  refine ⟨nofun,fun _ => trivial, returned r a b ns gone, val, fun _ => ⟨pc,floats⟩, t.g,t.V,?_,?_,
    keeps,rfl,result,nofun,trivial,trivial,?_,mem⟩
  · refine ⟨?_,?_,nofun⟩
    · rw [news]; exact List.Perm.refl _
    · rw [back]
  · rw [still]
    exact ⟨stay.trans (.ofWalks snap.1),snap.2.1,snap.2.2.1.trans sp,trivial,snap.2.2.2.2⟩
  · rwa [still]

theorem missPost (c : Facts E s own m) (r : Miss s m t) {u : State}
    (pc : u.regs._PC = E.ret) (floats : Library.LowFloats s u)
    (stay : StaysFor own.leaves s s) (snap : atSnap s t u) :
    Post E s own m [] u := by
  obtain ⟨no,none⟩ := c.miss r.ear
  apply postReturn (a := firstOf m) (b := lastAt m) (ns := nodes m) (gone := []) (r := 0)
    pc floats stay snap r.sp (fun j hj ge _ => r.saved j hj ge)
  · change t.g[0].extractLsb' 0 32 = _
    rw [r.zero]; rfl
  · unfold value
    rw [show firstWith ((nodes m).map Item.data) ((H.seen s).x 1) = Option.none from no]
  · rfl
  · rw [none]; rfl
  · rw [none]; rfl
  · rw [r.mem]
    exact fun _ _ _ _ => rfl
  · rw [none,r.mem]; exact c.start.holds own

theorem onMiss (c : Context plan E s own m) (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) :
    OnMiss plan E s own m (Post E s own m) := by
  intro t r
  have row : Return.RetRow plan E (site image 21) :=
    ⟨c.placed.code 21 (by decide),_,c.placed.planAt 21 (by decide)⟩
  exact HeapRest.finish c.good c.det row low ((r.saved 30 (by decide) (by decide)).trans lr)
    (fun _ => missPost c.toFacts r)

theorem planAway (only : OnlyThese plan [CertiFFI.Card.Tests.Forget.code]) : NoFar plan (fars own s) := by
  intro f hf x eq
  cases List.mem_singleton.mp hf
  obtain ⟨code,hc,j,hj,e⟩ := only _ _ eq
  cases List.mem_singleton.mp hc
  have outside : ∀ j < 29, (0x407590#64) ≠ site image j := by
    have h : (List.range 29).all (fun j => 0x407590#64 != site image j) = true := by decide +kernel
    intro j hj
    exact bne_iff_ne.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  exact outside j hj e

theorem contextOf {h : Hidden H.guard} (p : prem plan E s own h m)
    (l : Claim.Loaded plan E [CertiFFI.Card.Tests.Forget.code]) (g : E.Safe) (d : CodeDet E.code) :
    Context plan E s own m :=
  ⟨enter p,l,g,d,planAway ((p.2.2.2.2.2.2.2.2.2.1 rfl).2)⟩

theorem notFound (c : Context plan E s own m) (here : At E (site image 0) s)
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)
    (no : firstWith ((nodes m).map Item.data) (key s) = none) :
    Sure false plan (fun _ => E) (scope s m) (fars own s) [] s.regs.SP_EL0 (Post E s own m) [] s := by
  apply HeapRest.start here (startSnap s)
  refine searchRest c (onMiss c low lr) ?_
  intro i t r eq
  have yes := (c.toFacts.hit r.lt r.ear eq).1
  rw [no] at yes
  contradiction
