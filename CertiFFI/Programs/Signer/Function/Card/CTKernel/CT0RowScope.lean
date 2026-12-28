/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RecordedRows
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage

/-! A scope bounded away from the translation limit gives narrow paired
loads the extra eight bytes of arithmetic headroom. Readability remains
an obligation only for the eight bytes actually accessed. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Forms.Impl.Forms.LoadStore
open CT0Route CT0Decode CT0Plan EntryCT0
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000

variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {n : Nat}
  {a z : State} {c : Context} {R : VA → Prop}

/-- Use this shortcut only when the writable part of the scope is private.
The envelope as a whole also contains public saves and needs StoresIn
on the inner segment instead. -/
theorem StoresIn.ofScope (inside : ∀ q, P q → TagClosed E.writes q → R q) :
    StoresIn plan E P a n R := by
  intro p op d j hj pre hit h b sh write i hi
  have acc := h.access
  rw [sh] at acc
  have v : b.Valid E P p d := acc
  have perm := v.permission
  rw [ite_eq_left write] at perm
  exact inside _ (v.span.covers i hi) (perm.inW _ ⟨i,hi,rfl⟩)

def Headroom (P : VA → Prop) := ∀ q, P q → q.toNat < 2^55 → q.toNat + 16 ≤ 2^55

theorem Headroom.mono (h : Headroom P) (sub : ∀ q, R q → P q) : Headroom R :=
  fun q inside => h q (sub q inside)

/-- The signed low-half premise supplies headroom even if the scope
contains tagged aliases. The actual access is below 2^55 by SpanAt. -/
theorem Headroom.full {L : CtKernelLayout} {args : CtSignArgs}
    (dis : CtSignDisjoint L args) : Headroom (ctFullScope L args) := by
  rintro q ⟨v,inside,alias⟩ low
  have small := dis.low_half v inside
  obtain rfl := (tagEq_iff_of_lt (x := q) (y := v) (by omega) (by omega)).mp alias
  omega

theorem Headroom.inner {L : CtKernelLayout} {args : CtSignArgs}
    (dis : CtSignDisjoint L args) :
    Headroom (fun q => ctInnerStack (args.sp0 - 32#64) q ∨ ctRodataScope L q) := by
  apply (Headroom.full dis).mono
  intro q h
  refine ⟨q,.inr ?_,rfl⟩
  rcases h with ⟨i,hi,rfl⟩|ro
  · refine .inr (.inl ⟨i,by omega,?_⟩)
    rw [BitVec.sub_sub]
    rfl
  exact .inl ro

/-- Event-family premises do not depend on the execution. -/
def RowGrant (d : Nat) (op : Listing.Op) :=
  scalarEvents d op ∧ (match op with
    | .ldp x => x.sf = 1#1 → d ≠ 8 → LdpExact.NormalEvents
    | .stp x => x.sf = 0#1 → IsaWitness.Release.TwoRun.StpWord.LaneEvents 8 4
    | _ => True)

theorem RowExtras.ofScope (room : Headroom P)
    (grants : ∀ pc op d, plan pc = some (op,d) → RowGrant d op) :
    RowExtras plan E P a n := by
  intro p op d j hj pre hit h
  obtain ⟨scalar,pair⟩ := grants _ _ _ hit
  refine ⟨scalar,?_⟩
  unfold pairExtra
  split
  · rename_i x
    refine ⟨pair,fun sf => ?_⟩
    let b : CertiFFI.Card.Entry.Access := ⟨x.Rn,LdpOffset.offset x,8,false,none⟩
    have acc := h.access
    have size : 2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LdpOffset.dsz x) = 8 := by
      simp only [LdpOffset.dsz,sf]
      decide +kernel
    simp only [CertiFFI.Card.Entry.shape,size] at acc
    have v : b.Valid E P p d := acc
    have low : (b.addr p.pre).toNat + 8 ≤ 2^55 := v.span.low
    apply room (b.addr p.pre) _ (by omega)
    simpa only [BitVec.add_zero] using v.span.covers 0 (by change 0 < 8; decide)
  · exact pair
  · trivial

/-- Reuse the event proofs by listing and index, including when identical
encodings at two sites have different alignment guarantees. -/
theorem RowExtras.ofPlanAt {ls : List Listing.Text} {width : Listing.Text → Nat → Nat}
    (room : Headroom P)
    (grants : ∀ l ∈ ls, ∀ k < l.count, RowGrant (width l k) (l.op k)) :
    RowExtras (planAt c width ls) E P a n := by
  apply ofScope room
  intro pc op d hit
  obtain ⟨t,mem,k,hk,_,eq⟩ := planAt_hit hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact grants t mem k hk

/-- Lift a child's actual footprint through plan extension and changes of
ambient scope. The child's record supplies the very same pre-state, even
when a parent has more writable bytes or the same PC is visited twice. -/
theorem StoresIn.extend {child : AccessPlan} {Q : VA → Prop}
    (inside : StoresIn child E Q a n R) (kernel : LinuxK) (log : Recorded child E Q n a z)
    (placed : ∀ pc row, child pc = some row → plan pc = some row) :
    StoresIn plan E P a n R := by
  intro p op d j hj pre hit _ b sh write i hi
  obtain ⟨_,_,_,u,_,_,_,other,w,_,_,_,_,pos,_,_,pc,h⟩ := log.lookup 0 kernel hj pre
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((placed _ _ pc).symm.trans hit))
  rw [← pos] at pre pc ⊢
  exact inside u other w j hj pre pc h b sh write i hi

/-- The last 32 bytes are public saves. Only actual stores must miss
them. In particular loads need no restriction on this part of the stack. -/
def outsideSaves (args : CtSignArgs) (q : VA) : Prop :=
  ∀ j : Nat, 4096 ≤ j → j < 4128 → q ≠ args.sp0 - 4128#64 + BitVec.ofNat 64 j

theorem StoresIn.private_iff_outsideSaves {L : CtKernelLayout} {args : CtSignArgs}
    (dis : CtSignDisjoint L args) (writes : ∀ q, E.writes q → ctWriteScope args q) :
    StoresIn plan E P a n (privateWrites args) ↔ StoresIn plan E P a n (outsideSaves args) := by
  constructor
  · intro h
    refine h.mono (S := outsideSaves args) ?_
    rintro q privateQ j lo hi rfl
    exact privateWrites.excludesSaved dis lo hi privateQ
  intro h p op d j hj pre hit retired b sh write i hi
  have acc := retired.access
  rw [sh] at acc
  have v : b.Valid E P p d := acc
  have perm := v.permission
  rw [ite_eq_left write] at perm
  obtain ⟨q,w,alias⟩ := perm.inW _ ⟨i,hi,rfl⟩
  have wr := writes q w
  have small : q.toNat < 2^48 := by
    apply dis.low_half
    rcases wr with stack|out
    · exact .inr (.inr (.inl stack))
    exact .inr (.inr (.inr (.inr out)))
  have low := v.span.low
  have byte : (b.addr p.pre + BitVec.ofNat 64 i).toNat < 2^55 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have same := (tagEq_iff_of_lt (x := b.addr p.pre + BitVec.ofNat 64 i) (y := q)
    (by omega) (by omega)).mp alias
  rw [same]
  rcases wr with ⟨k,hk,eq⟩|out
  · left
    have safe := h p op d j hj pre hit retired b sh write i hi
    exact ⟨k, Nat.lt_of_not_ge (fun ge => safe k ge hk (same.trans eq)),eq⟩
  exact .inr out

/-- A local scope may include all read-only inputs, the output, and any
part of the inner stack. Read-only inputs need not be mutually disjoint. -/
theorem StoresIn.ofSignerScope {L : CtKernelLayout} {args : CtSignArgs}
    (dis : CtSignDisjoint L args) (writes : ∀ q, E.writes q → ctWriteScope args q)
    (scope : ∀ q, P q → ctInnerStack (args.sp0 - 32#64) q ∨ ctRodataScope L q ∨
      ctInScope args q ∨ ctOutScope args q ∨ ctCodeScope L q) :
    StoresIn plan E P a n (privateWrites args) := by
  refine (private_iff_outsideSaves dis writes).mpr (ofScope ?_)
  rintro q h _ j lo hi rfl
  have stack : ctEnvStack args (args.sp0 - 4128#64 + BitVec.ofNat 64 j) := ⟨j,hi,rfl⟩
  rcases scope _ h with inner|ro|input|out|code
  · unfold ctInnerStack at inner
    rw [BitVec.sub_sub] at inner
    exact privateWrites.excludesSaved dis lo hi (.inl inner)
  · exact dis.stack_rodata _ stack ro
  · exact dis.stack_in _ stack input
  · exact dis.stack_out _ stack out
  exact dis.stack_code _ stack code

/-- Project a segment recorded under the full signer permissions. Checking
the static rows and proving that the segment misses the public save slots
suffice. The physical destination proof uses the selected entry state. -/
theorem Project.ofSignerRows {ls : List Listing.Text} {width : Listing.Text → Nat → Nat}
    (log : Recorded (planAt c width ls) (imageEnv Shared.layout Shared.args Shared.image)
      (ctFullScope Shared.layout Shared.args) n a z)
    (rows : ∀ l ∈ ls, ∀ k < l.count, recordedCheck (width l k) (l.op k) = true ∧
      RowGrant (width l k) (l.op k))
    (stores : StoresIn (planAt c width ls) (imageEnv Shared.layout Shared.args Shared.image)
      (ctFullScope Shared.layout Shared.args) a n (outsideSaves Shared.args))
    (i : Fin 2) (label : c.sec = ctSignExitSec Shared.args (Shared.state i))
    (front : Walks (seeReset (Shared.state i)) (seeReset a)) :
    Project (planAt c width ls) (imageEnv Shared.layout Shared.args Shared.image)
      (ctFullScope Shared.layout Shared.args) c a n := by
  have dis := (Shared.system i).disjoint
  exact ofInnerRows Shared.k log (planAt_checked fun l mem k hk => (rows l mem k hk).1)
    (RowExtras.ofPlanAt (Headroom.full dis) fun l mem k hk => (rows l mem k hk).2)
    ((StoresIn.private_iff_outsideSaves dis (fun _ h => h)).mpr stores) i label front

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
end
