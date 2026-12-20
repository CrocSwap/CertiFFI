/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocSites
public import CertiFFI.Card.Walk.Memory

/-! D2712. The warm allocation as a walk table: its 27 rows are the entry record's trajectory, and
every admitted entry state starts the walk at row 0 with the access each store needs. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The warm path's rows. -/
@[expose] def allocTable (e : Alloc.Ent) : Table where
  len := 27
  pc := e.pcAt
  word := Alloc.warmWord
  gpr := e.gAt
  sp := e.spAt
  view := e.viewAt
  region := e.Region
  writes := e.foot
  ret := e.g0[30]

theorem pcAt_lt (e : Alloc.Ent) {i : Nat} (hi : i < 27) :
    e.pcAt i = e.b + Alloc.entryV2 + BitVec.ofNat 64 (4 * i) := by
  simp [Alloc.Ent.pcAt, hi]

variable {r : LaunchRecord} {P : VA → Prop} {e : Alloc.Ent} {k : LinuxK} {s : State}

theorem XA.valid (x : XA r P e k s) : (allocTable e).Valid where
  region := fun i hi => ⟨i, hi, pcAt_lt e hi⟩
  miss := fun i hi => x.miss hi
  low := by
    intro i hi
    have hi' : i < 27 := hi
    have lo : e.b.toNat + Alloc.entryV2.toNat + 108 ≤ 2 ^ 55 := x.ok.bLo
    show (e.pcAt i).toNat + 4 ≤ 2 ^ 55
    rw [pcAt_lt e hi']
    bv_omega
  clear := by
    intro i hi j hj
    have hi' : i < 27 := hi
    show ¬ KitMem.TagClosed e.foot (e.pcAt i + BitVec.ofNat 64 j)
    rw [pcAt_lt e hi']
    have a : e.b + Alloc.entryV2 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j =
        e.b + Alloc.entryV2 + BitVec.ofNat 64 (4 * i + j) := by bv_omega
    rw [a]
    exact codeClear x.ok (by omega)

/-- Every admitted entry state is at row 0. -/
theorem XA.start (x : XA r P e k s) : (allocTable e).At s 0 s := by
  obtain ⟨pc, gpr, sp, view⟩ := x.row
  refine Table.entry ⟨pc, gpr, sp, view, trivial⟩ ?_ x.small x.system.btype x.entry.rdd ?_
  · have h := x.ready
    rw [show e.b + Alloc.entryV2 = e.pcAt 0 by simp [Alloc.Ent.pcAt]] at h
    exact h
  · intro j hj
    have hj' : j < 27 := hj
    exact x.fetch ⟨j, hj', pcAt_lt e hj', rfl⟩

/-- Every store has its access at the entry. -/
theorem XA.store (x : XA r P e k s) {b : VA} {n : Nat} (h : (b, n) ∈ e.stores) :
    StoreAccess s b n := by
  refine ⟨x.entry.wna _ h, x.entry.wr _ h, ?_⟩
  have sl := x.ok.spLo
  have tl := x.ok.tlsLo
  have pl := x.ok.pgLo
  have bl := x.ok.blkLo
  simp only [Alloc.Ent.stores, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> bv_omega

/-- Every load byte has a normal leaf at the entry. -/
theorem XA.leaf (x : XA r P e k s) {b : VA} {n : Nat} (h : (b, n) ∈ e.loads) :
    ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s)
      (b + BitVec.ofNat 64 i) := x.entry.nl _ h

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
