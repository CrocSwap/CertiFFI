/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.SpanAt
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeFetch

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open CertiFFI.Card.Walk (cycleEdge)
open IsaWitness.Std (State)
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {r : LaunchRecord} {P : VA → Prop} {k : LinuxK} {s : State} {i : Nat} {p : RunStep}

variable {b : VA} {n : Nat}

/-- The byte footprint of every listed access is in scope. Pairs are
aligned to an element even when the full pair crosses a quantity. -/
theorem XA.span {e : Alloc.Ent} (x : XA r P e k s)
    (atSite : (b,n) ∈ e.loads ++ e.stores) : SpanAt P b n (min n 8) := by
  have cover : ∀ j < n, P (b + BitVec.ofNat 64 j) := by
    intro j hj
    apply x.covers
    right
    rcases List.mem_append.mp atSite with h|h
    · exact .inl ⟨(b,n),h,j,hj,rfl⟩
    · exact .inr ⟨(b,n),h,j,hj,rfl⟩
  have tls := x.ok.tlsLo
  have ta := x.ok.tlsAl
  have slot := x.ok.slotLo
  have sa := x.ok.slotAl
  have pg := x.ok.pgLo
  have pa := x.ok.pgAl
  have blk := x.ok.blkLo
  have ba := x.ok.blkAl
  have sp := x.ok.spLo
  have al := x.ok.spAl
  simp only [Alloc.Ent.loads,Alloc.Ent.stores,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at atSite
  rcases atSite with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    cases h <;> refine ⟨?_,?_,cover⟩ <;> (try assumption) <;>
    (try simp only [Alloc.Ent.fp,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,show min 2 8 = 2 from rfl,
      show min 4 8 = 4 from rfl,show min 8 8 = 8 from rfl,show min 16 8 = 8 from rfl]) <;>
    omega

theorem XF.span {e : FreeObj.Ent} (x : XF r P e k s)
    (atSite : (b,n) ∈ e.loads ++ e.stores) : SpanAt P b n (min n 8) := by
  have cover : ∀ j < n, P (b + BitVec.ofNat 64 j) := by
    intro j hj
    apply x.covers
    right; right
    rcases List.mem_append.mp atSite with h|h
    · exact .inl ⟨(b,n),h,j,hj,rfl⟩
    · exact .inr ⟨(b,n),h,j,hj,rfl⟩
  have img : e.b.toNat + (FreeObj.mapSlot.toNat + 8) ≤ 2^55 := x.ok.bLo
  have al := x.ok.bAl
  have align : FreeObj.mapSlot.toNat % 8 = 0 := by decide
  have hdr := x.ok.aLo
  have ha := x.ok.aAl
  have pg := x.ok.pgLo
  have pa := x.ok.pgAl
  have l1 := x.ok.l1Lo
  have a1 := x.ok.l1Al
  have l2 := x.ok.l2Lo
  have a2 := x.ok.l2Al
  have first : (e.a + 4#64).toNat + 4 ≤ 2^55 ∧ (e.a + 4#64).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have map : (e.b + FreeObj.mapSlot).toNat + 8 ≤ 2^55 ∧ (e.b + FreeObj.mapSlot).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    omega
  have head : (e.pg + 24#64).toNat + 8 ≤ 2^55 ∧ (e.pg + 24#64).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have used : (e.pg + 16#64).toNat + 4 ≤ 2^55 ∧ (e.pg + 16#64).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  generalize eq : (b,n) = z at atSite
  rw [show b = z.1 by rw [← eq], show n = z.2 by rw [← eq]] at cover ⊢
  clear eq
  simp only [FreeObj.Ent.loads,FreeObj.Ent.stores,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at atSite
  rcases atSite with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨first.1,first.2,cover⟩
  · exact ⟨map.1,map.2,cover⟩
  · exact ⟨l1,a1,cover⟩
  · exact ⟨l2,a2,cover⟩
  · exact ⟨show e.pg.toNat + 8 ≤ 2^55 by omega,pa,cover⟩
  · exact ⟨head.1,head.2,cover⟩
  · exact ⟨used.1,used.2,cover⟩
  · exact ⟨head.1,head.2,cover⟩
  · exact ⟨hdr,ha,cover⟩
  · exact ⟨used.1,used.2,cover⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
