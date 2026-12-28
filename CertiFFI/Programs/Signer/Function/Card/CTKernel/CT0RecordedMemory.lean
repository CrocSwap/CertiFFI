/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Retired

/-! Project offset and post-indexed scalar accesses from the shared record.
For a post-index instruction the register increment is absent from the
recorded address. Its use in the instruction's writeback is independent. -/
open IsaWitness.Release.TwoRun.ScalarIndex (Op addr base n seen word)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep (stackOK WriteNormalOK)
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
open IsaWitness.Release.TwoRun.ScalarIndex hiding Op word
open CT0Route OSWitness.Machine
open IsaWitness.Std.Mem.Store
set_option autoImplicit false
set_option maxRecDepth 40000

variable {E : Env} {P : VA → Prop} {p : RunStep} {op : Listing.Op}
  {c : Context} {align : Nat}

def accessAt (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (bytes : Nat) (write : Bool) : Access :=
  ⟨x.rn,if x.post then 0 else x.offset,bytes,write,none⟩

theorem accessAt_addr (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (bytes : Nat) (write : Bool) (s : State) :
    addr x (seeReset s) = (accessAt x bytes write).addr s := by
  unfold addr base seen
  simp only [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitLdpPost.baseVal_see,Access.addr,accessAt]
  cases h : x.post <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rfl
  · exact (BitVec.add_zero _).symm

theorem sourceAt (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (h : Retired E P p op align)
    (sh : CertiFFI.Card.Entry.shape op = .memory (accessAt x (n x) false))
    (mode : align = n x ∨ (n x = 4 ∧ IsaWitness.Release.TwoRun.ScalarIndex.Read.NormalEvents)) :
    stackOK p.pre.regs.SP_EL0 x.rn ∧ Source p.pre (addr x (seeReset p.pre)) (n x) := by
  let d := accessAt x (n x) false
  have a : d.Valid E P p align := by
    have acc := h.access
    rw [sh] at acc
    exact acc
  have perm : Access.Read p (d.addr p.pre) (n x) := a.permission
  have pos : 0 < n x := by
    rcases mode with e|⟨e,_⟩
    · exact e ▸ a.positive
    rw [e]; decide
  rw [accessAt_addr x (n x) false]
  refine ⟨a.stack,?_,a.span.low,by simpa only [BitVec.add_zero] using perm.readable 0 pos⟩
  rcases mode with e|⟨e,events⟩
  · apply Or.inl
    change isAligned (d.addr p.pre) (n x) = true
    simp [isAligned,← e,a.span.aligned]
  exact .inr ⟨e,events,fun i hi => perm.readable i (by omega),
    fun i hi => perm.normal i (by omega)⟩

theorem targetAt (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (bytes : Nat) (allow : VA → Prop)
    (h : Retired E P p op align)
    (sh : CertiFFI.Card.Entry.shape op = .memory (accessAt x bytes true))
    (grant : allow ((accessAt x bytes true).addr p.pre))
    (priv : StorePrivate c P p.pre op) :
    stackOK p.pre.regs.SP_EL0 x.rn ∧ Target allow c E p.pre
      (addr x (seeReset p.pre)) bytes align := by
  let d := accessAt x bytes true
  have a : d.Valid E P p align := by
    have acc := h.access
    rw [sh] at acc
    exact acc
  have ok : WriteNormalOK E p.pre (d.addr p.pre) bytes := a.permission
  rw [accessAt_addr x bytes true]
  refine ⟨a.stack,grant,?_,ok,?_⟩
  · change isAligned (d.addr p.pre) align = true
    simp [isAligned,a.span.aligned]
  intro i hi
  obtain ⟨⟨pa,upd⟩,e⟩ := Option.isSome_iff_exists.mp (ok.access.wr i hi)
  exact ⟨pa,upd,e,fun pub => pub (priv d sh rfl i hi (a.span.covers i hi) pa upd e)⟩

open IsaWitness.Forms.Impl.Forms.LoadStore

theorem retiredLdur {x : Ldur.Fields} (h : Retired E P p (.ldur x) align)
    (mode : align = n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldur x) ∨ (n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldur x) = 4 ∧ IsaWitness.Release.TwoRun.ScalarIndex.Read.NormalEvents)) :
    (ldur x).view c E p.pre :=
  sourceAt (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldur x) h rfl mode

theorem retiredLdrPost {x : LdrImmPost.Fields} (h : Retired E P p (.ldrPost x) align)
    (ok : LdrImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31)
    (mode : align = n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPost x) ∨ (n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPost x) = 4 ∧ IsaWitness.Release.TwoRun.ScalarIndex.Read.NormalEvents)) :
    (ldrPost x).view c E p.pre := by
  unfold ldrPost
  erw [dite_eq_left ok]
  exact sourceAt (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPost x) h rfl mode

theorem retiredLdrb {x : LdrbImmU.Fields} (h : Retired E P p (.ldrbU x) 1) :
    (ldrbU x).view c E p.pre := by
  have size : n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrbU x) = 1 := by change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide +kernel
  exact sourceAt (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrbU x) h (by rw [size]; rfl) (.inl size.symm)

theorem retiredLdrbPost {x : LdrbImmPost.Fields} (h : Retired E P p (.ldrbPost x) 1)
    (ok : LdrbImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31) :
    (ldrbPost x).view c E p.pre := by
  unfold ldrbPost
  erw [dite_eq_left ok]
  have size : n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrb x) = 1 := by change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide +kernel
  exact sourceAt (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrb x) h (by rw [size]; rfl) (.inl size.symm)

theorem retiredStrPost {x : StrImmPost.Fields}
    (h : Retired E P p (.strPost x) (n (IsaWitness.Release.TwoRun.ScalarIndex.Write.strPost x)))
    (ok : StrImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31)
    (priv : StorePrivate c P p.pre (.strPost x)) :
    (strPost x).view c E p.pre := by
  unfold strPost
  erw [dite_eq_left ok]
  exact targetAt (IsaWitness.Release.TwoRun.ScalarIndex.Write.strPost x) _ (fun _ => True) h rfl trivial priv

theorem retiredStrb {x : StrbImmU.Fields} (h : Retired E P p (.strbU x) 1)
    (priv : StorePrivate c P p.pre (.strbU x)) :
    (strbU x).view c E p.pre := by
  have size : n (strbOp x) = 1 := by change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide +kernel
  change stackOK _ (strbOp x).rn ∧ Target (fun _ => True) c E p.pre
    (addr (strbOp x) (seeReset p.pre)) (n (strbOp x)) (n (strbOp x))
  rw [size]
  exact targetAt (strbOp x) 1 (fun _ => True) h rfl trivial priv

theorem retiredStrbPost {x : StrbImmPost.Fields} (h : Retired E P p (.strbPost x) 1)
    (ok : StrbImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31)
    (priv : StorePrivate c P p.pre (.strbPost x)) :
    (strbPost x).view c E p.pre := by
  unfold strbPost
  erw [dite_eq_left ok]
  have size : n (IsaWitness.Release.TwoRun.ScalarIndex.Write.strb x) = 1 := by change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide +kernel
  change stackOK _ (IsaWitness.Release.TwoRun.ScalarIndex.Write.strb x).rn ∧ Target (fun _ => True) c E p.pre
    (addr (IsaWitness.Release.TwoRun.ScalarIndex.Write.strb x) (seeReset p.pre)) (n (IsaWitness.Release.TwoRun.ScalarIndex.Write.strb x)) (n (IsaWitness.Release.TwoRun.ScalarIndex.Write.strb x))
  rw [size]
  exact targetAt (IsaWitness.Release.TwoRun.ScalarIndex.Write.strb x) 1 (fun _ => True) h rfl trivial priv

open CT0Caller

theorem retiredLdpW {x : LdpOffset.Fields} (h : Retired E P p (.ldp x) 8)
    (sf : x.sf = 0#1) (ov : LdpOffset.ovLDP x = false)
    (low : (OpStep.baseOf p.pre.regs.gpr p.pre.regs.SP_EL0 x.Rn + LdpOffset.offset x).toNat
      + 16 ≤ 2^55) : (load x).view c E p.pre := by
  let d : Access := ⟨x.Rn,LdpOffset.offset x,8,false,none⟩
  have a := h.access
  simp only [CertiFFI.Card.Entry.shape,LdpOffset.dsz,sf] at a
  have b : d.Valid E P p 8 := a
  have perm : Access.Read p (d.addr p.pre) 8 := b.permission
  unfold load
  rw [dite_eq_right (show ¬ (x.sf = 1#1 ∧ LdpOffset.ovLDP x = false) by simp [sf])]
  erw [dite_eq_left ⟨sf,ov⟩]
  have eq : IsaWitness.Release.TwoRun.LdpExact.addr (IsaWitness.Release.TwoRun.LdpExact.narrow x sf ov) (seeReset p.pre) = d.addr p.pre := by
    unfold IsaWitness.Release.TwoRun.LdpExact.addr IsaWitness.Release.Export.KitLdpExact.address IsaWitness.Release.TwoRun.LdpExact.seen
    simp only [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
    rfl
  refine ⟨b.stack,?_⟩
  change PairView _ _ (IsaWitness.Release.TwoRun.LdpExact.addr (IsaWitness.Release.TwoRun.LdpExact.narrow x sf ov) (seeReset p.pre))
  have len : IsaWitness.Release.TwoRun.LdpExact.len (IsaWitness.Release.TwoRun.LdpExact.narrow x sf ov) = 8 := by
    change IsaWitness.Forms.Impl.LdstKit.pbytes2 32 = 8
    decide +kernel
  rw [eq,len]
  exact ⟨b.span.aligned,low,perm.readable,perm.normal⟩

theorem retiredStpW {x : StpOffset.Fields} (h : Retired E P p (.stp x) 4)
    (ok : x.sf = 0#1 ∧ StpOffset.ovST x = false)
    (events : IsaWitness.Release.TwoRun.StpWord.LaneEvents 8 4)
    (priv : StorePrivate c P p.pre (.stp x)) :
    (storePair x).view c E p.pre := by
  let y := IsaWitness.Release.TwoRun.PairIndex.offset x
  have len : IsaWitness.Release.TwoRun.PairIndex.len y = 8 := by
    simp only [IsaWitness.Release.TwoRun.PairIndex.len,y,IsaWitness.Release.TwoRun.PairIndex.offset,StpOffset.dsz,ok.1]
    decide +kernel
  unfold storePair
  erw [dite_eq_left ok]
  change stackOK _ y.rn ∧ Target (IsaWitness.Release.TwoRun.PairIndex.Permission (IsaWitness.Release.TwoRun.PairIndex.len y)) c E p.pre
    (addr y (seeReset p.pre)) (IsaWitness.Release.TwoRun.PairIndex.len y) (IsaWitness.Release.TwoRun.PairIndex.len y / 2)
  rw [len]
  refine targetAt y 8 _ h ?_ (.inr events) priv
  simp only [CertiFFI.Card.Entry.shape,accessAt,y,IsaWitness.Release.TwoRun.PairIndex.offset,StpOffset.dsz,ok.1]
  rfl

theorem retiredStpPostView {x : StpPost.Fields} (h : Retired E P p (.stpPost x) 8)
    (ok : x.sf = 1#1 ∧ StpPost.ovST x = false ∧ x.Rn.toNat ≠ 31)
    (priv : StorePrivate c P p.pre (.stpPost x)) :
    (storePost x).view c E p.pre := by
  let y := IsaWitness.Release.TwoRun.PairIndex.post x
  have len : IsaWitness.Release.TwoRun.PairIndex.len y = 16 := by
    simp only [IsaWitness.Release.TwoRun.PairIndex.len,y,IsaWitness.Release.TwoRun.PairIndex.post,StpPost.dsz,ok.1,↓reduceIte]
    decide +kernel
  have sh : CertiFFI.Card.Entry.shape (.stpPost x) = .memory (accessAt y 16 true) := by
    simp only [CertiFFI.Card.Entry.shape,accessAt,y,IsaWitness.Release.TwoRun.PairIndex.post,StpPost.dsz,ok.1,↓reduceIte]
    rfl
  unfold storePost
  erw [dite_eq_left ok]
  change stackOK _ y.rn ∧ Target (IsaWitness.Release.TwoRun.PairIndex.Permission (IsaWitness.Release.TwoRun.PairIndex.len y)) c E p.pre
    (addr y (seeReset p.pre)) (IsaWitness.Release.TwoRun.PairIndex.len y) (IsaWitness.Release.TwoRun.PairIndex.len y / 2)
  rw [len]
  refine targetAt y 16 _ h sh (.inl ?_) priv
  have a := h.access
  rw [sh] at a
  have b : (accessAt y 16 true).Valid E P p 8 := a
  simp [isAligned,b.span.aligned]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
