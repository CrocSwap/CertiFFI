/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayWrites
public import CertiFFI.Card.Rules.Release.Export.LineCert.SingleMode
public import CertiFFI.Card.Rules.Release.Export.KitLdpPost
public import CertiFFI.Card.Interrupt.DescriptorBody
public import CertiFFI.Card.Interrupt.ShortReads
public import CertiFFI.Card.Rules.Release.Export.KitLoadUSp
public import CertiFFI.Card.Rules.Release.Export.KitStoreUGpr

/-! A GPR access uses an independently drawn descriptor. On the selected
path, no other draw or call remains after the memory operation. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.LdstKit
set_option autoImplicit false

def RegisterTail (p : Prog) : Prop :=
  p.ChoiceSites [] ∧ p.Calls [] ∧ p.NoRaise

theorem RegisterTail.spe : RegisterTail speTail :=
  ⟨.test (.setRegs .done) .done,.test (.setRegs .done) .done,.test (.setRegs .done) .done⟩

theorem RegisterTail.set {p : Prog} {g fp} (h : RegisterTail p) :
    RegisterTail (.setRegs g fp p) :=
  ⟨.setRegs h.1,.setRegs h.2.1,.setRegs h.2.2⟩

/-- These are the only continuations after a successful GPR access. -/
inductive AccessTail : Prog → Prop where
  | spe : AccessTail speTail
  | set {p g fp} (tail : AccessTail p) (bound : ∀ l ∈ fp, l ∈ replayWrites) :
      AccessTail (.setRegs g fp p)
  | bump {site p} (tail : AccessTail p) : AccessTail (.bump site p)
  | skip {ks p} (tail : AccessTail p) : AccessTail (.skip ks p)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} (next : ∀ v, AccessTail (k v)) :
      AccessTail (.peek f k)

theorem AccessTail.reg {p : Prog} (h : AccessTail p) : RegisterTail p := by
  induction h with
  | spe => exact .spe
  | set _ _ ih => exact ih.set
  | bump _ ih => exact ⟨.bump ih.1,.bump ih.2.1,.bump ih.2.2⟩
  | skip _ ih => exact ⟨.skip ih.1,.skip ih.2.1,.skip ih.2.2⟩
  | peek _ ih => exact ⟨.peek (fun v => (ih v).1),.peek (fun v => (ih v).2.1),
      .peek (fun v => (ih v).2.2)⟩

theorem AccessTail.x {p g} (h : AccessTail p) {d : BitVec 5} :
    AccessTail (.setRegs g (xFp d) p) :=
  h.set (by
    unfold xFp
    split
    · intro l hl
      cases List.mem_singleton.mp hl
      simp [replayWrites,BtiStep.allGprs]
    · simp)

/-- A scalar access. Outside the descriptor it reads only `shortReads`. -/
inductive AccessProgram (R : Regs → Prop)
    (allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop)
    (op : MemOp) : Prog → Prop where
  | bump {site p} (next : AccessProgram R @allow op p) : AccessProgram R @allow op (.bump site p)
  | peek {α : Type} {f : Regs → α} {k : α → Prog}
      (same : ∀ r r', HostAgree shortReads r r' → f r = f r')
      (next : ∀ r, R r → AccessProgram R @allow op (k (f r))) :
      AccessProgram R @allow op (.peek f k)
  | descriptor {tc k} (body : DescriptorBody R @allow AccessTail k)
      (reads : ∀ D, HostReads shortReads (k D)) :
      AccessProgram R @allow op (IsaWitness.Forms.Impl.Mem.accGPRProg op false false tc k)

variable {R : Regs → Prop} {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}

open IsaWitness.Release.Export.KitLdpPost (baseVal)

theorem DescriptorBody.base {n : BitVec 5} {k : AccessDescriptor → BitVec 64 → Prog}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (next : ∀ r, R r → DescriptorBody R @allow AccessTail (fun a => k a (baseVal n r))) :
    DescriptorBody R @allow AccessTail (fun a => baseProg n (k a)) := by
  unfold baseProg
  by_cases h : n.toNat = 31
  · simp only [h, ↓reduceIte,spCheckProg]
    refine .bump (.skip (.test ?_ (fun _ _ _ => .peek ?_)))
    · intro s hs bad
      rw [sp h _ hs] at bad
      contradiction
    · simpa only [baseVal,h,↓reduceIte] using next
  · simp only [h,↓reduceIte]
    exact .peek (by simpa only [baseVal,h,↓reduceIte] using next)

theorem AccessProgram.load {n t : BitVec 5} {off : BitVec 64} {dsz : Nat}
    (regsize : Nat) (signed : Bool)
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → allow (fun a => Mem.Call.read (baseVal n r + off) (dbytes dsz) a)) :
    AccessProgram R @allow .MemOp_LOAD (loadUProg dsz regsize signed n t off) := by
  refine .bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .call (fun _ _ _ => rfl) fun _ => ShortReads.setX _ _ ShortReads.spe))
  intro r hr
  exact .call (mem r hr) (fun _ => AccessTail.spe.x)

theorem AccessProgram.store {n t : BitVec 5} {off : BitVec 64} {dsz : Nat}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → ∀ v : BitVec (dbytes dsz * 8),
      allow (fun a => Mem.Call.write (baseVal n r + off) (dbytes dsz) a v)) :
    AccessProgram R @allow .MemOp_STORE (storeUProg dsz n t off) := by
  refine .bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .peek (fun _ _ h => ShortReads.data _ _ h.same) fun _ => .call (fun _ _ _ => rfl) fun _ => ShortReads.spe))
  intro r hr
  exact .peek (fun _ _ => .call (mem r hr _) (fun _ => AccessTail.spe))

theorem AccessTail.writeback (n : BitVec 5) (wb : Bool) (a : BitVec 64) :
    AccessTail (wbTail n wb false a) := by
  cases wb
  · exact spe
  · simp only [wbTail,setBase,↓reduceIte,Bool.false_eq_true]
    split
    · exact spe.set (by decide +kernel)
    · exact spe.x

theorem AccessTail.endian {k : Bool → Prog} (next : ∀ b, AccessTail (k b)) :
    AccessTail (bigEndProg k) :=
  .bump (.skip (.bump (.peek next)))

theorem AccessProgram.loadPair {n t u : BitVec 5} {off : BitVec 64} {dsz : Nat}
    {post wb tc : Bool}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (lse : ∀ r, R r → featureAt r .FEAT_LSE2 = true)
    (mem : ∀ r, R r → allow (fun a => Mem.Call.readP
      (if !post then baseVal n r + off else baseVal n r) (pbytes2 dsz) a true)) :
    AccessProgram R @allow .MemOp_LOAD
      (pairLoadProg dsz false n t u off post wb false false tc) := by
  have rest : ∀ v w a, HostReads shortReads (setPair dsz false false t u v w (wbTail n wb false a)) :=
    fun _ _ _ => ShortReads.setX _ _ (ShortReads.setX _ _ (ShortReads.writeback _ _ _))
  refine .bump (.bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .test (fun _ _ h => by rw [ShortReads.feature h.same])
      (.call (fun _ _ _ => rfl) fun _ => ShortReads.endian fun _ => rest _ _ _)
      (.call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ => rest _ _ _))))
  intro r hr
  refine .test (fun _ _ _ => .call (mem r hr) (fun _ => .endian ?_)) ?_
  · intro b
    exact (AccessTail.writeback _ _ _).x.x
  · intro s hs bad
    simp [lse _ hs] at bad

theorem AccessProgram.storePair {n t u : BitVec 5} {off : BitVec 64} {dsz : Nat}
    {post wb tc : Bool}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (lse : ∀ r, R r → featureAt r .FEAT_LSE2 = true)
    (mem : ∀ r, R r → ∀ v : BitVec (pbytes2 dsz * 8), allow (fun a => Mem.Call.writeP
      (if !post then baseVal n r + off else baseVal n r) (pbytes2 dsz) a true v)) :
    AccessProgram R @allow .MemOp_STORE
      (pairStoreProg dsz n t u off post wb false false tc) := by
  refine .bump (.bump (.bump (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
    .peek (fun _ _ h => ShortReads.data _ _ h.same) fun _ => .peek (fun _ _ h => ShortReads.data _ _ h.same) fun _ =>
    .test (fun _ _ h => ShortReads.feature h.same _)
      (.bump (ShortReads.endian fun _ => .call (fun _ _ _ => rfl) fun _ => ShortReads.writeback _ _ _))
      (.call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ => ShortReads.writeback _ _ _))))
  intro r hr
  refine .peek (fun _ _ => .peek (fun _ _ => .test ?_ ?_))
  · intro _ _ _
    exact .bump (.bump (.skip (.bump (.peek (fun _ _ =>
      .call (mem r hr _) (fun _ => AccessTail.writeback _ _ _))))))
  · intro s hs bad
    exact False.elim (Bool.noConfusion ((lse _ hs).symm.trans bad))

open CertiFFI.Card.Rules.Release.Export.LineCert

theorem AccessProgram.bumps {op : MemOp} {p : Prog}
    (sites : List Nat) (body : AccessProgram R @allow op p) :
    AccessProgram R @allow op (IsaWitness.Forms.Impl.BtiStep.bumps sites p) := by
  induction sites with
  | nil => exact body
  | cons _ _ ih => exact .bump ih

theorem AccessProgram.indexed {n t rm : BitVec 5} {ext : ExtendType} {sh dsz : Nat}
    {regsize : Nat} {signed : Bool}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → ∀ r', R r' → allow (fun a => Mem.Call.read
      (baseVal n r + (SingleMode.reg rm ext sh).offset r') (dbytes dsz) a)) :
    AccessProgram R @allow .MemOp_LOAD
      (loadSingleProg (.reg rm ext sh) dsz regsize signed n t) := by
  refine .peek (fun _ _ h => ShortReads.x _ h.same) (fun r' hr' => .bumps _ (.bump (.bump
    (.descriptor (.base sp ?_) fun _ => ShortReads.base _ fun _ =>
      .call (fun _ _ _ => rfl) fun _ => ShortReads.setX _ _ ShortReads.spe))))
  intro r hr
  exact .call (mem r hr r' hr') (fun _ => AccessTail.spe.x)

end CertiFFI.Card.Interrupt
end
