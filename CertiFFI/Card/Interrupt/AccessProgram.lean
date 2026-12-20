/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.SingleMode
public import CertiFFI.Card.Rules.Release.Export.KitLdpPost
public import CertiFFI.Card.Interrupt.DescriptorBody
public import CertiFFI.Card.Rules.Release.Export.KitLoadUSp
public import CertiFFI.Card.Rules.Release.Export.KitStoreUGpr

/-! A GPR access uses an independently drawn descriptor. On the selected
path, no other draw or call remains after the memory operation. -/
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

inductive AccessProgram (R : Regs → Prop)
    (allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop)
    (op : MemOp) : Prog → Prop where
  | bump {site p} (next : AccessProgram R @allow op p) : AccessProgram R @allow op (.bump site p)
  | peek {α : Type} {f : Regs → α} {k : α → Prog}
      (next : ∀ r, R r → AccessProgram R @allow op (k (f r))) :
      AccessProgram R @allow op (.peek f k)
  | descriptor {tc k} (body : DescriptorBody R @allow RegisterTail k) :
      AccessProgram R @allow op (IsaWitness.Forms.Impl.Mem.accGPRProg op false false tc k)

variable {R : Regs → Prop} {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}

open CertiFFI.Card.Rules.Release.Export.KitLdpPost (baseVal)

theorem DescriptorBody.base {n : BitVec 5} {k : AccessDescriptor → BitVec 64 → Prog}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (next : ∀ r, R r → DescriptorBody R @allow RegisterTail (fun a => k a (baseVal n r))) :
    DescriptorBody R @allow RegisterTail (fun a => baseProg n (k a)) := by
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
  refine .bump (.bump (.descriptor (.base sp ?_)))
  intro r hr
  exact .call (mem r hr) (fun _ => RegisterTail.spe.set)

theorem AccessProgram.store {n t : BitVec 5} {off : BitVec 64} {dsz : Nat}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (mem : ∀ r, R r → ∀ v : BitVec (dbytes dsz * 8),
      allow (fun a => Mem.Call.write (baseVal n r + off) (dbytes dsz) a v)) :
    AccessProgram R @allow .MemOp_STORE (storeUProg dsz n t off) := by
  refine .bump (.bump (.descriptor (.base sp ?_)))
  intro r hr
  exact .peek (fun _ _ => .call (mem r hr _) (fun _ => RegisterTail.spe))

theorem RegisterTail.writeback (n : BitVec 5) (wb : Bool) (a : BitVec 64) :
    RegisterTail (wbTail n wb false a) := by
  cases wb
  · exact spe
  · simp only [wbTail,setBase,↓reduceIte,Bool.false_eq_true]
    split <;> exact spe.set

theorem RegisterTail.endian {k : Bool → Prog} (next : ∀ b, RegisterTail (k b)) :
    RegisterTail (bigEndProg k) :=
  ⟨.bump (.skip (.bump (.peek (fun b => (next b).1)))),
    .bump (.skip (.bump (.peek (fun b => (next b).2.1)))),
    .bump (.skip (.bump (.peek (fun b => (next b).2.2))))⟩

theorem AccessProgram.loadPair {n t u : BitVec 5} {off : BitVec 64} {dsz : Nat}
    {post wb tc : Bool}
    (sp : n.toNat = 31 → ∀ r, R r → spBad r = false)
    (lse : ∀ r, R r → featureAt r .FEAT_LSE2 = true)
    (mem : ∀ r, R r → allow (fun a => Mem.Call.readP
      (if !post then baseVal n r + off else baseVal n r) (pbytes2 dsz) a true)) :
    AccessProgram R @allow .MemOp_LOAD
      (pairLoadProg dsz false n t u off post wb false false tc) := by
  refine .bump (.bump (.bump (.descriptor (.base sp ?_))))
  intro r hr
  refine .test (fun _ _ _ => .call (mem r hr) (fun _ => .endian ?_)) ?_
  · intro b
    exact (RegisterTail.writeback _ _ _).set.set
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
  refine .bump (.bump (.bump (.descriptor (.base sp ?_))))
  intro r hr
  refine .peek (fun _ _ => .peek (fun _ _ => .test ?_ ?_))
  · intro _ _ _
    exact .bump (.bump (.skip (.bump (.peek (fun _ _ =>
      .call (mem r hr _) (fun _ => RegisterTail.writeback _ _ _))))))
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
  refine .peek (fun r' hr' => .bumps _ (.bump (.bump (.descriptor (.base sp ?_)))))
  intro r hr
  exact .call (mem r hr r' hr') (fun _ => RegisterTail.spe.set)

end CertiFFI.Card.Interrupt
end
