/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.SingleMode

/-! Register reads of a scalar access outside its access descriptor.

The MPAM registers label a memory access for bandwidth and cache accounting. They reach a scalar
access only through its descriptor. The rest of the program reads `shortReads`, the load and store
inventory without them. Two runs whose MPAM registers differ, for example on different cores,
therefore still agree on everything the rest of the program reads. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Forms.Impl.SimdAccess
open IsaWitness.ModelIface
open IsaWitness.Forms.Impl.Forms.AddSubShift (rd64 writeX64)
set_option autoImplicit false
set_option maxRecDepth 40000

def mpamFields : List Loc :=
  [.MPAM0_EL1,._MPAM1_EL1,.MPAM2_EL2,._MPAM3_EL3,.MPAMIDR_EL1,.MPAMHCR_EL2,.MPAMVPMV_EL2,
   .MPAMVPM0_EL2,.MPAMVPM1_EL2,.MPAMVPM2_EL2,.MPAMVPM3_EL2,.MPAMVPM4_EL2,.MPAMVPM5_EL2,
   .MPAMVPM6_EL2,.MPAMVPM7_EL2].map Loc.bBitVec_64

/-- The load and store inventory without the MPAM registers. -/
def shortReads : List Loc := ldstReads.filter fun l => decide (l ∉ mpamFields)

theorem shortBti : IsaWitness.Forms.Impl.BtiStep.btiReads ⊆ shortReads := by
  have h : ∀ l ∈ IsaWitness.Forms.Impl.BtiStep.btiReads, l ∈ shortReads := by decide +kernel
  exact fun _ hl => h _ hl

namespace ShortReads
variable {r r' : Regs} {k : Prog}

private theorem bank (h : Agree shortReads r r') (i : Bank_BitVec_64)
    (mem : Loc.bBitVec_64 i ∈ shortReads) : r.bank_BitVec_64 i = r'.bank_BitVec_64 i := by
  simpa [Loc.copy,RegMap.set] using congrArg (fun q : Regs => q.bank_BitVec_64 i) (h _ mem)

theorem feat (h : Agree shortReads r r') : r.FeatureImpl = r'.FeatureImpl := by
  simpa [Loc.copy] using
    congrArg (fun q : Regs => q.FeatureImpl) (h (.field .FeatureImpl) (by decide +kernel))

theorem stack (h : Agree shortReads r r') : r.SP_EL0 = r'.SP_EL0 := by
  simpa [Loc.copy] using
    congrArg (fun q : Regs => q.SP_EL0) (h (.field .SP_EL0) (by decide +kernel))

theorem gpr (h : Agree shortReads r r') : r.gpr = r'.gpr := by
  apply Vector.ext
  intro i hi
  have mem : ∀ j : Fin 31, Loc.gpr j ∈ shortReads := by decide +kernel
  simpa [Loc.copy] using congrArg (fun q : Regs => q.gpr[i]) (h _ (mem ⟨i,hi⟩))

theorem feature (h : Agree shortReads r r') (f : Feature) : featureAt r f = featureAt r' f := by
  unfold featureAt
  rw [feat h]

private theorem scr (h : Agree shortReads r r') :
    Register.SCR_EL3.get r = Register.SCR_EL3.get r' := bank h .SCR_EL3 (by decide +kernel)
private theorem hcr (h : Agree shortReads r r') :
    Register.HCR_EL2.get r = Register.HCR_EL2.get r' := bank h .HCR_EL2 (by decide +kernel)
private theorem sctlr1 (h : Agree shortReads r r') :
    Register.SCTLR_EL1.get r = Register.SCTLR_EL1.get r' := bank h .SCTLR_EL1 (by decide +kernel)
private theorem sctlr2 (h : Agree shortReads r r') :
    Register.SCTLR_EL2.get r = Register.SCTLR_EL2.get r' := bank h .SCTLR_EL2 (by decide +kernel)

/-! The regime checks written out, so that the proofs below need only public names. -/
private def el2List (r : Regs) : List Nat :=
  if hasEL2 r && hasEL3 r then
    if !nonSecure r && secureEL2 r then [490, 490, 487, 488] else [490]
  else []

private def hostList (r : Regs) : List Nat :=
  if featureAt r .FEAT_VHE then
    (if hasEL3 r then [490, 487, 488] else [487, 488]) ++ el2List r
  else []

private def hostOn (r : Regs) : Bool := featureAt r .FEAT_VHE && el2At r && hostBits r

theorem sites (h : Agree shortReads r r') : regime0Sites r = regime0Sites r' := by
  have f : featureAt r = featureAt r' := funext (feature h)
  have e : ∀ q, regime0Sites q = (if hasEL3 q then [490, 487, 488] else []) ++ hostList q :=
    fun _ => rfl
  rw [e,e]
  unfold hostList el2List hasEL2 hasEL3 nonSecure secureEL2
  rw [f,scr h]

theorem control (h : Agree shortReads r r') : sctlr0 r = sctlr0 r' := by
  have f : featureAt r = featureAt r' := funext (feature h)
  have e : ∀ q, sctlr0 q = if hostOn q then Register.SCTLR_EL2.get q else Register.SCTLR_EL1.get q :=
    fun _ => rfl
  rw [e,e]
  unfold hostOn hostBits el2At hasEL2 hasEL3 nonSecure secureEL2 secureEL2Allowed
  rw [f,scr h,hcr h,sctlr1 h,sctlr2 h]

theorem x (n : BitVec 5) (h : Agree shortReads r r') : rd64 n r = rd64 n r' := by
  simp only [rd64,gpr h]

theorem data (dsz : Nat) (n : BitVec 5) (h : Agree shortReads r r') :
    storeData dsz n r = storeData dsz n r' := by
  simp only [storeData,gpr h]

theorem spe : speTail.Reads shortReads := by
  have flag {a b : Regs} (h : Agree shortReads a b) :
      Register.SPESampleInFlight.get a = Register.SPESampleInFlight.get b := by
    simpa [Loc.copy] using congrArg Register.SPESampleInFlight.get
      (h (.bBool .SPESampleInFlight) (by decide +kernel))
  refine .test (fun _ _ h => flag h) (.setRegs (fun _ _ a b _ h => ?_) .done) .done
  have hs : a.bank_BitVec_8 .SPESampleSubclass = b.bank_BitVec_8 .SPESampleSubclass := by
    simpa [Loc.copy] using congrArg (fun q : Regs => q.bank_BitVec_8 .SPESampleSubclass)
      (h (.bBitVec_8 .SPESampleSubclass) (by decide +kernel))
  intro l hl
  simp only [speFp,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;>
    simp [Loc.copy,speGPR,hs]

private theorem setTwice (v : Vector (BitVec 64) 31) (i : Nat) (a : BitVec 64) (h : i < 31) :
    (v.setIfInBounds i a).set i a h = v.setIfInBounds i a := by
  ext j hj
  by_cases e : i = j
  · subst e; simp [Vector.getElem_set, Vector.getElem_setIfInBounds]
  · simp [Vector.getElem_set, Vector.getElem_setIfInBounds, e]

theorem setX (d : BitVec 5) (v : BitVec 64) (hk : k.Reads shortReads) :
    (IsaWitness.Forms.Impl.LdstKit.setX d v k).Reads shortReads := by
  refine .setRegs (fun _ _ _ _ _ _ => ?_) hk
  intro l hl
  unfold xFp at hl
  split at hl
  · rename_i range
    have ne : d.toNat ≠ 31 := by omega
    simp only [List.mem_singleton] at hl
    subst l
    simp [writeX64,ne,Loc.copy,setTwice]
  · simp at hl

theorem writeback (n : BitVec 5) (wb : Bool) (a : BitVec 64) :
    (wbTail n wb false a).Reads shortReads := by
  cases wb
  · exact spe
  · simp only [wbTail,setBase,↓reduceIte,Bool.false_eq_true]
    split
    · exact .setRegs (fun _ _ _ _ _ _ l hl => by
        rcases List.mem_cons.mp hl with rfl | hl
        · rfl
        · nomatch hl) spe
    · exact setX n _ spe

theorem base (n : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ v, (k v).Reads shortReads) :
    (baseProg n k).Reads shortReads := by
  have bad {a b : Regs} (h : Agree shortReads a b) : spBad a = spBad b := by
    simp only [spBad,control h,stack h]
  unfold baseProg
  split
  · exact .bump (.skip (fun _ _ h => by rw [sites h])
      (.test (fun _ _ h => bad h) (.call (fun _ _ _ => rfl) fun _ => .peek (fun _ _ h => stack h) hk)
        (.peek (fun _ _ h => stack h) hk)))
  · exact .peek (fun _ _ h => x n h) hk

theorem endian {k : Bool → Prog} (hk : ∀ b, (k b).Reads shortReads) :
    (bigEndProg k).Reads shortReads := by
  unfold bigEndProg
  refine .bump (.skip (fun _ _ h => sites h) (.bump (.peek (fun _ _ h => ?_) hk)))
  unfold bigEnd
  rw [control h]

end ShortReads
end CertiFFI.Card.Interrupt
end
