/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.Listing
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace CT0Reg

def check (g : Nat → Bool) : Op → Bool
  | .movk x | .movz x | .movn x => !Forms.MoveWide.bad x && g x.Rd.toNat
  | .sbfm x | .ubfm x => !Forms.Bitfield.rejectsBeforeBti x &&
      !Forms.Bitfield.wrongFields x && (Forms.Bitfield.masks x).isSome && g x.Rd.toNat
  | .addsShift x => !Forms.AddSubShift.bad x && g x.Rd.toNat
  | .sbc x => g x.Rd.toNat
  | .addsImm x => g x.Rd.toNat
  | .csinc x => g x.Rd.toNat
  | .csinv x => g x.Rd.toNat
  | .csneg x => g x.Rd.toNat
  | .csel x => g x.Rd.toNat
  | .subsShift x => !Forms.AddSubShift.bad x && g x.Rd.toNat
  | .orn x => !Forms.LogicalShift.bad (Forms.LogicalShift.Orn.operands x) && g x.Rd.toNat
  | .orr x => !Forms.LogicalShift.bad (Forms.LogicalShift.Orr.operands x) && g x.Rd.toNat
  | .andShift x => !Forms.LogicalShift.bad (Forms.LogicalShift.And.operands x) && g x.Rd.toNat
  | .bic x => !Forms.LogicalShift.bad (Forms.LogicalShift.Bic.operands x) && g x.Rd.toNat
  | .andImm x => !Forms.LogicalImm.rejectsBeforeBti x && !Forms.LogicalImm.wrongWidth x &&
      (Forms.LogicalImm.masks x).isSome && decide (x.Rd.toNat < 31) && g x.Rd.toNat
  | .addImm x | .subImm x => decide (x.Rd.toNat < 31) && g x.Rd.toNat
  | .addShift x | .subShift x => !Forms.AddSubShift.bad x && g x.Rd.toNat
  | .adc x => g x.Rd.toNat
  | .adcs x => g x.Rd.toNat
  | .sbcs x => g x.Rd.toNat
  | _ => false

theorem checked [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {f g : Nat → Bool} (mono : ∀ i, f i = true → g i = true)
    (op : Op) (h : check g op = true) : Paired op.encode f g := by
  cases op <;> simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  case movk x => exact movk x h.1 mono h.2
  case movz x => exact movz x h.1 mono h.2
  case movn x => exact movn x h.1 mono h.2
  case sbfm x => exact sbfm x h.1.1.1 h.1.1.2 h.1.2 mono h.2
  case ubfm x => exact ubfm x h.1.1.1 h.1.1.2 h.1.2 mono h.2
  case addsShift x => exact addsShift x h.1 mono h.2
  case sbc x => exact sbc x mono h
  case addsImm x => exact addsImm x mono h
  case csinc x => exact csinc x mono h
  case csinv x => exact csinv x mono h
  case csneg x => exact csneg x mono h
  case csel x => exact csel x mono h
  case subsShift x => exact subsShift x h.1 mono h.2
  case orn x => exact orn x h.1 mono h.2
  case orr x => exact orr x h.1 mono h.2
  case andShift x => exact andShift x h.1 mono h.2
  case bic x => exact bic x h.1 mono h.2
  case andImm x => exact andImm x h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 mono h.2
  case addImm x => exact addImm x h.1 mono h.2
  case subImm x => exact subImm x h.1 mono h.2
  case addShift x => exact addShift x h.1 mono h.2
  case subShift x => exact subShift x h.1 mono h.2
  case adc x => exact adc x mono h
  case adcs x => exact adcs x mono h
  case sbcs x => exact sbcs x mono h
  all_goals contradiction

end CT0Reg

namespace CT0ReadLeaf
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun IsaWitness.Forms.TwoRun
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (EndCore)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CT0LdpCard CT0HundCard CT0KernelEnv CT0ScIsZero
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config

theorem loadPair {f g : Nat → Bool} {w : BitVec 32} (x : Forms.LoadStore.LdpOffset.Fields)
    (enc : LdpEnc w x) (monoFG : ∀ i, f i = true → g i = true)
    (src : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ kernelPub f)
    (hdj : ∀ l ∈ kernelPub g,
      (IsaWitness.Forms.Impl.LdstKit.xFp x.Rt).all (fun w => !w.overlaps l) = true ∧
      (IsaWitness.Forms.Impl.LdstKit.xFp x.Rt2).all (fun w => !w.overlaps l) = true)
    (sec : Nat → Prop) (r0 : Regs)
    (D : State → Prop)
    (hd : ∀ s, D s → LoadInv r0 s ∧ LdpReadFacts (fun p => ¬ sec p) x s)
    (hr : ∀ s, (kernelDLab f sec w r0 D).sinv s →
      UserReady Forms.LoadStore.LdpOffset.form s) :
    SPairM eraseValue
      (kernelDLab f sec w r0 D)
      (kernelDLab f sec w r0 D)
      (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 w : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 w) := by
  let A := kernelDLab f sec w r0 D
  have hp := ldpWord_card (real := Rat) (R := A.sinv) (pub := kernelPub f)
    (pubMem := fun p => ¬ sec p) w x enc
    (List.mem_filter.mpr ⟨List.mem_append_left _ (by decide), rfl⟩) (kernelPub_pc _)
    (fun l hl hn => List.mem_filter.mpr ⟨List.mem_append_left _ hl, kernelKeep_of_ne _ hn⟩)
    (kernelPub_igp _) src
    (loadInv_core r0) (loadInv_write _) (loadInv_write _)
    (fun s _ h => hr s h) (fun _ h => h.prof.1)
  have he : ∀ s, LoadInv r0 s → EndCore s ∧ True :=
    fun _ h => ⟨⟨h.ready.off, h.ready.user, h.icntr, h.ns⟩, trivial⟩
  refine SPairM.mono ?_ ?_ ?_ (fun _ _ h => h) hp
  · intro s t h
    have a := hd s h.2.1.2.2
    have b := hd t h.2.2.2.2
    exact ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem, profInv_noBti a.1.prof, profInv_noBti b.1.prof⟩,
      ⟨a, h.2.1⟩, ⟨b, h.2.2⟩⟩
  · intro s t h
    exact ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩, h.2.1.2, h.2.2.2⟩
  · intro s t h
    refine ⟨⟨?_, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩, he s h.2.1.1, he t h.2.2.1⟩
    intro l hl
    apply h.1.regs l
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨kernelPub_mono monoFG l hl, (hdj l hl).1⟩, (hdj l hl).2⟩


def mask (last k i : Nat) : Bool := i != 30 && (i != 0 || k ≥ last)

theorem mono (last k : Nat) : ∀ i, mask last k i = true → mask last (k+1) i = true := by
  intro i
  simp [mask]
  omega

def fields (txt : Text) (k : Nat) : Forms.LoadStore.LdpOffset.Fields :=
  match txt.op k with
  | .ldp x => x
  | _ => pairFields 0

def extra (txt : Text) (last : Nat) (load : Nat → Prop) (r0 : Regs) (sec : Nat → Prop)
    (k : Nat) : State → Prop :=
  extraFor r0 sec (fields txt k) (load k) (k = last)

structure Checked (txt : Text) (last : Nat) (load : Nat → Prop) : Prop where
  count : txt.count = last+1
  ret : txt.words last = CtScIsZero.words 7
  noLoad : ¬ load last
  enc : ∀ k, load k → LdpEnc (txt.words k) (fields txt k)
  src : ∀ k, load k → ∀ hn : (fields txt k).Rn.toNat < 31,
    Loc.gpr ⟨(fields txt k).Rn.toNat, hn⟩ ∈ kernelPub (mask last k)
  clear : ∀ k, load k → ∀ l ∈ kernelPub (mask last (k+1)),
    (IsaWitness.Forms.Impl.LdstKit.xFp (fields txt k).Rt).all (fun w => !w.overlaps l) = true ∧
    (IsaWitness.Forms.Impl.LdstKit.xFp (fields txt k).Rt2).all (fun w => !w.overlaps l) = true
  reg : ∀ k, k < last → ¬ load k → (txt.op k).encode = txt.words k ∧
    CT0Reg.check (mask last (k+1)) (txt.op k) = true

theorem decode [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {txt : Text} {n : Nat} {load : Nat → Prop} (check : Checked txt n load)
    (sec : Nat → Prop) (r0 : Regs) (k : Nat) (hk : k < txt.count) :
    SPairM eraseValue
      (kernelDLab (mask n k) sec (txt.words k) r0 (extra txt n load r0 sec k))
      (kernelDLab (mask n k) sec (txt.words k) r0 (extra txt n load r0 sec k))
      (kernelELab (mask n (k+1)) sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (txt.words k) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (txt.words k)) ∧
    ∀ s, (kernelDLab (mask n k) sec (txt.words k) r0 (extra txt n load r0 sec k)).sinv s →
      ∃ t, (__DecodeExecute (real := Rat) .__A64 (txt.words k) : SailM Unit) s = .ok () t := by
  rw [check.count] at hk
  by_cases last : k = n
  · subst k
    have h7 : mask n n = callerGpr (fun _ => true) 7 := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp [mask, callerGpr, scIsZeroSecGpr]
      omega
    have h8 : mask n (n+1) = callerGpr (fun _ => true) 8 := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp [mask, callerGpr, scIsZeroSecGpr]
      omega
    have he : extra txt n load r0 sec n = extraAt r0 sec 7 := by
      funext s
      simp [extra, extraAt, extraFor, check.noLoad]
    rw [h7, h8, he, check.ret]
    exact ⟨ret_pair (fun _ => true) sec r0, ok_all (fun _ => true) sec r0 7 (by decide)⟩
  by_cases h : load k
  · have enc := check.enc k h
    constructor
    · refine loadPair (fields txt k) enc (mono n k) (check.src k h) (check.clear k h) sec r0 _
        (fun _ a => ⟨a.1, a.2.2.1 h⟩) ?_
      · intro s hs
        have u := hs.1.user
        obtain ⟨_, see, impl, census⟩ := hs.2.2.2.1
        exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
          u.noAArch32Above, impl, u.securityEncoding, census⟩
    · intro s hs
      have u := hs.1.user
      obtain ⟨prof, see, impl, census⟩ := hs.2.2.2.1
      refine ldpDecodeExecute_ok _ (fields txt k) enc (hs.2.2.2.2.1 h) ?_ prof.1 hs.1.off
      exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
        u.noAArch32Above, impl, u.securityEncoding, census⟩
  obtain ⟨eq, ok⟩ := check.reg k (by omega) h
  rw [← eq]
  exact CT0Reg.checked (mono n k) (txt.op k) ok sec r0 _ (fun _ a => ⟨a.1, a.2.1⟩)

end CT0ReadLeaf
end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
