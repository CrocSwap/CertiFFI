/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Stp
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RegMore


/-! Decode and observation frames for leaves using register operations and paired memory accesses. -/
open IsaWitness.Release.TwoRun.StpWord (Facts WriteEvents addr)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PairLeaf
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.StpWord
open IsaWitness.Release.TwoRun.StoreFrame
open CT0KernelEnv CT0ScIsZero
open CertiFFI.Card.Walk.Listing
open IsaWitness.Forms.Impl IsaWitness.Release.TwoRun
open CT0LdpCard CT0HundCard
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config


structure Shape where
  txt : Listing.Text
  last : Nat
  mask : Nat → Bool
  load : Nat → Prop
  store : Nat → Prop
  target : Nat → Option (BitVec 64)

namespace Shape
variable (p : Shape)

abbrev ld (k : Nat) := CT0ReadLeaf.fields p.txt k
def st (k : Nat) : StpOffset.Fields :=
  match p.txt.op k with
  | .stp x => x
  | _ => ⟨0,0,0,0,0⟩

def extra (r0 : Regs) (sec : Nat → Prop) (k : Nat) (s : State) : Prop :=
  extraFor r0 sec (p.ld k) (p.load k) (k = p.last) s ∧
  (p.store k → Facts (fun a => ¬ sec a) (addr (p.st k) s) s ∧
    ∀ va, p.target k = some va → addr (p.st k) s = va)

structure Checked : Prop where
  count : p.txt.count = p.last + 1
  ret : p.txt.words p.last = CtScIsZero.words 7
  noLoad : ¬ p.load p.last
  noStore : ¬ p.store p.last
  lo : ∀ i, p.mask i = true → callerGpr (fun _ => true) 7 i = true
  hi : ∀ i, scIsZeroSecGpr 0 i = true → p.mask i = true
  mem : ∀ k, p.load k → LdpEnc (p.txt.words k) (p.ld k)
  base : ∀ k, p.load k → ∀ hn : (p.ld k).Rn.toNat < 31,
    Loc.gpr ⟨(p.ld k).Rn.toNat,hn⟩ ∈ kernelPub p.mask
  dest : ∀ k, p.load k → ∀ l ∈ kernelPub p.mask,
    (IsaWitness.Forms.Impl.LdstKit.xFp (p.ld k).Rt).all (fun w => !w.overlaps l) = true ∧
    (IsaWitness.Forms.Impl.LdstKit.xFp (p.ld k).Rt2).all (fun w => !w.overlaps l) = true
  write : ∀ k, p.store k → StpOffset.data.encode (p.st k) = p.txt.words k ∧
    (p.st k).sf = 1#1 ∧ StpOffset.ovST (p.st k) = false ∧ (p.st k).Rn.toNat ≠ 31 ∧
    (p.target k = none → ∀ hn : (p.st k).Rn.toNat < 31,
      Loc.gpr ⟨(p.st k).Rn.toNat,hn⟩ ∈ kernelPub p.mask)
  reg : ∀ k, k < p.last → ¬ p.load k → ¬ p.store k →
    (p.txt.op k).encode = p.txt.words k ∧ CT0Reg.checkMore p.mask (p.txt.op k) = true

theorem decode [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (c : p.Checked) (events : WriteEvents) (sec : Nat → Prop) (r0 : Regs)
    (k : Nat) (hk : k < p.txt.count) :
    let D := kernelDLab p.mask sec (p.txt.words k) r0 (p.extra r0 sec k)
    SPairM eraseValue D D (kernelELab p.mask sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (p.txt.words k) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (p.txt.words k)) ∧
    ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (p.txt.words k) :
      SailM Unit) s = .ok () u := by
  dsimp only
  by_cases last : k = p.last
  · subst k
    have he : p.extra r0 sec p.last = extraAt r0 sec 7 := by
      funext s
      simp [extra,extraAt,extraFor,c.noLoad,c.noStore]
    rw [he,c.ret]
    exact ⟨ret_pair_between p.mask (kernelPub_mono c.lo) (kernelPub_mono c.hi) sec r0,
      ok_all (fun _ => true) sec r0 7 (by decide)⟩
  by_cases hs : p.store k
  · obtain ⟨enc,sf,ov,rn,src⟩ := c.write k hs
    rw [← enc]
    refine CT0Stp.pairedAt events _ sf ov rn p.mask sec r0 _
      (fun _ e => e.1.2.1) (fun _ e => (e.2 hs).1) ?_
    intro s t h
    cases hv : p.target k with
    | none => exact CT0Stp.addrSame _ rn (fun i => IsaWitness.Std.agree_gpr h.1.regs _ (src hv i))
    | some v => exact ((h.2.1.2.2.2 hs).2 _ hv).trans ((h.2.2.2.2.2 hs).2 _ hv).symm
  by_cases h : p.load k
  · have enc := c.mem k h
    constructor
    · refine CT0ReadLeaf.loadPair (p.ld k) enc (fun _ h => h) (c.base k h) (c.dest k h) sec r0 _
        (fun _ a => ⟨a.1.1, a.1.2.2.1 h⟩) ?_
      intro s hs
      have u := hs.1.user
      obtain ⟨_, see, impl, census⟩ := hs.2.2.1.2.1
      exact ⟨u.el0,u.aarch64,u.aa64el0,see ▸ (by decide),(fun k hk => nomatch hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩
    · intro s hs
      have u := hs.1.user
      obtain ⟨prof, see, impl, census⟩ := hs.2.2.1.2.1
      refine ldpDecodeExecute_ok _ (p.ld k) enc (hs.2.2.1.2.2.1 h) ?_ prof.1 hs.1.off
      exact ⟨u.el0,u.aarch64,u.aa64el0,see ▸ (by decide),(fun k hk => nomatch hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩
  rw [c.count] at hk
  obtain ⟨e,hc⟩ := c.reg k (by omega) h hs
  rw [← e]
  exact CT0Reg.checkedMore (fun _ h => h) _ hc sec r0 _ (fun _ a => ⟨a.1.1,a.1.2.1⟩)

open CertiFFI.Card.Rules.Release.TwoRun (ct0ClaimV_iff)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (ct0V_of_words)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open CT0ScIsZero (extra_reg extra_fetch)
open IsaWitness.ModelIface.Step.TwoRun

open CertiFFI.Card.Walk.RegionRelLoop (LockstepCert)

def wordOfExtra [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (check : p.Checked) (k : Nat) (hk : k < p.txt.count)
    (events : WriteEvents) (sec : Nat → Prop) (r0 : Regs) (P : State → Prop)
    (prog : ∀ s, reached P k s → ∃ t, UserCycle Rat fullInventory s t)
    (auth : ∀ s, reached P k s →
      AuthorityFor sec r0 p.mask (p.txt.words k) (p.extra r0 sec k) s) :
    LockstepCert Rat fullInventory eraseValue (kernelLLab p.mask sec (reached P k))
      (kernelLLab p.mask sec (reached P (k+1))) := by
  let L := fun n => kernelLLab p.mask sec (reached P n)
  let D := kernelDLab p.mask sec (p.txt.words k) r0 (p.extra r0 sec k)
  let B := kernelELab p.mask sec (fun _ => True)
  apply lockstepCert_of_ct0ClaimV_one (L := fun i => L (k + i))
  refine ct0ClaimV_iff.mpr ?_
  have dec := p.decode check events sec r0 k hk
  have hh := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6.ct0V_of_words (real := Rat) (inv := fullInventory)
    (L := fun i => L (k + i)) (D := fun _ => D) (E := fun _ => B)
    (w := fun _ => p.txt.words k) (N := 1)
    (fun _ _ => dec.1) (fun _ _ => dec.2)
    (by
      intro i hi s t h
      have : i = 0 := by omega
      subst i
      have a := auth s h.2.1
      have b := auth t h.2.2
      exact ⟨⟨⟨CT0ScIsZero.agreeReset (s := s) (t := t) h.1.regs, h.1.choice, h.1.occ, h.1.mem,
        trivial,trivial⟩,a.1,b.1⟩,a.2,b.2⟩)
    (fun _ _ _ _ h e => reached_up h e)
    (by
      intro i hi
      have : i = 0 := by omega
      subst i
      exact prog)
    (fun _ _ => rfl)
    (fun _ _ _ _ lo => lo)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ h => h.1) (fun _ _ _ h => h.1)
    (by
      intro _ _ s t h o m e w
      have ax := extra_reg h.2.2.1 o m e w
      refine ⟨w,walkBaseM_obs o h.2.1,ax,?_⟩
      intro hs
      rw [CT0Stp.addrObs _ (check.write k hs).2.2.2.1 o]
      refine ⟨CT0Stp.reg (h.2.2.2 hs).1 o m w ax.2.2.2.1,(h.2.2.2 hs).2⟩)
    (by
      intro _ _ s t _ _ _ h o c p r m w
      have ax := extra_fetch h.2.2.1 o c p r m w
      refine ⟨w,walkBaseM_obs o h.2.1,ax,?_⟩
      intro hs
      rw [CT0Stp.addrObs _ (check.write k hs).2.2.2.1 o]
      refine ⟨CT0Stp.fetch (h.2.2.2 hs).1 o c p m h.1 w ax.2.2.2.1,(h.2.2.2 hs).2⟩)
    (fun _ _ _ _ h => kernelD_walk h)
    (fun _ _ => kernelPub_pc p.mask) (fun _ _ => kernelPub_ok p.mask) (fun _ _ => kernelPub_ok p.mask)
    (fun _ _ => kernelPub_ctl p.mask) (fun _ _ => kernelPub_bound p.mask) (fun _ _ => kernelPub_bound p.mask)
  exact hh.2

def cert [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (check : p.Checked) (spec : TwoRunTable.CT1ListingSpec p.txt)
    (events : WriteEvents) (sec : Nat → Prop) (r0 : Regs) (P : State → Prop)
    (prog : ∀ k, k < p.txt.count → ∀ s, reached P k s → ∃ t, UserCycle Rat fullInventory s t)
    (auth : ∀ k, k < p.txt.count → ∀ s, reached P k s →
      AuthorityFor sec r0 p.mask (p.txt.words k) (p.extra r0 sec k) s) :
    CT0FnCert [p.txt] (kernelLLab p.mask sec (reached P 0))
      (kernelLLab p.mask sec (reached P p.txt.count)) := by
  let L := fun k => kernelLLab p.mask sec (reached P k)
  refine CT0FnCert.straightLeaf spec L p.txt.count ?_
  intro k hk
  exact p.wordOfExtra check k hk events sec r0 P (prog k hk) (auth k hk)

end Shape
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PairLeaf
end
