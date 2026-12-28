/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PairLeaf
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Destination


/-! Carry the initial walk environment along an exact straight-line execution. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
open IsaWitness.Release.TwoRun.StpWord (WriteEvents)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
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
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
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



namespace Shape
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg SvebM1b
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Forms.Impl.Forms.LoadStore
open CT0Frames
variable (p : Shape)

structure Safe : Prop where
  mem : ∀ k, p.load k ∨ p.store k →
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs) (p.txt.words k)
  reg : ∀ k, k < p.last → ¬ p.load k → ¬ p.store k →
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (_root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs ++ g4Locs))
      (p.txt.words k)
  read : ∀ k, p.load k →
    classifyForm (p.txt.words k) = some LdpOffset.form ∧
    LdpOffset.encode (p.ld k) = p.txt.words k ∧ (p.ld k).sf = 1#1 ∧
    LdpOffset.ovLDP (p.ld k) = false ∧ (p.ld k).Rt.toNat ≠ 31 ∧ (p.ld k).Rt2.toNat ≠ 31 ∧
    IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (p.txt.words k) = true ∧ (p.ld k).Rn.toNat ≠ 31 ∧
    LdpOffset.tc (p.ld k) = true
  write : ∀ k, p.store k → classifyForm (p.txt.words k) = some StpOffset.form
  /-- No instruction before the return changes the branch type. -/
  zero : ∀ k, k < p.last → CertiFFI.Card.Walk.Continues (p.txt.words k)

structure ViewsWith (Source : State → BitVec 64 → Prop) (E : Env) (sec : Nat → Prop) (k : Nat) (s : State) : Prop where
  read : p.load k → Source (seeReset s) (ldpVA (p.ld k) (seeReset s).regs) ∧
    ∃ lo hi, LineCert.LdpView (ldpVA (p.ld k) (seeReset s).regs) lo hi (seeReset s)
  write : p.store k → WriteNormalOK E s (pairVa (p.st k) s) 16 ∧
    Mem.Store.isAligned (pairVa (p.st k) s) 8 = true ∧
    Destination (fun a => ¬ sec a) (seeReset s) (pairVa (p.st k) s) 16 ∧
    ∀ va, p.target k = some va → pairVa (p.st k) s = va

abbrev Views := p.ViewsWith PairSource

theorem step {Source : State → BitVec 64 → Prop} (check : p.Checked) (safe : p.Safe)
    {E : Env} {sec : Nat → Prop} {s t : State} {k : Nat} (hk : k < p.last)
    {pc : BitVec 64} {r0 : Regs} (hu : Setup r0 (seeReset s))
    (cur : Cursor E.code s pc (p.txt.words k)) (v : p.ViewsWith Source E sec k s)
    (last : UserCycle Rat fullInventory s t) : Setup r0 (seeReset t) := by
  by_cases hl : p.load k
  · obtain ⟨_,lo,hi,view⟩ := v.read hl
    obtain ⟨cf,enc,sf,ov,rt,rt2,nr,rn,tc⟩ := safe.read k hl
    have av := safe.mem k (.inl hl)
    have drop := IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av
    have ag : Agree g4Locs (seeReset s).regs t.regs := by
      refine pairAgree (x := p.ld k) (lo := lo) (hi := hi) cur.ready
        ⟨cf,enc,sf,ov,rt,rt2,nr,drop,cur.bt,fun e => False.elim (rn e),?_⟩ rn tc last
      unfold IsaWitness.Release.Export.KitLdpPost.baseVal
      simp only [rn,↓reduceIte]
      exact view
    exact hu.step cur.ready drop last (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
      (CT0ScIsZero.zeroStep cur.ready (safe.zero k hk) last)
  by_cases hs : p.store k
  · obtain ⟨wr,al,_⟩ := v.write hs
    have av := safe.mem k (.inr hs)
    obtain ⟨enc,sf,ov,rn,_⟩ := check.write k hs
    have site := CT0ScCmov.storeSite cur rn wr al
    have ag := storeAgree cur.ready (safe.write k hs) enc sf ov site last
    exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
      (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
      (CT0ScIsZero.zeroStep cur.ready (safe.zero k hk) last)
  have av := safe.reg k hk hl hs
  exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
    (walkRegStep cur.ready av last hu.walk)
      (CT0ScIsZero.zeroStep cur.ready (safe.zero k hk) last)

structure Entry (E : Env) (pc : Nat → BitVec 64) (sec : Nat → Prop) (r0 : Regs)
    (start : State → Prop) (a : State) : Prop where
  init : start a
  setup : Setup r0 (seeReset a)
  image : ImageAt sec pc p.txt.count (seeReset a)
  dest : Destination (fun q => ¬ sec q) (seeReset a) a.regs.gpr[0] 32

def ofSubset [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (check : p.Checked) (safe : p.Safe) (spec : TwoRunTable.CT1ListingSpec p.txt)
    (events : WriteEvents) (sec : Nat → Prop) (r0 : Regs)
    (E : Env) (pc : Nat → BitVec 64) (start : State → Prop)
    (prog : ∀ k, k < p.txt.count → ∀ s, reached start k s → ∃ t, UserCycle Rat fullInventory s t)
    (views : ∀ k, k < p.txt.count → ∀ a s, start a →
      Destination (fun q => ¬ sec q) (seeReset a) a.regs.gpr[0] 32 →
      RunG (UserCycle Rat fullInventory) k a s →
      Region.Run E k a s ∧ Cursor E.code s (pc k) (p.txt.words k) ∧ p.Views E sec k s)
    (P : State → Prop) (sub : ∀ a, P a → p.Entry E pc sec r0 start a) :
    CT0FnCert [p.txt] (kernelLLab p.mask sec (reached P 0))
      (kernelLLab p.mask sec (reached P p.txt.count)) := by
  refine p.cert check spec events sec r0 P ?_ ?_
  · rintro k hk s ⟨a,hp,r⟩
    have h := sub a hp
    exact prog k hk s ⟨a,h.init,r⟩
  rintro k hk s ⟨a,hp,r⟩
  have h := sub a hp
  have setup : Setup r0 (seeReset s) := by
    induction k generalizing s with
    | zero => cases r; exact h.setup
    | succ k ih =>
      obtain ⟨u,front,last⟩ := unsnoc r
      have hu := ih (by omega) u front
      obtain ⟨_,cur,v⟩ := views k (by omega) a u h.init h.dest front
      rw [check.count] at hk
      exact p.step check safe (by omega) hu cur v last
  obtain ⟨reg,cur,v⟩ := views k hk a s h.init h.dest r
  have phys := physicalOfImageAt (s := seeReset s) hk cur.ready.atPC
    (h.image.transport reg.walk) setup.walk setup.ic setup.gcs setup.enc setup.zero
  obtain ⟨⟨wc,wb,ex⟩,fr⟩ := authorityFor_cursor (E := E) (mask := p.mask) (x := p.ld k)
    (load := p.load k) (ret := k = p.last) cur phys (fun hl => (v.read hl).1)
  refine ⟨⟨wc,wb,ex,?_⟩,fr⟩
  intro hs
  obtain ⟨wr,al,d,same⟩ := v.write hs
  obtain ⟨_,_,_,b⟩ := cur.ready.start
  rw [CT0Stp.addrReset]
  exact ⟨⟨IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H setup.enc _ (beq_iff_eq.mp al) wr.access.low,
    b.H.hdataBacked,d,wr.access.low,wr.normal,al⟩,same⟩

def ofViews [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (check : p.Checked) (safe : p.Safe) (spec : TwoRunTable.CT1ListingSpec p.txt)
    (events : WriteEvents) (sec : Nat → Prop) (r0 : Regs)
    (E : Env) (pc : Nat → BitVec 64) (start : State → Prop)
    (prog : ∀ k, k < p.txt.count → ∀ s, reached start k s → ∃ t, UserCycle Rat fullInventory s t)
    (views : ∀ k, k < p.txt.count → ∀ a s, start a →
      Destination (fun q => ¬ sec q) (seeReset a) a.regs.gpr[0] 32 →
      RunG (UserCycle Rat fullInventory) k a s →
      Region.Run E k a s ∧ Cursor E.code s (pc k) (p.txt.words k) ∧ p.Views E sec k s) :
    let P := p.Entry E pc sec r0 start
    CT0FnCert [p.txt] (kernelLLab p.mask sec (reached P 0))
      (kernelLLab p.mask sec (reached P p.txt.count)) :=
  p.ofSubset check safe spec events sec r0 E pc start prog views _ (fun _ h => h)

end Shape
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PairLeaf
end
