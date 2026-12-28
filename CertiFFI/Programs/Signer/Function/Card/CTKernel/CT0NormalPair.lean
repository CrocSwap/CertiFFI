/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PairViews
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Caller
public import CertiFFI.Card.Rules.Release.TwoRun.LdpNormal


/-! Normal-memory paired loads from public base registers at arbitrary alignment. -/
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
open IsaWitness.Release.TwoRun.StpWord (WriteEvents)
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
set_option maxHeartbeats 3000000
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

open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk.RegionRelLoop (LockstepCert)
open CT0Route
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg

/-- Unlike aligned views, a normal view needs only the actual readable bytes. -/
abbrev NormalViews := p.ViewsWith (fun _ _ => True)

theorem hides {mask : Nat → Bool} {rt : BitVec 5} (ne : rt.toNat ≠ 31)
    (drop : ∀ l ∈ kernelPub mask,
      (IsaWitness.Forms.Impl.LdstKit.xFp rt).all (fun w => !w.overlaps l) = true) :
    mask rt.toNat = true := by
  have lt : rt.toNat < 31 := by have := rt.isLt; omega
  let i : Fin 31 := ⟨rt.toNat,lt⟩
  have all : ∀ j : Fin 31, Loc.gpr j ∈
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6.pubBound := by decide +kernel
  cases h : mask rt.toNat
  · have d := drop (.gpr i) (List.mem_filter.mpr ⟨all i,by simp [kernelKeep,i,h]⟩)
    have self : ∀ j : Fin 31, (Loc.gpr j).overlaps (.gpr j) = true := by decide +kernel
    simp [IsaWitness.Forms.Impl.LdstKit.xFp,lt,i,self] at d
  rfl

theorem normalAuth {c : Context} {E : Env} {s : State} {pc : BitVec 64}
    {w : BitVec 32} (f : Nat → Bool) (x : IsaWitness.Release.TwoRun.LdpExact.Op) (cur : Cursor E.code s pc w)
    (phys : Physical c.sec c.r0 (seeReset s)) (sp : stackOK s.regs.SP_EL0 x.rn)
    (src : ∃ lo hi, LineCert.LdpView (IsaWitness.Release.TwoRun.LdpExact.addr x (seeReset s)) lo hi (seeReset s)) :
    AuthorityFor c.sec c.r0 f w (CT0Caller.LoadAt IsaWitness.Release.TwoRun.LdpExact.scopeAddress c x) s := by
  obtain ⟨⟨wc,wb,ex⟩,fr⟩ := CT0Caller.coreAuth (c := c) f cur phys
  obtain ⟨_,_,_,b⟩ := cur.ready.start
  obtain ⟨lo,hi,sep,bytes,normal,low⟩ := src
  let va := IsaWitness.Release.TwoRun.LdpExact.addr x (seeReset s)
  have al : (IsaWitness.Release.TwoRun.LdpExact.scopeAddress va).toNat % 8 = 0 := by
    unfold IsaWitness.Release.TwoRun.LdpExact.scopeAddress; split
    · assumption
    rfl
  have le : (IsaWitness.Release.TwoRun.LdpExact.scopeAddress va).toNat + 16 ≤ 2 ^ 55 := by
    unfold IsaWitness.Release.TwoRun.LdpExact.scopeAddress; split
    · exact low
    decide
  have sz : IsaWitness.Release.TwoRun.LdpExact.len x ≤ 16 := by unfold IsaWitness.Release.TwoRun.LdpExact.len; have := x.size; omega
  refine ⟨⟨wc,wb,ex,sp,IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H phys.enc _ al le,
    b.H.hdataBacked,sep,low,?_,fun i hi => normal i (by omega)⟩,fr⟩
  intro i hi
  rw [bytes i (by omega)]
  rfl

def normalWord [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (check : p.Checked) (safe : p.Safe) (reads : LdpExact.NormalEvents)
    (sec : Nat → Prop) (r0 : Regs) (P : State → Prop)
    (k : Nat) (hl : p.load k) (E : Env) (pc : BitVec 64)
    (prog : ∀ s, reached P k s → ∃ t, UserCycle Rat fullInventory s t)
    (auth : ∀ s, reached P k s → Cursor E.code s pc (p.txt.words k) ∧
      Physical sec r0 (seeReset s) ∧ p.NormalViews E sec k s) :
    LockstepCert Rat fullInventory eraseValue (kernelLLab p.mask sec (reached P k))
      (kernelLLab p.mask sec (reached P (k+1))) := by
  obtain ⟨_,_,sf,ov,rt,rt2,_,rn,_⟩ := safe.read k hl
  let c : Context := ⟨fun _ => 0,0,sec,r0⟩
  let x := p.ld k
  let op := IsaWitness.Release.TwoRun.LdpExact.offset x sf ov
  let a : Point := ⟨p.mask,reached P k⟩
  let b : Point := ⟨p.mask,reached P (k+1)⟩
  have vis : x.Rn.toNat < 31 → p.mask x.Rn.toNat = false := by
    intro h
    have visible := (List.mem_filter.mp (check.base k hl h)).2
    simpa only [kernelKeep,Bool.not_eq_true'] using visible
  have dec := CT0Caller.loadDecAt IsaWitness.Release.TwoRun.LdpExact.scopeAddress reads c p.mask x sf ov vis
    (hides rt (fun l h => (check.dest k hl l h).1))
    (hides rt2 (fun l h => (check.dest k hl l h).2))
  have enc : LdpOffset.data.encode x = p.txt.words k := (check.mem k hl).1.symm
  rw [enc] at dec
  have init : ∀ s, a.holds s → AuthorityFor c.sec c.r0 a.secret (p.txt.words k)
      (CT0Caller.LoadAt IsaWitness.Release.TwoRun.LdpExact.scopeAddress c op) s := by
    intro s hs
    obtain ⟨cur,phys,v⟩ := auth s hs
    refine normalAuth (E := E) (c := c) a.secret op cur phys (fun e => (rn e).elim) ?_
    have e : IsaWitness.Release.TwoRun.LdpExact.addr op (seeReset s) = ldpVA x (seeReset s).regs := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (IsaWitness.Release.TwoRun.LdpExact.seen op (seeReset s)).regs + LdpOffset.offset x = _
      rw [IsaWitness.Release.TwoRun.LdpExact.seen,IsaWitness.Release.Export.KitLdpPost.baseVal_see]
      simp only [IsaWitness.Release.Export.KitLdpPost.baseVal,IsaWitness.Release.TwoRun.LdpReadOk.ldpVA,show x.Rn.toNat ≠ 31 from rn,↓reduceIte]
    rw [e]
    exact (v.read hl).2
  exact (CT0Caller.word (c := c) (p := a) (q := b) dec
    (CT0Caller.loadFrameAt _ c op _) (fun _ h => h) init prog
    (fun _ _ h e => reached_up h e) (fun _ m n => by cases m.symm.trans n)).one.lock

def ofNormal [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (check : p.Checked) (safe : p.Safe) (spec : TwoRunTable.CT1ListingSpec p.txt)
    (reads : LdpExact.NormalEvents) (events : WriteEvents) (sec : Nat → Prop) (r0 : Regs)
    (E : Env) (pc : Nat → BitVec 64) (start : State → Prop)
    (prog : ∀ k, k < p.txt.count → ∀ s, reached start k s → ∃ t, UserCycle Rat fullInventory s t)
    (views : ∀ k, k < p.txt.count → ∀ a s, start a →
      Destination (fun q => ¬ sec q) (seeReset a) a.regs.gpr[0] 32 →
      RunG (UserCycle Rat fullInventory) k a s →
      Region.Run E k a s ∧ Cursor E.code s (pc k) (p.txt.words k) ∧ p.NormalViews E sec k s)
    (P : State → Prop) (sub : ∀ a, P a → p.Entry E pc sec r0 start a) :
    CT0FnCert [p.txt] (kernelLLab p.mask sec (reached P 0))
      (kernelLLab p.mask sec (reached P p.txt.count)) := by
  refine CT0FnCert.straightLeaf spec (fun k => kernelLLab p.mask sec (reached P k)) p.txt.count ?_
  intro k hk
  have advance : ∀ s, reached P k s → ∃ t, UserCycle Rat fullInventory s t := by
    rintro s ⟨a,hp,r⟩
    exact prog k hk s ⟨a,(sub a hp).init,r⟩
  have ready : ∀ s, reached P k s → Cursor E.code s (pc k) (p.txt.words k) ∧
      Physical sec r0 (seeReset s) ∧ p.NormalViews E sec k s := by
    rintro s ⟨a,hp,r⟩
    have h := sub a hp
    have setup : Setup r0 (seeReset s) := by
      clear advance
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
    exact ⟨cur,phys,v⟩
  by_cases hl : p.load k
  · exact p.normalWord check safe reads sec r0 P k hl E (pc k) advance ready
  refine p.wordOfExtra check k hk events sec r0 P advance ?_
  intro s hs
  obtain ⟨cur,phys,v⟩ := ready s hs
  obtain ⟨⟨wc,wb,ex⟩,fr⟩ := authorityFor_cursor (E := E) (mask := p.mask) (x := p.ld k)
    (load := p.load k) (ret := k = p.last) cur phys (fun h => (hl h).elim)
  refine ⟨⟨wc,wb,ex,?_⟩,fr⟩
  intro hs
  obtain ⟨wr,al,d,same⟩ := v.write hs
  obtain ⟨_,_,_,b⟩ := cur.ready.start
  rw [CT0Stp.addrReset]
  exact ⟨⟨IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H phys.enc _ (beq_iff_eq.mp al) wr.access.low,
    b.H.hdataBacked,d,wr.access.low,wr.normal,al⟩,same⟩


end Shape
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PairLeaf
end
