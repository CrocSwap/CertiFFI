/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LoadFrame
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LoadCarry
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScalarFrame
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Destination
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RegMore


/-! Decode and observation frames for leaves using register operations and paired loads, scalar loads and word stores. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open IsaWitness.Release.TwoRun.ScalarStore (Facts WriteEvents addr n word)
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0MixedLeaf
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
open CertiFFI.Card.Rules.Release.TwoRun.ScalarStore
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


open IsaWitness.Forms
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

open IsaWitness.Std.Translate (el0ReadByte?)

structure Shape where
  txt : Listing.Text
  last : Nat
  mask : Nat → Bool
  load : Nat → Prop
  store : Nat → Prop
  single : Nat → Prop

namespace Shape
variable (p : Shape)

abbrev ld (k : Nat) := CT0ReadLeaf.fields p.txt k
def fields (k : Nat) : StrImmU.Fields :=
  match p.txt.op k with
  | .strU x => ⟨1#1,x.imm12,0,x.Rt⟩
  | _ => ⟨1#1,0,0,0⟩

def st (k : Nat) := CT0Scalar.str (p.fields k) (by
  unfold fields
  split <;> exact (by decide : (0#5).toNat ≠ 31))

def va (k : Nat) (s : State) := s.regs.gpr[0] + StrImmU.offset (p.fields k)

theorem lenEight (k : Nat) : IsaWitness.Forms.Impl.LdstKit.dbytes (p.st k).dsz = 8 := by
  change IsaWitness.Forms.Impl.LdstKit.dbytes (StrImmU.dsz (p.fields k)) = 8
  unfold fields
  split <;> simp only [StrImmU.dsz,↓reduceIte] <;> exact (by decide +kernel : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8)

theorem baseZero (k : Nat) : (p.st k).rn = 0 := by
  change (p.fields k).Rn = 0
  unfold fields
  split <;> rfl

theorem address (k : Nat) (s : State) : addr (p.st k) s = p.va k s := by
  unfold addr va
  rw [p.baseZero]
  rfl

def src (k : Nat) : LdrImmU.Fields :=
  match p.txt.op k with
  | .ldrU x => ⟨1#1,x.imm12,1,x.Rt⟩
  | _ => ⟨1#1,0,1,0⟩

def rd (k : Nat) := CT0Load.ldr (p.src k)
  (by unfold src; split <;> exact (by decide : (1#5).toNat ≠ 31))
  (by unfold src; split <;> rfl)

def ra (k : Nat) (s : State) := s.regs.gpr[1] + LdrImmU.offset (p.src k)

theorem width (k : Nat) : IsaWitness.Forms.Impl.LdstKit.dbytes (p.rd k).dsz = 8 := by
  change IsaWitness.Forms.Impl.LdstKit.dbytes (LdrImmU.dsz (p.src k)) = 8
  unfold src
  split <;> simp only [LdrImmU.dsz,↓reduceIte] <;> exact (by decide +kernel : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8)

theorem baseOne (k : Nat) : (p.rd k).rn = 1 := by
  change (p.src k).Rn = 1
  unfold src
  split <;> rfl

theorem source (k : Nat) (s : State) : IsaWitness.Release.TwoRun.ScalarLoad.addr (p.rd k) s = p.ra k s := by
  unfold IsaWitness.Release.TwoRun.ScalarLoad.addr ra
  rw [p.baseOne]
  rfl

def extra (r0 : Regs) (sec : Nat → Prop) (k : Nat) (s : State) : Prop :=
  extraFor r0 sec (p.ld k) (p.load k) (k = p.last) s ∧
  (p.store k → Facts (fun a => ¬ sec a) (addr (p.st k) s) 8 s) ∧
  (p.single k → IsaWitness.Release.TwoRun.ScalarLoad.Facts (fun a => ¬ sec a) (IsaWitness.Release.TwoRun.ScalarLoad.addr (p.rd k) s) s)

structure Checked : Prop where
  count : p.txt.count = p.last + 1
  ret : p.txt.words p.last = CtScIsZero.words 7
  noLoad : ¬ p.load p.last
  noSingle : ¬ p.single p.last
  noStore : ¬ p.store p.last
  lo : ∀ i, p.mask i = true → callerGpr (fun _ => true) 7 i = true
  hi : ∀ i, scIsZeroSecGpr 0 i = true → p.mask i = true
  mem : ∀ k, p.load k → LdpEnc (p.txt.words k) (p.ld k)
  base : ∀ k, p.load k → ∀ hn : (p.ld k).Rn.toNat < 31,
    Loc.gpr ⟨(p.ld k).Rn.toNat,hn⟩ ∈ kernelPub p.mask
  dest : ∀ k, p.load k → ∀ l ∈ kernelPub p.mask,
    (IsaWitness.Forms.Impl.LdstKit.xFp (p.ld k).Rt).all (fun w => !w.overlaps l) = true ∧
    (IsaWitness.Forms.Impl.LdstKit.xFp (p.ld k).Rt2).all (fun w => !w.overlaps l) = true
  scalar : ∀ k, p.single k → IsaWitness.Release.TwoRun.ScalarLoad.word (p.rd k) = p.txt.words k ∧
    Loc.gpr ⟨1,by decide⟩ ∈ kernelPub p.mask ∧ p.mask (p.rd k).rt.toNat = true
  write : ∀ k, p.store k → word (p.st k) = p.txt.words k ∧ Loc.gpr ⟨0,by decide⟩ ∈ kernelPub p.mask
  reg : ∀ k, k < p.last → ¬ p.load k → ¬ p.store k → ¬ p.single k →
    (p.txt.op k).encode = p.txt.words k ∧ CT0Reg.checkMore p.mask (p.txt.op k) = true

theorem decode [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (c : p.Checked) (events : WriteEvents) (reads : IsaWitness.Release.TwoRun.ScalarLoad.ReadEvents) (sec : Nat → Prop) (r0 : Regs)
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
      simp [extra,extraAt,extraFor,c.noLoad,c.noStore,c.noSingle]
    rw [he,c.ret]
    exact ⟨ret_pair_between p.mask (kernelPub_mono c.lo) (kernelPub_mono c.hi) sec r0,
      ok_all (fun _ => true) sec r0 7 (by decide)⟩
  by_cases hs : p.store k
  · obtain ⟨enc,src⟩ := c.write k hs
    rw [← enc]
    let I := IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
      (V := IsaWitness.Release.Export.FormInventory.quiet)
    have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I rfl).valid StrImmU.form StrImmU.data rfl
    refine CT0Scalar.pairedAt events (p.st k) hv (by change -1 < StrImmU.form.seeIndex; decide) rfl p.mask sec r0 _
      (fun _ e => e.1.2.1) (fun _ e => by unfold n; rw [p.lenEight]; exact e.2.1 hs) ?_
    intro s t h
    rw [p.address,p.address]
    unfold va
    exact congrArg (fun q => q + StrImmU.offset (p.fields k)) (IsaWitness.Std.agree_gpr h.1.regs _ src)
  by_cases hr : p.single k
  · obtain ⟨enc,src,secret⟩ := c.scalar k hr
    rw [← enc]
    let I := IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
      (V := IsaWitness.Release.Export.FormInventory.quiet)
    have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I rfl).valid LdrImmU.form LdrImmU.data rfl
    refine CT0Load.pairedAt reads (p.rd k) hv (by change -1 < LdrImmU.form.seeIndex; decide) rfl
      p.mask secret (p.width k) sec r0 _ (fun _ e => e.1.2.1) (fun _ e => e.2.2 hr) ?_
    intro s t h
    rw [p.source,p.source]
    unfold ra
    exact congrArg (fun q => q + LdrImmU.offset (p.src k)) (IsaWitness.Std.agree_gpr h.1.regs _ src)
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
  obtain ⟨e,hc⟩ := c.reg k (by omega) h hs hr
  rw [← e]
  exact CT0Reg.checkedMore (fun _ h => h) _ hc sec r0 _ (fun _ a => ⟨a.1.1,a.1.2.1⟩)

open CertiFFI.Card.Rules.Release.TwoRun (ct0ClaimV_iff)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (ct0V_of_words)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open CT0ScIsZero (extra_reg extra_fetch)
open IsaWitness.ModelIface.Step.TwoRun

def cert [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (check : p.Checked) (spec : TwoRunTable.CT1ListingSpec p.txt)
    (events : WriteEvents) (reads : IsaWitness.Release.TwoRun.ScalarLoad.ReadEvents) (sec : Nat → Prop) (r0 : Regs) (P : State → Prop)
    (prog : ∀ k, k < p.txt.count → ∀ s, reached P k s → ∃ t, UserCycle Rat fullInventory s t)
    (auth : ∀ k, k < p.txt.count → ∀ s, reached P k s →
      AuthorityFor sec r0 p.mask (p.txt.words k) (p.extra r0 sec k) s) :
    CT0FnCert [p.txt] (kernelLLab p.mask sec (reached P 0))
      (kernelLLab p.mask sec (reached P p.txt.count)) := by
  let L := fun k => kernelLLab p.mask sec (reached P k)
  refine CT0FnCert.straightLeaf spec L p.txt.count ?_
  intro k hk
  let D := kernelDLab p.mask sec (p.txt.words k) r0 (p.extra r0 sec k)
  let B := kernelELab p.mask sec (fun _ => True)
  apply lockstepCert_of_ct0ClaimV_one (L := fun i => L (k + i))
  refine ct0ClaimV_iff.mpr ?_
  have dec := p.decode check events reads sec r0 k hk
  have hh := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6.ct0V_of_words (real := Rat) (inv := fullInventory)
    (L := fun i => L (k + i)) (D := fun _ => D) (E := fun _ => B)
    (w := fun _ => p.txt.words k) (N := 1)
    (fun _ _ => dec.1) (fun _ _ => dec.2)
    (by
      intro i hi s t h
      have : i = 0 := by omega
      subst i
      have a := auth k hk s h.2.1
      have b := auth k hk t h.2.2
      exact ⟨⟨⟨CT0ScIsZero.agreeReset (s := s) (t := t) h.1.regs, h.1.choice, h.1.occ, h.1.mem,
        trivial,trivial⟩,a.1,b.1⟩,a.2,b.2⟩)
    (fun _ _ _ _ h e => reached_up h e)
    (by
      intro i hi
      have : i = 0 := by omega
      subst i
      exact prog k hk)
    (fun _ _ => rfl)
    (fun _ _ _ _ lo => lo)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ h => h.1) (fun _ _ _ h => h.1)
    (by
      intro _ _ s t h o m e w
      have ax := extra_reg h.2.2.1 o m e w
      refine ⟨w,walkBaseM_obs o h.2.1,ax,?_,?_⟩
      · intro hs
        rw [CT0Scalar.addrObs _ o]
        exact CT0Scalar.reg (h.2.2.2.1 hs) o m w ax.2.2.2.1
      · intro hr
        rw [CT0Load.addrObs _ o]
        exact CT0Load.reg (h.2.2.2.2 hr) o m w ax.2.2.2.1)
    (by
      intro _ _ s t _ _ _ h o c p r m w
      have ax := extra_fetch h.2.2.1 o c p r m w
      refine ⟨w,walkBaseM_obs o h.2.1,ax,?_,?_⟩
      · intro hs
        rw [CT0Scalar.addrObs _ o]
        exact CT0Scalar.fetch (h.2.2.2.1 hs) o c p m h.1 w ax.2.2.2.1
      · intro hr
        rw [CT0Load.addrObs _ o]
        exact CT0Load.fetch (h.2.2.2.2 hr) o c p m h.1 w ax.2.2.2.1)
    (fun _ _ _ _ h => kernelD_walk h)
    (fun _ _ => kernelPub_pc p.mask) (fun _ _ => kernelPub_ok p.mask) (fun _ _ => kernelPub_ok p.mask)
    (fun _ _ => kernelPub_ctl p.mask) (fun _ _ => kernelPub_bound p.mask) (fun _ _ => kernelPub_bound p.mask)
  exact hh.2

open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg SvebM1b
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Forms.Impl.Forms.LoadStore
open CT0Frames
variable (p : Shape)

structure Safe : Prop where
  mem : ∀ k, p.load k ∨ p.store k ∨ p.single k →
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs) (p.txt.words k)
  reg : ∀ k, k < p.last → ¬ p.load k → ¬ p.store k → ¬ p.single k →
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (_root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs ++ g4Locs))
      (p.txt.words k)
  read : ∀ k, p.load k →
    classifyForm (p.txt.words k) = some LdpOffset.form ∧
    LdpOffset.encode (p.ld k) = p.txt.words k ∧ (p.ld k).sf = 1#1 ∧
    LdpOffset.ovLDP (p.ld k) = false ∧ (p.ld k).Rt.toNat ≠ 31 ∧ (p.ld k).Rt2.toNat ≠ 31 ∧
    IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (p.txt.words k) = true ∧ (p.ld k).Rn.toNat ≠ 31 ∧
    LdpOffset.tc (p.ld k) = true
  scalar : ∀ k, p.single k → classifyForm (p.txt.words k) = some LdrImmU.form
  write : ∀ k, p.store k → classifyForm (p.txt.words k) = some StrImmU.form
  /-- No instruction before the return changes the branch type. -/
  zero : ∀ k, k < p.last → CertiFFI.Card.Walk.Continues (p.txt.words k)

structure Views (E : Env) (sec : Nat → Prop) (k : Nat) (s : State) : Prop where
  read : p.load k → PairSource (seeReset s) (ldpVA (p.ld k) (seeReset s).regs) ∧
    ∃ lo hi, LineCert.LdpView (ldpVA (p.ld k) (seeReset s).regs) lo hi (seeReset s)
  scalar : p.single k → (p.ra k s).toNat % 8 = 0 ∧ (p.ra k s).toNat + 16 ≤ 2 ^ 55 ∧
    (∀ i < 8, (el0ReadByte? (seeReset s) (p.ra k s + BitVec.ofNat 64 i)).isSome) ∧
    (∀ i < 8, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p.ra k s + BitVec.ofNat 64 i))
  write : p.store k → Mem.Store.isAligned (p.va k s) 8 = true ∧ WriteNormalOK E s (p.va k s) 8 ∧
    Destination (fun a => ¬ sec a) (seeReset s) (p.va k s) 8

theorem step (check : p.Checked) (safe : p.Safe)
    {E : Env} {sec : Nat → Prop} {s t : State} {k : Nat} (hk : k < p.last)
    {pc : BitVec 64} {r0 : Regs} (hu : Setup r0 (seeReset s))
    (cur : Cursor E.code s pc (p.txt.words k)) (v : p.Views E sec k s)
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
  · obtain ⟨al,wr,_⟩ := v.write hs
    have av := safe.mem k (.inr (.inl hs))
    obtain ⟨_,_,_,b⟩ := cur.ready.start
    have site : LineCert.siteStoreUB (p.txt.words k) (p.st k).form.seeIndex (p.st k).dsz
        (p.st k).rn (p.st k).offset (seeReset s) := by
      refine Site.siteStoreUB_of_view (inv := fullInventory) (hCL := IsaWitness.Export.C2.cfgAtControlLocal)
        (hS4 := IsaWitness.Export.S4.s4_fetchInstr) _ _ _ _ _ b.H cur.bt cur.sep
        (fun h => False.elim ((p.st k).base h)) ?_ ?_ ?_ ?_
      · rw [p.baseZero,p.lenEight]; exact wr.access.wr
      · rw [p.baseZero,p.lenEight]; exact al
      · simp [p.lenEight]
      · rw [p.baseZero,p.lenEight]; exact wr.access.low
    have ag := CT0ScalarFrame.storeAgree (p.st k) cur.ready (safe.write k hs)
      (check.write k hs).1 rfl site last
    exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
      (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
      (CT0ScIsZero.zeroStep cur.ready (safe.zero k hk) last)
  by_cases hr : p.single k
  · obtain ⟨_,low,rd,normal⟩ := v.scalar hr
    have av := safe.mem k (.inr (.inr hr))
    obtain ⟨_,_,_,b⟩ := cur.ready.start
    have site : LineCert.siteLoadUB (p.txt.words k) (p.rd k).form.seeIndex (p.rd k).dsz
        (p.rd k).rn (p.rd k).offset (seeReset s) := by
      refine Site.siteLoadUB_of_view (inv := fullInventory) (hCL := IsaWitness.Export.C2.cfgAtControlLocal)
        (hS4 := IsaWitness.Export.S4.s4_fetchInstr) _ _ _ _ _ b.H cur.bt cur.sep
        (fun h => False.elim ((p.rd k).base h)) ?_ ?_ ?_ ?_
      · simp [p.width]
      · rw [p.baseOne,p.width]; exact rd
      · rw [p.baseOne,p.width]; exact normal
      · rw [p.baseOne,p.width]; change (p.ra k s).toNat + 8 ≤ 2 ^ 55; omega
    have ag := CT0LoadFrame.loadAgree (p.rd k) cur.ready (safe.scalar k hr)
      (check.scalar k hr).1 rfl site last
    exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
      (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
      (CT0ScIsZero.zeroStep cur.ready (safe.zero k hk) last)
  have av := safe.reg k hk hl hs hr
  exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
    (walkRegStep cur.ready av last hu.walk)
      (CT0ScIsZero.zeroStep cur.ready (safe.zero k hk) last)

structure Entry (E : Env) (pc : Nat → BitVec 64) (sec : Nat → Prop) (r0 : Regs)
    (start : State → Prop) (a : State) : Prop where
  init : start a
  setup : Setup r0 (seeReset a)
  image : ImageAt sec pc p.txt.count (seeReset a)
  normal : ∀ i < 32, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset a) (a.regs.gpr[0] + BitVec.ofNat 64 i)
  dest : Destination (fun q => ¬ sec q) (seeReset a) a.regs.gpr[0] 32

def ofViews [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (check : p.Checked) (safe : p.Safe) (spec : TwoRunTable.CT1ListingSpec p.txt)
    (events : WriteEvents) (reads : IsaWitness.Release.TwoRun.ScalarLoad.ReadEvents) (sec : Nat → Prop) (r0 : Regs)
    (E : Env) (pc : Nat → BitVec 64) (start : State → Prop)
    (prog : ∀ k, k < p.txt.count → ∀ s, reached start k s → ∃ t, UserCycle Rat fullInventory s t)
    (views : ∀ k, k < p.txt.count → ∀ a s, start a →
      (∀ i < 32, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset a) (a.regs.gpr[0] + BitVec.ofNat 64 i)) →
      Destination (fun q => ¬ sec q) (seeReset a) a.regs.gpr[0] 32 →
      RunG (UserCycle Rat fullInventory) k a s →
      Region.Run E k a s ∧ Cursor E.code s (pc k) (p.txt.words k) ∧ p.Views E sec k s) :
    let P := p.Entry E pc sec r0 start
    CT0FnCert [p.txt] (kernelLLab p.mask sec (reached P 0))
      (kernelLLab p.mask sec (reached P p.txt.count)) := by
  intro P
  refine p.cert check spec events reads sec r0 P ?_ ?_
  · rintro k hk s ⟨a,h,r⟩
    exact prog k hk s ⟨a,h.init,r⟩
  rintro k hk s ⟨a,h,r⟩
  have setup : Setup r0 (seeReset s) := by
    induction k generalizing s with
    | zero => cases r; exact h.setup
    | succ k ih =>
      obtain ⟨u,front,last⟩ := unsnoc r
      have hu := ih (by omega) u front
      obtain ⟨_,cur,v⟩ := views k (by omega) a u h.init h.normal h.dest front
      rw [check.count] at hk
      exact p.step check safe (by omega) hu cur v last
  obtain ⟨reg,cur,v⟩ := views k hk a s h.init h.normal h.dest r
  have phys := physicalOfImageAt (s := seeReset s) hk cur.ready.atPC
    (h.image.transport reg.walk) setup.walk setup.ic setup.gcs setup.enc setup.zero
  obtain ⟨⟨wc,wb,ex⟩,fr⟩ := authorityFor_cursor (E := E) (mask := p.mask) (x := p.ld k)
    (load := p.load k) (ret := k = p.last) cur phys (fun hl => (v.read hl).1)
  refine ⟨⟨wc,wb,ex,?_,?_⟩,fr⟩
  · intro hs
    obtain ⟨al,wr,d⟩ := v.write hs
    obtain ⟨_,_,_,b⟩ := cur.ready.start
    rw [p.address]
    change Facts _ (p.va k s) 8 _
    exact ⟨IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H setup.enc 0 (by decide) (by decide),
      b.H.hdataBacked,d,wr.access.low,wr.normal,by simp,al⟩
  · intro hr
    obtain ⟨al,low,rd,_⟩ := v.scalar hr
    obtain ⟨_,_,_,b⟩ := cur.ready.start
    rw [p.source]
    exact ⟨IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H setup.enc _ al low,
      by simpa [ra,seeReset] using rd 0 (by decide)⟩

end Shape
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0MixedLeaf
end
