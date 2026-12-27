/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.VectorLoad
public import IsaWitness.Release.Export.TwoRunReadPair

/-! LDP of two vector registers (S, D or Q) at a fixed offset. The model reads twice. The first read may set the access
flag of its page; the second read is ready all the same (`ReadPair.readReady_after_read` of the Arm library). -/
open IsaWitness.Release.Export.ReadReadyView (UnalignedReadOk unalignedReadOk_of_normal)
open IsaWitness.Release.Export.SvebM1b (eq_of_bytes plannedRead_view site_view)
open IsaWitness.Std.Simd (KeepsControls pairPrefixRun readElement readyElement writeMem writeThen)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.SimdFpPair
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorPairSize VectorPairAddressing pairPrefix readVectorPair writeVectorPair
  vectorPairExit ldrVectorPairProg)
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release IsaWitness.Release.Export.ReadReadyView CertiFFI.Card.Rules.Release.Export.ReadReadyView
open IsaWitness.Std.Mem.Store
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts



variable {s₀ s a u st : State} {x : Snap} {pc nextPC va vb : BitVec 64} {w nextW : BitVec 32} {see : Int} {E : Env} {n : Nat}

/-- Two reads, one after the other, both from the memory before the instruction. -/
theorem TransferSite.twoReads (site : TransferSite s₀ x s a u pc w see) (size : Table.Width n) {d e : BitVec (n * 8)}
    (lo : ReadGrant s₀ x.core.V va n d) (hi : ReadGrant s₀ x.core.V vb n e) (er : st.regs = u.regs) (em : st.mem = u.mem) (tc : Bool) (D : AccessDescriptor) :
    ∃ mid t, (Call.mem (Mem.Call.read va n (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_LOAD false tc D st.regs))).run st = .ok d mid ∧
      (Call.mem (Mem.Call.read vb n (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_LOAD false tc D st.regs))).run mid = .ok e t ∧
      t.regs = st.regs ∧ (∀ q, cfgAt t q = cfgAt (seeReset s) q) ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := by
  have hr := er.trans site.regs
  have hm := em.trans site.mem
  have ready₁ := readyElement site.ready.start site.sep site.exec (site.element size lo) hr hm tc D
  have ready₂ := readyElement site.ready.start site.sep site.exec (site.element size hi) hr hm tc D
  obtain ⟨_, _, _, B⟩ := site.ready.start
  obtain ⟨_, _, reach⟩ := site.exec
  have dis := (site_view IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr B.H reach site.sep hr hm).2.1
  obtain ⟨mid, run₁, post₁, rd₁, cfg₁⟩ := readElement site.ready.start site.sep site.exec (site.element size lo) hr hm tc D
  obtain ⟨next, regs₁, dis₁, normal₁, same₁⟩ :=
    IsaWitness.Release.Export.ReadPair.readReady_after_read ready₁ ready₂ dis (.inr ⟨rfl, run₁⟩)
  obtain ⟨got, t, run₂, post₂⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run next
  have second := site.element size hi
  obtain ⟨some₂, ok₂⟩ := second.siteFacts site.ready.start site.sep site.exec hr hm
  have okMid : ∀ i < n, UnalignedReadOk mid (vb + BitVec.ofNat 64 i) := fun i h =>
    unalignedReadOk_of_normal (by rw [same₁]; exact some₂ i h) (normal₁ _ (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
      IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr B.H reach hr hm (second.normal i h)))
  have seen := plannedRead_view post₂ dis₁ (fun i h => by rw [same₁]; exact some₂ i h) (fun _ => okMid)
  have value : got = e := eq_of_bytes fun i h => Option.some.inj
    ((seen i h).symm.trans ((same₁ _).trans ((site_view IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr B.H reach
      site.sep hr hm).1 _ |>.trans (second.bytes i h))))
  subst value
  have regs₂ : t.regs = mid.regs := post₂.1
  refine ⟨mid, t, run₁, run₂, regs₂.trans regs₁, fun q => ?_, fun q low => ?_⟩
  · exact (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only mid t q regs₂).trans (cfg₁ q)
  · obtain ⟨_, _, _, _, _, frame⟩ := post₂.2
    exact (frame dis₁ q low).trans (rd₁ q low)

def ldpVResult (x : Snap) (rt rt2 : BitVec 5) {bits : Nat} (d e : BitVec bits) : Snap := withLoad (withLoad x rt d) rt2 e

theorem ldpProgram (f : LdpOffset.Fields) (sz : VectorPairSize) (size : pairSize f.opc = some sz) (ne : duplicates f.rt f.rt2 = false) (bti : Bool) :
    LdpOffset.program bti f = IsaWitness.Forms.Impl.EodCases.eodW bti (ldrVectorPairProg .offset sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) false) := by
  unfold LdpOffset.program pairDecodeProg LdstKit.pairOverlap
  rw [size, ne]
  rfl

theorem stepLdpV (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : LdpOffset.Fields) (cf : classifyForm w = some LdpOffset.form) (enc : LdpOffset.encode f = w)
    (sz : VectorPairSize) (size : pairSize f.opc = some sz) (ne : duplicates f.rt f.rt2 = false)
    (stack : OpStep.stackOK x.core.sp f.rn) (d e : BitVec (sz.transfer.bytes * 8))
    (lo : ReadGrant s₀ x.core.V (address x f.rn + pairOffset sz f.imm) sz.transfer.bytes d)
    (hi : ReadGrant s₀ x.core.V (address x f.rn + pairOffset sz f.imm + BitVec.ofNat 64 sz.transfer.bytes) sz.transfer.bytes e) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (ldpVResult x f.rt f.rt2 d e)) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr LdpOffset.data rfl cf f enc LdpOffset.form.seeIndex []
    (ldrVectorPairProg .offset sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) false) ?_ rfl ?_
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact ⟨false, congrArg (IsaWitness.Std.BtiStep.decodePrefix LdpOffset.form.seeIndex []) (ldpProgram f sz size ne false)⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, congrArg (IsaWitness.Std.BtiStep.decodePrefix LdpOffset.form.seeIndex []) (ldpProgram f sz size ne true)⟩
    · cases h
  intro s a u site
  let off := pairOffset sz f.imm
  let k := fun acc base => readVectorPair sz.transfer (base + off) acc fun v z =>
    writeVectorPair f.rt.toFin f.rt2.toFin v z (vectorPairExit .offset f.rn (base + off))
  obtain ⟨st, D, er, em, run⟩ := pairPrefixRun .offset .MemOp_LOAD f.rn k u site.enabled (site.spOk stack)
  obtain ⟨mid, t, h₁, h₂, regs, cfg, rd⟩ := site.twoReads (elementWidth sz.transfer) lo hi er em (f.rn.toNat != 31) D
  have start := site.start.same (regs.trans er)
  obtain ⟨b, he, mb, out⟩ := ((start.load f.rt d).load f.rt2 e).exit .offset f.rn (address x f.rn + off)
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans ((writeMem ..).trans (writeMem ..))) cfg rd rfl)⟩
  change (pairPrefix .offset .MemOp_LOAD f.rn k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by rw [er]; exact site.base f.rn
  rw [base]
  have zero : Sail.BitVec.addInt (address x f.rn + off) 0 = address x f.rn + off := by
    simpa using IsaWitness.Std.Mem.Store.addInt_natCast (address x f.rn + off) 0
  unfold k readVectorPair writeVectorPair
  rw [zero, run_call _ _ _ d mid h₁, IsaWitness.Std.Mem.Store.addInt_natCast, run_call _ _ _ e t h₂, writeThen, writeThen]
  exact he

end CertiFFI.Card.Walk.Simd
end
