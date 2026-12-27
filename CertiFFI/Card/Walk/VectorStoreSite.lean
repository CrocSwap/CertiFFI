/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.VectorLoad

/-! Store grants for an individual SIMD element. Distinct addresses in
a short interval have distinct page offsets, even across page boundaries. -/
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall_at_exec)
open IsaWitness.Release.Export.KitMem (WriteNoAlias)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open KitMem KitStoreVec
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk.Region (Env)
open Sail ArmFull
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

local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

/-- KitStoreVec handles unaligned Normal stores, including across page boundaries. -/
abbrev WriteGrant (E : Env) (s₀ : State) (va : BitVec 64) (n : Nat) :=
  OpStep.WriteNormalOK E s₀ va n

private theorem pageOffset (c : Translate.Cfg) (l b d : Nat) (x : BitVec 64) :
    c.outputAddr l b d x % 2^12 = x.toNat % 2^12 := by
  let k := granuleBits c.tgx + stride c.tgx * (3 - l) +
    (if c.contiguous l d then contiguousLog c.tgx l else 0)
  have min : 12 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  have bound : 12 ≤ k := by unfold k; omega
  change (((b >>> k) <<< k) ||| (x.toNat % 2^k)) % 2^12 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : i < 12
  · have hi : i < k := by omega
    have hn : ¬ k ≤ i := by omega
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, hi, hn]
  · simp [h]

private theorem paOffset {st : State} {x : BitVec 64} {pa : Nat}
    (h : el0ReadPA? st x = some pa) : pa % 2^12 = x.toNat % 2^12 := by
  let p := (inferInstance : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts)
  unfold el0ReadPA? at h
  cases hc : cfgAt st x with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    let ac : Access := ⟨false, true, false, true⟩
    change (okResult (translate c (memOf st) ac x)).bind (fun v => some v.1) = some pa at h
    rcases p.translate_cases c (memOf st) ac x with bad | ⟨good, r, k, l, hw⟩ |
        ⟨good, r, l, a, d, t, hw⟩
    · rw [p.translate_noleaf c _ _ _ bad] at h
      cases h
    · rw [p.translate_walkErr c _ _ _ good hw] at h
      cases h
    · obtain ⟨al, pf, idv, afw, dbw, hal, -, hidv, -, hdb, eq⟩ :=
        p.translate_ok_shape c (memOf st) ac x good hw
      have a0 : al = false := by simp [hal, ac]
      have d0 : idv = false := by simp [hidv, ac]
      have b0 : dbw = false := by simp [hdb, ac]
      rw [eq, a0, d0, b0] at h
      cases pf with
      | false =>
        cases h
        exact pageOffset _ _ _ _ _
      | true => cases afw <;> cases h

theorem distinctBytes (st : State) (va : BitVec 64) (n : Nat) (size : Table.Width n) :
    ∀ i < n, ∀ k < n, ∀ pa,
      el0ReadPA? st (va + BitVec.ofNat 64 i) = some pa →
      el0ReadPA? st (va + BitVec.ofNat 64 k) = some pa → i = k := by
  intro i hi k hk pa h₁ h₂
  have eq := (paOffset h₁).symm.trans (paOffset h₂)
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
  have limit : n ≤ 16 := by unfold Table.Width at size; omega
  omega

variable {s₀ s a u st : State} {x : Snap} {pc va : BitVec 64} {w : BitVec 32}
  {see : Int} {E : Env} {n : Nat}

theorem TransferSite.writeReady (site : TransferSite s₀ x s a u pc w see)
    (size : Table.Width n) (grant : WriteGrant E s₀ va n)
    (er : st.regs = u.regs) (em : st.mem = u.mem) (tc : Bool) (D : AccessDescriptor) :
    IsaWitness.Std.Leak.WriteReady st va
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D st.regs) n false false := by
  obtain ⟨_, _, _, B⟩ := site.ready.start
  obtain ⟨_, _, reach⟩ := site.exec
  have path := site.pre.1.1
  exact vectorWriteReadyNormal B.H reach (er.trans site.regs) (em.trans site.mem)
    (fun i hi => path.writable (grant.access.wr i hi))
    (fun i hi => path.normal (grant.normal i hi))
    size (fun h => Bool.noConfusion h) grant.access.low tc D

theorem TransferSite.debugCounts (site : TransferSite s₀ x s a u pc w see)
    (er : st.regs = u.regs) :
    st.regs.bank_Int .NUM_BREAKPOINTS ≠ -1 ∧ st.regs.bank_Int .NUM_WATCHPOINTS ≠ -1 ∧
      st.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1 := by
  obtain ⟨_, _, _, B⟩ := site.ready.start
  obtain ⟨sf, draw, reach⟩ := site.exec
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have user := (userPcall_at_exec IsaWitness.Export.S4.s4_fetchInstr H B.hK B.hP sf a draw w reach).1
  rw [er, site.regs]
  exact ⟨user.1.1, user.1.2.1, user.1.2.2⟩

/-- A current view at the start of the first or second store. -/
structure StoreView (E : Env) (s st : State) (V : Bytes) : Prop where
  cfg : ∀ q, cfgAt st q = cfgAt (seeReset s) q
  frame : OwnWritesView s st (TagClosed E.writes)
  bytes : View st V

theorem TransferSite.storeView (site : TransferSite s₀ x s a u pc w see)
    (er : st.regs = u.regs) (em : st.mem = u.mem) :
    StoreView E s st x.core.V ∧ IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint st ∧
      ∀ b k, WriteNoAlias (seeReset s₀) b k → WriteNoAlias st b k := by
  obtain ⟨_, _, _, B⟩ := site.ready.start
  obtain ⟨_, _, reach⟩ := site.exec
  obtain ⟨cfg, rd, sep, alias, -⟩ := Step.st_view IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr B.H reach site.sep (er.trans site.regs) (em.trans site.mem)
  refine ⟨⟨cfg, fun q _ _ => (rd q).trans (Site.el0ReadByte_seeReset s q), ?_⟩, sep,
    fun b k h => alias b k (site.pre.1.1.alias h)⟩
  intro q hq
  rw [Site.el0ReadByte_seeReset, rd]
  exact site.pre.1.2.2.2.2 q hq

def storeBytes (V : Bytes) (va : BitVec 64) (n : Nat) (d : BitVec (n * 8)) : Bytes :=
  patch V va n (fun j => d.extractLsb' (8 * j) 8)

theorem StoreView.write {t : State} {V : Bytes} {d : BitVec (n * 8)}
    (v : StoreView E s st V) (grant : WriteGrant E s₀ va n)
    (post : VecWriteCallPost st va n d t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint st)
    (na : WriteNoAlias st va n) : StoreView E s t (storeBytes V va n d) := by
  obtain ⟨fr, rb⟩ := post.2.2.2 sep na
  have out : Outside st t va n := fun q lo no =>
    (fr q lo no).trans (Site.el0ReadByte_seeReset st q).symm
  refine ⟨fun q => (post.2.2.1 q).trans (v.cfg q), ?_, out.view v.bytes grant.access.low rb⟩
  intro q lo no
  exact (fr q lo (fun hit => no (grant.inW q hit))).trans (v.frame q lo no)

theorem StoreView.finish {b : State} {V : Bytes} {y : Snap} (v : StoreView E s st V)
    (mem : b.mem = st.mem) (hv : y.core.V = V) : TransferBytes E s b y := by
  intro z hm hc
  have eq : ∀ q, el0ReadByte? z q = el0ReadByte? st q :=
    IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
      (fun q => (hc q).trans (v.cfg q).symm) (hm.trans mem)
  refine ⟨fun q lo no => (eq q).trans (v.frame q lo no), ?_⟩
  intro q hq
  rw [Site.el0ReadByte_seeReset, eq, hv, ← Site.el0ReadByte_seeReset st]
  exact v.bytes q hq

theorem TransferSite.singleStore (site : TransferSite s₀ x s a u pc w see)
    (size : Table.Width n) (grant : WriteGrant E s₀ va n)
    (er : st.regs = u.regs) (em : st.mem = u.mem)
    (tc : Bool) (D : AccessDescriptor) (d : BitVec (n * 8)) :
    ∃ t, (Call.mem (Mem.Call.write va n
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D st.regs) d)).run st =
      .ok () t ∧ TransferRegs a t x ∧ StoreView E s t (storeBytes x.core.V va n d) := by
  obtain ⟨v, sep, na⟩ := site.storeView (E := E) er em
  obtain ⟨bp, wp, cb⟩ := site.debugCounts er
  have wr := site.writeReady size grant er em tc D
  obtain ⟨t, run, post⟩ := vecWriteCall_post wr rfl bp wp cb (distinctBytes st va n size) d
  exact ⟨t, run, (site.start.same er).store post.1 post.2.1,
    v.write grant post sep (na va n grant.access.alias)⟩

end CertiFFI.Card.Walk.Simd
end
