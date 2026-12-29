/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SignedReads
public import IsaWitness.Release.Export.TwoRunClz
public import CertiFFI.Card.Entry.CallSafety.LoadPost

@[expose] public noncomputable section
open IsaWitness.Release.Export.KitL1 (extraKept_writeX64S flagWrite_hW gprVec gprVec_projRegs hWf_keep userNZCV writeX64_gprA writeX64_kept)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.TwoRunClz
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

namespace CertiFFI.Card.Walk
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions KitL1

theorem umsubl {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : MultiplySubLong.Umsubl.Fields)
    (cf : classifyForm w = some MultiplySubLong.Umsubl.form)
    (enc : MultiplySubLong.Umsubl.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (umsublV (gprVec (projRegs s)) x) (userNZCV (projRegs s)) := by
  refine regForm r g _ MultiplySubLong.Umsubl.data rfl cf
    MultiplySubLong.Umsubl.form.seeIndex [] MultiplySubLong.sites
    (fun reg => AddSubShift.writeX64 x.Rd
      (MultiplySubLong.result true (MultiplySubLong.Umsubl.operands x) reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => umsublV (gprVec u) x)
    (fun m _ => by
      change (AddSubShift.writeX64 x.Rd
        (MultiplySubLong.result true (MultiplySubLong.Umsubl.operands x) m.regs) m.regs).gpr = _
      rw [umsublV_value, gprVec_projRegs, writeX64_gprA])
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ (umsubl_program x) Rat

namespace OpStep
open CertiFFI.Card.Walk.Region

theorem stepUmsublTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MultiplySubLong.Umsubl.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some MultiplySubLong.Umsubl.form)
    (enc : MultiplySubLong.Umsubl.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (umsublV g x)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := umsubl cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

end OpStep
end CertiFFI.Card.Walk

namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Region
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left site_bti)
open IsaWitness.Release.Export.KitLoadPost (loadWbProg)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {E : Env} {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}

def preGpr (g : Vector (BitVec 64) 31) (rn rt : BitVec 5) (b v : BitVec 64) :=
  (g.setIfInBounds rt.toNat v).setIfInBounds rn.toNat b

/-- Write back the address even when Rt is XZR. When Rn is SP the GPR write to 31 has no effect. -/
theorem signedPreTimed (good : E.Safe) (det : CodeDet E.code)
    {f : Form} (D : FormData f) (hd : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (x : D.Fields) (ks : List Nat) (dsz regsz : Nat) (rn rt : BitVec 5) (off : BitVec 64)
    (shape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog Rat x = IsaWitness.Forms.Impl.BtiStep.decodePrefix f.seeIndex ks
      (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg 4463 4464 dsz regsz true rn rt off false true)))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (cf : classifyForm w = some f) (enc : D.encode x = w)
    (hsp : stackOK sp rn) (sz : Table.Width (dbytes dsz)) (d : BitVec (dbytes dsz * 8))
    (read : ReadOK s₀ V (baseOf g sp rn + off) (dbytes dsz) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (preGpr g rn rt (baseOf g sp rn + off) (loadVal dsz regsz true (Sail.BitVec.castWidth d)))
        (if rn.toNat = 31 then baseOf g sp rn + off else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur⟩ := hAt
  obtain rfl := det pc w' w mem' mem
  obtain ⟨t, _, _, r⟩ := loadWbNormal cur.ready D hd cf x enc f.seeIndex ks 4463 4464
    dsz regsz true rn rt off false true shape d (by
      rw [baseVal_of_atState hSt]
      refine ⟨nr, formAvoidsOkPL_append_left hw.av, ?_, cur.sep, by rw [hSt.2.2.1]; exact hsp,
        sz, bytes_of_readOK hSt read, fun j hj => hSt.1.normal (read.normal j hj), read.low⟩
      rintro u ⟨_, _, reach⟩
      obtain ⟨_, _, _, B⟩ := cur.ready.start
      exact site_bti IsaWitness.Export.S4.s4_fetchInstr _ B.H reach cur.bt)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨path, after⟩ := stepNoWrite good mem nextMem atPC cur hw r.cycle hp r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), path, after, hSt.1.trans path.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, baseVal_of_atState hSt]
    unfold preGpr
    split
    · rename_i eq
      rw [eq]
      rw [Vector.setIfInBounds_eq_of_size_le (Nat.le_refl 31)]
    · rfl
  · rw [r.sp, hSt.2.2.1, baseVal_of_atState hSt]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq
end CertiFFI.Card.Walk.OpStep

namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Region IsaWitness.Forms.Impl.Forms.LoadStore

theorem stepLdrsbPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (x : LdrsbImmPre.Fields) (d : BitVec 8)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (cf : classifyForm w = some LdrsbImmPre.form)
    (enc : LdrsbImmPre.encode x = w) (hov : LdrsbImmPre.overlap x = false)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V (baseOf g sp x.Rn + LdrsbImmPre.offset x) 1 d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (preGpr g x.Rn x.Rt (baseOf g sp x.Rn + LdrsbImmPre.offset x)
          (if LdrsbImmPre.regsz x = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64))
        (if x.Rn.toNat = 31 then baseOf g sp x.Rn + LdrsbImmPre.offset x else sp) fl V) := by
  rw [← signedLoad_value]
  exact signedPreTimed good det LdrsbImmPre.data rfl x [4495, 4496, 4497] 8 (LdrsbImmPre.regsz x)
    x.Rn x.Rt (LdrsbImmPre.offset x) (ldrsbpre_program x hov) mem nextMem hw nr hnext cf enc hsp
    (by unfold Table.Width IsaWitness.Forms.Impl.LdstKit.dbytes; decide) d read
end CertiFFI.Card.Walk.OpStep

namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Region IsaWitness.Forms.Impl.Forms.LoadStore

theorem stepLdrshPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (x : LdrshImmPre.Fields) (d : BitVec 16)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (cf : classifyForm w = some LdrshImmPre.form)
    (enc : LdrshImmPre.encode x = w) (hov : LdrshImmPre.overlap x = false)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V (baseOf g sp x.Rn + LdrshImmPre.offset x) 2 d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (preGpr g x.Rn x.Rt (baseOf g sp x.Rn + LdrshImmPre.offset x)
          (if LdrshImmPre.regsz x = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64))
        (if x.Rn.toNat = 31 then baseOf g sp x.Rn + LdrshImmPre.offset x else sp) fl V) := by
  rw [← signedLoad_value]
  exact signedPreTimed good det LdrshImmPre.data rfl x [4504, 4505, 4506] 16 (LdrshImmPre.regsz x)
    x.Rn x.Rt (LdrshImmPre.offset x) (ldrshpre_program x hov) mem nextMem hw nr hnext cf enc hsp
    (by unfold Table.Width IsaWitness.Forms.Impl.LdstKit.dbytes; decide) d read
end CertiFFI.Card.Walk.OpStep

namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Region IsaWitness.Forms.Impl.Forms.LoadStore

theorem stepLdrswPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (x : LdrswImmPre.Fields) (d : BitVec 32)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (cf : classifyForm w = some LdrswImmPre.form)
    (enc : LdrswImmPre.encode x = w) (hov : LdrswImmPre.overlap x = false)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V (baseOf g sp x.Rn + LdrswImmPre.offset x) 4 d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (preGpr g x.Rn x.Rt (baseOf g sp x.Rn + LdrswImmPre.offset x)
          (if LdrswImmPre.regsz x = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64))
        (if x.Rn.toNat = 31 then baseOf g sp x.Rn + LdrswImmPre.offset x else sp) fl V) := by
  rw [← signedLoad_value]
  exact signedPreTimed good det LdrswImmPre.data rfl x [4513, 4514, 4515] 32 (LdrswImmPre.regsz x)
    x.Rn x.Rt (LdrswImmPre.offset x) (ldrswpre_program x hov) mem nextMem hw nr hnext cf enc hsp
    (by unfold Table.Width IsaWitness.Forms.Impl.LdstKit.dbytes; decide) d read
end CertiFFI.Card.Walk.OpStep

namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.SignedReads
open IsaWitness.Forms.Impl.Forms.LoadStore

theorem stepLdpswOffsetTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State} (a : StateSnap)
    (x : LdpswOffset.Fields) (d e : BitVec 32)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (cf : classifyForm w = some LdpswOffset.form)
    (enc : LdpswOffset.encode x = w)
    (distinct : LdpswOffset.ovLDP x = false)
    (hsp : stackOK a.sp x.Rn)
    (lo : ReadOK s₀ a.V (SignedReads.pairAddr a x.Rn (LdpswOffset.offset x) false) 4 d)
    (hi : ReadOK s₀ a.V (SignedReads.pairAddr a x.Rn (LdpswOffset.offset x) false + 4#64) 4 e) :
    Timed 1 E pc nextPC (atSnap s₀ a)
      (atSnap s₀ (pairSnap a x.Rn x.Rt x.Rt2 (LdpswOffset.offset x) false d e)) := by
  refine timed good det mem nextMem hw nr hnext LdpswOffset.data rfl cf x enc
    (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 true x.Rn x.Rt x.Rt2
      (LdpswOffset.offset x) false false false false (LdpswOffset.tc x)) ?_ ?_ ?_
    (fun _ _ _ site => site.pair x.Rn x.Rt x.Rt2 _ false false (LdpswOffset.tc x) hsp lo hi)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, by simp only [IsaWitness.Forms.Impl.EodCases.caseB, ldpswOffset_program x false distinct]; rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, by simp only [IsaWitness.Forms.Impl.EodCases.caseB, ldpswOffset_program x true distinct]; rfl⟩
    cases hc
  all_goals simp [pairSnap, update, put] <;> split <;> rfl
end CertiFFI.Card.Walk.OpStep

namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.SignedReads
open IsaWitness.Forms.Impl.Forms.LoadStore

theorem stepLdpswPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State} (a : StateSnap)
    (x : LdpswPre.Fields) (d e : BitVec 32)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (cf : classifyForm w = some LdpswPre.form)
    (enc : LdpswPre.encode x = w)
    (distinct : LdpswPre.ovLDP x = false) (wb : LdpswPre.ovWB x = false)
    (hsp : stackOK a.sp x.Rn)
    (lo : ReadOK s₀ a.V (SignedReads.pairAddr a x.Rn (LdpswPre.offset x) false) 4 d)
    (hi : ReadOK s₀ a.V (SignedReads.pairAddr a x.Rn (LdpswPre.offset x) false + 4#64) 4 e) :
    Timed 1 E pc nextPC (atSnap s₀ a)
      (atSnap s₀ (pairSnap a x.Rn x.Rt x.Rt2 (LdpswPre.offset x) true d e)) := by
  refine timed good det mem nextMem hw nr hnext LdpswPre.data rfl cf x enc
    (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 true x.Rn x.Rt x.Rt2
      (LdpswPre.offset x) false true false false true) ?_ ?_ ?_
    (fun _ _ _ site => site.pair x.Rn x.Rt x.Rt2 _ false true true hsp lo hi)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, by simp only [IsaWitness.Forms.Impl.EodCases.caseB, ldpswPre_program x false distinct wb]; rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, by simp only [IsaWitness.Forms.Impl.EodCases.caseB, ldpswPre_program x true distinct wb]; rfl⟩
    cases hc
  all_goals simp [pairSnap, update, put] <;> split <;> rfl
end CertiFFI.Card.Walk.OpStep

namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.SignedReads
open IsaWitness.Forms.Impl.Forms.LoadStore

theorem stepLdpswPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State} (a : StateSnap)
    (x : LdpswPost.Fields) (d e : BitVec 32)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (cf : classifyForm w = some LdpswPost.form)
    (enc : LdpswPost.encode x = w)
    (distinct : LdpswPost.ovLDP x = false) (wb : LdpswPost.ovWB x = false)
    (hsp : stackOK a.sp x.Rn)
    (lo : ReadOK s₀ a.V (SignedReads.pairAddr a x.Rn (LdpswPost.offset x) true) 4 d)
    (hi : ReadOK s₀ a.V (SignedReads.pairAddr a x.Rn (LdpswPost.offset x) true + 4#64) 4 e) :
    Timed 1 E pc nextPC (atSnap s₀ a)
      (atSnap s₀ (pairSnap a x.Rn x.Rt x.Rt2 (LdpswPost.offset x) true d e)) := by
  refine timed good det mem nextMem hw nr hnext LdpswPost.data rfl cf x enc
    (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 true x.Rn x.Rt x.Rt2
      (LdpswPost.offset x) true true false false true) ?_ ?_ ?_
    (fun _ _ _ site => site.pair x.Rn x.Rt x.Rt2 _ true true true hsp lo hi)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, by simp only [IsaWitness.Forms.Impl.EodCases.caseB, ldpswPost_program x false distinct wb]; rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, by simp only [IsaWitness.Forms.Impl.EodCases.caseB, ldpswPost_program x true distinct wb]; rfl⟩
    cases hc
  all_goals simp [pairSnap, update, put] <;> split <;> rfl
end CertiFFI.Card.Walk.OpStep

end
