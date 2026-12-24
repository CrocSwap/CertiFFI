/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem

/-! One step of `STR Xt, [Xn|SP, #imm]!`. The store goes to the new base, and the base register
receives that same address. NZCV stays as it was. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes pbytes2 storeData)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
set_option autoImplicit false
attribute [local instance] SveV1Closed.step_StepFacts

private theorem strPre_shape (x : StrImmPre.Fields)
    (hov : StrImmPre.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ StrImmPre.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        StrImmPre.form.seeIndex [4522, 4523, 4524]
        (IsaWitness.Forms.Impl.EodCases.eodW b (KitStorePost.storeWbProg 4463 4464
          (StrImmPre.dsz x) x.Rn x.Rt (StrImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, KitStorePost.storeWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, KitStorePost.storeWbProg]⟩
  · cases hc2

theorem stepStrPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrImmPre.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrImmPre.form)
    (enc : StrImmPre.encode x = w)
    (hov : StrImmPre.overlap x = false)
    (addr : baseOf g sp x.Rn + StrImmPre.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrImmPre.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (StrImmPre.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrImmPre.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g else g.setIfInBounds x.Rn.toNat b)
        (if x.Rn.toNat = 31 then b else sp) fl
        (patch V b (dbytes (StrImmPre.dsz x))
          (fun j => (Sail.BitVec.castWidth (m := dbytes (StrImmPre.dsz x) * 8)
            (storeData (StrImmPre.dsz x) x.Rt (KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have back : KitLdpPost.baseVal x.Rn s.regs + StrImmPre.offset x = b := by
    rw [baseVal_of_atState hSt, addr]
  have hva : KitLoadPost.accessAt false (KitLdpPost.baseVal x.Rn s.regs)
      (StrImmPre.offset x) = b := back
  obtain ⟨t, _, _, r⟩ := storeWb cur'.ready StrImmPre.data rfl cf x enc
    StrImmPre.form.seeIndex [4522, 4523, 4524] 4463 4464
    (StrImmPre.dsz x) x.Rn x.Rt (StrImmPre.offset x) false true
    (strPre_shape x hov Rat)
    (writeGuard_of_atState cur' hw nr hSt hva hsp sz wr.access al)
  rw [hva, back, storeData_of_atState hSt] at r
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec r.frame wr.inW
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 r.bytes r.frame

end CertiFFI.Card.Walk.OpStep
end
