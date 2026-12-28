/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.LdpPre

/-! One step of a load or store that moves its base register: `STR`, `STRB`, `STRH`, `LDR`, `LDRB`,
`LDRH` and `LDP` before the access (`[Xn|SP, #imm]!`), and `STRH` after it (`[Xn|SP], #imm`). Before the access means:
it goes to the new base, and the base register receives that same address. NZCV stays as it was. -/

open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left pair16 site_bti)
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
open IsaWitness.Forms.Impl.LdstKit (dbytes pbytes2 storeData loadVal)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

private theorem strPre_shape (x : StrImmPre.Fields)
    (hov : StrImmPre.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ StrImmPre.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        StrImmPre.form.seeIndex [4522, 4523, 4524]
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464
          (StrImmPre.dsz x) x.Rn x.Rt (StrImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  · cases hc2

theorem stepStrPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrImmPre.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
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
            (storeData (StrImmPre.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have back : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StrImmPre.offset x = b := by
    rw [baseVal_of_atState hSt, addr]
  have hva : IsaWitness.Release.Export.KitLoadPost.accessAt false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs)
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

private theorem strbPre_shape (x : StrbImmPre.Fields)
    (hov : StrbImmPre.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ StrbImmPre.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        StrbImmPre.form.seeIndex [4531, 4532, 4533]
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464
          (StrbImmPre.dsz x) x.Rn x.Rt (StrbImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrbImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrbImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  · cases hc2

theorem stepStrbPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrbImmPre.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbImmPre.form)
    (enc : StrbImmPre.encode x = w)
    (hov : StrbImmPre.overlap x = false)
    (addr : baseOf g sp x.Rn + StrbImmPre.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteOK E s₀ b (dbytes (StrbImmPre.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g else g.setIfInBounds x.Rn.toNat b)
        (if x.Rn.toNat = 31 then b else sp) fl
        (patch V b (dbytes (StrbImmPre.dsz x))
          (fun j => (Sail.BitVec.castWidth (m := dbytes (StrbImmPre.dsz x) * 8)
            (storeData (StrbImmPre.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have back : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StrbImmPre.offset x = b := by
    rw [baseVal_of_atState hSt, addr]
  have hva : IsaWitness.Release.Export.KitLoadPost.accessAt false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs)
      (StrbImmPre.offset x) = b := back
  obtain ⟨t, _, _, r⟩ := storeWb cur'.ready StrbImmPre.data rfl cf x enc
    StrbImmPre.form.seeIndex [4531, 4532, 4533] 4463 4464
    (StrbImmPre.dsz x) x.Rn x.Rt (StrbImmPre.offset x) false true
    (strbPre_shape x hov Rat)
    (writeGuard_of_atState cur' hw nr hSt hva hsp
      (by unfold StrbImmPre.dsz dbytes Table.Width; decide) wr.access
      (by rw [show dbytes (StrbImmPre.dsz x) = 1 by unfold StrbImmPre.dsz dbytes; decide]; simp [Mem.Store.isAligned, Nat.mod_one]))
  rw [hva, back, storeData_of_atState hSt] at r
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec r.frame wr.inW
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 r.bytes r.frame

private theorem strhPre_shape (x : StrhImmPre.Fields)
    (hov : StrhImmPre.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ StrhImmPre.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        StrhImmPre.form.seeIndex [4540, 4541, 4542]
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464
          (StrhImmPre.dsz x) x.Rn x.Rt (StrhImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrhImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrhImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  · cases hc2

theorem stepStrhPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrhImmPre.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrhImmPre.form)
    (enc : StrhImmPre.encode x = w)
    (hov : StrhImmPre.overlap x = false)
    (addr : baseOf g sp x.Rn + StrhImmPre.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrhImmPre.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (StrhImmPre.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrhImmPre.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g else g.setIfInBounds x.Rn.toNat b)
        (if x.Rn.toNat = 31 then b else sp) fl
        (patch V b (dbytes (StrhImmPre.dsz x))
          (fun j => (Sail.BitVec.castWidth (m := dbytes (StrhImmPre.dsz x) * 8)
            (storeData (StrhImmPre.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have back : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StrhImmPre.offset x = b := by
    rw [baseVal_of_atState hSt, addr]
  have hva : IsaWitness.Release.Export.KitLoadPost.accessAt false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs)
      (StrhImmPre.offset x) = b := back
  obtain ⟨t, _, _, r⟩ := storeWb cur'.ready StrhImmPre.data rfl cf x enc
    StrhImmPre.form.seeIndex [4540, 4541, 4542] 4463 4464
    (StrhImmPre.dsz x) x.Rn x.Rt (StrhImmPre.offset x) false true
    (strhPre_shape x hov Rat)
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

private theorem strhPost_shape (x : StrhImmPost.Fields)
    (hov : StrhImmPost.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ StrhImmPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        StrhImmPost.form.seeIndex [4537, 4538, 4539]
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464
          (StrhImmPost.dsz x) x.Rn x.Rt (StrhImmPost.offset x) true true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrhImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrhImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  · cases hc2

theorem stepStrhPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrhImmPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrhImmPost.form)
    (enc : StrhImmPost.encode x = w)
    (hov : StrhImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrhImmPost.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (StrhImmPost.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrhImmPost.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g else g.setIfInBounds x.Rn.toNat (b + StrhImmPost.offset x))
        (if x.Rn.toNat = 31 then b + StrhImmPost.offset x else sp) fl
        (patch V b (dbytes (StrhImmPost.dsz x))
          (fun j => (Sail.BitVec.castWidth (m := dbytes (StrhImmPost.dsz x) * 8)
            (storeData (StrhImmPost.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have back : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs = b := by rw [baseVal_of_atState hSt, addr]
  have hva : IsaWitness.Release.Export.KitLoadPost.accessAt true (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs)
      (StrhImmPost.offset x) = b := back
  obtain ⟨t, _, _, r⟩ := storeWb cur'.ready StrhImmPost.data rfl cf x enc
    StrhImmPost.form.seeIndex [4537, 4538, 4539] 4463 4464
    (StrhImmPost.dsz x) x.Rn x.Rt (StrhImmPost.offset x) true true
    (strhPost_shape x hov Rat)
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

theorem loadPreView_of_atState {code : Text} {s₀ s : State} {pc : BitVec 64} {w : BitVec 32}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    {see : Int} {dsz : Nat} {rn : BitVec 5} {b off : BitVec 64}
    {d : BitVec (dbytes dsz * 8)}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hSt : atState s₀ g sp fl V s)
    (addr : baseOf g sp rn + off = b) (hsp : stackOK sp rn)
    (sz : Table.Width (dbytes dsz)) (read : ReadOK s₀ V b (dbytes dsz) d)
    (al : Mem.Store.isAligned b (dbytes dsz) = true) :
    LoadWbView s w see dsz rn (IsaWitness.Release.Export.KitLoadPost.accessAt false (IsaWitness.Release.Export.KitLdpPost.baseVal rn s.regs) off) d := by
  have back : IsaWitness.Release.Export.KitLoadPost.accessAt false (IsaWitness.Release.Export.KitLdpPost.baseVal rn s.regs) off = b := by
    change IsaWitness.Release.Export.KitLdpPost.baseVal rn s.regs + off = b
    rw [baseVal_of_atState hSt, addr]
  rw [back]
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, ?_, cur.sep,
    by rw [hSt.2.2.1]; exact hsp, sz, bytes_of_readOK hSt read,
    fun j hj => hSt.1.normal (read.normal j hj), read.low, al⟩
  rintro u ⟨f, draw, reach⟩
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  exact site_bti IsaWitness.Export.S4.s4_fetchInstr see B.H reach cur.bt

private theorem ldrPre_shape (x : LdrImmPre.Fields)
    (hov : LdrImmPre.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ LdrImmPre.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        LdrImmPre.form.seeIndex [4468, 4469, 4470]
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464
          (LdrImmPre.dsz x) (LdrImmPre.regsz x) false x.Rn x.Rt (LdrImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, IsaWitness.Release.Export.KitLoadPost.loadWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, IsaWitness.Release.Export.KitLoadPost.loadWbProg]⟩
  · cases hc2

/-- `LDR` pre-index: the base register receives the address of the load. -/
theorem stepLdrPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrImmPre.Fields) (d : BitVec (dbytes (LdrImmPre.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmPre.form)
    (enc : LdrImmPre.encode x = w)
    (hov : LdrImmPre.overlap x = false)
    (addr : baseOf g sp x.Rn + LdrImmPre.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmPre.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmPre.dsz x)) d)
    (al : Mem.Store.isAligned b (dbytes (LdrImmPre.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPre.dsz x) (LdrImmPre.regsz x) false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPre.dsz x) (LdrImmPre.regsz x) false (Sail.BitVec.castWidth d))).setIfInBounds x.Rn.toNat b)
        (if x.Rn.toNat = 31 then b else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := loadWb cur'.ready LdrImmPre.data rfl cf x enc
    LdrImmPre.form.seeIndex [4468, 4469, 4470] 4463 4464
    (LdrImmPre.dsz x) (LdrImmPre.regsz x) false x.Rn x.Rt (LdrImmPre.offset x) false true
    (ldrPre_shape x hov Rat) d (loadPreView_of_atState cur' hw nr hSt addr hsp sz read al)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, baseVal_of_atState hSt, addr]
  · rw [r.sp, hSt.2.2.1, baseVal_of_atState hSt, addr]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

private theorem ldrbPre_shape (x : LdrbImmPre.Fields)
    (hov : LdrbImmPre.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ LdrbImmPre.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        LdrbImmPre.form.seeIndex [4477, 4478, 4479]
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464
          (LdrbImmPre.dsz x) (LdrbImmPre.regsz x) false x.Rn x.Rt (LdrbImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrbImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, IsaWitness.Release.Export.KitLoadPost.loadWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrbImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, IsaWitness.Release.Export.KitLoadPost.loadWbProg]⟩
  · cases hc2

/-- `LDRB` pre-index: the base register receives the address of the load. -/
theorem stepLdrbPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbImmPre.Fields) (d : BitVec (dbytes (LdrbImmPre.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbImmPre.form)
    (enc : LdrbImmPre.encode x = w)
    (hov : LdrbImmPre.overlap x = false)
    (addr : baseOf g sp x.Rn + LdrbImmPre.offset x = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b (dbytes (LdrbImmPre.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal (LdrbImmPre.dsz x) (LdrbImmPre.regsz x) false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal (LdrbImmPre.dsz x) (LdrbImmPre.regsz x) false (Sail.BitVec.castWidth d))).setIfInBounds x.Rn.toNat b)
        (if x.Rn.toNat = 31 then b else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := loadWb cur'.ready LdrbImmPre.data rfl cf x enc
    LdrbImmPre.form.seeIndex [4477, 4478, 4479] 4463 4464
    (LdrbImmPre.dsz x) (LdrbImmPre.regsz x) false x.Rn x.Rt (LdrbImmPre.offset x) false true
    (ldrbPre_shape x hov Rat) d (loadPreView_of_atState cur' hw nr hSt addr hsp (by unfold LdrbImmPre.dsz dbytes Table.Width; decide) read
      (by rw [show dbytes (LdrbImmPre.dsz x) = 1 by unfold LdrbImmPre.dsz dbytes; decide]; simp [Mem.Store.isAligned, Nat.mod_one]))
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, baseVal_of_atState hSt, addr]
  · rw [r.sp, hSt.2.2.1, baseVal_of_atState hSt, addr]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

private theorem ldrhPre_shape (x : LdrhImmPre.Fields)
    (hov : LdrhImmPre.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ LdrhImmPre.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        LdrhImmPre.form.seeIndex [4486, 4487, 4488]
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464
          (LdrhImmPre.dsz x) (LdrhImmPre.regsz x) false x.Rn x.Rt (LdrhImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrhImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, IsaWitness.Release.Export.KitLoadPost.loadWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrhImmPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, IsaWitness.Release.Export.KitLoadPost.loadWbProg]⟩
  · cases hc2

/-- `LDRH` pre-index: the base register receives the address of the load. -/
theorem stepLdrhPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrhImmPre.Fields) (d : BitVec (dbytes (LdrhImmPre.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrhImmPre.form)
    (enc : LdrhImmPre.encode x = w)
    (hov : LdrhImmPre.overlap x = false)
    (addr : baseOf g sp x.Rn + LdrhImmPre.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrhImmPre.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrhImmPre.dsz x)) d)
    (al : Mem.Store.isAligned b (dbytes (LdrhImmPre.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal (LdrhImmPre.dsz x) (LdrhImmPre.regsz x) false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal (LdrhImmPre.dsz x) (LdrhImmPre.regsz x) false (Sail.BitVec.castWidth d))).setIfInBounds x.Rn.toNat b)
        (if x.Rn.toNat = 31 then b else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := loadWb cur'.ready LdrhImmPre.data rfl cf x enc
    LdrhImmPre.form.seeIndex [4486, 4487, 4488] 4463 4464
    (LdrhImmPre.dsz x) (LdrhImmPre.regsz x) false x.Rn x.Rt (LdrhImmPre.offset x) false true
    (ldrhPre_shape x hov Rat) d (loadPreView_of_atState cur' hw nr hSt addr hsp sz read al)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, baseVal_of_atState hSt, addr]
  · rw [r.sp, hSt.2.2.1, baseVal_of_atState hSt, addr]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

/-- A 64-bit `LDP` pre-index, any base: both registers are loaded, then the base register receives the address. -/
theorem stepLdpPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {lo hi b : BitVec 64}
    (x : LdpPre.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpPre.form)
    (enc : LdpPre.encode x = w)
    (sf : x.sf = 1#1) (wb : LdpPre.ovWB x = false) (ov : LdpPre.ovLDP x = false)
    (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdpPre.offset x = b) (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b 16 (pair16 lo hi)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (if x.Rn.toNat = 31 then (g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi
          else ((g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi).setIfInBounds x.Rn.toNat b)
        (if x.Rn.toNat = 31 then b else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have back : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpPre.offset x = b := by
    rw [baseVal_of_atState hSt, addr]
  obtain ⟨t, _, _, r⟩ := ldpPre cur'.ready (x := x) (lo := lo) (hi := hi)
    ⟨cf, enc, sf, wb, ov, rt, rt2, nr, formAvoidsOkPL_append_left hw.av, cur'.bt,
      cur'.small, by rw [hSt.2.2.1]; exact hsp, by rw [back]; exact ldpView_of_atState cur' hSt read⟩
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, back]
  · rw [r.sp, hSt.2.2.1, back]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

end CertiFFI.Card.Walk.OpStep
end
