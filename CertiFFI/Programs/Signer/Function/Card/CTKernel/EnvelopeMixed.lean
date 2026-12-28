/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeScrub
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeRecord0At0
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeRecord0At3
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeRecord3At14
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeRecord3At36
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeRecord3At39

open IsaWitness.Release.Export.Walk.OpStep (feat_of_rebuildAgree)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeRows
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.CTKernel
open Gen.CtEcdsaSignEnvelope Gen.CtEcdsaSignEnvelopeBlocks Gen.CtEcdsaSignEnvelopeRecords
open ECDSA ECDSA.Envelope
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std hiding SysOp
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {r : LaunchRecord} {k : LinuxK} {entry s₀ s : State} {base : VA} {c : Envelope.Call}
  {plan : AccessPlan} {al : Nat → Nat}

private theorem carry {E : Env} {n : Nat} {t : State}
    {g g' sp sp' fl fl' dit ssbs V V'}
    (pre : atSysState s₀ g sp fl dit ssbs V s) (run : Run E n s t)
    (post : atState s₀ g' sp' fl' V' t) :
    atSysSnap s₀ ⟨g',sp',fl',dit,ssbs,V'⟩ t :=
  ⟨post,run.extra.2.1.trans pre.2.1,run.extra.2.2.1.trans pre.2.2.1,
    (feat_of_rebuildAgree run.agree).trans pre.2.2.2⟩

theorem front (im : Envelope.Image (imageEnv L a img) base)
    (h : Envelope.Start (imageEnv L a img) c) (place : Placement plan base al)
    (dispatch : PlanDispatch plan (imageEnv L a img) L a)
    (start : At (imageEnv L a img) (pcAt base 0) s) (init : atSysSnap c.s₀ c.init s) :
    ∃ x, SysRun (imageEnv L a img) 7 s x ∧ At (imageEnv L a img) (pcAt base 7) x ∧
      atSysSnap c.s₀ (c.front base) x ∧
      VisitRows (imageEnv L a img) r.main k (EntrySite s L a systemWord) 0 s x := by
  let E := imageEnv L a img
  have ok := frontAccess base h.stack h.features
  have b := upper h.stack
  have off : LoadStore.StpPre.offset ⟨1,124,30,31,29⟩ = -32#64 := by decide +kernel
  have addr : c.init.sp + -32#64 = c.sp := by rw [Envelope.Call.sp,BitVec.sub_eq_add_neg]
  obtain ⟨x,rx,ax,hx,lx⟩ := seg0At0 E im.good im.det s base c.init.g c.init.sp c.init.fl
    c.init.dit c.init.ssbs c.init.V im.code ok start init.1 plan al place.put place.positive
    (ctFullScope L a)
    (by rw [off,addr]; simpa using span (off := 0) (n := 16) b (by decide)
          (by decide) (place.stack 0 (by decide)))
    (by rw [off,addr]; simpa using b.write 0 16 (by decide))
  obtain ⟨y,ry,ay,hy,ly⟩ := systemStep (r := r) (k := k) (entry := s) (L := L) (a := a)
    (i := 2) im.good im.det im.code (by decide) (.readDit 16) rfl trivial ax (carry init rx hx)
  obtain ⟨z,rz,az,hz,lz⟩ := seg0At3 E im.good im.det y base c.init.g c.init.sp c.init.fl
    c.init.dit c.init.ssbs c.init.V im.code ok ay hy.1 plan al place.put place.positive
    (ctFullScope L a)
    (by simp only [baseOf,push]; exact span (off := 16) (n := 8) b (by decide)
          (by decide) (place.stack 3 (by decide)))
    (by simp only [baseOf,push]; exact b.write 16 8 (by decide))
  obtain ⟨t,rt,atEnd,ht,lt⟩ := enable (r := r) (k := k) (entry := s) (L := L) (a := a)
    im.good im.det im.code h.features.dit h.features.ssbs h.features.sb az (carry hy rz hz)
  exact ⟨t,((rx.toSysRun.append ry).append rz.toSysRun).append rt,atEnd,ht,
    (((recordedEntryRows (r := r) lx dispatch).append ly).append
      (recordedEntryRows (r := r) lz dispatch)).append lt⟩

theorem back {u : StateSnap} (im : Envelope.Image (imageEnv L a img) base)
    (h : Envelope.Start (imageEnv L a img) c) (cleaned : Clean c u)
    (place : Placement plan base al) (dispatch : PlanDispatch plan (imageEnv L a img) L a)
    (mem : (imageEnv L a img).code (pcAt base 40) (words 40)) (link : c.init.g[30] = a.ret)
    (start : At (imageEnv L a img) (pcAt base 14) s)
    (init : atSysState c.s₀ u.g u.sp u.fl 1#1 0#1 u.V s) :
    ∃ t, SysRun (imageEnv L a img) 27 s t ∧ t.regs._PC = a.ret ∧
      atSysSnap c.s₀ (result base c u) t ∧
      VisitRows (imageEnv L a img) r.main k (EntrySite entry L a systemWord) 0 s t := by
  let E := imageEnv L a img
  let d := slot c.init.dit
  let fp := c.init.g[29]
  let lr := c.init.g[30]
  have b := upper h.stack
  have ok := tailAccess base u.g u.sp u.fl 1#1 0#1 cleaned.saved b h.features (top cleaned)
  have sp : b3_sp_15 base u.g u.sp u.fl 1#1 0#1 u.V d fp lr = c.sp :=
    (stack base u.g u.sp u.fl 1#1 0#1 u.V c.init.dit fp lr).trans (top cleaned)
  obtain ⟨x,rx,ax,hx,lx⟩ := seg3At14 E im.good im.det s base u.g u.sp u.fl 1#1 0#1 u.V
    d fp lr im.code ok start init.1 plan al place.put place.positive (ctFullScope L a)
    (by simp only [baseOf,sp]; exact span (off := 16) (n := 8) b (by decide)
          (by decide) (place.stack 33 (by decide)))
    (by simp only [baseOf,sp]; exact span (off := 16) (n := 8) b (by decide)
          (by decide) (place.stack 34 (by decide)))
    (by simp only [baseOf,sp]; exact b.write 16 8 (by decide))
  obtain ⟨y,ry,ay,hy,ly⟩ := systemStep (r := r) (k := k) (entry := entry) (L := L) (a := a)
    (i := 35) im.good im.det im.code (by decide) (.writeDit 16) rfl trivial ax (carry init rx hx)
  obtain ⟨z,rz,az,hz,lz⟩ := seg3At36 E im.good im.det y base u.g u.sp u.fl 1#1 0#1 u.V
    d fp lr im.code ok ay hy.1 plan al place.put place.positive (ctFullScope L a)
  obtain ⟨v,rv,av,hv,lv⟩ := restore (r := r) (k := k) (entry := entry) (L := L) (a := a)
    im.good im.det im.code h.features.ssbs h.features.sb az (carry hy rz hz)
  obtain ⟨w,rw',aw,hw,lw⟩ := seg3At39 E im.good im.det v base u.g u.sp u.fl 1#1 0#1 u.V
    d fp lr im.code ok av hv.1 plan al place.put place.positive (ctFullScope L a)
    (by rw [sp]; simpa using span (off := 0) (n := 16) b (by decide)
          (by decide) (place.stack 39 (by decide)))
  have savedLR : (result base c u).g[30] = E.ret :=
    ((Envelope.post base h cleaned).regs 30 (by decide)).trans link
  obtain ⟨t,rt,done,ht,lt⟩ := terminal (L := L) (a := a) (v := result base c u)
    im.good im.det mem a.ret_low savedLR aw (carry hv rw' hw) place.ret
  have rows := ((recordedEntryRows (r := r) lx dispatch).append ly).append
    (recordedEntryRows (r := r) lz dispatch)
  exact ⟨t,((((rx.toSysRun.append ry).append rz.toSysRun).append rv).append
    rw'.toSysRun).append rt.toSysRun,done,ht,
    ((rows.append lv).append (recordedEntryRows (r := r) lw dispatch)).append
      (recordedEntryRows (r := r) lt dispatch)⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeRows
end
