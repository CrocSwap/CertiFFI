/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeMixed
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacement
public import CertiFFI.Card.Entry.RecordedContract

open IsaWitness.Release.Export.Walk.OpStep (feat_of_rebuildAgree)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeRows
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.CTKernel
open Gen.CtEcdsaSignEnvelope Gen.CtEcdsaSignEnvelopeBlocks Gen.CtEcdsaSignEnvelopeRecords
open ECDSA ECDSA.Envelope
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std hiding SysOp
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 250000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {r : LaunchRecord} {k : LinuxK} {entry s₀ s : State} {base : VA} {c : Envelope.Call}
  {plan : AccessPlan} {al : Nat → Nat}

/-- The one child is entered at the actual BL post-state. Both functional
preconditions refer to the same saved frame as the envelope. The continuation
is a placed instruction, and the child record includes the internal RET. -/
def Child (L : CtKernelLayout) (a : CtSignArgs) (img : CtKernelImage)
    (plan : AccessPlan) (c : Envelope.Call) : Prop :=
  let E := imageEnv L a img
  let child := c.inner (envBase L)
  Inner.Start E child → Inner.Permissions E child →
    RecordedContract plan E (ctFullScope L a)
      (Gen.CtEcdsaSignInnerBlocks.pcAt (innerBase L) 0) (pcAt (envBase L) 8)
      (atSnap c.s₀ child.init) (holds c.s₀ (Inner.Post child))

variable {scalar : VA} {tab : Inner.Table}

private theorem enter {E : Env} {b dst : VA} {v : StateSnap} {d : Nat}
    (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code (pcAt b 7) (words 7)) (target : ∃ w, E.code dst w)
    (low : dst.toNat < 2^55) (dest : Table.destination (pcAt b 7) innerImm = dst)
    (put : plan (pcAt b 7) = some (operands 7,d))
    (start : At E (pcAt b 7) s) (init : atSnap s₀ v s) (P : VA → Prop) :
    ∃ x, Run E 1 s x ∧ At E dst x ∧ atSnap s₀ (linked (pcAt b 7) v) x ∧
      Recorded plan E P 1 s x := by
  obtain ⟨_,backing⟩ := target
  obtain ⟨x,_,call,atChild,entered⟩ := stepBlTimed (s₀ := s₀) (g := v.g) (sp := v.sp)
    (fl := v.fl) (V := v.V) good det innerImm mem backing (continues_of_ok (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [dest]; exact low) dest s start init
  exact ⟨x,call,atChild,entered,Recorded.noData (op := operands 7)
    call det start mem put (by decide +kernel) (by decide +kernel) rfl⟩

theorem middle (image : EnvelopePlacement L img)
    (pr : Envelope.Program (imageEnv L a img) (envBase L) (innerBase L) scalar tab c)
    (h : Envelope.Start (imageEnv L a img) c) (place : Placement plan (envBase L) al)
    (bl : plan (pcAt (envBase L) 7) = some (operands 7,al 7))
    (child : Child L a img plan c)
    (start : At (imageEnv L a img) (pcAt (envBase L) 7) s)
    (init : atSnap c.s₀ (c.plain (envBase L)) s) :
    ∃ n y, Run (imageEnv L a img) n s y ∧ At (imageEnv L a img) (pcAt (envBase L) 14) y ∧
      holds c.s₀ (Clean c) y ∧ Recorded plan (imageEnv L a img) (ctFullScope L a) n s y := by
  let b := envBase L
  let E := imageEnv L a img
  have mem : E.code (pcAt b 7) (words 7) := image.symbol.code (a := a) (envPlace L) 7 (by decide)
  have im := pr.inner.image
  obtain ⟨x,call,atChild,entered,row⟩ := enter (v := c.plain b) pr.image.good pr.image.det
    mem ⟨_,im.code.1 0 (by decide)⟩ (im.low 0 (by decide)) image.target bl start init (ctFullScope L a)
  obtain ⟨m,y,run,atScrub,⟨u,post,snap⟩,log⟩ :=
    child (innerStart b h) (permissions b h) x atChild entered
  have budget : ByteBudget E c.s₀ (bot u) 4096 := by
    unfold bot
    rw [post.sp,innerSp]
    change ByteBudget E c.s₀ c.bottom 4096
    simpa only [Nat.mul_zero,BitVec.add_zero] using h.stack.slice 0 4096 (by decide)
  obtain ⟨z,wipe,exit,⟨w,loop,view⟩,scrubLog⟩ := scrubRows pr.image place budget atScrub snap
  exact ⟨_,z,(call.append run).append wipe,exit,⟨w,clean h post loop,view⟩,
    (row.append log).append scrubLog⟩

/-- System restoration is established only at the outer boundary. The
functional post and replay use the same entry, intermediate states and RET. -/
theorem run (image : EnvelopePlacement L img)
    (inner : Inner.Program (imageEnv L a img) (innerBase L) scalar (c.inner (envBase L)) tab)
    (h : Envelope.Start (imageEnv L a img) c)
    (place : Placement plan (envBase L) al)
    (bl : plan (pcAt (envBase L) 7) = some (operands 7,al 7))
    (dispatch : PlanDispatch plan (imageEnv L a img) L a) (child : Child L a img plan c)
    (facts : CoreFacts s.regs) (dis : CtSignDisjoint L a) (link : c.init.g[30] = a.ret)
    (start : At (imageEnv L a img) (pcAt (envBase L) 0) s) (init : atSysSnap c.s₀ c.init s)
    (zero : s.regs.PSTATE.BTYPE = 0#2) :
    (∃ n t, Run (imageEnv L a img) n s t ∧ t.regs._PC = a.ret ∧
      ∃ v, Envelope.Post c v ∧ atSysSnap c.s₀ v t) ∧
    ReturnForms r L a (imageEnv L a img) k s := by
  have pr := image.program (c := c) dis inner
  obtain ⟨x,rx,ax,hx,fx⟩ := front (r := r) (k := k) pr.image h place dispatch start init
  obtain ⟨_,y,ry,ay,⟨u,cleaned,snap⟩,fy⟩ := middle image pr h place bl child ax hx.1
  have sys : atSysState c.s₀ u.g u.sp u.fl 1#1 0#1 u.V y :=
    ⟨snap,ry.extra.2.1.trans hx.2.1,ry.extra.2.2.1.trans hx.2.2.1,
      (feat_of_rebuildAgree ry.agree).trans hx.2.2.2⟩
  obtain ⟨t,rt,stop,ht,ft⟩ := back (r := r) (k := k) (entry := s) pr.image h cleaned
    place dispatch pr.ret link ay sys
  have post := Envelope.post (envBase L) h cleaned
  have full := (rx.append ry.toSysRun).append rt
  exact ⟨⟨_,t,full.toRun (ht.2.1.trans (post.dit.trans init.2.1.symm))
    (ht.2.2.1.trans (post.ssbs.trans (h.ssbs.symm.trans init.2.2.1.symm))),stop,_,post,ht⟩,
    envelopeForms (r := r) fx fy dispatch ft stop facts dis zero⟩


open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Contract OSWitness.Standard
open CertiFFI.Card.Walk.FirstReturn
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)

variable {F : ArmFull.Feature → Bool} {es : EcdsaSpec}
  {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)}

/-- Project uninterrupted progress and physical return from the very run
used to derive ReturnForms. No independent replay or postcondition premise. -/
theorem signResult
    (rc : NonceRfc6979Contract (LinuxK × State) CycleObs (ctSignFrame r L a) Drbg.model)
    (image : EnvelopePlacement L img)
    (place : Placement plan (envBase L) al)
    (bl : plan (pcAt (envBase L) 7) = some (operands 7,al 7))
    (dispatch : PlanDispatch plan (imageEnv L a img) L a)
    (x : CtSignX L a img F sk msg nd r k s) (facts : CoreFacts s.regs)
    (acc : EntryY.AccessOK (ctFullScope L a) k s)
    (inner : Inner.Program (imageEnv L a img) (innerBase L) scalar
      ((entryCall s es ctx sk msg nd).inner (envBase L)) tab)
    (child : Child L a img plan (entryCall s es ctx sk msg nd)) :
    CtSignResult Replay.limit r L a es (nonceRfc6979_as_nonceCallee rc) ctx sk msg nd k s := by
  let c := entryCall s es ctx sk msg nd
  have pc : L.textBase + BitVec.ofNat 64 L.envOff = pcAt (envBase L) 0 := by
    simp [pcAt,envPlace]
  have atPC := x.atEntry facts (image.text (a := a)) x.system.btype x.system.os.dataBacked
  rw [pc] at atPC
  obtain ⟨⟨_,_,walk,returned,_,h,snap⟩,forms⟩ := EnvelopeRows.run
    (c := c) (r := r) (k := k) image inner (x.start facts acc rfl) place bl dispatch child
    facts x.system.disjoint x.user.link atPC (entrySnap_at s) x.system.btype
  refine x.result facts acc atPC rfl rfl walk returned ?_ forms
  intro el
  refine x.post rc rfl walk snap el h.sp h.regs ?_ ?_ h.zero h.flags ?_
  · have bottom : c.bottom = a.sp0 - 4128#64 := by
      change s.regs.SP_EL0 - 32#64 - 4096#64 = _
      rw [x.user.sp]; bv_omega
    rw [← bottom]
    exact h.clear
  · rw [← x.user.sp]; exact h.slot
  · rw [← x.user.x0]; exact h.output

theorem signContract
    (rc : NonceRfc6979Contract (LinuxK × State) CycleObs (ctSignFrame r L a) Drbg.model)
    (image : EnvelopePlacement L img)
    (place : Placement plan (envBase L) al)
    (bl : plan (pcAt (envBase L) 7) = some (operands 7,al 7))
    (dispatch : PlanDispatch plan (imageEnv L a img) L a)
    (prepare : CtSignX L a img F sk msg nd r k s → OnCore s →
      EntryY.AccessOK (ctFullScope L a) k s →
      let c := entryCall s es ctx sk msg nd
      Inner.Program (imageEnv L a img) (innerBase L) scalar (c.inner (envBase L)) tab ∧
      Child L a img plan c) :
    CtSignContract Replay.limit r L a img F es
      (nonceRfc6979_as_nonceCallee rc) ctx sk msg nd k s := by
  rintro ⟨x,core⟩ acc
  obtain ⟨inner,child⟩ := prepare x core acc
  exact signResult rc image place bl dispatch x core.facts acc inner child

end CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeRows
end
