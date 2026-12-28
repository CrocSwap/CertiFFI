/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Machine
public import CertiFFI.Card.Walk.FormReplay

/-! The uninterrupted signer in three parts: up to the call of the inner function, the call, and
the clean-up with the return. -/

open IsaWitness.Release.Export.Walk.OpStep (feat_of_rebuildAgree)
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.CTKernel
open Gen.CtEcdsaSignEnvelope Gen.CtEcdsaSignEnvelopeBlocks
open ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes EcdsaSpec)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry (AccessPlan)
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.SealStep
open IsaWitness.Std (State)
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

/-- The address of the signer. -/
abbrev here : VA := envBase witnessLayout

variable (i : Fin 2) (es : EcdsaSpec)

/-- The call of the signer. -/
abbrev call : Envelope.Call := entryCall (start i) es Shared.ctx (Shared.key i) Shared.msg none

theorem begins : Envelope.Start signer (call i es) :=
  (CtSign.x i).start (es := es) (ctx := Shared.ctx) (E := signer) (on i).facts (access i) rfl

abbrev plan : AccessPlan := EnvelopePlan.access (EnvelopeRows.context Shared.args (start i))

theorem sites : ∀ j < Gen.CtEcdsaSignEnvelope.count, plan i (pcAt here j) = some (operands j, 8) := by
  intro j hj
  change j < listing.count at hj
  have h := (EnvelopePlan.atWord (c := EnvelopeRows.context Shared.args (start i))
    (u := EnvelopeRows.context Shared.args (start i)) (l := listing) rfl rfl
    List.mem_cons_self j hj Shared.args).2
  rw [CT0Route.Context.pc, ite_eq_right (Nat.ne_of_lt hj),
    show (EnvelopeRows.context Shared.args (start i)).base listing = here from EnvelopeRows.sharedBase,
    EnvelopePlan.width] at h
  exact h

/-- The last step of a run in the signer clears `BTYPE`. -/
theorem zeroEnd {n : Nat} {k l : LinuxK} {s t : State} {xs : List RunStep} {ks os}
    (path : PathOf (cycleEdge n) k s xs ks os l t) (each : ∀ p ∈ xs, Within signer p)
    (zero : s.regs.PSTATE.BTYPE = 0#2) : t.regs.PSTATE.BTYPE = 0#2 := by
  induction path with
  | nil => exact zero
  | cons _ _ _ ih =>
    obtain ⟨_,_,_,_,_,clear⟩ := each _ List.mem_cons_self
    exact ih (fun r hr => each r (List.mem_cons_of_mem _ hr)) (clear trivial)

theorem zeroSys {n : Nat} {s t : State} (r : SysRun signer n s t)
    (zero : s.regs.PSTATE.BTYPE = 0#2) : t.regs.PSTATE.BTYPE = 0#2 := by
  obtain ⟨_, _, _, p, _, each⟩ := r.path 0 kernel
  exact zeroEnd p each zero

/-- The first seven instructions: the prologue, and DIT and SSBS set for the secret work. -/
theorem prologue :
    ∃ x, SysRun signer 7 (start i) x ∧ Region.At signer (pcAt here 7) x ∧
      atSysSnap (start i) ((call i es).front here) x := by
  obtain ⟨place, _⟩ := EnvelopeRows.placementOfSlots (sites i)
  have im : Envelope.Image signer here := (witnessPlacement.program (a := Shared.args) (c := call i es)
    (CtSign.x i).system.disjoint (Linked.entryProgram _ Shared.ctx (CtSign.x i) (on i) (access i))).image
  obtain ⟨x, r, a, h, _⟩ := EnvelopeRows.front (r := record) (k := kernel) (c := call i es) im (begins i es)
    place (fun p op d => EnvelopePlan.dispatch _ p op d) (WholeRun.atEntry (CtSign.x i) (on i).facts)
    (entrySnap_at (start i))
  exact ⟨x, r, a, h⟩

theorem frontDit : ((call i es).front here).dit = 1#1 := by rfl
theorem frontSsbs : ((call i es).front here).ssbs = 0#1 := by rfl

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
  (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)

/-- The call of this signer. -/
abbrev signing : Envelope.Call := call i (Secp.spec hp cl ha hs)

/-- What is known after the inner function: its postcondition, and the two system bits. -/
def After (v : SysSnap) : Prop :=
  Inner.Post ((signing i hs).inner here) ⟨v.g, v.sp, v.fl, v.V⟩ ∧ v.dit = 1#1 ∧ v.ssbs = 0#1

include hf in
/-- The inner function, from its call to the instruction after the call. -/
theorem inner {u : State} (a : Region.At signer (pcAt here 7) u)
    (h : atSysSnap (start i) ((signing i hs).front here) u) :
    ∃ n y, SysRun signer n u y ∧ Region.At signer (pcAt here 8) y ∧
      ∃ v, After i hs v ∧ atSysSnap (start i) v y := by
  have x := CtSign.x i
  have core := on i
  have acc := access i
  have pr := witnessPlacement.program (a := Shared.args) (c := signing i hs) x.system.disjoint
    (Linked.entryProgram _ Shared.ctx x core acc)
  have b := begins i (Secp.spec hp cl ha hs)
  have im := pr.inner.image
  have mem : signer.code (pcAt here 7) (words 7) :=
    witnessPlacement.symbol.code (a := Shared.args) (envPlace witnessLayout) 7 (by decide)
  obtain ⟨_, backing⟩ : ∃ w, signer.code _ w := ⟨_, im.code.1 0 (by decide)⟩
  obtain ⟨z, _, step, atChild, entered⟩ := stepBlTimed (s₀ := start i) (g := ((signing i hs).plain here).g)
    (sp := ((signing i hs).plain here).sp) (fl := ((signing i hs).plain here).fl)
    (V := ((signing i hs).plain here).V) pr.image.good pr.image.det innerImm mem backing
    (continues_of_ok (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [show Table.destination (pcAt here 7) innerImm = _ from witnessPlacement.target]
        exact im.low 0 (by decide)) witnessPlacement.target u a h.1
  have child := (EnvelopeRows.recordedChild hf hs Shared.ctx x core acc).withEnvelope
    (EnvelopePlan.placed rfl)
  obtain ⟨m, y, run, atY, ⟨v, post, snap⟩, _⟩ :=
    child (Envelope.innerStart here b) (Envelope.permissions here b) z atChild entered
  have whole := (step.append run)
  refine ⟨_, y, whole.toSysRun, atY, ⟨v.g, v.sp, v.fl, 1#1, 0#1, v.V⟩, ⟨post, rfl, rfl⟩, snap, ?_, ?_, ?_⟩
  · exact whole.extra.2.1.trans h.2.1
  · exact whole.extra.2.2.1.trans h.2.2.1
  · exact (feat_of_rebuildAgree whole.agree).trans h.2.2.2

/-- The clean-up of the secrets and the return. -/
theorem cleanup {u : State} (a : Region.At signer (pcAt here 8) u)
    (h : ∃ v, After i hs v ∧ atSysSnap (start i) v u) :
    ∃ n z, SysRun signer n u z ∧ z.regs._PC = Shared.args.ret ∧
      z.regs.PSTATE.DIT = (start i).regs.PSTATE.DIT ∧
      z.regs.PSTATE.SSBS = (start i).regs.PSTATE.SSBS := by
  obtain ⟨v, ⟨post, d, s⟩, snap⟩ := h
  have x := CtSign.x i
  have b := begins i (Secp.spec hp cl ha hs)
  have pr := witnessPlacement.program (a := Shared.args) (c := signing i hs) x.system.disjoint
    (Linked.entryProgram _ Shared.ctx x (on i) (access i))
  obtain ⟨place, _⟩ := EnvelopeRows.placementOfSlots (sites i)
  have budget : ByteBudget signer (start i) (Envelope.bot ⟨v.g, v.sp, v.fl, v.V⟩) 4096 := by
    unfold Envelope.bot
    rw [post.sp, Envelope.innerSp]
    have s : ByteBudget signer (start i) (signing i hs).bottom 4128 := b.stack
    have h := s.slice 0 4096 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h
    exact h
  obtain ⟨y, wipe, exit, ⟨w, loop, view⟩, _⟩ := EnvelopeRows.scrubRows pr.image place budget a snap.1
  have cleaned := Envelope.clean b post loop
  have sys : atSysState (start i) w.g w.sp w.fl 1#1 0#1 w.V y :=
    ⟨view, wipe.extra.2.1.trans (snap.2.1.trans d), wipe.extra.2.2.1.trans (snap.2.2.1.trans s),
      (feat_of_rebuildAgree wipe.agree).trans snap.2.2.2⟩
  obtain ⟨z, back, stop, ht, _⟩ := EnvelopeRows.back (r := record) (k := kernel) (entry := start i)
    pr.image b cleaned place (fun p op d => EnvelopePlan.dispatch _ p op d) pr.ret x.user.link exit sys
  have after := Envelope.post here b cleaned
  exact ⟨_, z, wipe.toSysRun.append back, stop, ht.2.1.trans after.dit,
    ht.2.2.1.trans (after.ssbs.trans b.ssbs.symm)⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
