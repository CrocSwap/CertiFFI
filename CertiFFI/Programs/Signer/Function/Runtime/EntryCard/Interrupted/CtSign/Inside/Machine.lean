/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Theorem
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Follow
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Place
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.UserMap

/-! The signer, interrupted any number of times at one instruction on its way. The place is a
parameter: a state that the signer reaches, and what is known there. -/

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes nonceRfc6979_as_nonceCallee)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn (Returned)
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.Cycle
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

/-- The signer's code and buffers. -/
abbrev signer : Env := imageEnv witnessLayout Shared.args witnessImage
abbrev scope : VA → Prop := ctFullScope witnessLayout Shared.args

/-- A real return to `x`, ending in `t`. -/
structure Return (x t : State) : Prop where
  resume : ∃ u, Resume Rat u t
  back : Returned x t
  idle : ArmFull.Register.__GIC_Pending.get t.regs = none
  keys : pacKeysOf t = pacKeysOf CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness.state
  unmasked : t.regs.PSTATE.I = 0#1

theorem Return.again {x t : State} (h : Return x t) : Return t t :=
  { h with back := ⟨rfl, rfl, rfl,
      fun _ _ => IsaWitness.Std.UserView.LocAlg.copy_self _ _, rfl,
      h.back.notReset, h.back.next, h.back.spe⟩ }

/-- What holds each time the signer is about to go on at `pc`. -/
structure Here (s : State) (pc : VA) (Q : SysSnap → Prop) (x u : State) : Prop where
  config : entryConfig record scope (MachineProfile s) kernel u
  same : CertiFFI.Card.Interrupt.Entry.Same scope kernel x kernel u
  el : u.regs.PSTATE.EL = 0#2
  btype : u.regs.PSTATE.BTYPE = 0#2
  at_ : Region.At signer pc u
  snap : ∃ v, Q v ∧ atSysSnap s v u
  «open» : Open u

variable {s x u t : State} {pc : VA} {Q : SysSnap → Prop}

theorem Here.profile (h : Here s pc Q x u) : MachineProfile s u := by
  have c := h.config
  unfold entryConfig EntryY.Config at c
  rw [ite_eq_left h.el] at c
  exact c.1.2

theorem Here.again (h : Here s pc Q x u) (b : Return u t) : Here s pc Q x t := by
  have side := b.back.side
  have elt := b.back.el.trans h.el
  have bt : t.regs.PSTATE.BTYPE = 0#2 :=
    (CertiFFI.Programs.Signer.Function.Card.LessThanBit.el0_regs_of_userSide h.el elt
      (congrArg (·.regs) side)).2.2.trans h.btype
  obtain ⟨v, q, a⟩ := h.snap
  refine ⟨b.back.config h.el h.config, ⟨h.same.regs.trans b.back.user.symm, fun w hw => ?_⟩, elt, bt,
    Returned.at_ b.back h.at_ h.el b.idle bt (b.back.profile h.profile),
    ⟨v, q, Returned.snap b.back h.el elt a⟩,
    ⟨b.unmasked, (congrArg UserSide.map side).trans h.open.map, fun i hi =>
      (congrFun (congrArg UserSide.mem side) _).trans (h.open.zero i hi)⟩⟩
  refine (h.same.bytes w hw).trans ?_
  change (userMem u w <|> OSWitness.Linux.space.stored kernel w) =
    (userMem t w <|> OSWitness.Linux.space.stored kernel w)
  rw [show userMem t = userMem u from congrArg UserSide.mem side]

/-- One interruption at this instruction. -/
theorem Here.one (D : DeploymentConstraints record.os) (h : Here s pc Q x u) (b : Return u t)
    (code : ∀ j < 4, scope (pc + BitVec.ofNat 64 j)) :
    ∃ e, Round record D scope (entryControls (MachineProfile s)) (Here s pc Q x) kernel u t
      (arrival u) (handled u t) e := by
  have again := h.again b
  obtain ⟨eq, w, mem, cur⟩ := h.at_
  have clean : NoResidual.AtFetch u := by
    rw [← eq] at cur; exact SystemFetch.atFetch cur
  exact filled D h.config h.el h.btype h.open.unmasked (by rw [eq]; exact cur.ready.aligned)
    (by rw [eq]; exact code) clean h.open.map h.open.zero b.back.side b.keys again.config again.el
    b.resume again

theorem edges {n : Nat} {k l : LinuxK} {u t : State} {xs : List RunStep}
    {ks : List LinuxK} {os : List Source} (p : PathOf (cycleEdge n) k u xs ks os l t) :
    ∀ p ∈ xs, cycleEdge n k p .user k := by
  induction p with
  | nil => simp
  | cons _ step _ ih =>
    obtain ⟨rfl,b,c,d,rfl,e⟩ := show cycleEdge _ _ _ _ _ from step
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl,b,c,d,rfl,e⟩
    · exact ih p h

theorem userOnly {n : Nat} {k l : LinuxK} {u t : State} {xs : List RunStep}
    {ks : List LinuxK} {os : List Source} (p : PathOf (CertiFFI.Card.Interrupt.Entry.user n) k u xs ks os l t) :
    ∀ o ∈ os, o = .user := by
  induction p with
  | nil => simp
  | cons _ step _ ih =>
    intro o h
    rcases List.mem_cons.mp h with rfl | h
    · exact step.1
    · exact ih o h

theorem lastLevel {n : Nat} {k l : LinuxK} {u t : State} {xs : List RunStep}
    {ks : List LinuxK} {os : List Source} (p : PathOf (CertiFFI.Card.Interrupt.Entry.user n) k u xs ks os l t) :
    u.regs.PSTATE.EL = 0#2 → t.regs.PSTATE.EL = 0#2 := by
  induction p with
  | nil => exact id
  | cons _ e _ ih => exact fun _ => ih e.2.2.2.2.2.2.2

/-- A state on the uninterrupted run keeps the machine profile of the start. -/
theorem profiled {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (i : Fin 2) {m n : Nat} {z : State}
    (front : SysRun signer m (start i) x) (back : SysRun signer n x z)
    (stop : z.regs._PC = Shared.args.ret)
    (dit : z.regs.PSTATE.DIT = (start i).regs.PSTATE.DIT)
    (ssbs : z.regs.PSTATE.SSBS = (start i).regs.PSTATE.SSBS) : MachineProfile (start i) x := by
  have r : Ready Shared.args Shared.F (Shared.key i) Shared.msg none (start i) :=
    ⟨CtSign.x i, on i, access i⟩
  have init := config (profile i).2 r
  obtain ⟨xs, ks, os, p, len, each⟩ := front.path record.main kernel
  obtain ⟨ys, qs, ns, q, len', each'⟩ := back.path record.main kernel
  obtain ⟨_, _, join⟩ := Table.concat p q
  have inside : ∀ st ∈ xs ++ ys, Within signer st := by
    intro st h
    rcases List.mem_append.mp h with h | h
    · exact each st h
    · exact each' st h
  have visits := (WholeRun.run hf hs Shared.ctx r.1 r.2.1 r.2.2).2 _ z
    ((front.append back).toRun dit ssbs) stop _ _ _ join (by rw [List.length_append, len, len']) inside
  have cx := carried p (fun p hp => supplyOfForm (visits p (List.mem_append_left _ hp)
    (edges join p (List.mem_append_left _ hp)))) init
  unfold entryConfig EntryY.Config at cx
  rw [ite_eq_left (lastLevel p r.1.env.level)] at cx
  exact cx.1.2

/-- The signer's run with `n` interrupts at one place, for every `n`, on the machine `M`. The first `m`
instructions lead from the start to the state `x`. There `n` times an interrupt arrives, the processor
takes it and the kernel returns, each time to the state `t`. From there the signer runs to its return,
and the result of `ctSignKernel` holds: a valid signature, or a reported failure with the output
cleared. -/
def InterruptedAt {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hs : Secp.VerifyKeySound hp cl ha) (i : Fin 2) (M : RealSys) (m : Nat) (x t : State) : Prop :=
  ∀ n : Nat, ∃ xs ks ls u, RealPath M kernel (start i) xs ks ls kernel u ∧ Fetches xs ls ∧
    arrivals xs (ls.map Prod.snd) = n ∧
    (∃ (ys : List RunStep) (os : List (Option CycleObs × Source)), ys.length = m ∧ ys <+: xs ∧
      (∃ js, RealPath M kernel (start i) ys js os kernel x) ∧ (∀ o ∈ os, o.2 = .user) ∧
      ∃ us : List Source, (∀ o ∈ us, o = .user) ∧
        Interrupts n (os.map Prod.snd) us xs (ls.map Prod.snd)) ∧
    (∀ p ∈ xs.zip (ls.map Prod.snd), ∀ e, p.2 = .entry e → p.1.post = t) ∧
    CardReturned Shared.args.ret u ∧
    (∀ st ∈ xs, ¬ CardReturned Shared.args.ret st.pre) ∧ Observed xs ls ∧
    CtSignPost record Shared.layout Shared.args (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee (Nonce.indexed record Shared.args))
      Shared.ctx (Shared.key i) Shared.msg none kernel (start i) kernel u ∧
    attempts (fun _ => ctWriteScope Shared.args) xs (ls.map Prod.snd)

/-- The signer interrupted `n` times at `pc`, for every `n`, on one machine. `front` are the first
`m` instructions, up to the state `x` at `pc`; every interrupt arrives there. `rest` says that the
signer reaches its return from every state at `pc` with what `Q` says. -/
theorem interruptedAt {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)
    (i : Fin 2) (D : DeploymentConstraints record.os) (C : ChipMemConfig) {m : Nat}
    (front : SysRun signer m (start i) x) (place : Region.At signer pc x)
    (known : ∃ v, Q v ∧ atSysSnap (start i) v x) (o : Open x) (btype : x.regs.PSTATE.BTYPE = 0#2)
    (code : ∀ j < 4, scope (pc + BitVec.ofNat 64 j)) (away : pc ≠ Shared.args.ret)
    (rest : ∀ u, Region.At signer pc u → (∃ v, Q v ∧ atSysSnap (start i) v u) →
      ∃ n z, SysRun signer n u z ∧ z.regs._PC = Shared.args.ret ∧
        z.regs.PSTATE.DIT = (start i).regs.PSTATE.DIT ∧
        z.regs.PSTATE.SSBS = (start i).regs.PSTATE.SSBS)
    (b : Return x t) :
    ∃ M, CtSignPhysical record Shared.layout Shared.args D M C (start i) ∧
      InterruptedAt hs i M m x t := by
  have r : Ready Shared.args Shared.F (Shared.key i) Shared.msg none (start i) :=
    ⟨CtSign.x i, on i, access i⟩
  have core := r.2.1
  have init := config (profile i).2 r
  -- the uninterrupted run, in two parts
  obtain ⟨m', z, back, stop, dit, ssbs⟩ := rest x place known
  obtain ⟨xs, ks, os, p, len, each⟩ := front.path record.main kernel
  obtain ⟨ys, qs, ns, q, len', each'⟩ := back.path record.main kernel
  obtain ⟨_, _, join⟩ := Table.concat p q
  have inside : ∀ st ∈ xs ++ ys, Within signer st := by
    intro st h
    rcases List.mem_append.mp h with h | h
    · exact each st h
    · exact each' st h
  have forms := (WholeRun.run hf hs Shared.ctx r.1 r.2.1 r.2.2).2
  have visits := forms _ z ((front.append back).toRun dit ssbs) stop _ _ _ join
    (by rw [List.length_append, len, len']) inside
  have all : Supported scope (entryConfig record scope (MachineProfile (start i))) kernel (xs ++ ys) :=
    fun p hp => supplyOfForm (visits p hp (edges join p hp))
  have all1 : Supported scope (entryConfig record scope (MachineProfile (start i))) kernel xs :=
    fun p hp => all p (List.mem_append_left _ hp)
  have all2 : Supported scope (entryConfig record scope (MachineProfile (start i))) kernel ys :=
    fun p hp => all p (List.mem_append_right _ hp)
  have cx := carried p all1 init
  have elx := lastLevel p r.1.env.level
  have done : CardReturned signer.ret z := ⟨lastLevel q elx, stop⟩
  have early : ∀ st ∈ xs ++ ys, ¬ CardReturned signer.ret st.pre := fun st h e => (inside st h).1 e.2
  -- the interrupts
  have h0 : Here (start i) pc Q x x :=
    ⟨cx, ⟨rfl, fun _ _ => rfl⟩, elx, btype, place, known, o⟩
  have h1 := h0.again b
  obtain ⟨_, first⟩ := h0.one D b code
  obtain ⟨_, more⟩ := h1.one D b.again code
  obtain ⟨atomic, machine, rounds⟩ := RoundMachine.machine first more
  have phys := physical (machine C)
  obtain ⟨ls, real, labels⟩ := recordedPath (atomic := atomic) core.facts p init all1
  have before : RoundMachine.Part (recordedSys record.main atomic) kernel Shared.args.ret (start i) xs ls x :=
    ⟨⟨_, real⟩, fun o h => userOnly p _ (labels ▸ List.mem_map_of_mem h),
      fun st h => FirstReturn.Replay.clean (each st h),
      fun st h => early st (List.mem_append_left _ h)⟩
  refine ⟨_, phys, fun n => ?_⟩
  obtain ⟨steps, w, turns, _, kernelEdges, ends⟩ := rounds n
  have hw := turns.ready h0
  obtain ⟨_, u, on', stop', _, _⟩ := rest w hw.at_ hw.snap
  obtain ⟨us, _, _, own, _, eachU⟩ := on'.path record.main kernel
  obtain ⟨_, ms, path, users, cleans, ret, firsts⟩ := follow (atomic := atomic) core.facts q done
    (fun st h => early st (List.mem_append_right _ h)) all2 cx hw.config hw.same hw.el own eachU stop'
  obtain ⟨zs, ts, rfl, rfl, ⟨js, whole⟩, fetch, count, inter, only, never⟩ :=
    RoundMachine.assembly before turns kernelEdges h0 (fun _ h => h.el)
      (fun v h eq => away (h.at_.1.symm.trans eq)) ⟨⟨_, path⟩, users, cleans, firsts⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,results⟩ :=
    (EnvelopeRows.recordedResult hf hs Shared.ctx r.1 r.2.1 r.2.2).actual _ D C phys
  obtain ⟨seen,_,_,post,wr⟩ := results _ _ _ _ _ whole fetch ret never
  refine ⟨_, js, _, u, whole, fetch, count,
    ⟨xs, ls, len, List.prefix_append _ _, ⟨_, real⟩, before.users, ms.map Prod.snd, ?_, inter⟩,
    fun a mem e eq => ends a (only a mem e eq) e eq, ret, never, seen, post, wr⟩
  intro o mem
  obtain ⟨a, at_, rfl⟩ := List.mem_map.mp mem
  exact users a at_

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
