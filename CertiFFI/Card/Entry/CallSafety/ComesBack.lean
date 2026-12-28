/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Claim
public import CertiFFI.Card.Entry.CallSafety.Return
public import CertiFFI.Card.Entry.NopRetry
public import CertiFFI.Card.Walk.Inverted
public import CertiFFI.Card.Walk.Return
import OSWitness.Standard.V1CallLinuxDefs   -- `v1QuietK`: `visits` says `∀ main k, …`, so one `k` must be named to get a path

/-! A certified function comes back to its caller. A certificate speaks of a function that returns to an address outside
the program (`E.ret`). `comesBack` uses it for a call inside a program: `only` hides all code but that of the callee, so pc + 4
is outside. The theorem then says that the caller's next instruction is ready to run. It works for every
certificate that says `Returns`, `comesBackSome` for one that says `Stops`. The function may loop. Not for recursion: there pc + 4 lies inside the function, and `Code.returnsTo` is false. -/
open IsaWitness.Release.Export.CardCycle (userCycle_of_el0)
open IsaWitness.Release.Export.CardProgress (noNmi_of_intCfg quiet_cycleTakePending)
open IsaWitness.Release.Export.KitMem (OwnWritesView)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
/-! ## 0. A bare step is a user step
Copied from Walk/Inverted.lean: its `open` lines, its limits and instances, and the proof of `Ready.invertedWith`.
Only the end is new. Its own namespace keeps these instances away from the rest, and avoids a second name for the last instance.
Do NOT add it to Inverted.lean: NopRetry, RecordedLift and so nearly all of CallSafety would be built again. -/
namespace CertiFFI.Card.Walk.Bare
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.Retry
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

local instance bareFacts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

theorem userCycle {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (exclude : (∀ sF sX drawn v, ReachExec (seeReset s) sF sX drawn v → v = w) →
      ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t)
    (cycle : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) : UserCycle Rat fullInventory s t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  have hIn : InScope (seeReset s) (seeReset s).regs._PC acc c := by
    cases H.tr <;> assumption
  have al : (seeReset s).regs._PC.toNat % 4 = 0 := by
    change s.regs._PC.toNat % 4 = 0
    rw [r.atPC]; exact r.aligned
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  obtain ⟨b0, b1, b2, b3, eq, code⟩ := r.code
  have fw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w := by
    change fetchWord? (seeReset s) s.regs._PC = some w
    rw [r.atPC, ← eq]
    exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code
  have fetchOk := fun s4 drawn (hr : ReachFetch (seeReset s) s4 drawn) =>
    IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hr fw sc
  have hw0 : ∀ sF sX drawn v, ReachExec (seeReset s) sF sX drawn v → v = w := by
    rintro sF sX drawn v ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', h⟩ := fetchOk s4 drawn hRF
    rw [h] at hF
    cases hF
    rfl
  have ready := H.ready
  have user : Debug.UserCtx (seeReset s) :=
    ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.securityEncoding, ready.aa64el0,
      ready.census.pmuCounters⟩
  obtain ⟨req, s1, hd, htpi, -⟩ :=
    quiet_cycleTakePending user (noNmi_of_intCfg H.intCfg) r.quiet
  obtain ⟨t', hrun, hout, -, -⟩ :=
    s3_body_of_notTaken_proved Rat fullInventory (seeReset s) c acc H B.hcs B.hWR B.hRS hd htpi
  have same : t' = t := by
    have top : (__TopLevel (real := Rat) () : SailM Unit) (seeReset s) = .ok () t := cycle
    rw [top] at hrun
    cases hrun
    rfl
  subst same
  rcases hout with out | retry
  · exact userCycle_of_el0 hrun out el
  · exact absurd retry (exclude hw0)
end CertiFFI.Card.Walk.Bare

namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Std.Translate (el0ReadByte?)                       -- carryFetch
open IsaWitness.Release.Export.FormInventory (fullInventory)       -- land
open KitMem S3Rebuild S3RebuildCfg SvebM1b                         -- land: `OwnWritesView`, `TagClosed`; proof: `rebuildAvoid`
open OSWitness.Linux (LinuxK)
open OSWitness.Standard.SealStep (PathOf)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts              -- for `el0ReadByte_seeReset`
set_option autoImplicit false

/-! ## 1. Statements -/
/-- `E` as the callee sees it: only the code of `fs` counts, and `next`, the instruction after the call, is the return address.
Permissions are those of `E`. -/
def only (E : Env) (fs : List Code) (next : BitVec 64) : Env :=
  { E with
    code := fun p w => E.code p w ∧ ∃ f ∈ fs, ∃ i < f.text.count, p = Layout.pc f.pc f.text i
    ret := next
    clears := True }

/-- A check of the listing: no instruction of `f` lies at `next`, no NOP lies just before it, and every other instruction is a supported one
or `ret`. False for a recursive call. -/
def Code.returnsTo (f : Code) (next : BitVec 64) : Bool :=
  (List.range f.text.count).all fun i =>
    let pc := Layout.pc f.pc f.text i
    let w := f.text.words i
    pc != next && if w == Listing.Op.nop.encode then pc + 4#64 != next else wordContinuesOk w || w == retX30Word

/-- From `v`, the state after `bl`, a run of `n` steps ends ready to execute `next`, and `Post` holds. The `bl` is not counted. -/
def ComesBack (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (n : Nat) (next : BitVec 64)
    (v : State) (Post : State → Prop) : Prop :=
  ∃ t, Run E n v t ∧ At E next t ∧ Post t ∧ Recorded plan E scope n v t

/-! ## 2. The small view -/
variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {n : Nat} {next : BitVec 64} {w : BitVec 32}
  {f : Code} {fs reaches : List Code} {a t v : State} {Post : State → Prop}

/-- The test, read at one instruction. -/
theorem Code.returnsTo_at (h : f.returnsTo next = true) {i : Nat} (hi : i < f.text.count) :
    Layout.pc f.pc f.text i ≠ next ∧
    (f.text.words i = Listing.Op.nop.encode → Layout.pc f.pc f.text i + 4#64 ≠ next) ∧
    (f.text.words i ≠ Listing.Op.nop.encode → wordContinuesOk (f.text.words i) = true ∨ f.text.words i = retX30Word) := by
  have r := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  obtain ⟨miss, rest⟩ := Bool.and_eq_true_iff.mp r
  refine ⟨bne_iff_ne.mp miss, fun e => ?_, fun e => ?_⟩
  · rw [ite_eq_left (beq_iff_eq.mpr e)] at rest
    exact bne_iff_ne.mp rest
  · rw [ite_eq_right (fun c => e (beq_iff_eq.mp c))] at rest
    exact (Bool.or_eq_true_iff.mp rest).imp id beq_iff_eq.mp

theorem only_safe (good : E.Safe) (back : ∀ c ∈ fs, c.returnsTo next = true) : (only E fs next).Safe := by
  refine ⟨fun p w h => good.region p w h.1, ?_, fun p w h => good.low p w h.1, fun p w h => good.clear p w h.1⟩
  rintro p w ⟨_, c, hc, i, hi, rfl⟩
  exact (Code.returnsTo_at (back c hc) hi).1

theorem only_det (det : CodeDet E.code) : CodeDet (only E fs next).code := fun p x y h g => det p x y h.1 g.1

-- Two lists: induction on `fs` alone fails, because `fs` also stands in `only E fs next`.
theorem only_placed {c : Code} (h : Layout.Placed plan E c.pc c.text c.width) (mem : c ∈ fs) :
    Layout.Placed plan (only E fs next) c.pc c.text c.width :=
  ⟨fun i hi => ⟨h.code i hi, c, mem, i, hi, rfl⟩, h.planAt, h.positive, h.valid⟩
theorem only_loaded_part : ∀ gs : List Code, (∀ c ∈ gs, c ∈ fs) → Loaded plan E gs → Loaded plan (only E fs next) gs
  | [], _, _ => trivial
  | [_], sub, h => only_placed h (sub _ (List.mem_singleton_self _))
  | _ :: d :: gs, sub, h => ⟨only_placed h.1 (sub _ (List.mem_cons_self ..)),
      only_loaded_part (d :: gs) (fun c m => sub c (List.mem_cons_of_mem _ m)) h.2⟩
theorem only_loaded (h : Loaded plan E fs) : Loaded plan (only E fs next) fs := only_loaded_part fs (fun _ m => m) h
/-- `comesBack` needs it to get from "function c, index i" to the word that was tested. -/
theorem loaded_mem : ∀ gs : List Code, Loaded plan E gs → ∀ c ∈ gs, Layout.Placed plan E c.pc c.text c.width
  | [], _, _, m => by cases m
  | [_], h, _, m => by cases List.mem_singleton.mp m; exact h
  | _ :: d :: gs, h, c, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact loaded_mem (d :: gs) h.2 c m

/-- The converse of `loaded_mem`. -/
theorem loaded_of : ∀ gs : List Code, (∀ c ∈ gs, Layout.Placed plan E c.pc c.text c.width) → Loaded plan E gs
  | [], _ => trivial
  | [_], h => h _ (List.mem_singleton_self _)
  | _ :: d :: gs, h => ⟨h _ (List.mem_cons_self ..), loaded_of (d :: gs) fun c m => h c (List.mem_cons_of_mem _ m)⟩

/-- A caller has one `Loaded` for all its callees. `comesBack` asks for the list of the one that is called now. -/
theorem loaded_part {gs : List Code} (h : Loaded plan E fs) (sub : ∀ c ∈ gs, c ∈ fs) : Loaded plan E gs :=
  loaded_of gs fun c m => loaded_mem fs h c (sub c m)

/-- Permission for a callee's stack bytes, in the small view. As `KnownReturn.budget`, which does it for `stopAt`. -/
theorem only_budget {b : BitVec 64} {size : Nat} (h : ByteBudget E v b size) : ByteBudget (only E fs next) v b size :=
  ⟨⟨h.alignBot, h.alignBits, h.normal, h.w16, h.low, h.inW⟩, h.byte⟩

theorem only_at (live : 0 < f.text.count) (h : At E (Layout.pc f.pc f.text 0) v) :
    At (only E (f :: reaches) next) (Layout.pc f.pc f.text 0) v := by
  obtain ⟨pos, w, mem, cur⟩ := h
  exact ⟨pos, w, ⟨mem, f, List.mem_cons_self .., 0, live, rfl⟩, cur.ready, cur.small, cur.bt, cur.sep,
    fun p v h => cur.image p v h.1⟩

/-! ## 3. Two facts about one state -/
theorem carryFetch {p : BitVec 64} (h : FetchAt v p w) (walk : Walks (seeReset v) (seeReset a))
    (bytes : ∀ i < 4, el0ReadByte? (seeReset a) (p + BitVec.ofNat 64 i) = el0ReadByte? (seeReset v) (p + BitVec.ofNat 64 i)) :
    FetchAt a p w := by
  obtain ⟨img, code, word⟩ := h.image
  exact ⟨h.aligned, h.static, img, Step.CodeImg.keepK walk.keeps bytes code, word⟩

/-! `Bare.userCycle` (section 0) is the second one. -/

/-! ## 4. The last step -/
private theorem codeLow (good : E.Safe) {q : BitVec 64} {b : BitVec 32} (h : E.code q b) {i : Nat} (hi : i < 4) :
    (q + BitVec.ofNat 64 i).getLsbD 55 = false := by
  have := good.low q b h
  refine IsaWitness.Release.Export.KitMem.Untagged.low (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The last step ends ready at `next`. -/
theorem land {pc : BitVec 64} {op : Listing.Op} (good : E.Safe) (cur : Cursor E.code a pc op.encode)
    (nr : RetrySafe a op) (notNop : op = .nop → pc + 4#64 ≠ next)
    (word : op ≠ .nop → wordContinuesOk op.encode = true ∨ op.encode = retX30Word) (low : pc.toNat < 2^55)
    (cycle : SailCycleV42 Rat a t) (el : t.regs.PSTATE.EL = 0#2) (clear : t.regs.PSTATE.BTYPE = 0#2)
    (own : OwnWritesView a t (TagClosed E.writes)) (stop : t.regs._PC = next) (resume : E.code next w) : At E next t := by
  -- NOP: one step from one state has one result (`cyclePost`), so t is at pc + 4
  have ne : op ≠ .nop := by
    rintro rfl
    obtain ⟨u, post⟩ := nopStep cur.ready rfl (by decide +kernel) cur.bt cur.sep
    have same : u = t := by
      have x : SailCycleV42 Rat a u := post.cycle.1
      unfold SailCycleV42 at x cycle
      injection x.symm.trans cycle
    exact notNop rfl (by rw [← cur.ready.atPC, ← post.pc, same]; exact stop)
  -- PACIASP and AUTIASP do not pass the word check.
  have plain : ¬ op.single = true := by
    intro e
    unfold Listing.Op.single at e
    split at e
    · exact ne rfl
    · rcases word (by simp) with h | h <;> exact absurd h (by decide +kernel)
    · rcases word (by simp) with h | h <;> exact absurd h (by decide +kernel)
    · cases e
  have user : UserCycle Rat fullInventory a t := CertiFFI.Card.Walk.Bare.userCycle cur.ready (fun hw =>
    IsaWitness.Release.Export.CardNoRetry.not_noTargetRetry (fun _ _ h => h) (fun sF sX drawn x g reach hf =>
      IsaWitness.Release.Export.CardNoRetry.nonRaiser_of_word (nr.ordinary plain) g (hw sF sX drawn x reach ▸ hf))) cycle el
  have av : FormAvoidsOkPL @IsaWitness.Release.Export.CycleKeepsUserSplitPT.scallPT IsaWitness.Release.Export.CycleKeepsUserSplitPL.userPcall fullInventory rebuildAvoid op.encode := by
    rcases word ne with ok | ret
    · exact formAvoidsOkPL_append_left (continues_of_ok ok).av
    · rw [ret]                                                     -- as Walk/TerminalRet.lean:30-34
      have chk : wordRetAvoidsOk retX30Word = true := by decide +kernel
      simp only [wordRetAvoidsOk, Bool.and_eq_true] at chk
      exact ChecksFor.avoids ⟨chk.1, chk.2⟩ rfl fun l hl => List.mem_append_left _ (List.mem_append_left _ hl)
  have top := good.low _ _ resume
  have half : next.getLsbD 55 = pc.getLsbD 55 :=
    (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by omega)).low.trans (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt low).low.symm
  exact ⟨stop, w, resume, (cur.advanceWithBti av user stop half (.inl clear) resume fun q b hq i hi => by
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
    exact own _ (codeLow good hq hi) (good.clear q b hq i hi)).1⟩

/-! ## 5. The theorem: four small lemmas and one assembly -/
/-- The code bytes at `b` are those at `v`. -/
def CodeSame (E : Env) (v b : State) : Prop :=
  ∀ q x, E.code q x → ∀ i < 4, el0ReadByte? b (q + BitVec.ofNat 64 i) = el0ReadByte? v (q + BitVec.ofNat 64 i)

theorem codeSame_path (good : E.Safe) {main : Nat} {k l : LinuxK} {b z : State} {xs ks os}
    (path : PathOf (cycleEdge main) k b xs ks os l z) :
    (∀ p ∈ xs, OwnWritesView p.pre p.post (TagClosed E.writes)) → CodeSame E v b → ∀ p ∈ xs, CodeSame E v p.pre := by
  induction path with
  | nil => intro _ _ p m; cases m
  | cons pre _ _ ih =>
    intro own same p m
    have first := pre.symm ▸ same
    rcases List.mem_cons.mp m with rfl | m
    · exact first
    · exact ih (fun q hq => own q (List.mem_cons_of_mem _ hq)) (fun q x hq i hi =>
        (own _ (List.mem_cons_self ..) _ (codeLow good hq hi) (good.clear q x hq i hi)).trans (first q x hq i hi)) p m

/-- The last step of a path that is not empty. -/
theorem lastStep {main : Nat} {k l : LinuxK} {b z : State} {xs ks os} (path : PathOf (cycleEdge main) k b xs ks os l z) :
    xs ≠ [] → ∃ p ∈ xs, p.post = z ∧ SailCycleV42 Rat p.pre p.post ∧ p.post.regs.PSTATE.EL = 0#2 := by
  induction path with
  | nil => intro h; exact absurd rfl h
  | cons _ edge tail ih =>
    intro _
    cases tail with
    | nil => exact ⟨_, List.mem_cons_self .., rfl, edge.2.2.2.2.2.1, edge.2.2.2.2.2.2.2⟩
    | cons e s r =>
      obtain ⟨p, m, rest⟩ := ih (by simp)
      exact ⟨p, List.mem_cons_of_mem _ m, rest⟩

/-- "The rest unchanged" is not `rfl`: `WriteNormalOK` has `E` as a parameter. As `WriteNormalOK.stopped` (Entry/ReachedAccess.lean:25). -/
theorem accessUp {p : RunStep} {d : Access} {m : Nat} (h : d.Valid (only E fs next) scope p m) : d.Valid E scope p m := by
  refine ⟨h.stack, h.positive, h.span, ?_⟩
  have q := h.permission
  split at q
  · rename_i yes; rw [ite_eq_left yes]; exact ⟨⟨q.access, q.inW⟩, q.normal⟩
  · rename_i no; rw [ite_eq_right no]; exact q

/-- Every step of the view is a step of `E`, and it lies in one of the functions. -/
theorem lift (good : E.Safe) (image : ∀ q x, E.code q x → FetchAt v q x) {main : Nat} {k l : LinuxK} {xs ks os}
    (path : PathOf (cycleEdge main) k v xs ks os l t)
    (each : ∀ p ∈ xs, Within (only E fs next) p ∧ Walks (seeReset v) (seeReset p.pre) ∧ ∃ op m,
      plan p.pre.regs._PC = some (op, m) ∧ Retired (only E fs next) scope p op m) :
    ∀ p ∈ xs, (Within E p ∧ Walks (seeReset v) (seeReset p.pre) ∧ ∃ op m,
        plan p.pre.regs._PC = some (op, m) ∧ Retired E scope p op m) ∧ p.post.regs.PSTATE.BTYPE = 0#2 ∧
      ∃ c ∈ fs, ∃ i < c.text.count, p.pre.regs._PC = Layout.pc c.pc c.text i := by
  intro p m
  have same := codeSame_path (v := v) good path (fun q hq => (each q hq).1.2.2.1) (fun _ _ _ _ _ => rfl) p m
  obtain ⟨⟨_, region, own, _, _, zero⟩, walk, op, d, row, r⟩ := each p m
  have cur : Cursor E.code p.pre p.pre.regs._PC op.encode :=
    ⟨r.cursor.ready, r.cursor.small, r.cursor.bt, r.cursor.sep, fun q x hq => carryFetch (image q x hq) walk fun i hi => by
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
      exact same q x hq i hi⟩
  have clear := zero True.intro
  refine ⟨⟨⟨good.miss _ _ r.code.1, region, own, _, cur, fun _ => clear⟩, walk, op, d, row, r.code.1, cur, r.plain, r.nr, ?_⟩,
    clear, r.code.2⟩
  have q := r.access
  cases e : shape op <;> rw [e] at q <;> simp only at q ⊢
  exact accessUp q

/-- Use a callee's certificate inside its caller: `claim` is that certificate, taken at `only E (f :: reaches) next`. Not for recursion. -/
theorem comesBack (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (back : ∀ c ∈ f :: reaches, c.returnsTo next = true) (resume : E.code next w)
    (start : At E (Layout.pc f.pc f.text 0) v) (link : v.regs.gpr[30] = next)
    (claim : Returns plan (only E (f :: reaches) next) v scope n Post) : ComesBack plan E scope n next v Post := by
  have low : next.toNat < 2^55 := by have := good.low _ _ resume; omega
  obtain ⟨t, ran, log, stop, post⟩ := claim low link
  obtain ⟨_, _, _, first⟩ := start
  have up := fun main k xs ks os (path : PathOf (cycleEdge main) k v xs ks os k t) =>
    lift (plan := plan) (scope := scope) (fs := f :: reaches) (next := next) good first.image path
  have paths : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k v xs ks os k t ∧ xs.length = n ∧ ∀ p ∈ xs,
      Within E p ∧ Walks (seeReset v) (seeReset p.pre) ∧ ∃ op m, plan p.pre.regs._PC = some (op, m) ∧ Retired E scope p op m := by
    intro main k
    obtain ⟨xs, ks, os, path, len, each⟩ := log.visits main k
    exact ⟨xs, ks, os, path, len, fun p m => (up main k xs ks os path each p m).1⟩
  have bare : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k v xs ks os k t ∧ xs.length = n ∧ ∀ p ∈ xs, Within E p := by
    intro main k
    obtain ⟨xs, ks, os, path, len, each⟩ := paths main k
    exact ⟨xs, ks, os, path, len, fun p m => (each p m).1⟩
  refine ⟨t, ⟨bare, ran.walk, ran.agree, ran.extra, ran.vec, ran.frame⟩, ?_, post,
    ⟨⟨bare, log.run.walk, log.run.agree, log.run.extra, log.run.vec, log.run.frame⟩, paths⟩⟩
  -- the last step
  obtain ⟨k⟩ : Nonempty LinuxK := ⟨OSWitness.Standard.v1QuietK 0 0⟩
  obtain ⟨xs, ks, os, path, _, each⟩ := log.visits 0 k
  have ne : xs ≠ [] := by
    rintro rfl
    cases path
    exact (Code.returnsTo_at (back f (List.mem_cons_self ..)) live).1 (first.ready.atPC.symm.trans stop)
  obtain ⟨p, m, last, cycle, el⟩ := lastStep path ne
  obtain ⟨⟨⟨_, _, own, _⟩, _, op, _, _, r⟩, clear, c, hc, i, hi, here⟩ := up 0 k xs ks os path each p m
  have test := Code.returnsTo_at (back c hc) hi
  have same : c.text.words i = op.encode := det _ _ _ ((loaded_mem _ loaded c hc).code i hi) (here ▸ r.code)
  subst last
  refine land good r.cursor r.nr (fun h => ?_) (fun h => ?_) (by have := good.low _ _ r.code; omega) cycle el clear own stop resume
  · rw [here]
    exact test.2.1 (by rw [same, h])
  · rw [← same]
    -- `returnsTo` compares words, `land` compares `op`. A word that is NOP under another `op` is excluded by `nr`.
    refine test.2.2 fun e => ?_
    have plain : ¬ op.single = true := by
      intro s
      unfold Listing.Op.single at s
      split at s
      · exact h rfl
      · rw [same] at e; exact absurd e (by decide +kernel)
      · rw [same] at e; exact absurd e (by decide +kernel)
      · cases s
    have raise := r.nr.ordinary plain
    rw [← same, e] at raise
    exact absurd raise (by decide +kernel)

theorem comesBackSome (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (back : ∀ c ∈ f :: reaches, c.returnsTo next = true) (resume : E.code next w)
    (start : At E (Layout.pc f.pc f.text 0) v) (link : v.regs.gpr[30] = next)
    (claim : Stops plan (only E (f :: reaches) next) v scope Post) : ∃ n, ComesBack plan E scope n next v Post := by
  have low : next.toNat < 2^55 := by have := good.low _ _ resume; omega
  obtain ⟨n, t, h⟩ := claim low link
  exact ⟨n, comesBack good det loaded live back resume start link fun _ _ => ⟨t, h⟩⟩

end CertiFFI.Card.Entry.CallSafety.Claim
end
