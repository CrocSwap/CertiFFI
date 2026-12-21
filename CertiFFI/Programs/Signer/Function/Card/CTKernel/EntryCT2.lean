/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CT1Rebase
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard
public import CertiFFI.Card.Walk.CT2Envelope
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Envelope

/-! A return witness uses the actual two runs and their cycle count. The
selected attempt can vary across invocations. No equality of signatures is
required. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT2
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.TwoRun IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Walk.CT0Step CertiFFI.Card.Walk.CT1Lift CertiFFI.Card.Walk.CT2Envelope
open CertiFFI.Grades CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Route
set_option autoImplicit false

abbrev cycle := UserCycle Rat fullInventory

private theorem run_of_return {img : List (BitVec 64 × BitVec 32)} {e s t : State}
    {n : Nat} {obs : TraceObs} (h : RunToReturn cycle img e n s t obs) :
    RunG cycle n s t ∧ ReturnFrom e t := by
  induction h with
  | ret _ _ _ step ret => exact ⟨.succ step (.zero _), ret⟩
  | step _ step _ _ ih => exact ⟨.succ step ih.1, ih.2⟩

private theorem unique_end {s t u : State} {n : Nat}
    (a : RunG cycle n s t) (b : RunG cycle n s u) : t = u := by
  induction a generalizing u with
  | zero => cases b; rfl
  | succ h _ ih =>
    cases b with
    | succ j tail =>
      cases CT0KernelEnv.userCycle_det h j
      exact ih tail

/-- Per-invocation evidence at the actual envelope endpoints. The inner
certificate and each of the 806 local cycles are those of D3005. -/
structure Paired (base : Card.Walk.Listing.Text → BitVec 64)
    (frame : Nat → Prop) (s u : State) (n : Nat) where
  c : Context
  sameBase : c.base = base
  p : Point
  entry : Point
  resume : Point
  q : Point
  env : CT0Envelope.Inputs c p entry resume q
  inner : CT0FnCert [CtEcdsaSignInner.listing] (entry.lab c) (resume.lab c)
  count : 806 + inner.lock.steps = n
  low : SLow (p.lab c) s u
  status : Loc.gpr 0 ∈ (q.lab c).lab.pub
  saved : ∀ pa, frame pa → (q.lab c).lab.pubMem pa

theorem Paired.agreement {base : Card.Walk.Listing.Text → BitVec 64}
    {frame : Nat → Prop} {s u t v : State} {n : Nat}
    (h : Paired base frame s u n) (a : RunG cycle n s t) (b : RunG cycle n u v) :
    t.regs.gpr[0] = v.regs.gpr[0] ∧ ∀ pa, frame pa → t.mem.get? pa = v.mem.get? pa := by
  let K := CT0Envelope.envelopeCert h.env h.inner
  have len : K.lock.steps = n := (CT0Envelope.envelopeCert_steps h.env h.inner).trans h.count
  rw [← len] at a b
  have hs : SLow (K.lock.sched 0) s u := by rw [K.lock.headEq]; exact h.low
  obtain ⟨z, hz, _, l⟩ := K.lock.toCT0ClaimV s u t hs a
  rw [unique_end hz b, K.lock.tailEq] at l
  exact ⟨IsaWitness.Std.agree_gpr l.1.regs 0 h.status, fun pa hp => l.1.mem pa (h.saved pa hp)⟩

/-- Each output byte gets its own translated address. Neither contiguity nor
identity mapping across a page boundary is assumed. -/
structure Layout where
  args : CtSignArgs
  base : Card.Walk.Listing.Text → BitVec 64
  pa : BitVec 64 → Nat

namespace Layout
variable (d : Layout)

def listings := AllCT1.allListings.map fun t => rebase (d.base t) t

def image := kernelImagePairs d.listings

theorem classified : CT1KernelCert d.listings :=
  AllCT1.all_ct1_cert.rebaseAll d.base

def regions : List MemRegion :=
  (List.range 65).map fun i => ⟨d.pa (d.args.sig65 + BitVec.ofNat 64 i), 1⟩

def policy : ResiduePolicy :=
  { outputResiduePolicy 0 65 with declSecretOutMem := inMemRegions d.regions }

private theorem bytes (xs : List Nat) (acc : Nat) :
    (xs.map (fun i => (⟨d.pa (d.args.sig65 + BitVec.ofNat 64 i), 1⟩ : MemRegion))).foldl
      (fun a r => a + r.size) acc = acc + xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, ih, List.length_cons]
    omega

theorem bounded : ResiduePolicy.WellFormedV2 d.policy d.regions := by
  refine ⟨⟨?_, ?_, fun _ => Iff.rfl⟩, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  unfold totalMemRegionBytes regions
  rw [bytes, List.length_range]
  decide

theorem output {va : BitVec 64} (h : ctOutScope d.args va) :
    d.policy.declSecretOutMem (d.pa va) := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, Nat.le_refl _, Nat.lt_succ_self _⟩

def stackVA (i : Nat) := d.args.sp0 - 4128#64 + BitVec.ofNat 64 i

def scrub (pa : Nat) : Prop :=
  (∃ i < 4096, pa = d.pa (d.stackVA i)) ∨
    ∃ i < 8, pa = d.pa (d.args.sp0 - 16#64 + BitVec.ofNat 64 i)

/-- Includes the public padding so the entire permitted frame is covered. -/
def frame (pa : Nat) : Prop :=
  ∃ i < 4128, 4096 ≤ i ∧ pa = d.pa (d.stackVA i)

theorem writes {pa : Nat} {va : BitVec 64} (scope : ctWriteScope d.args va)
    (addr : d.pa va = pa) (notOut : ¬ d.policy.declSecretOutMem pa) :
    d.scrub pa ∨ d.frame pa := by
  subst pa
  rcases scope with ⟨i, hi, rfl⟩ | out
  · by_cases h : i < 4096
    · exact .inl (.inl ⟨i, h, rfl⟩)
    · exact .inr ⟨i, hi, Nat.le_of_not_lt h, rfl⟩
  · exact absurd (d.output out) notOut

structure Entry (s : State) : Prop where
  pc : s.regs._PC = d.base CtEcdsaSignEnvelope.listing + CtEcdsaSignEnvelope.entry
  sp : s.regs.SP_EL0 = d.args.sp0
  link : s.regs.gpr[30] = d.args.ret
  dst : s.regs.gpr[0] = d.args.sig65
  arch : EnvelopeEntry s
  map : ∀ va, ctWriteScope d.args va → el0WritePA? s va = some (d.pa va)

end Layout

open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open IsaWitness.Std.UserView

/-- The entry memory contract supplies DIT and SSBS. The hardware SB
feature and actual translation of writable bytes are additional obligations. -/
theorem entry_of_sign {d : Layout} {L : CtKernelLayout} {img : CtKernelImage}
    {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    {r : LaunchRecord} {k : LinuxK} {s : State}
    (x : CtSignX L d.args img F sk msg nd r k s)
    (start : L.textBase + BitVec.ofNat 64 L.envOff =
      d.base CtEcdsaSignEnvelope.listing + CtEcdsaSignEnvelope.entry)
    (sb : featureAt s.regs .FEAT_SB = true)
    (map : ∀ va, ctWriteScope d.args va → el0WritePA? s va = some (d.pa va)) :
    d.Entry s := by
  refine ⟨x.user.pc.trans start, x.user.sp, x.user.link, x.user.x0,
    ⟨?_, ?_, x.user.ssbs, x.system.feat.1, x.system.feat.2, sb⟩, map⟩
  · rw [x.user.sp]; exact d.args.sp_align
  · rw [x.user.sp]; exact d.args.sp_room

/-- CardFrame covers x19..x29, whereas the grade also includes x30.
The logical scrub applies to resident physical memory only with a byte bridge. -/
structure ReturnFacts (d : Layout) (s t : State) : Prop where
  saved : ∀ i : Fin 31, 19 ≤ i.val → i.val ≤ 29 → t.regs.gpr[i] = s.regs.gpr[i]
  lr : t.regs.gpr[30] = s.regs.gpr[30]
  cleared : ∃ (r : LaunchRecord) (l : LinuxK), CtSignScrubbed r d.args s (l,t) ∧
    ∀ va, (inRange (d.args.sp0 - 4128#64) 4096 va ∨ inRange (d.args.sp0 - 16#64) 8 va) →
      r.os.space.content l (userSide t) va = t.mem.get? (d.pa va)

theorem return_of_sign {d : Layout} {L : CtKernelLayout} {es : EcdsaSpec}
    {r : LaunchRecord} {nc : NonceCalleeContract (LinuxK × State) OSWitness.Deploy.MemLink.CycleObs (ctSignFrame r L d.args)}
    {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    {k l : LinuxK} {s t : State}
    (post : CtSignPost r L d.args es nc ctx sk msg nd k s l t)
    (lr : t.regs.gpr[30] = s.regs.gpr[30])
    (mem : ∀ va, (inRange (d.args.sp0 - 4128#64) 4096 va ∨ inRange (d.args.sp0 - 16#64) 8 va) →
      r.os.space.content l (userSide t) va = t.mem.get? (d.pa va)) :
    ReturnFacts d s t := by
  obtain ⟨_, _, _, _, _, contract, _, frame⟩ := post
  exact ⟨fun i lo hi => frame.1.1 i lo hi, lr, r, l, contract.2.1, mem⟩

theorem ReturnFacts.toPost {d : Layout} {s t : State} (h : ReturnFacts d s t)
    (ret : ReturnFrom s t) : EnvelopePost d.scrub 0 1 1 0 s t := by
  obtain ⟨r, l, clear, mem⟩ := h.cleared
  refine ⟨clear.ditRestored, clear.ssbsRestored, agree_calleeSavedLocs_of_eq ?_ ret.2.symm,
    fun i lo hi => clear.regsScrub i ⟨lo,hi⟩, clear.nzcvScrub, ?_⟩
  · intro i hi
    by_cases lt : i.val ≤ 29
    · exact (h.saved i hi lt).symm
    · have eq : i = 30 := by omega
      subst i; exact h.lr.symm
  · intro pa hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact (mem (d.stackVA i) (.inl ⟨i,hi,rfl⟩)).symm.trans (clear.stackScrub i hi)
    · exact (mem _ (.inr ⟨i,hi,rfl⟩)).symm.trans (clear.ditSlotScrub i hi)

/-- Obligations from the image, the one-run functional proof and CT0.
The grade has its own trace and universal liveness fields. It is not inferred
from value-erased event equality alone. -/
structure Common (d : Layout) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) : Prop where
  entry : ∀ s, inv s → d.Entry s
  paired : ∀ s u n t obs, inv s → inv u → LowEq (SecPolicy.ofLocs pub pubMem) s u →
    RunToReturn cycle d.image s n s t obs → Nonempty (Paired d.base d.frame s u n)
  post : ∀ n s t obs, inv s → RunToReturn cycle d.image s n s t obs →
    ReturnFacts d s t
  writes : ∀ n s t obs, inv s → RunToReturn cycle d.image s n s t obs →
    ∀ pa, writtenPA obs pa → ∃ va, ctWriteScope d.args va ∧ el0WritePA? s va = some pa

/-- V5 additionally requires the grade's direct-address image model.
This interface does not claim that v3 meets ImageBoundV3. -/
structure Evidence (d : Layout) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) : Prop extends Common d pub pubMem inv where
  grade : CT0V5 d.image cycle pub pubMem inv
  image : ImageBoundV3 d.image pubMem inv cycle

variable {d : Layout} {pub : List Loc} {pubMem : Nat → Prop} {inv : State → Prop}

theorem Evidence.exitEq (e : Evidence d pub pubMem inv)
    {n m : Nat} {s u t v : State} {o z : TraceObs}
    (hs : inv s) (hu : inv u) (low : LowEq (SecPolicy.ofLocs pub pubMem) s u)
    (a : RunToReturn cycle d.image s n s t o) (b : RunToReturn cycle d.image u m u v z) :
    t.regs.gpr[0] = v.regs.gpr[0] ∧ ∀ pa, d.frame pa → t.mem.get? pa = v.mem.get? pa := by
  obtain ⟨eq, _⟩ := e.grade.1.2.2.2.1 n m s u t v o z hs hu low a b
  subst m
  obtain ⟨h⟩ := e.paired s u n t o hs hu low a
  exact h.agreement (run_of_return a).1 (run_of_return b).1

theorem kernelCT2 (e : Evidence d pub pubMem inv) :
    CT2_R4_V5 d.image cycle pub pubMem inv d.policy d.regions := by
  refine ct2_r4_v5_of_envelope (fns := d.listings)
    (scrubbed := fun _ => d.scrub) (pubWritten := fun _ => d.frame)
    e.grade e.image d.bounded d.classified rfl (outputResiduePolicy_pubArgs_ok 0 65)
    (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl)
    (fun n s t obs hs a => (e.post n s t obs hs a).toPost (run_of_return a).2)
    (fun _ _ _ _ _ _ _ _ hs hu l a b => (e.exitEq hs hu l a b).1) ?_
    (fun _ _ _ _ _ _ _ _ hs hu l a b => (e.exitEq hs hu l a b).2)
  intro n s t obs hs run pa hw no
  obtain ⟨va, scope, trans⟩ := e.writes n s t obs hs run pa hw
  exact d.writes scope (Option.some.inj (((e.entry s hs).map va scope).symm.trans trans)) no

/-- The remaining evidence cannot be filled by an empty invariant, a
zero-cycle identity or a vacuous pair. Extract a pair differing on a secret,
a genuine return on each side, and the invoked envelope certificate. -/
theorem Evidence.witness (e : Evidence d pub pubMem inv) :
    ∃ s u n t v o z, d.Entry s ∧ d.Entry u ∧
      LowEq (SecPolicy.ofLocs pub pubMem) s u ∧
      ((∃ pa, ¬ pubMem pa ∧ s.mem.get? pa ≠ u.mem.get? pa) ∨
       (∃ l : Loc, l ∉ pub ∧ l.copy s.regs u.regs ≠ u.regs)) ∧
      RunToReturn cycle d.image s n s t o ∧ RunToReturn cycle d.image u n u v z ∧
      806 ≤ n ∧ Nonempty (Paired d.base d.frame s u n) := by
  obtain ⟨s, u, hs, hu, low, diff⟩ := e.grade.1.1.1.2.2.2.1
  obtain ⟨n, t, o, a⟩ := e.grade.2 s hs
  obtain ⟨m, v, z, b⟩ := e.grade.2 u hu
  obtain ⟨eq, _⟩ := e.grade.1.2.2.2.1 n m s u t v o z hs hu low a b
  subst m
  obtain ⟨h⟩ := e.paired s u n t o hs hu low a
  exact ⟨s, u, n, t, v, o, z, e.entry s hs, e.entry u hu, low, diff, a, b,
    h.count ▸ Nat.le_add_right 806 h.inner.lock.steps, ⟨h⟩⟩

/-! ## Translated deployments

ImageBoundV3 reads memory at PC.toNat. It is **not** the binding for v3:
an instruction PC and its physical fetch address differ. Keep virtual lookup
and physical bytes separate and use the existing R4 Spec lift. Require an
actual return through RET, progress and distinct-secret entries explicitly. -/

open Sail Sail.ConcurrencyInterfaceV1

def Fetched (d : Layout) (s : State) (slot : Grades.CycleObs) : Prop :=
  ∃ w pa, lookupWord d.image slot.1 = some w ∧
    Translate.el0FetchPA? s slot.1 = some pa ∧ readWord32 s.mem pa = some w ∧
    ∃ sz va tag, Event.memRead pa sz va (.AK_ifetch ()) tag ∈ slot.2

structure Translated (d : Layout) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) : Prop extends Common d pub pubMem inv where
  ct0 : CT0Return cycle pub pubMem inv d.args.ret
  distinct : ∃ s u, inv s ∧ inv u ∧ LowEq (SecPolicy.ofLocs pub pubMem) s u ∧
    ∃ pa, ¬ pubMem pa ∧ s.mem.get? pa ≠ u.mem.get? pa
  live : ∀ s, inv s → ∃ n t obs, RunToHalt cycle (ReturnTo d.args.ret) n s t obs
  returned : ∀ n s t obs, inv s → RunToHalt cycle (ReturnTo d.args.ret) n s t obs →
    RunToReturn cycle d.image s n s t obs
  fetch : ∀ n s t obs, inv s → RunToHalt cycle (ReturnTo d.args.ret) n s t obs →
    ∀ slot ∈ obs, Fetched d s slot

theorem Translated.exitEq (e : Translated d pub pubMem inv)
    {n m : Nat} {s u t v : State} {o z : TraceObs}
    (hs : inv s) (hu : inv u) (low : LowEq (SecPolicy.ofLocs pub pubMem) s u)
    (a : RunToHalt cycle (ReturnTo d.args.ret) n s t o)
    (b : RunToHalt cycle (ReturnTo d.args.ret) m u v z) :
    t.regs.gpr[0] = v.regs.gpr[0] ∧ ∀ pa, d.frame pa → t.mem.get? pa = v.mem.get? pa := by
  obtain ⟨eq, _⟩ := e.ct0.2.1 n m s u t v o z hs hu low a b
  subst m
  have ra := e.returned n s t o hs a
  have rb := e.returned n u v z hu b
  obtain ⟨h⟩ := e.paired s u n t o hs hu low ra
  exact h.agreement (run_of_return ra).1 (run_of_return rb).1

theorem kernelCT2Translated (e : Translated d pub pubMem inv) :
    CT2_R4_Spec d.image cycle pub pubMem inv d.args.ret d.policy ∧
    ResiduePolicy.WellFormedV2 d.policy d.regions ∧
    (∀ s, inv s → ∃ n t obs, RunToReturn cycle d.image s n s t obs ∧
      runNoSveSmeV2 d.image obs ∧ ∀ slot ∈ obs, Fetched d s slot) := by
  have obsImg : ∀ n s t obs, inv s → RunToHalt cycle (ReturnTo d.args.ret) n s t obs →
      ∀ slot ∈ obs, ∃ w, lookupWord d.image slot.1 = some w := by
    intro n s t obs hs run slot h
    obtain ⟨w, _, hw, _⟩ := e.fetch n s t obs hs run slot h
    exact ⟨w, hw⟩
  refine ⟨?_, d.bounded, ?_⟩
  · refine ct2_r4_spec_of_envelope (fns := d.listings)
      (scrubbed := fun _ => d.scrub) (pubWritten := fun _ => d.frame)
      (nF := 0) (zF := 1) (cF := 1) (vF := 0)
      e.ct0 d.classified rfl (outputResiduePolicy_pubArgs_ok 0 65)
      (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl) ?_
      (fun _ _ _ _ _ _ _ _ hs hu l a b => (e.exitEq hs hu l a b).1) ?_
      (fun _ _ _ _ _ _ _ _ hs hu l a b => (e.exitEq hs hu l a b).2) obsImg
    · intro n s t obs hs run
      have r := e.returned n s t obs hs run
      exact (e.post n s t obs hs r).toPost (run_of_return r).2
    · intro n s t obs hs run pa hw no
      obtain ⟨va, scope, trans⟩ := e.writes n s t obs hs (e.returned n s t obs hs run) pa hw
      exact d.writes scope (Option.some.inj (((e.entry s hs).map va scope).symm.trans trans)) no
  · intro s hs
    obtain ⟨n, t, obs, run⟩ := e.live s hs
    exact ⟨n, t, obs, e.returned n s t obs hs run,
      d.classified.runNoSveSmeV2_of_obs (obsImg n s t obs hs run), e.fetch n s t obs hs run⟩

theorem Translated.witness (e : Translated d pub pubMem inv) :
    ∃ s u n t v o, d.Entry s ∧ d.Entry u ∧
      LowEq (SecPolicy.ofLocs pub pubMem) s u ∧
      (∃ pa, ¬ pubMem pa ∧ s.mem.get? pa ≠ u.mem.get? pa) ∧
      RunToReturn cycle d.image s n s t o ∧ RunToReturn cycle d.image u n u v o ∧
      806 ≤ n ∧ Nonempty (Paired d.base d.frame s u n) := by
  obtain ⟨s, u, hs, hu, low, diff⟩ := e.distinct
  obtain ⟨n, t, o, a⟩ := e.live s hs
  obtain ⟨m, v, z, b⟩ := e.live u hu
  obtain ⟨eq, same, _⟩ := e.ct0.2.1 n m s u t v o z hs hu low a b
  subst m; subst z
  have ra := e.returned n s t o hs a
  obtain ⟨h⟩ := e.paired s u n t o hs hu low ra
  exact ⟨s, u, n, t, v, o, e.entry s hs, e.entry u hu, low, diff, ra,
    e.returned n u v o hu b, h.count ▸ Nat.le_add_right 806 h.inner.lock.steps, ⟨h⟩⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT2
end
