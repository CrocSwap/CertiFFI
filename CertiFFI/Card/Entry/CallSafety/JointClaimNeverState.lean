/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Interrupt.ReadFrame
import CertiFFI.Card.Walk.DirectReady
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import IsaWitness.Release.Export.UserWriteBacked
/-! # Some state shows what an answer asks for (first half of `JointClaimNever`)
`state_can`: at a call or a jump at the end there is a state behind the return that shows any memory the function may write (`Writable`) and any registers with the saved ones kept (`PreservesHigh`).
Only changes at addresses without a tag matter. That one byte may be written keeps it apart from other addresses and from the translation tables.
NOT SAID HERE: that a run of some code comes to this state. It is a STATE that fits, not a run. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
open IsaWitness.Release.Export IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.Release.Export.KitMem (Untagged)
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
variable {s v t : State} {E : Env} {e : Entry} {how : How} {target q b : BitVec 64} {room n : Nat}

theorem Owed.image (h : Owed E s e how target room v) :
    ∃ w, E.code target w ∧ Walk.Ready v target w ∧ Small v ∧ ReadDescDisjoint (seeReset v) ∧
      ∀ p u, E.code p u → FetchAt v p u := by
  have a := h.there
  cases e with
  | at_ =>
    obtain ⟨_, w, hw, cur⟩ := a
    exact ⟨w, hw, cur.ready, cur.small, cur.sep, cur.image⟩
  | behind | behindVar =>
    cases hj : how.jump <;> rw [hj] at a <;> exact a.2.2

theorem Owed.grant_backed (h : Owed E s e how target room v)
    (grant : Access.WriteGrant E v b n) (mem : bytes b n q) :
    ∃ pa, el0ReadPA? (seeReset v) q = some pa ∧ OkWritePage (seeReset v) pa ∧
      BackedRam (seeReset v) pa ∧ (memory v q).isSome := by
  obtain ⟨_, _, ready, _, sep, _⟩ := h.image
  obtain ⟨_, _, _, st⟩ := ready.start
  obtain ⟨i, hi, rfl⟩ := mem
  have wr := (grant.byte i hi).wr 0 (by decide)
  simp only [BitVec.add_zero] at wr
  obtain ⟨pa, rd, wp, ram⟩ := UserWriteBacked.backed_of_write st.H.hdataBacked wr
  refine ⟨pa, rd, wp, ram, ?_⟩
  rw [memory, IsaWitness.Release.Instruction.Atomic.el0ReadByte_of_pa sep rd ram.2]
  exact ram.1

open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed tagEq_iff_of_lt)
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

/-- Only changed, untagged bytes need witnesses. No finiteness or disjointness is needed. -/
def Writable (E : Env) (v : State) (W : Bytes) : Prop :=
  ∀ q, Untagged q → W q ≠ memory v q →
    (W q).isSome ∧ ∃ b n, Access.WriteGrant E v b n ∧ bytes b n q

namespace ReturnState
variable {W : Bytes} {pa : Nat}
abbrev Ram := Std.ExtHashMap Nat (BitVec 8)

def Hits (v : State) (W : Bytes) (pa : Nat) (q : BitVec 64) : Prop :=
  Untagged q ∧ W q ≠ memory v q ∧ el0ReadPA? (seeReset v) q = some pa

theorem single (h : Writable E v W) (hit : Hits v W pa q) :
    StoreAccess v q 1 ∧ TagClosed E.writes q := by
  obtain ⟨_, b, n, g, i, hi, rfl⟩ := h _ hit.1 hit.2.1
  exact ⟨g.byte i hi, g.inW _ ⟨i, hi, rfl⟩⟩

theorem unique (h : Writable E v W) (hit : Hits v W pa q)
    {x : BitVec 64} (lo : Untagged x) (rd : el0ReadPA? (seeReset v) x = some pa) : x = q := by
  have a := (single h hit).1.alias.1 x lo.low 0 (by decide) pa
  simp only [BitVec.add_zero] at a
  obtain ⟨j, hj, tag⟩ := a hit.2.2 rd
  have : j = 0 := by omega
  subst j
  simp only [BitVec.add_zero] at tag
  have l := hit.1
  unfold Untagged at lo l
  exact (tagEq_iff_of_lt (by omega) (by omega)).mp tag

def replacement (v : State) (W : Bytes) (a : Nat) (old : BitVec 8) : BitVec 8 := by
  classical
  exact if h : ∃ q, Hits v W a q then (W h.choose).getD old else old

def paint (v : State) (W : Bytes) : Ram := v.mem.map (replacement v W)

theorem lookup (v : State) (W : Bytes) (a : Nat) :
    (paint v W).get? a = ((seeReset v).mem.get? a).map (replacement v W a) := by
  simp only [paint, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_map]
  rfl

theorem changed (diff : (paint v W).get? pa ≠ (seeReset v).mem.get? pa) :
    ∃ q, Hits v W pa q := by
  classical
  refine Classical.byContradiction fun no => ?_
  apply diff
  rw [lookup]
  cases (seeReset v).mem.get? pa <;> simp [replacement, no]

theorem desc (h : Writable E v W) {c : Translate.Cfg} {y : BitVec 64} {a : Translate.Access}
    (cfg : cfgAt (seeReset v) y = some c) {d : Nat}
    (hd : d ∈ (translate c (memOf (seeReset v)) a y).reads) {i : Nat} (hi : i < 8) :
    (paint v W).get? (d + i) = (seeReset v).mem.get? (d + i) := by
  refine Classical.byContradiction fun diff => ?_
  obtain ⟨x, hit⟩ := changed diff
  have dis := (single h hit).1.alias.2.1 0 (by decide) (d + i)
  simp only [BitVec.add_zero] at dis
  exact dis hit.2.2 y c a cfg d hd (by omega)

theorem localized (h : Writable E v W) {u : State} (m : u.mem = paint v W)
    {c : Translate.Cfg} {y : BitVec 64} (cfg : cfgAt (seeReset v) y = some c) (a : Translate.Access) :
    AgreeOn (translate c (memOf (seeReset v)) a y).reads (memOf (seeReset v)) (memOf u) := by
  intro d hd i hi
  have eq := desc h cfg hd hi
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?] at eq
  simp only [memOf, m, Std.ExtHashMap.getD_eq_getD_getElem?, eq]

theorem hop (o : Owed E s e how target room v) (h : Writable E v W) {u : State}
    (m : u.mem = paint v W) (tags : u.tags = (seeReset v).tags)
    (cfg : ∀ q, cfgAt u q = cfgAt (seeReset v) q) : Step.Hop (seeReset v) u := by
  refine ⟨⟨tags, ?_, ?_, ?_⟩, cfg⟩
  · intro a diff
    rw [m] at diff
    obtain ⟨x, hit⟩ := changed diff
    obtain ⟨_, _, _, g, hx⟩ := h _ hit.1 hit.2.1
    obtain ⟨p, rd, wp, _⟩ := o.grant_backed g hx
    have : p = a := Option.some.inj (rd.symm.trans hit.2.2)
    exact .inl (this ▸ wp)
  · intro y c a hc d hd
    rw [readDesc_congr c.ee (localized h m hc a d hd)]
    exact ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩
  · intro a old
    rw [m, lookup]
    simpa only [Option.isSome_map] using old

theorem pa_kept (h : Writable E v W) {u : State} (m : u.mem = paint v W)
    (cfg : ∀ q, cfgAt u q = cfgAt (seeReset v) q) (x : BitVec 64) :
    el0ReadPA? u x = el0ReadPA? (seeReset v) x := by
  have tr (c : Translate.Cfg) (hc : cfgAt (seeReset v) x = some c) :=
    IsaWitness.Std.Translate.readSetLocal _ _ _ _ _ (localized h m hc ⟨false,true,false,true⟩)
  simp only [el0ReadPA?, cfg, Option.bind_eq_bind]
  apply Option.bind_congr
  intro c hc
  rw [tr c hc]

theorem view (o : Owed E s e how target room v) (h : Writable E v W)
    (m : (seeReset t).mem = paint v W) (hp : Step.Hop (seeReset v) (seeReset t))
    (lo : Untagged q) : memory t q = W q := by
  obtain ⟨_, _, _, _, sep, _⟩ := o.image
  have raw {u : State} (sep : ReadDescDisjoint u) :=
    Interrupt.rawRead (s := u) (fun x p _ rd c cfg d hd => sep x x c p cfg rd d hd) lo.low
  by_cases eq : W q = memory v q
  · rw [eq, memory, memory]
    refine (raw (hp.rdd sep)).trans (Eq.trans ?_ (raw sep).symm)
    rw [pa_kept h m hp.2, m]
    cases rd : el0ReadPA? (seeReset v) q with
    | none => rfl
    | some p =>
      have same : (paint v W).get? p = (seeReset v).mem.get? p := by
        refine Classical.byContradiction fun diff => ?_
        obtain ⟨x, hit⟩ := changed diff
        obtain rfl := unique h hit lo rd
        exact hit.2.1 eq
      simp only [Option.bind_some, same]
  · obtain ⟨tot, _, _, g, mem⟩ := h q lo eq
    obtain ⟨p, rd, _, ram, _⟩ := o.grant_backed g mem
    have ex : ∃ x, Hits v W p x := ⟨q, lo, eq, rd⟩
    have uq := unique h ex.choose_spec lo rd
    rw [memory, IsaWitness.Release.Instruction.Atomic.el0ReadByte_of_pa (hp.rdd sep)
      ((pa_kept h m hp.2 q).trans rd) ram.2, m, lookup]
    obtain ⟨old, hOld⟩ := Option.isSome_iff_exists.mp ram.1
    obtain ⟨new, hNew⟩ := Option.isSome_iff_exists.mp tot
    simp only [hOld, Option.map_some, replacement, dite_eq_left ex, ← uq, hNew]
    rfl
end ReturnState

namespace ReturnState
open CycleKeepsUser S3RebuildCfg
open IsaWitness.Std.UserView
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate SveV1Closed.step_S3ExecChain
  SveV1Closed.step_S3MemHelpers SveV1Closed.modelFacts_Model_LocFrame_Restore
  SveV1Closed.arch_ArchFacts_Debug_Off_Pmu

abbrev Gprs := Vector (BitVec 64) 31
abbrev Zregs := Vector (BitVec 2048) 32

def finish (v : State) (m : Ram) (g : Gprs) (z : Zregs) : State :=
  { v with
    mem := m
    regs := { v.regs with
      gpr := g
      _Z := z
      _PC := v.regs.gpr[30]
      PSTATE := { v.regs.PSTATE with BTYPE := 0 } } }

variable {m : Ram} {g : Gprs} {z : Zregs}

def unchanged : Loc → Bool
  | .bBitVec_2 _ | .bBool _ | .bInt _ | .bBitVec_32 _ | .bBitVec_64 _ | .bBitVec_128 _
  | .field .TSTATE | .field .FeatureImpl | .field .VariantImplemented
  | .field .__emulator_termination_opcode
  | .pstate .EL | .pstate .nRW | .pstate .SS | .pstate .IL => true
  | _ => false

theorem agree {ls : List Loc} (ok : ls.all unchanged = true) :
    Agree ls v.regs (finish v m g z).regs := by
  intro l hl
  have yes := List.all_eq_true.mp ok l hl
  refine Eq.trans ?_ (LocAlg.copy_self l (finish v m g z).regs)
  unfold unchanged at yes
  split at yes <;> first | rfl | contradiction

theorem keys : Pac.SameKey v (finish v m g z) :=
  ⟨agree (v := seeReset v) (m := m) (g := g) (z := z) (ls := rebuildLocs) (by decide),
   agree (v := seeReset v) (m := m) (g := g) (z := z) (ls := Pac.kernelLocs) (by decide)⟩

theorem simd (a : Simd.Enabled v) : Simd.Enabled (finish v m g z) :=
  ⟨a.el1, a.el2, a.tfp, a.el3, a.full⟩

/-- Reconstruct the debug answers from the control registers, as in Card/Entry/Transfer. -/
theorem off (a : Debug.Off v) (ctx : Debug.UserCtx (finish v m g z))
    (ns : NonSecureCycle (finish v m g z).regs) (km : KernelMaintainedCfg (finish v m g z).regs) :
    Debug.Off (finish v m g z) := by
  obtain ⟨w, hw, hd, ht, hs⟩ := a.noHalt.edscr
  have e := answers_unique hw (IsaWitness.Std.Debug.edscr_answers v)
  have d := answers_unique a.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers v)
  refine ⟨a.mdscr, ⟨⟨_, IsaWitness.Std.Debug.edscr_answers _, ?_, ?_, ?_⟩,
    ?_, a.noHalt.edecr⟩, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs ctx ns km,
    a.speIdle, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs ctx ns km⟩
  · rw [e] at hd; exact hd
  · rw [e] at ht; exact ht
  · rw [e] at hs; exact hs
  · have k := IsaWitness.Std.Debug.edeccr_answers (finish v m g z)
    rw [show Sail.BitVec.slice (ArmFull.Register.OSECCR_EL1.get (finish v m g z).regs) 0 32 = 0#32 from d.symm] at k
    exact k

theorem kept (a : CycleReadyKept v) (ns : NonSecureCycle v.regs) : CycleReadyKept (finish v m g z) := by
  let u := finish v m g z
  have mid : Agree midLocs v.regs u.regs := agree (by decide)
  have r := a.ready
  have census : CensusReady u.regs := census_of_agree (agree (by decide)) r.census
  have km : KernelMaintainedCfg u.regs := kmc_of_agree mid rfl r.cfg.software census.encoding.mairEncodings
  have ctx : Debug.UserCtx u :=
    ⟨r.el0, r.aarch64, r.noAArch32Above, secEnc_of_agree mid r.securityEncoding, r.aa64el0, census.pmuCounters⟩
  have dbg := off r.cfg.debugOff ctx (nonSecure_of_agree mid ns) km
  refine ⟨⟨r.el0, r.aarch64, r.aa64el0, r.noAArch32Above, r.implementationParameters,
    ctx.securityEncoding, census, r.seeClean, r.noTx, ⟨km, dbg, r.cfg.catchQuiet,
    ⟨r.cfg.cycleReady.emulatorOff, r.cfg.cycleReady.edesrZero⟩⟩⟩, ?_, a.emuOff⟩
  obtain ⟨a1,a2,a3,a4,a5⟩ := a.scope
  exact ⟨a1,a2,a3,a4,a5⟩

open FormInventory (fullInventory)
open S3Rebuild (Start NextWordFacts)
open S3RebuildMem (littleEndian_of_agree dataBacked_of_taken)
open CycleKeepsUserOk (userP)
open CodeFetchView (codeWord)
open IsaWitness.Std.Cycle.InstrFrame (cfgLocs)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
variable {w : BitVec 32} {c : Translate.Cfg} {acc : ArmFull.AccessDescriptor} {sf : State}

theorem readyAt {p : BitVec 64} {word : BitVec 32}
    (B : Start Rat fullInventory v c acc w sf)
    (ag : Agree rebuildLocs (seeReset v).regs (seeReset t).regs)
    (hk : CycleReadyKept (seeReset t)) (hu : userP (seeReset t))
    (nr : BttNotReset (seeReset t).regs)
    (hp : Step.Hop (seeReset v) (seeReset t))
    (quiet : QuietPend t.regs) (next : ArmFull.Register.BTypeNext.get (seeReset t).regs = 0#2)
    (small : Small v) (half : p.getLsbD 55 = v.regs._PC.getLsbD 55)
    (pc : t.regs._PC = p) (ft : FetchAt t p word) : Walk.Ready t p word ∧ Small t := by
  have hin : InScope (seeReset v) (seeReset v).regs._PC acc c := by cases B.H.tr <;> assumption
  have cfg := hin.cfg
  have pt : (seeReset t).regs._PC = p := pc
  have cfg' : cfgAt (seeReset t) (seeReset t).regs._PC = some c := by
    rw [hp.2, pt]
    exact (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.cfgAt_sameHalf
      (seeReset v) p (seeReset v).regs._PC half).trans cfg
  obtain ⟨img, hi, eq⟩ := ft.image
  have code := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at code
  have back := hi.backed (k := 0) (by decide)
  simp only [BitVec.add_zero] at back
  have ce : CycleExecReady (seeReset t) :=
    ⟨⟨hk.ready.cfg.debugOff,
      ⟨hk.ready.el0, hk.ready.aarch64, hk.ready.noAArch32Above, hk.ready.securityEncoding,
       hk.ready.aa64el0, hk.ready.census.pmuCounters⟩,
      hk.ready.cfg.cycleReady, nr⟩, (cfgCarry_of_agree ag (cfgCarry_of_hyp B.H)).nonSecure⟩
  obtain ⟨a, ha, scope⟩ := SvebM1b.fetchScopeAt ce cfg' (by rw [pt] at cfg' ⊢; exact back c cfg')
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls, ld, imp, esb, ok, retry, _, _⟩ := st
  have N : NextWordFacts fullInventory (seeReset t) (img 0) (img 1) (img 2) (img 3) :=
    ⟨⟨c, a, ha, scope, small c cfg⟩, by rw [pt]; exact ft.aligned, by rw [pt]; exact code,
      cls, ld, imp, esb, ok, retry⟩
  refine ⟨⟨pc, hk.ready.el0, quiet, next, ft.aligned, ⟨_, _, _, _, eq, code⟩,
    fun j hj => hi.backed hj, ?_⟩, ?_⟩
  · -- A start again from the new word and one memory hop; the premises follow Card/Walk/DirectReady.
    -- This step is about Arm alone. It stays here until `start_of_entry`, which it uses, moves to IsaWitness.
    rw [← eq]
    show ∃ c' a' f', Start Rat fullInventory t c' a' (codeWord (img 0) (img 1) (img 2) (img 3)) f'
    have endian := littleEndian_of_agree ag
      ⟨B.H.ready.el0, B.H.ready.aarch64, B.H.ready.noAArch32Above, B.H.ready.aa64el0⟩
      ⟨hk.ready.el0, hk.ready.aarch64, hk.ready.noAArch32Above, hk.ready.aa64el0⟩
      B.H.hdataBacked.littleEndian
    have db := dataBacked_of_taken B.H.hdataBacked hp.2 hp.1 endian
    have hc := cfgCarry_of_agree ag (cfgCarry_of_hyp B.H)
    have mc : Mem.Store.MemPremises (seeReset t) :=
      ⟨hc.lse2, hc.noMTE2, noAlignCheck_of_agree ag B.H.ready.el0 B.H.ready.noAArch32Above
        ⟨0, B.H.hdataBacked.cfg 0⟩ B.H.memCfg.noAlignCheck⟩
    have feat := InstrFrame.featureAt_of_agree ag (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
    exact CertiFFI.Card.Rules.Release.Export.S3RebuildStart.start_of_entry
      ⟨hk.ready.aa64el0, hk.ready.noAArch32Above, hk.ready.implementationParameters,
        hk.ready.securityEncoding, hk.ready.census, hc.intCfg, hc.nonSecure, hc.gcsEnRes0,
        hc.ls64Dep, hc.noMteStoreOnly, hc.mte4PAuth2, ⟨hc.esm, hc.pien⟩⟩
      ⟨hk.ready.cfg.software, hk.ready.cfg.debugOff, hk.ready.cfg.catchQuiet,
        hk.ready.cfg.cycleReady, hc.syncCfg, mc, hc.pmuUserOff,
        (pstate_SS_of_agree ag).symm.trans B.H.noStep, db⟩
      ⟨hk.ready.el0, hk.ready.aarch64, hk.ready.seeClean, hk.ready.noTx, nr,
        (pstate_IL_of_agree ag).symm.trans B.H.hnoIllegal⟩
      hk.scope hk.emuOff hu N (fun h => B.H.ls64Out (by rw [feat]; exact h)) B.H.invCanon
  · intro d hd
    rw [pt] at cfg'
    rw [pc, cfg'] at hd
    cases hd
    exact small c cfg

variable {W : Bytes}

theorem codeKept (safe : E.Safe) (h : Writable E v W)
    (hp : Step.Hop (seeReset v) (seeReset t)) (mem : ∀ x, Untagged x → memory t x = W x)
    (img : ∀ p u, E.code p u → FetchAt v p u) : ∀ p u, E.code p u → FetchAt t p u := by
  intro p u hu
  obtain ⟨al, st, data, old, eq⟩ := img p u hu
  have walk : Walks (seeReset v) (seeReset t) := .snoc (.refl _) hp
  refine ⟨al, st, data, Step.CodeImg.keepK walk.keeps ?_ old, eq⟩
  intro i hi
  have low : Untagged (p + BitVec.ofNat 64 i) := by
    have := safe.low p u hu
    unfold Untagged
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine (mem _ low).trans ?_
  refine Classical.byContradiction fun diff => ?_
  obtain ⟨_, _, _, g, j, hj, he⟩ := h _ low diff
  apply safe.clear p u hu i hi
  apply g.inW
  exact ⟨j, hj, by rw [he]; rfl⟩

theorem cursorAt (safe : E.Safe) (o : Owed E s e how target room v)
    (hp : Step.Hop (seeReset v) (seeReset (finish v m g z)))
    (img : ∀ p u, E.code p u → FetchAt (finish v m g z) p u)
    (known : ∃ u, E.code v.regs.gpr[30] u) : At E v.regs.gpr[30] (finish v m g z) := by
  obtain ⟨_, entry, r, sm, sep, _⟩ := o.image
  obtain ⟨_, _, _, B⟩ := r.start
  obtain ⟨u, hu⟩ := known
  have half : v.regs.gpr[30].getLsbD 55 = v.regs._PC.getLsbD 55 := by
    rw [r.atPC]
    have l := safe.low _ _ entry
    have k := safe.low _ _ hu
    have a : Untagged target := by unfold Untagged; omega
    have b' : Untagged v.regs.gpr[30] := by unfold Untagged; omega
    rw [a.low, b'.low]
  have hk : CycleReadyKept (seeReset (finish v m g z)) :=
    kept (m := m) (g := g) (z := z) B.hK B.H.nonSecure
  obtain ⟨ready, small⟩ := readyAt B keys.1 hk B.hP B.H.hnoReset hp r.quiet r.next sm half rfl (img _ _ hu)
  exact ⟨rfl, u, hu, ready, small, .inl rfl, hp.rdd sep, img⟩

theorem home (o : Owed E s e how target room v) (back : how ≠ .last) :
    ∃ u, E.code v.regs.gpr[30] u := by
  cases how with
  | last => exact False.elim (back rfl)
  | call | inner => exact o.home

def vectors (v : State) (d : Option (BitVec 64)) : Zregs :=
  match d with
  | none => v.regs._Z
  | some x => v.regs._Z.set 0 (x.setWidth 2048)

variable {d : Option (BitVec 64)}

theorem floats : Library.LowFloats v (finish v m g (vectors v d)) := by
  intro i hi _
  cases d with
  | none => rfl
  | some x =>
    have hz : (finish v m g (vectors v (some x))).regs._Z = v.regs._Z.set 0 (x.setWidth 2048) := rfl
    rw [hz]
    have h : (v.regs._Z.set 0 (x.setWidth 2048))[i.val] = v.regs._Z[i.val] := by rw [Vector.getElem_set_ne]; omega
    exact congrArg (BitVec.extractLsb' 0 64) h

theorem result : lane (finish v m g (vectors v d)) 0 64 = d.getD (lane v 0 64) := by
  cases d with
  | none => rfl
  | some x =>
    have hz : (finish v m g (vectors v (some x))).regs._Z = v.regs._Z.set 0 (x.setWidth 2048) := rfl
    simp only [lane, hz, dite_eq_left (by decide : 0 < 32), Vector.getElem_set_self, Option.getD_some]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 2048 by omega]

end ReturnState

open ReturnState (Gprs)

/-- The caller chooses x0 through x17. The rest of the supplied vector is copied from v. -/
def PreservesHigh (v : State) (g : Gprs) : Prop :=
  ∀ j (_ : j < 31), 18 ≤ j → g[j] = v.regs.gpr[j]

/-- Everything available to the contract proof about this particular return. -/
structure Realizes (E : Env) (how : How) (v t : State) (W : Bytes) (g : Gprs)
    (d : Option (BitVec 64)) : Prop where
  returned : Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t
  mem : ∀ q, Untagged q → memory t q = W q
  regs : t.regs.gpr = g
  saved : PreservesHigh v t.regs.gpr
  sp : t.regs.SP_EL0 = v.regs.SP_EL0
  v0 : lane t 0 64 = d.getD (lane v 0 64)
  fpcr : t.regs.FPCR = v.regs.FPCR
  enabled : Simd.Enabled v → Simd.Enabled t
  thread : ThreadSame v t
  walk : Walks (seeReset v) (seeReset t)
  float : Library.LowFloats v t
  key : Pac.SameKey v t
  kernel : Agree Pac.kernelLocs (seeReset v).regs (seeReset t).regs
  btype : t.regs.PSTATE.BTYPE = 0#2
  atHome : how ≠ .last → At E v.regs.gpr[30] t

open ReturnState in
theorem state_can (safe : E.Safe) (o : Owed E s e how target room v)
    {W : Bytes} (h : Writable E v W) {g : Gprs} (high : PreservesHigh v g)
    (d : Option (BitVec 64)) : ∃ t, Realizes E how v t W g d := by
  let z := vectors v d
  let m := paint v W
  let u := finish v m g z
  have key : Pac.SameKey v u := keys
  have hp : Step.Hop (seeReset v) (seeReset u) :=
    hop o h rfl rfl (S3RebuildCfg.cfgAt_of_agree key.1)
  have mem : ∀ x, Untagged x → memory u x = W x := fun _ l => view o h rfl hp l
  refine ⟨u, ⟨rfl, rfl⟩, mem, rfl, high, rfl, result, rfl, simd, ⟨rfl, fun free => free⟩, .snoc (.refl _) hp,
    floats, key, key.2, rfl, fun back => ?_⟩
  obtain ⟨_, _, _, _, _, img⟩ := o.image
  exact cursorAt safe o hp (codeKept safe h hp mem img) (home o back)

/-- A list consisting of the written areas suffices. The code exclusion follows
    from the grants and E.Safe. Only the untagged part of W is observed. -/
theorem Writable.ofAreas {W : Bytes} (written : List Area)
    (grants : ∀ a ∈ written, Access.WriteGrant E v a.start a.size)
    (outside : ∀ q, Untagged q → (∀ a ∈ written, ¬ bytes a.start a.size q) → W q = memory v q)
    (total : ∀ q, Untagged q → W q = memory v q ∨ (W q).isSome) :
    Writable E v W := by
  intro q lo diff
  refine ⟨(total q lo).resolve_left diff, ?_⟩
  refine Classical.byContradiction fun no => ?_
  exact diff (outside q lo fun a ha hit => no ⟨_, _, grants a ha, hit⟩)
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
