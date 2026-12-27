/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Kernel
public import CertiFFI.Card.Entry.InterruptedTwinStartConditions

/-! A real start with an absent declared page that meets every condition of `AbsentStart`: the signer's comparator,
after Linux has taken the page of its two inputs away. The declared memory is the first instruction and the eight
bytes that it loads. -/

open IsaWitness.Release.Export.KitMem (TagEq)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault.Twin
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (words)
open CertiFFI.Card.Entry.Interrupted CertiFFI.Card.Entry.Interrupted.TwinPlan
open CertiFFI.Card.Entry.Interrupted.TwinKeys
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Release.Export.KitMem (TagEq)
open OSWitness.Machine OSWitness.Standard OSWitness.Linux OSWitness.Contract
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000

/-- The declared memory: the first instruction, and the eight bytes on the page that is gone. -/
def P (v : VA) : Prop :=
  (∃ i < 4, v = compPC + BitVec.ofNat 64 i) ∨ ∃ i < 8, v = comparatorArg1 + 8#64 + BitVec.ofNat 64 i

/-- The code: the first instruction alone. -/
def env : Region.Env where
  code p w := p = compPC ∧ w = words 0
  region p := p = compPC
  writes _ := False
  ret := compPC + 4#64

def codePage : Nat := vpn compPC
/-- What is used of each declared address. All of it looks at the address without its top byte. -/
def Fine (code : Bool) (v : VA) : Prop :=
  untag v < 0x60000000 ∧ far v = true ∧
    (if code then vpn v = codePage ∧ pageClass (vpn v * 4096) = some (false, true)
     else vpn v = 0x20010 ∧ pageClass (vpn v * 4096) = some (true, false))
instance (b : Bool) (v : VA) : Decidable (Fine b v) := by unfold Fine; infer_instance

theorem fineCode : ∀ i : Fin 4, Fine true (compPC + BitVec.ofNat 64 i.val) ∧
    pageClass (ProgramWitness.page (compPC + BitVec.ofNat 64 i.val)) = some (false, true) := by decide +kernel
theorem fineData : ∀ i : Fin 8, Fine false (comparatorArg1 + 8#64 + BitVec.ofNat 64 i.val) ∧
    pageClass (ProgramWitness.page (comparatorArg1 + 8#64 + BitVec.ofNat 64 i.val)) = some (true, false) := by decide +kernel
theorem apart : codePage ≠ 0x20010 := by decide +kernel

theorem Fine.congr {b : Bool} {v u : VA} (e : untag v = untag u) (h : Fine b u) : Fine b v := by
  unfold Fine far vpn physAt at *; rw [e]; exact h

theorem untagEq {v u : VA} (h : TagEq v u) : untag v = untag u := by
  have h := congrArg BitVec.toNat h
  unfold IsaWitness.Release.Export.KitMem.untag at h
  rw [BitVec.toNat_and, BitVec.toNat_and] at h
  have m : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := by decide
  rw [m, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h
  exact h

/-- A declared address, with any top byte, and its plain address. -/
theorem plain {v : VA} (h : TagClosed P v) : ∃ b u, untag v = untag u ∧ Fine b v ∧ P u ∧
    (pageClass (ProgramWitness.page u)).isSome = true := by
  obtain ⟨u, m, e⟩ := h
  have e := untagEq e
  rcases m with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨true, _, e, (fineCode ⟨i, hi⟩).1.congr e, .inl ⟨i, hi, rfl⟩, by rw [(fineCode ⟨i, hi⟩).2]; rfl⟩
  · exact ⟨false, _, e, (fineData ⟨i, hi⟩).1.congr e, .inr ⟨i, hi, rfl⟩, by rw [(fineData ⟨i, hi⟩).2]; rfl⟩

theorem byteC {b : Bool} {v : VA} (h : Fine b v) : userMem sC v = compState.mem.get? (physAt v) := by
  rw [kept h.2.1]
  have lt : untag v < 2^31 := by have := h.1; omega
  cases b
  · exact (views (bt := .comparator) lt h.2.2.2).2.2.2
  · exact (views (bt := .comparator) lt h.2.2.2).2.2.2

theorem byteSome {v : VA} (h : TagClosed P v) : ∃ x, userMem sC v = some x ∧
    ∀ u, TagClosed P u → untag u = untag v → userMem sC u = some x := by
  obtain ⟨b, y, e, f, m, pg⟩ := plain h
  have fy : Fine b y := f.congr e.symm
  have x := compMem pg
  rw [← kept fy.2.1, byteC fy] at x
  have all : ∀ u, TagClosed P u → untag u = untag v → userMem sC u = some (virtualByte y) := by
    intro u hu eu
    obtain ⟨_, _, _, g, _⟩ := plain hu
    rw [byteC g, ← x]; unfold physAt; rw [eu, e]
  exact ⟨_, all v h rfl, all⟩

theorem contentAt (v : VA) (x : BitVec 8) (h : userMem sC v = some x) : CertiFFI.Card.Interrupt.content kernelE sE v = some x := by
  refine (contentE v).trans ?_
  change (userMem sC v <|> kernel.stored v) = _
  rw [h]; rfl

theorem regionOf {b : Bool} {v : VA} (h : Fine b v) :
    space.region kernelE v = some ⟨⟨true, !b, b⟩, .anon⟩ := by
  change region v = _
  have lt := h.1
  have e : untag v = v.toNat ∨ 2 ^ 56 ≤ v.toNat := by unfold untag; omega
  unfold region
  rw [ite_eq_right (by unfold untag at *; omega), ite_eq_right (by unfold untag at *; omega)]
  cases b
  · rw [h.2.2.2]; rfl
  · rw [h.2.2.2]; rfl

theorem cfgE (v : VA) : cfgAt sE v = cfgAt compState v := (cut.cfg v).trans (same.cfg v)

theorem lowOf {v : VA} (lo : v.getLsbD 55 = false) : cfgAt compState v = cfgAt compState 0#64 :=
  cfgAt_sameVARange _ v 0#64 lo

theorem numberOf {c : Cfg} (hc : Low c) {v : VA} (h : untag v < 2^48) : pageNo c v = vpn v := by
  unfold pageNo vpn untag at *
  rw [hc.ia, hc.g4]
  change _ / 4096 = _
  omega

theorem bitLow {b : Bool} {v : VA} (h : Fine b v) : v.getLsbD 55 = false := by
  have := h.1
  unfold untag at this
  simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; omega

theorem footprint {v : VA} (h : P v) : SignerFootprint record v := by
  obtain ⟨e, x, _, _, _, pb, _⟩ := Comparator.Start.ready
  apply x.footprint
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact .inl ⟨i, by omega, rfl⟩
  · exact .inr ⟨i, by omega, .inr (by rw [pb]; rfl)⟩

theorem accessE : EntryY.AccessOK (TagClosed P) kernelE sE := by
  have a := cut.access (k := kernel) (l := kernelE) rfl accessC
  have sub : ∀ v, TagClosed P v → TagClosed (SignerFootprint record) v :=
    fun v ⟨y, m, e⟩ => ⟨y, footprint m, e⟩
  exact {
    read := fun v p h => a.read v p (sub v h)
    fetch := fun v p h => a.fetch v p (sub v h)
    write := fun v p h => a.write v p (sub v h)
    ram := fun v p h => a.ram v p (sub v h)
    aliases := fun v w p h => a.aliases v w p (h.imp (sub v) (sub w))
    tags := fun v w p q h => a.tags v w p q (sub v h)
    tables := a.tables }

theorem entryE : CertiFFI.Card.Entry.Interrupted.Entry P kernelE sE where
  core := by
    obtain ⟨_, _, on, _⟩ := Comparator.Start.ready
    unfold OnCore at on ⊢; rw [sE_regs]; exact on
  chip := chipE
  os := osE
  «run» := runE
  host := host _
  access := accessE

theorem poisedE : Poised sE where
  quiet := by
    rw [regsE]; unfold IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend; decide +kernel
  next := by rw [sE_reset]; rfl
  scope := by
    have scope : IsaWitness.Std.Cycle.Proof.CfgScope (initial .comparator ∅) := by
      unfold IsaWitness.Std.Cycle.Proof.CfgScope; decide +kernel
    rw [sE_reset]
    unfold IsaWitness.Std.Cycle.Proof.CfgScope at scope ⊢
    rw [regsE]; exact scope
  emulator := by rw [sE_reset]; exact ArchWitness.emulator _
  counts := by rw [sE_reset]; exact ArchWitness.user _
  branch := .inl (by rw [regsE]; decide +kernel)

/-- One declared page is not in memory. -/
theorem absent : ∃ v, P v ∧ el0ReadByte? sE v = none :=
  ⟨comparatorArg1 + 8#64, .inr ⟨0, by decide, (BitVec.add_zero _).symm⟩,
    cut.byteGone (by rw [← hole_eq]; exact hole_gone)⟩

theorem Fine.other {b d : Bool} {v u : VA} (f : Fine b v) (g : Fine d u) (e : vpn v = vpn u) : b = d := by
  cases b <;> cases d
  · rfl
  · exact absurd (g.2.2.1.symm.trans (e.symm.trans f.2.2.1)) apart
  · exact absurd (f.2.2.1.symm.trans (e.trans g.2.2.1)) apart
  · rfl

/-- Every condition of `AbsentStart` holds here, so the conditions do not contradict each other. -/
theorem start : ∃ c, CertiFFI.Card.Entry.CallSafety.Claim.AbsentStart env P kernelE c [codePage, 0x20010] sE := by
  obtain ⟨c, cfg, hc, _⟩ := lowConfig (bt := .comparator) (v := 0#64) (by decide)
  have num : ∀ {b v}, Fine b v → pageNo c v = vpn v := fun h => numberOf hc (by have := h.1; omega)
  refine ⟨c, entryE, poisedE, ⟨words 0, pcE, rfl⟩, (cfgE _).trans cfg, ⟨hc.epd, hc.e0pd, 0, by decide, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hc.mair
    change (BitVec.ofNat 8 (field c.mair.toNat 7 0)).toNat >>> 4 ≠ 0
    rw [this]; decide
  · rw [hc.base]
    exact Nat.lt_of_lt_of_le (by decide : _ < 2 ^ 36) (Nat.pow_le_pow_right (by decide) hc.oa.1)
  · intro v h _
    obtain ⟨b, _, _, f, _⟩ := plain h
    refine ⟨?_, ?_⟩
    · rw [num f]
      cases b
      · rw [f.2.2.1]; simp
      · rw [f.2.2.1]; simp
    · rw [hc.ia]; have := f.1; unfold untag at this; omega
  · rw [hc.g4]
    refine Nat.le_trans (by decide : _ ≤ 2 ^ 36) (Nat.pow_le_pow_right (by decide) ?_)
    have := hc.oa.1; omega
  · intro v h _
    obtain ⟨x, e, _⟩ := byteSome h
    rw [contentAt v x e]; rfl
  · intro v u hv hu t
    obtain ⟨x, e, all⟩ := byteSome hv
    rw [contentAt v x e, contentAt u x (all u hu t.symm)]
  · intro v h
    obtain ⟨b, _, _, f, _⟩ := plain h
    exact ⟨_, regionOf f, rfl⟩
  · intro v u a hv hu _ _ e al
    obtain ⟨b, _, _, f, _⟩ := plain hv
    obtain ⟨d, _, _, g, _⟩ := plain hu
    rw [num f, num g] at e
    have same := f.other g e
    subst same
    have rg : space.region kernelE v = space.region kernelE u := (regionOf f).trans (regionOf g).symm
    cases a <;> (obtain ⟨q, hq, ok⟩ := al; exact ⟨q, rg.symm.trans hq, ok⟩)
  · rintro p w' ⟨rfl, rfl⟩
    have fine := fun i (hi : i < 4) => (fineCode ⟨i, hi⟩).1
    refine ⟨by decide +kernel, ?_, ⟨byte0, word0, ?_⟩, fun i hi => ⟨_, regionOf (fine i hi), rfl⟩⟩
    · obtain ⟨a, b, c, d, e, f⟩ := CertiFFI.Programs.Signer.Function.Card.LessThanBit.Words.word0_static
      exact ⟨a, b, c, d, e, f,
        fun _ h => CertiFFI.Programs.Signer.Function.Card.LessThanBit.Words.form_noLs64 (by decide) h,
        fun _ _ h => CertiFFI.Programs.Signer.Function.Card.LessThanBit.Words.formAbove_noLs64 (by decide) h⟩
    · intro i hi
      apply contentAt
      have len : i < CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes.length := by
        rw [CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes_length]; omega
      have b : virtualByte (compPC + BitVec.ofNat 64 i) = byte0 i := by
        refine (comparatorBytes i len).trans ?_
        unfold byte0
        simp [List.getD, List.getElem?_eq_getElem len]
      rw [kept (fine i hi).2.1, compCodeBytes i (by omega), b]

theorem safe : env.Safe where
  region _ _ h := h.1
  miss := by rintro p _ ⟨rfl, _⟩; decide +kernel
  low := by rintro p _ ⟨rfl, _⟩; decide +kernel
  clear := by rintro p _ _ j _ ⟨_, no, _⟩; exact no

theorem inside : CertiFFI.Card.Entry.Interrupted.CodeIn env P := by
  rintro p _ ⟨rfl, _⟩ i hi; exact .inl ⟨i, hi, rfl⟩

/-- So this start has a twin, in which the declared bytes are present. -/
theorem twin (r : Launch) : ∃ t, Region.At env compPC t ∧ CertiFFI.Card.Entry.Interrupted.Twin r P kernelE t sE ∧
    CertiFFI.Card.Entry.CallSafety.Claim.Ready P kernelE sE t := by
  obtain ⟨c, h⟩ := start
  obtain ⟨t, here, same, ready⟩ := h.twin (launch := r) safe inside
  rw [pcE] at here
  exact ⟨t, here, same, ready⟩

/-- The byte that is gone in the real start is there in every such state, with the same content. -/
theorem back {t : State} (h : CertiFFI.Card.Entry.CallSafety.Claim.Ready P kernelE sE t) :
    ∃ v b, P v ∧ el0ReadByte? sE v = none ∧ userMem t v = some b ∧
      CertiFFI.Card.Interrupt.content kernelE sE v = some b := by
  obtain ⟨v, m, gone⟩ := absent
  have lo : v.toNat < 2 ^ 55 := by
    rcases m with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have k : compPC.toNat < 2 ^ 32 := by decide +kernel
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · have k : (comparatorArg1 + 8#64).toNat < 2 ^ 32 := by decide +kernel
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨b, here, same⟩ := (h.untagged m lo).2.1
  exact ⟨v, b, m, gone, here, same⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault.Twin
end
