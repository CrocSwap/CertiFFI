/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import CertiFFI.Card.OS.Standard.V1Witness
import IsaWitness.ModelIface.Arch.Export.CardArch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.GprsScope
import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.LoadStore.BigEndian
import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.LoadStore.Align
import CertiFFI.Card.Rules.Release.Export.SveV1Closed
import CertiFFI.Card.Interrupt.ReadAlias

/-! Cheap card-side memory-cover proofs (D2921) for three of the five D2780 obligations:
1. `pages.disj` (`tablesProtected_of_readDescDisjoint`): derived directly from `ReadDescDisjoint`
   (`D-READDESCDISJ`) with zero new premises, because `Cfg.el0Perms` guarantees `uw → ur` (no
   write-only EL0 pages when `pie = 0`), page-offset shifts preserve `cfgAt`/`walkFrom`/leaf, and
   `addrTop read ≤ addrTop fetch`.
2. `little` (`littleEndian_of_e0e`, `littleEndian_of_vhe_e0e`): derived for all `AccessType`
   (including `AccessType_NV2` when `FEAT_NV2 = false`) from `bigEndPre` + `FEAT_NV2 = false` +
   the 1-bit `SCTLR.E0E = 0` control, with negative control `neg_e0e_bigEndian`.
3. `total` low-half + `e0pd1` upper-half vacuity (`cfgAt_low_eq`, `cfgAt_low_isSome`,
   `cfgAt_total_of_pair`, `upper_e0pd`, `upper_walk_empty`, `upper_alts_fault`): low-half
   `cfgAt` totality follows from a single low-half witness (`cfg0`), and `EL0E0pd1` proves zero
   walk reads and zero `.ok` alternatives for every upper-half VA. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Bridge.Cycle.MemoryCover
open _root_.Sail _root_.Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Export.ArchS3Straddle.instFacts
attribute [local instance] IsaWitness.Export.StepS3Straddle.instFacts
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-! ### 1. `pages.disj` (`tablesProtected`) from `ReadDescDisjoint` (zero new premises) -/

/-- Under v1 stage-1 permissions (`pie = 0`), every EL0-writable leaf is also EL0-readable. -/
theorem el0Perms_read_of_write (c : Cfg) (t : TablePerms) (dn : Nat)
    (hw : (c.el0Perms t dn).w = true) : (c.el0Perms t dn).r = true := by
  unfold Cfg.el0Perms at hw ⊢
  dsimp only at hw ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hw ⊢
  obtain ⟨hap, htab⟩ := hw
  refine ⟨Or.inl hap, ?_⟩
  rw [htab]
  decide

private theorem field_eq_of_div_eq {x y hi lo : Nat} (hlo : 12 ≤ lo)
    (hdiv : x / 4096 = y / 4096) : field x hi lo = field y hi lo := by
  unfold field
  have hx : x >>> lo = (x / 4096) / 2 ^ (lo - 12) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    have hpow : 4096 * 2 ^ (lo - 12) = 2 ^ lo := by
      have : (4096 : Nat) = 2 ^ 12 := by decide
      rw [this, ← Nat.pow_add, Nat.add_sub_cancel' hlo]
    rw [hpow]
  have hy : y >>> lo = (y / 4096) / 2 ^ (lo - 12) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    have hpow : 4096 * 2 ^ (lo - 12) = 2 ^ lo := by
      have : (4096 : Nat) = 2 ^ 12 := by decide
      rw [this, ← Nat.pow_add, Nat.add_sub_cancel' hlo]
    rw [hpow]
  rw [hx, hy, hdiv]

private theorem granuleBits_ge_12 (g : TGx) : 12 ≤ granuleBits g := by
  cases g <;> decide

private theorem bit55_eq_of_div_eq {va vb : BitVec 64} (hdiv : va.toNat / 4096 = vb.toNat / 4096) :
    va.getLsbD 55 = vb.getLsbD 55 := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h55 : (2 ^ 55 : Nat) = 4096 * 2 ^ 43 := by decide
  rw [h55, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]

private theorem pageShift_toNat (va : BitVec 64) {off : Nat} (hoff : off < 4096) :
    (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)).toNat = va.toNat / 4096 * 4096 + off := by
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hva := va.isLt
  omega

private theorem pageShift_div (va : BitVec 64) {off : Nat} (hoff : off < 4096) :
    (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)).toNat / 4096 = va.toNat / 4096 := by
  rw [pageShift_toNat va hoff]
  omega

private theorem descAddr_eq_of_div (c : Cfg) (level base : Nat) {va vb : BitVec 64}
    (hdiv : va.toNat / 4096 = vb.toNat / 4096) :
    c.descAddr level base va = c.descAddr level base vb := by
  unfold Cfg.descAddr
  dsimp only
  have hlsb : 12 ≤ (3 - level) * stride c.tgx + granuleBits c.tgx := by
    have := granuleBits_ge_12 c.tgx; omega
  rw [field_eq_of_div_eq hlsb hdiv]

private theorem outputAddr_pageShift_aux (base msb : Nat) (hmsb : 12 ≤ msb) (va : BitVec 64)
    {off : Nat} (hoff : off < 4096) :
    ((base >>> msb) <<< msb) ||| (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)).toNat % 2 ^ msb =
      (((base >>> msb) <<< msb) ||| va.toNat % 2 ^ msb) / 4096 * 4096 + off := by
  have hdiv4096 : 4096 ∣ 2 ^ msb := by
    refine ⟨2 ^ (msb - 12), ?_⟩
    have : (4096 : Nat) = 2 ^ 12 := by decide
    rw [this, ← Nat.pow_add, Nat.add_sub_cancel' hmsb]
  obtain ⟨k, hk⟩ := hdiv4096
  have hkpos : 0 < k := by
    cases hk0 : k with
    | zero =>
      rw [hk0, Nat.mul_zero] at hk
      exact absurd hk (Nat.ne_of_gt (Nat.two_pow_pos msb))
    | succ _ => exact Nat.succ_pos _
  have hhi_or : ∀ y : Nat, y < 2 ^ msb →
      ((base >>> msb) <<< msb) ||| y = (base >>> msb) * 2 ^ msb + y := by
    intro y hy
    rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]
  have h1 := hhi_or ((BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)).toNat % 2 ^ msb)
    (Nat.mod_lt _ (Nat.two_pow_pos msb))
  have h2 := hhi_or (va.toNat % 2 ^ msb) (Nat.mod_lt _ (Nat.two_pow_pos msb))
  rw [h1, h2, pageShift_toNat va hoff, hk]
  have hmod1 : (va.toNat / 4096 * 4096 + off) % (4096 * k) =
      (va.toNat / 4096 % k) * 4096 + off := by
    have hq := Nat.div_add_mod (va.toNat / 4096) k
    have hlt : (va.toNat / 4096 % k) * 4096 + off < 4096 * k := by
      have hm := Nat.mod_lt (va.toNat / 4096) hkpos
      omega
    have heq : va.toNat / 4096 * 4096 + off =
        (va.toNat / 4096 / k) * (4096 * k) + ((va.toNat / 4096 % k) * 4096 + off) := by
      have : va.toNat / 4096 * 4096 = (k * (va.toNat / 4096 / k) + va.toNat / 4096 % k) * 4096 := by
        rw [hq]
      rw [this, Nat.add_mul, Nat.mul_comm k, Nat.mul_assoc, Nat.mul_comm k 4096, Nat.add_assoc]
    rw [heq, Nat.mul_comm _ (4096 * k), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hmod2 : va.toNat % (4096 * k) / 4096 = va.toNat / 4096 % k := by
    rw [Nat.mod_mul_right_div_self]
  rw [hmod1]
  have hdiv_sum : ((base >>> msb) * (4096 * k) + va.toNat % (4096 * k)) / 4096 =
      (base >>> msb) * k + va.toNat / 4096 % k := by
    rw [show (base >>> msb) * (4096 * k) = 4096 * ((base >>> msb) * k) by
      rw [Nat.mul_comm 4096 k, ← Nat.mul_assoc, Nat.mul_comm _ 4096]]
    rw [Nat.mul_add_div (by decide : 0 < 4096), hmod2]
  rw [hdiv_sum, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm k 4096, Nat.add_assoc]

private theorem outputAddr_pageShift (c : Cfg) (level base dn : Nat) (va : BitVec 64)
    {off : Nat} (hoff : off < 4096) :
    c.outputAddr level base dn (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)) =
      pageBase (c.outputAddr level base dn va) + off := by
  unfold Cfg.outputAddr pageBase
  dsimp only
  apply outputAddr_pageShift_aux
  have := granuleBits_ge_12 c.tgx; omega
  exact hoff

private theorem oaOutOfRange_pageShift (c : Cfg) (hoa : 12 ≤ c.oaBits) (oa : Nat)
    {off : Nat} (hoff : off < 4096) :
    c.oaOutOfRange (pageBase oa + off) = c.oaOutOfRange oa := by
  unfold Cfg.oaOutOfRange pageBase
  have hdiv : (oa / 4096 * 4096 + off) >>> c.oaBits = oa >>> c.oaBits := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 4096 * 2 ^ (c.oaBits - 12) = 2 ^ c.oaBits := by
      have : (4096 : Nat) = 2 ^ 12 := by decide
      rw [this, ← Nat.pow_add, Nat.add_sub_cancel' hoa]
    rw [← hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have : (oa / 4096 * 4096 + off) / 4096 = oa / 4096 := by omega
    rw [this]
  rw [hdiv]

private theorem walkFrom_pageShift (c : Cfg) (hoa : 12 ≤ c.oaBits) (m : PhysMem) (va : BitVec 64)
    {off : Nat} (hoff : off < 4096) (fuel level base : Nat) (t : TablePerms) :
    c.walkFrom m (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)) fuel level base t =
      c.walkFrom m va fuel level base t := by
  induction fuel generalizing level base t with
  | zero => rfl
  | succ fuel ih =>
    unfold Cfg.walkFrom
    dsimp only
    rw [descAddr_eq_of_div c level base (pageShift_div va hoff)]
    cases hoor : c.oaOutOfRange (c.descAddr level base va) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases h0 : !(readDesc m c.ee (c.descAddr level base va)).toNat.testBit 0 with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases htbl : ((readDesc m c.ee (c.descAddr level base va)).toNat.testBit 1 && level != 3) with
        | true => simp only [ite_true, ih]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hleaf : ((readDesc m c.ee (c.descAddr level base va)).toNat.testBit 1 || c.blockOK level) with
          | true =>
            simp only [ite_true,
              outputAddr_pageShift c level _ _ va hoff,
              oaOutOfRange_pageShift c hoa _ hoff]
          | false => simp

private theorem vaOutOfRange_pageShift (c : Cfg) (hia : 12 ≤ c.iaBits) (a : Access)
    (va : BitVec 64) {off : Nat} (hoff : off < 4096) :
    c.vaOutOfRange a (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)) = c.vaOutOfRange a va := by
  unfold Cfg.vaOutOfRange upperHalf
  dsimp only
  rw [bit55_eq_of_div_eq (pageShift_div va hoff),
      field_eq_of_div_eq hia (pageShift_div va hoff)]

private theorem vaOutOfRange_read_of_any (c : Cfg) (a : Access) (va : BitVec 64)
    (h : c.vaOutOfRange a va = false) :
    c.vaOutOfRange { fetch := false, read := true, write := false, aligned := true } va = false := by
  unfold Cfg.vaOutOfRange at h ⊢
  dsimp only at h ⊢
  have htop_read : c.addrTop { fetch := false, read := true, write := false, aligned := true } =
      if c.tbi then 55 else 63 := by
    simp [Cfg.addrTop]
  have htop_a : c.addrTop a = if c.tbid && a.fetch then 63 else if c.tbi then 55 else 63 := rfl
  rw [htop_read]
  rw [htop_a] at h
  cases hbf : (c.tbid && a.fetch) with
  | false =>
    simp only [hbf, Bool.false_eq_true, ite_false] at h
    exact h
  | true =>
    simp only [hbf, ite_true] at h
    cases htbi : c.tbi with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact h
    | true =>
      simp only [ite_true]
      by_cases h55 : 55 < c.iaBits
      · simp [h55]
      · simp only [h55, ite_false]
        by_cases h63 : 63 < c.iaBits
        · exfalso; omega
        · simp only [h63, ite_false] at h
          have hle : c.iaBits ≤ 55 := Nat.le_of_not_lt h55
          unfold field at h ⊢
          cases hup : upperHalf va with
          | true =>
            simp only [hup, ite_true, bne_eq_false_iff_eq] at h ⊢
            have h64 : va.toNat >>> c.iaBits < 2 ^ (64 - c.iaBits) := by
              rw [Nat.shiftRight_eq_div_pow]
              have hva := va.isLt
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos c.iaBits), ← Nat.pow_add,
                  Nat.sub_add_cancel (by omega : c.iaBits ≤ 64)]
              exact hva
            have hmod64 : (va.toNat >>> c.iaBits) % 2 ^ (63 + 1 - c.iaBits) = va.toNat >>> c.iaBits :=
              Nat.mod_eq_of_lt h64
            rw [hmod64] at h
            rw [h]
            have hpow : 2 ^ (63 + 1 - c.iaBits) = 2 ^ (55 + 1 - c.iaBits) * 2 ^ 8 := by
              rw [← Nat.pow_add]; congr 1; omega
            have hpos : 0 < 2 ^ (55 + 1 - c.iaBits) := Nat.two_pow_pos _
            have hpos8 : 0 < 2 ^ 8 := by decide
            have hsub : 2 ^ (63 + 1 - c.iaBits) - 1 =
                2 ^ (55 + 1 - c.iaBits) * (2 ^ 8 - 1) + (2 ^ (55 + 1 - c.iaBits) - 1) := by
              rw [hpow, Nat.mul_sub, Nat.mul_one]
              have : 2 ^ (55 + 1 - c.iaBits) ≤ 2 ^ (55 + 1 - c.iaBits) * 2 ^ 8 :=
                Nat.le_mul_of_pos_right _ hpos8
              omega
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          | false =>
            simp only [hup, Bool.false_eq_true, ite_false, bne_eq_false_iff_eq] at h ⊢
            have h64 : va.toNat >>> c.iaBits < 2 ^ (64 - c.iaBits) := by
              rw [Nat.shiftRight_eq_div_pow]
              have hva := va.isLt
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos c.iaBits), ← Nat.pow_add,
                  Nat.sub_add_cancel (by omega : c.iaBits ≤ 64)]
              exact hva
            rw [Nat.mod_eq_of_lt h64] at h
            rw [h, Nat.zero_mod]

/-- Any walk descriptor read performed by an arbitrary access `a` (including fetch) is also
performed by the standard EL0 data read access. -/
theorem reads_of_any_access (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64) {d : Nat}
    (hd : d ∈ (translate c m a va).reads) :
    d ∈ (translate c m { fetch := false, read := true, write := false, aligned := true } va).reads := by
  unfold translate at hd ⊢
  by_cases hshort : (c.epd || c.vaOutOfRange a va || c.e0pd) = true
  · simp only [hshort, ↓reduceIte] at hd; cases hd
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hshort
    obtain ⟨⟨hepd, hoor⟩, he0pd⟩ := hshort
    have hoor' := vaOutOfRange_read_of_any c a va hoor
    have hshort1 : (c.epd || c.vaOutOfRange a va || c.e0pd) = false := by simp [hepd, hoor, he0pd]
    have hshort2 : (c.epd ||
        c.vaOutOfRange { fetch := false, read := true, write := false, aligned := true } va ||
        c.e0pd) = false := by simp [hepd, hoor', he0pd]
    simp only [hshort1, Bool.false_eq_true, ite_false] at hd
    simp only [hshort2, Bool.false_eq_true, ite_false]
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = wf at hd ⊢
    rcases wf with ⟨reads, w⟩
    cases w <;> exact hd

/-- Every byte in the 4096-byte page of a successfully write-translated address `pa` is
`el0ReadPA?`-reachable. -/
theorem el0ReadPA_page_of_write_ok {s : State} {va : BitVec 64} {c : Cfg}
    (hc : cfgAt s va = some c) {a : Access} (hf : a.fetch = false) (hw : a.write = true)
    {alt : Alt} (halt : alt ∈ (translate c (memOf s) a va).alts)
    {pa : Nat} {attrs : Attrs} {ng gp : Bool} (hok : alt.outcome = .ok pa attrs ng gp)
    {off : Nat} (hoff : off < 4096) :
    el0ReadPA? s (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)) = some (pageBase pa + off) := by
  have hwf := IsaWitness.ModelIface.Arch.Export.CardArch.cfgAt_wf hc
  have hia : 12 ≤ c.iaBits := Nat.le_trans (granuleBits_ge_12 c.tgx) hwf.2.1
  have hoa : 12 ≤ c.oaBits := Nat.le_trans (granuleBits_ge_12 c.tgx) hwf.2.2
  have hcfg' : cfgAt s (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)) = some c :=
    (IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) s va _
      (bit55_eq_of_div_eq (pageShift_div va hoff))).trans hc
  unfold translate at halt
  by_cases hshort : (c.epd || c.vaOutOfRange a va || c.e0pd) = true
  · simp only [hshort, ite_true, List.mem_singleton] at halt
    rw [halt] at hok; cases hok
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hshort
    obtain ⟨⟨hepd, hoor⟩, he0pd⟩ := hshort
    have hshort1 : (c.epd || c.vaOutOfRange a va || c.e0pd) = false := by simp [hepd, hoor, he0pd]
    simp only [hshort1, Bool.false_eq_true, ite_false] at halt
    cases hwf_eq : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} with
    | mk reads w =>
      rw [hwf_eq] at halt
      cases w with
      | error e =>
        simp only [List.mem_singleton] at halt
        rw [halt] at hok; cases hok
      | ok leaf =>
        rcases leaf with ⟨level, addr, d, t⟩
        dsimp only at halt
        have hno_fault_alt : ∀ k, alt ∈
            (if (c.ha && !d.toNat.testBit 10) then [false, true] else [false]).flatMap (fun af =>
              (if k == FaultKind.alignment && (c.dbmWritable d.toNat && a.write) then [false, true] else [false]).map fun db =>
                ({ outcome := Outcome.fault k level, update := leafUpdate addr d af db } : Alt)) → False := by
          intro k hm
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨_, _, _, _, heq⟩ := hm
          rw [← heq] at hok; cases hok
        simp only [hf, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
          ite_false] at halt
        have halign_false : ((c.attrs a d.toNat).device && !a.aligned) = false := by
          cases halign : ((c.attrs a d.toNat).device && !a.aligned) with
          | false => rfl
          | true =>
            simp only [halign, ite_true] at halt
            exact False.elim (hno_fault_alt .alignment halt)
        simp only [halign_false, Bool.false_eq_true, ite_false] at halt
        have hperm_false : ((a.read && !(c.el0Perms t d.toNat).r) ||
            (a.write && !(c.el0Perms t d.toNat).w)) = false := by
          cases hpt : ((a.read && !(c.el0Perms t d.toNat).r) ||
              (a.write && !(c.el0Perms t d.toNat).w)) with
          | false => rfl
          | true =>
            simp only [hpt, ite_true] at halt
            exact False.elim (hno_fault_alt .permission halt)
        simp only [hperm_false, Bool.false_eq_true, ite_false, List.mem_singleton] at halt
        have hpa : pa = c.outputAddr level (c.leafBase level d.toNat) d.toNat va := by
          rw [halt] at hok; cases hok; rfl
        have hpw : (c.el0Perms t d.toNat).w = true := by
          simp only [hw, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at hperm_false
          exact hperm_false.2
        have hpr : (c.el0Perms t d.toNat).r = true := el0Perms_read_of_write c t d.toNat hpw
        unfold el0ReadPA?
        rw [hcfg']
        dsimp only [bind, Option.bind]
        have hoor' : c.vaOutOfRange { fetch := false, read := true, write := false, aligned := true }
            (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)) = false := by
          rw [vaOutOfRange_pageShift c hia _ va hoff]
          exact vaOutOfRange_read_of_any c a va hoor
        have hshort2 : (c.epd ||
            c.vaOutOfRange { fetch := false, read := true, write := false, aligned := true }
              (BitVec.ofNat 64 (va.toNat / 4096 * 4096 + off)) ||
            c.e0pd) = false := by simp [hepd, hoor', he0pd]
        unfold translate
        simp only [hshort2, Bool.false_eq_true, ite_false]
        rw [walkFrom_pageShift c hoa (memOf s) va hoff, hwf_eq]
        simp only [hpr, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false,
          Bool.false_eq_true, ite_false, okResult, pure]
        rw [outputAddr_pageShift c level _ _ va hoff, ← hpa]

/-- **`pages.disj` (`DataMemoryBacked.tablesProtected`) proved from `ReadDescDisjoint` (`D-READDESCDISJ`)**
with zero new premises. -/
theorem tablesProtected_of_readDescDisjoint {s : State} (rdd : ReadDescDisjoint s) :
    ∀ (va : BitVec 64) c, Translate.cfgAt s va = some c →
    ∀ a : Translate.Access, a.fetch = false → a.write = true →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
    ∀ (va' : BitVec 64) c', Translate.cfgAt s va' = some c' →
    ∀ a' : Translate.Access,
    ∀ d ∈ (Translate.translate c' (Translate.memOf s) a' va').reads,
      pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa := by
  intro va c hc a hf hw alt halt pa attrs ng gp hok va' c' hc' a' d hd
  have hd_read := reads_of_any_access c' (memOf s) a' va' hd
  constructor
  · intro heq
    have h7 : pageBase pa + (d + 7) % 4096 = d + 7 := by
      rw [← heq]; unfold pageBase; omega
    have hread := el0ReadPA_page_of_write_ok hc hf hw halt hok (Nat.mod_lt (d + 7) (by decide))
    rw [h7] at hread
    exact rdd _ va' c' (d + 7) hc' hread d hd_read 7 (by decide) rfl
  · intro heq
    have h0 : pageBase pa + d % 4096 = d := by
      rw [← heq]; unfold pageBase; omega
    have hread := el0ReadPA_page_of_write_ok hc hf hw halt hok (Nat.mod_lt d (by decide))
    rw [h0] at hread
    exact rdd _ va' c' d hc' hread d hd_read 0 (by decide) (by omega)

/-- The canonical page-table page predicate for `Gb10Memory`: every page touched by any
8-byte descriptor read of any walk in `s`. -/
def WalkTablePage (s : State) (p : Nat) : Prop :=
  ∃ va' c' a' d, Translate.cfgAt s va' = some c' ∧
    d ∈ (Translate.translate c' (Translate.memOf s) a' va').reads ∧
    ∃ i < 8, pageBase (d + i) = p

theorem walkTablePage_of_read {s : State} {va' : BitVec 64} {c' : Cfg}
    (hc' : cfgAt s va' = some c') {a' : Access} {d : Nat}
    (hd : d ∈ (translate c' (memOf s) a' va').reads) {i : Nat} (hi : i < 8) :
    WalkTablePage s (pageBase (d + i)) :=
  ⟨va', c', a', d, hc', hd, i, hi, rfl⟩

/-- `Gb10Memory`-ready `pages.disj` from `ReadDescDisjoint` (`D-READDESCDISJ`). -/
theorem not_walkTablePage_of_write_ok {s : State} (rdd : ReadDescDisjoint s)
    {va : BitVec 64} {c : Cfg} (hc : cfgAt s va = some c)
    {a : Access} (hf : a.fetch = false) (hw : a.write = true)
    {alt : Alt} (halt : alt ∈ (translate c (memOf s) a va).alts)
    {pa : Nat} {attrs : Attrs} {ng gp : Bool} (hok : alt.outcome = .ok pa attrs ng gp) :
    ¬ WalkTablePage s (pageBase pa) := by
  rintro ⟨va', c', a', d, hc', hd, i, hi, heq⟩
  have hd_read := reads_of_any_access c' (memOf s) a' va' hd
  have hbyte : pageBase pa + (d + i) % 4096 = d + i := by
    rw [← heq]; unfold pageBase; omega
  have hread := el0ReadPA_page_of_write_ok hc hf hw halt hok (Nat.mod_lt (d + i) (by decide))
  rw [hbyte] at hread
  exact rdd _ va' c' (d + i) hc' hread d hd_read i hi rfl

/-! ### 2. `little` (`BigEndian k = some false`) from `bigEndPre` + `FEAT_NV2 = false` + 1-bit `E0E = 0` -/

/-- `BigEndian acctype` evaluates to `bigEnd0 s.regs` for every `acctype` (including
`AccessType_NV2`) when `FEAT_NV2 = false`. -/
theorem bigEndian_all_run (s : State) (hp : bigEndPre s.regs)
    (hnv2 : featureAt s.regs .FEAT_NV2 = false) (k : AccessType) :
    BigEndian k s = .ok (bigEnd0 s.regs) (bigEndState s) := by
  by_cases hk : k = AccessType.AccessType_NV2
  · subst hk
    have hnv : IsFeatureImplemented .FEAT_NV2 (bumpState 739 s) = .ok false (bumpState 739 s) := by
      have q : IsFeatureImplemented .FEAT_NV2 (bumpState 739 s) =
          .ok (featureAt (bumpState 739 s).regs .FEAT_NV2) (bumpState 739 s) :=
        IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts.isFeatureImplemented_query
          (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) .FEAT_NV2 (bumpState 739 s)
      have hf : featureAt (bumpState 739 s).regs .FEAT_NV2 = false := hnv2
      rw [hf] at q
      exact q
    have haa64 : (featureAt (bumpState 739 s).regs .FEAT_AA64EL0 ||
        featureAt (bumpState 739 s).regs .FEAT_AA64EL1 ||
        featureAt (bumpState 739 s).regs .FEAT_AA64EL2 ||
        featureAt (bumpState 739 s).regs .FEAT_AA64EL3) = true := by
      have h0 : featureAt (bumpState 739 s).regs .FEAT_AA64EL0 = true := hp.2.2.2
      rw [h0]; rfl
    have hu : UsingAArch32 () (bumpState 739 s) = .ok false (bumpState 739 s) :=
      IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts.usingAArch32_false
        (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) (bumpState 739 s) hp.2.1 haa64
    have hsc := IsaWitness.Std.LdstKit.sctlr1_run (bumpState 739 s) hp.1 hp.2.2.1 hp.2.2.2
    have hel : (bumpState 739 s).regs.PSTATE.EL = 0#2 := hp.1
    unfold BigEndian HaveNV2Ext
    simp (config := { decide := true }) only [bind, EStateM.bind, ArmFull.occLabel,
      IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0.occLabel_run,
      ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, hnv, hu, hsc,
      Bool.false_and, ↓reduceIte, readReg, PreSail.readReg, hel, EL0,
      beq_self_eq_true, Register.PSTATE]
    rfl
  · have hk' : (k == AccessType.AccessType_NV2) = false := by
      cases k <;> first | exact absurd rfl hk | rfl
    exact IsaWitness.Std.LdstKit.BigEnd.bigEndian_run' k hk' s hp

/-- **`little` (`DataMemoryBacked.littleEndian`)** from `bigEndPre` + `FEAT_NV2 = false` +
1-bit `SCTLR.E0E = 0` (the regime's active SCTLR via `sctlr0`). -/
theorem littleEndian_of_e0e {s : State} (hp : bigEndPre s.regs)
    (hnv2 : featureAt s.regs .FEAT_NV2 = false)
    (he0e : _get_SCTLRType_E0E (sctlr0 s.regs) = 0#1) :
    ∀ k : AccessType, Translate.runVal (BigEndian k) s = some false := by
  intro k
  unfold runVal
  rw [bigEndian_all_run s hp hnv2 k]
  simp [bigEnd0, he0e]

/-- VHE specialization: when `hostAt s.regs = true` (VHE host), `sctlr0` is `SCTLR_EL2`, so
only the 1-bit `SCTLR_EL2.E0E = 0` fact is needed. -/
theorem littleEndian_of_vhe_e0e {s : State} (hp : bigEndPre s.regs)
    (hnv2 : featureAt s.regs .FEAT_NV2 = false)
    (hhost : IsaWitness.Std.SimdAccess.hostAt s.regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get s.regs) = 0#1) :
    ∀ k : AccessType, Translate.runVal (BigEndian k) s = some false :=
  littleEndian_of_e0e hp hnv2 (by simpa [sctlr0, hhost] using he0e)

/-! ### 3. `total` low-half + `e0pd1` upper-half vacuity -/

/-- All low-half VAs share one `cfgAt` value. -/
theorem cfgAt_low_eq {s : State} {v₀ : BitVec 64} {c₀ : Cfg}
    (h0 : cfgAt s v₀ = some c₀) (hlow0 : v₀.getLsbD 55 = false) :
    ∀ va : BitVec 64, va.getLsbD 55 = false → cfgAt s va = some c₀ := by
  intro va hlow
  exact (IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange
    (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) s v₀ va (hlow.trans hlow0.symm)).trans h0

/-- Low-half `cfgAt` totality from a single low-half witness (`CardEntryS.cfg0`). -/
theorem cfgAt_low_isSome {s : State} {v₀ : BitVec 64} {c₀ : Cfg}
    (h0 : cfgAt s v₀ = some c₀) (hlow0 : v₀.getLsbD 55 = false) :
    ∀ va : BitVec 64, va.getLsbD 55 = false → (cfgAt s va).isSome := by
  intro va hlow
  rw [cfgAt_low_eq h0 hlow0 va hlow]
  rfl

/-- Full `cfgAt` totality from one low-half witness and one upper-half witness (`1 <<< 55`). -/
theorem cfgAt_total_of_pair {s : State} {v₀ : BitVec 64} {c₀ : Cfg}
    (h0 : cfgAt s v₀ = some c₀) (hlow0 : v₀.getLsbD 55 = false)
    (hhi : (cfgAt s (1#64 <<< 55)).isSome) :
    ∀ va : BitVec 64, (cfgAt s va).isSome := by
  intro va
  cases h55 : va.getLsbD 55
  · exact cfgAt_low_isSome h0 hlow0 va h55
  · have hhi55 : (1#64 <<< 55 : BitVec 64).getLsbD 55 = true := by decide
    rw [IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) s (1#64 <<< 55) va (h55.trans hhi55.symm)]
    exact hhi

/-- Under `EL0E0pd1` (`LinuxCfg.e0pd1`) and `FEAT_RME = false` (`D-NORME`), every upper-half
configuration has `c.e0pd = true` (zero regime side-hypothesis needed). -/
theorem upper_e0pd {s : State} {va : BitVec 64} {c : Cfg}
    (hc : cfgAt s va = some c) (hup : va.getLsbD 55 = true)
    (hrme : featureAt s.regs .FEAT_RME = false) (he0pd : EL0E0pd1 s.regs) :
    c.e0pd = true :=
  CertiFFI.Card.Interrupt.upperBlocked hrme he0pd va c hc hup

/-- Upper-half `walk` vacuity: when `c.e0pd = true`, translation performs zero descriptor reads. -/
theorem upper_walk_empty (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64)
    (he0pd : c.e0pd = true) :
    (translate c m a va).reads = [] := by
  simp [translate, he0pd]

/-- Upper-half `pages` / `tablesProtected` vacuity: when `c.e0pd = true`, translation produces
no `.ok` alternatives. -/
theorem upper_alts_fault (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64)
    (he0pd : c.e0pd = true) :
    ∀ alt ∈ (translate c m a va).alts, ∀ pa attrs nG gp, alt.outcome ≠ .ok pa attrs nG gp := by
  intro alt halt pa attrs ng gp hok
  simp only [translate, he0pd, Bool.or_true, ↓reduceIte, List.mem_singleton] at halt
  rw [halt] at hok
  cases hok

/-! ### 4. Negative controls -/

/-- Negative control (`little`): setting `SCTLR_EL2.E0E = 1` (bit 24) breaks
`runVal (BigEndian .AccessType_GPR) bad = some false`, showing the 1-bit `E0E = 0` premise cannot
be dropped. -/
theorem neg_e0e_bigEndian :
    let bad : State := { CertiFFI.Card.OS.Standard.V1W11M.stM with regs :=
      { CertiFFI.Card.OS.Standard.V1W11M.stM.regs with bank_BitVec_64 := fun r =>
          if r = .SCTLR_EL2 then
            CertiFFI.Card.OS.Standard.V1W11M.stM.regs.bank_BitVec_64 .SCTLR_EL2 ||| (1#64 <<< 24)
          else CertiFFI.Card.OS.Standard.V1W11M.stM.regs.bank_BitVec_64 r } }
    Translate.runVal (BigEndian .AccessType_GPR) bad ≠ some false := by
  intro bad
  have hp : bigEndPre bad.regs := by
    refine ⟨by decide +kernel, by decide +kernel,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  have hnv2 : featureAt bad.regs .FEAT_NV2 = false := by decide +kernel
  have hbe := bigEndian_all_run bad hp hnv2 .AccessType_GPR
  unfold runVal
  rw [hbe]
  have htrue : bigEnd0 bad.regs = true := by decide +kernel
  rw [htrue]
  decide

def selfMapCfg : Cfg :=
  { regime := .Regime_EL20, tgx := .TGx_4KB, txsz := 43,
    tbi := false, tbid := false, epd := false, e0pd := false,
    hpd := false, ha := false, hd := false, wxn := false, ee := false,
    oaBits := 48, lpa := false, ps52 := false, paMax52 := false,
    mair := 0xFF#64, ttbr := 0x20000#64, dcache := true, icache := true,
    contigFault := false, nTFault := false }

def selfMapMem : PhysMem := fun p =>
  if p < 0x20000 || p >= 0x20008 then 0#8
  else BitVec.ofNat 8 (0x20443 >>> (8 * (p - 0x20000)))

/-- Negative control (`pages.disj`): without `ReadDescDisjoint`, a self-mapping level-3 leaf at
`0x20000` translates an EL0 write at `va = 0` to `pa = 0x20000` while reading its own descriptor at
`d = 0x20000`, concretely violating `pageBase d ≠ pageBase pa`. -/
theorem neg_tablesProtected_selfMap :
    let a : Access := { fetch := false, read := false, write := true, aligned := true }
    0x20000 ∈ (translate selfMapCfg selfMapMem a 0#64).reads ∧
    (∃ alt ∈ (translate selfMapCfg selfMapMem a 0#64).alts,
      ∃ attrs nG gp, alt.outcome = .ok 0x20000 attrs nG gp) ∧
    pageBase 0x20000 = pageBase 0x20000 := by
  refine ⟨by decide, ?_, rfl⟩
  let a : Access := { fetch := false, read := false, write := true, aligned := true }
  have hmap : (translate selfMapCfg selfMapMem a 0#64).alts.map
      (fun x => match x.outcome with | .ok pa _ _ _ => some pa | .fault _ _ => none) =
      [some 0x20000] := by decide
  cases hl : (translate selfMapCfg selfMapMem a 0#64).alts with
  | nil => rw [hl] at hmap; cases hmap
  | cons alt rest =>
    rw [hl] at hmap
    simp only [List.map_cons, List.cons.injEq] at hmap
    cases hout : alt.outcome with
    | fault _ _ => rw [hout] at hmap; cases hmap.1
    | ok pa attrs ng gp =>
      rw [hout] at hmap
      have hpa : pa = 0x20000 := Option.some.inj hmap.1
      subst hpa
      exact ⟨alt, List.Mem.head _, attrs, ng, gp, hout⟩

/-- Negative control (`e0pd1`): when `c.e0pd = false`, translating an upper-half VA
(`0xFFFF_FFFF_FFE0_0000`, bit 55 = 1) performs a non-empty descriptor walk, showing `EL0E0pd1`
cannot be dropped from `upper_walk_empty`. -/
theorem neg_e0pd_upper_walks :
    let a : Access := { fetch := false, read := true, write := false, aligned := true }
    let va : BitVec 64 := 0xFFFF_FFFF_FFE0_0000#64
    va.getLsbD 55 = true ∧ (translate selfMapCfg selfMapMem a va).reads ≠ [] := by
  refine ⟨by decide, by decide⟩

end CertiFFI.Card.Bridge.Cycle.MemoryCover
end
