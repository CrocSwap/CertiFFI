/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimFollows
/-! # One memory of the library, both answers for `.told` (`BothTold`)
Proves `both_told : BothTold` from `JointClaimTold.lean`:
Given `Header.ExampleTold`, we construct a return state `(t₂, r₂)` realizing the `CanDeal` answer (by overlaying the prescribed bytes of `out.fresh` onto the view built by `written` and realizing it via `state_can`), extend the example's `own` by this single step `c₂ = ⟨k, v, t₂, r₂⟩`, and apply `own_follows_steps` to `c₂ :: h`.
The resulting `own'` keeps the start of `own`, preserves `Passed` and `Header.Answered` along `h`, satisfies `Assumption.Holds` for every assumed function with system calls, and returns both an answer with `r.new = []` (from `own_follows_steps`) and `(t₂, r₂)` (from `c₂ :: h`). -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (Untagged TagEq)
set_option autoImplicit false

namespace BothToldProof

/-! ## Overlaying prescribed bytes of `out.fresh` onto a byte view -/

open Classical in
def overlayOne (f : Fresh) (W : Bytes) : Bytes := fun q =>
  if Claim.bytes f.at_ f.bytes.length q then
    match f.bytes[q.toNat - f.at_.toNat]? with
    | some (some b) => some b
    | _ => W q
  else W q

def overlay (fs : List Fresh) (W : Bytes) : Bytes :=
  fs.foldr overlayOne W

def InFresh (fs : List Fresh) (q : BitVec 64) : Prop :=
  ∃ f ∈ fs, Claim.bytes f.at_ f.bytes.length q

theorem overlay_outside {fs : List Fresh} {W : Bytes} {q : BitVec 64}
    (no : ¬ InFresh fs q) : overlay fs W q = W q := by
  induction fs with
  | nil => rfl
  | cons f more ih =>
    have nf : ¬ Claim.bytes f.at_ f.bytes.length q := fun h => no ⟨f, List.mem_cons_self, h⟩
    have nm : ¬ InFresh more q := fun ⟨g, mg, h⟩ => no ⟨g, List.mem_cons_of_mem _ mg, h⟩
    simp only [overlay, List.foldr_cons, overlayOne, ite_eq_right nf]
    exact ih nm

theorem overlay_inside {fs : List Fresh} {W : Bytes}
    (apart : (fs.map fun f => (f.at_, f.bytes.length)).Pairwise fun a b =>
      ∀ q, Claim.bytes a.1 a.2 q → ¬ Claim.bytes b.1 b.2 q)
    (low : ∀ f ∈ fs, f.at_.toNat + f.bytes.length ≤ 2^55)
    {f : Fresh} (mf : f ∈ fs) {i : Nat} (hi : i < f.bytes.length) :
    overlay fs W (f.at_ + BitVec.ofNat 64 i) =
      match f.bytes[i]? with
      | some (some b) => some b
      | _ => W (f.at_ + BitVec.ofNat 64 i) := by
  induction fs with
  | nil => cases mf
  | cons g more ih =>
    rw [List.map_cons, List.pairwise_cons] at apart
    rcases List.mem_cons.mp mf with rfl | tail
    · have hit : Claim.bytes f.at_ f.bytes.length (f.at_ + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
      have nm : ¬ InFresh more (f.at_ + BitVec.ofNat 64 i) := by
        rintro ⟨g', mg', hg'⟩
        exact apart.1 (g'.at_, g'.bytes.length) (List.mem_map.mpr ⟨g', mg', rfl⟩) _ hit hg'
      have idx : (f.at_ + BitVec.ofNat 64 i).toNat - f.at_.toNat = i := by
        have hlow := low f List.mem_cons_self
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      simp only [overlay, List.foldr_cons, overlayOne, ite_eq_left hit, idx]
      change (match f.bytes[i]? with | some (some b) => some b | _ => overlay more W (f.at_ + BitVec.ofNat 64 i)) = _
      rw [overlay_outside nm]
    · have hit : Claim.bytes f.at_ f.bytes.length (f.at_ + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
      have ng : ¬ Claim.bytes g.at_ g.bytes.length (f.at_ + BitVec.ofNat 64 i) := fun hg =>
        apart.1 (f.at_, f.bytes.length) (List.mem_map.mpr ⟨f, tail, rfl⟩) _ hg hit
      simp only [overlay, List.foldr_cons, overlayOne, ite_eq_right ng]
      exact ih apart.2 (fun h mh => low h (List.mem_cons_of_mem _ mh)) tail

theorem overlay_diff {fs : List Fresh} {W : Bytes} {q : BitVec 64}
    (apart : (fs.map fun f => (f.at_, f.bytes.length)).Pairwise fun a b =>
      ∀ q, Claim.bytes a.1 a.2 q → ¬ Claim.bytes b.1 b.2 q)
    (low : ∀ f ∈ fs, f.at_.toNat + f.bytes.length ≤ 2^55)
    (diff : overlay fs W q ≠ W q) :
    ∃ f ∈ fs, ∃ i, ∃ (_ : i < f.bytes.length),
      q = f.at_ + BitVec.ofNat 64 i ∧ ∃ b, f.bytes[i]? = some (some b) ∧ overlay fs W q = some b := by
  have inf : InFresh fs q := Classical.byContradiction fun no => diff (overlay_outside no)
  obtain ⟨f, mf, i, hi, rfl⟩ := inf
  have eq := overlay_inside (W := W) apart low mf hi
  cases hb : f.bytes[i]? with
  | none =>
    rw [hb] at eq
    exact absurd eq diff
  | some o =>
    cases o with
    | none =>
      rw [hb] at eq
      exact absurd eq diff
    | some b =>
      rw [hb] at eq
      exact ⟨f, mf, i, hi, rfl, b, hb, eq⟩

/-! ## Building a `QuietView` and `Deals` witness for the `CanDeal` answer -/

theorem dealing_views_can {H : Header} {a : Assumption} {d : Described} {may : List Place} {align : Nat}
    {x : d.Dealing} {base : BitVec 64} {own : Own} {h : History} {E : Env} {v : State}
    {m : d.Input} {out : d.Output} {gone : List (BitVec 64)}
    (member : a ∈ H.assumed) (sound : Assumption.sound H a = true)
    (out_eq : a.outside = .system (.told may align)) (said : a.says = .dealing d may)
    (fair : Says.Fair (.dealing d may) x)
    (owes : ({ a with outside := .system (.told may align), says := .dealing d may }.contract x H.caller base own h).Owes a.room E v)
    (tidy_h : own.Tidy h)
    (prot_h : PossibleReturn.Protected own h)
    (finds : d.Finds base own h E v m) (yes : x (seen d.floats v) m out gone)
    (fit : FittingAll E (fun q => own.bytes h q ∨ ∃ p ∈ gone, own.Block h p q) own.errno v align
      (out.fresh.map fun f => (f.at_, f.bytes.length))) :
    ∃ g z W',
      gone.Nodup ∧
      (∀ p ∈ gone, p ≠ 0#64 ∧ ∃ y ∈ may, y.address v = p) ∧
      QuietView ({ a with outside := .system (.told may align), says := .dealing d may }.contract x H.caller base own h) E v g z W' ∧
      (∀ t : State, t.regs.gpr = g → t.regs._Z[0].extractLsb' 0 64 = z →
        (∀ q, Untagged q → memory t q = W' q) →
        d.Deals x base own h v t ⟨out.fresh.map fun f => (f.at_, f.bytes.length), gone⟩) ∧
      (∀ f ∈ out.fresh, ∀ i < f.bytes.length, (W' (f.at_ + BitVec.ofNat 64 i)).isSome = true) ∧
      (∀ y ∈ may, y.address v ∉ gone → ∀ q, own.Block h (y.address v) q → Untagged q ∧ W' q = memory v q) := by
  have ok_sound := sound
  unfold Assumption.sound at ok_sound
  rw [said, out_eq] at ok_sound
  simp only [Bool.and_eq_true] at ok_sound
  have d_lib : d.library = true := ok_sound.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have may_valid : may.all (fun p => match p with
      | .reg r => decide (r < 8) && (d.inputs.any (fun w => w.reg == r && w.low == 0 && w.bits == 64) ||
          (registerRows d.blocks d.arrays []).any fun row => row.1 == r)
      | .stored base o => d.blocks.any (Block.points base o) | _ => false) = true :=
    ok_sound.2.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h_lib : H.library = true :=
    List.any_eq_true.mpr ⟨a, member, by rw [said]; exact d_lib⟩
  let b : Assumption := { a with outside := .system .none, says := .described d }
  let K : Header := { H with assumed := b :: H.assumed }
  have lib : K.library = H.library := by
    change (d.library || H.library) = H.library
    rw [d_lib, h_lib]
    rfl
  have good : Assumption.sound K b = true := by
    simp only [Assumption.sound, K, b, Assumption.everywhere, Says.results,
      Bool.and_eq_true, true_and]
    exact ⟨⟨ok_sound.1.1, by simp [Says.library?, d_lib]⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok_sound.2.1.1.1.1.1.1.1.1.1.1.2, ok_sound.2.1.1.1.1.1.1.1.1.1.2⟩,
        ok_sound.2.1.1.1.1.1.1.1.1.2⟩, ok_sound.2.1.1.1.1.1.1.1.2⟩, ok_sound.2.1.1.1.1.1.1.2⟩,
        ok_sound.2.1.1.1.1.1.2⟩, ok_sound.2.1.1.1.1.2⟩, ok_sound.2.1.1.1.2⟩,
        ok_sound.2.1.1.2⟩, ok_sound.2.1.2⟩, ok_sound.2.2⟩⟩
  let f : d.Model := fun c m y => ∃ l, x c m y l
  have due_d : (d.dealing x may H.library base own h).Owes a.room E v := owes.1
  have due_block : own.OwesBlock h v (.system (.told may align)) := owes.2
  have owes_K : (d.contract f K.library base own h).Owes b.room E v := by
    rw [lib]
    exact due_d.1
  have proj : Says.Fair (.described d) f := dealing_fair fair
  have bs : b.says = .described d := rfl
  obtain ⟨g, z, W, hw⟩ := written (value := f) (out := out) List.mem_cons_self good bs proj owes_K finds ⟨gone, yes⟩
  obtain ⟨_, _, _, nd, places_ptr, _⟩ := (fair.2.1 _ m finds.2.2.2.2.2).2 out gone yes
  have places : ∀ p ∈ gone, p ≠ 0#64 ∧ ∃ y ∈ may, y.address v = p := by
    intro p mp
    obtain ⟨nz, y, my, ptr⟩ := places_ptr p mp
    exact ⟨nz, y, my, PossibleReturn.place_of_pointer (d := d) (m := m) finds.1 (List.all_eq_true.mp may_valid y my) nz ptr⟩
  have fresh_low : ∀ fr ∈ out.fresh, fr.at_.toNat + fr.bytes.length ≤ 2^55 := fun fr mfr =>
    (fit.each (fr.at_, fr.bytes.length) (List.mem_map.mpr ⟨fr, mfr, rfl⟩)).2.2.1
  have fresh_disj_target : ∀ q, InFresh out.fresh q → ¬ Target d base own v m q := by
    rintro q ⟨fr, mfr, hq⟩ hit
    have fe := fit.each (fr.at_, fr.bytes.length) (List.mem_map.mpr ⟨fr, mfr, rfl⟩)
    obtain ⟨from_q, not_err_q, _⟩ := fe.2.2.2.2.2 q hq
    rcases hit with ⟨area, marea, wr, harea⟩ | ⟨_, herr⟩
    · rcases from_q with lib_q | ⟨p, mp, blk_q⟩
      · obtain ⟨_, _, m₀, finds₀, _, away₀⟩ := owes_K
        have eq_areas : d.areas base v m₀ = d.areas base v m := same_areas good bs proj finds₀ finds
        rw [eq_areas] at away₀
        exact away₀ (lib.trans h_lib) area (List.mem_cons_of_mem _ marea) q harea lib_q
      · obtain ⟨_, y, my, rfl⟩ := places p mp
        exact due_d.2 m finds area marea wr q harea y my blk_q
    · exact not_err_q herr
  have fresh_untagged : ∀ q, InFresh out.fresh q → Untagged q := by
    rintro q ⟨fr, mfr, i, hi, rfl⟩
    exact Library.untagged_at (fresh_low fr mfr) hi
  have fresh_W_eq : ∀ q, InFresh out.fresh q → W q = memory v q :=
    fun q hq => hw.view.plain q (fresh_untagged q hq) (fresh_disj_target q hq)
  let W' : Bytes := byAddress (overlay out.fresh W)
  have W'_plain : ∀ q, Untagged q → W' q = overlay out.fresh W q :=
    fun q low => byAddress_plain (overlay out.fresh W) low
  have target_eq : ∀ q, Target d base own v m q → W' q = W q := by
    intro q hit
    have low : Untagged q := (target_access finds hit).1
    rw [W'_plain q low]
    exact overlay_outside fun inf => fresh_disj_target q inf hit
  have deals : ∀ t : State, t.regs.gpr = g → t.regs._Z[0].extractLsb' 0 64 = z →
      (∀ q, Untagged q → memory t q = W' q) →
      d.Deals x base own h v t ⟨out.fresh.map fun f => (f.at_, f.bytes.length), gone⟩ := by
    intro t rg rz eq F m' h'
    obtain ⟨bl, ar, vr, er, cd, _⟩ := finds_fixed good bs proj finds h'
    have same := (fair.2.2 (seen d.floats v) (seen d.floats v) m m' (d.same_self _) rfl bl ar vr er cd).1
    obtain ⟨_, r, _, left⟩ := hw.gives F m' h'
    refine ⟨out, by rw [← same]; exact yes, rfl, ?_, rg.symm ▸ r, hw.float t rz,
      left _ fun q hit => (eq q (target_access finds hit).1).trans (target_eq q hit)⟩
    intro fr mfr i byte hb
    have hi : i < fr.bytes.length := by
      cases Nat.lt_or_ge i fr.bytes.length with
      | inl lt => exact lt
      | inr ge => rw [List.getElem?_eq_none ge] at hb; cases hb
    have low : Untagged (fr.at_ + BitVec.ofNat 64 i) := Library.untagged_at (fresh_low fr mfr) hi
    rw [eq _ low, W'_plain _ low, overlay_inside fit.apart fresh_low mfr hi, hb]
  refine ⟨g, z, W', nd, places, ⟨hw.saved, fun _ _ e => byAddress_tag _ e, ?_, ?_, ?_⟩, deals, ?_, ?_⟩
  · intro q low no
    rw [W'_plain q low]
    have ninf : ¬ InFresh out.fresh q := by
      rintro ⟨fr, mfr, hq⟩
      have fe := fit.each (fr.at_, fr.bytes.length) (List.mem_map.mpr ⟨fr, mfr, rfl⟩)
      rcases (fe.2.2.2.2.2 q hq).1 with lib_q | ⟨p, mp, blk_q⟩
      · exact no (.inl (.inl ⟨d_lib, lib_q⟩))
      · obtain ⟨nz, y, my, rfl⟩ := places p mp
        exact no (.inr ⟨y, my, nz, blk_q⟩)
    rw [overlay_outside ninf]
    apply hw.view.plain q low
    rintro (hit | ⟨e, hq⟩)
    · exact no (.inl (.inr ⟨E, m, finds, hit⟩))
    · exact no (.inl (.inl ⟨(checked good bs).errno e, (errno_grant finds.2.2.2.2.1 e).2 q hq⟩))
  · intro q low diff
    rw [W'_plain q low] at diff ⊢
    by_cases eqW : overlay out.fresh W q = W q
    · rw [eqW] at diff ⊢
      obtain ⟨hit, there⟩ := hw.view.changed q low diff
      exact ⟨there, (target_access finds hit).2⟩
    · obtain ⟨fr, mfr, i, hi, rfl, byte, _, hval⟩ := overlay_diff fit.apart fresh_low eqW
      have fe := fit.each (fr.at_, fr.bytes.length) (List.mem_map.mpr ⟨fr, mfr, rfl⟩)
      refine ⟨by rw [hval]; rfl, fe.2.2.2.2.1.write i hi, fe.2.2.2.2.1.read.normal i hi,
        (fe.2.2.2.2.2 _ ⟨i, hi, rfl⟩).2.2⟩
  · intro t rg rz fp en th eq walk
    refine ⟨⟨fun hf => fp.trans (owes_K.2.1 hf), ?_⟩, ?_, PagesStay.of_walks walk (th.stays _ (vector_control fp en H.vectors))⟩
    · intro F m' h'
      obtain ⟨y, ok, _, _, regs, fl, left⟩ := deals t rg rz eq F m' h'
      exact ⟨y, ⟨gone, ok⟩, regs, fl, left⟩
    · intro i mi hi
      rw [rg]
      exact hw.keeps i mi hi
  · intro fr mfr i hi
    have low : Untagged (fr.at_ + BitVec.ofNat 64 i) := Library.untagged_at (fresh_low fr mfr) hi
    rw [W'_plain _ low, overlay_inside fit.apart fresh_low mfr hi]
    cases fr.bytes[i]? with
    | none =>
      rw [fresh_W_eq _ ⟨fr, mfr, i, hi, rfl⟩]
      exact (fit.each (fr.at_, fr.bytes.length) (List.mem_map.mpr ⟨fr, mfr, rfl⟩)).2.2.2.2.1.read.present i hi
    | some o =>
      cases o with
      | none =>
        rw [fresh_W_eq _ ⟨fr, mfr, i, hi, rfl⟩]
        exact (fit.each (fr.at_, fr.bytes.length) (List.mem_map.mpr ⟨fr, mfr, rfl⟩)).2.2.2.2.1.read.present i hi
      | some _ => rfl
  · intro y my not_gone q blk
    obtain ⟨low, not_err⟩ := prot_h _ (due_block.1 y my) q blk
    refine ⟨low, ?_⟩
    rw [W'_plain q low]
    have ninf : ¬ InFresh out.fresh q := by
      rintro ⟨fr, mfr, hq⟩
      have fe := fit.each (fr.at_, fr.bytes.length) (List.mem_map.mpr ⟨fr, mfr, rfl⟩)
      obtain ⟨m_y, gy, hqy⟩ := blk
      rcases (fe.2.2.2.2.2 q hq).1 with lib_q | ⟨p, mp, m_p, gp, hqp⟩
      · exact tidy_h.out _ _ gy _ hqy lib_q
      · have ne : y.address v ≠ p := fun eq => not_gone (eq ▸ mp)
        exact tidy_h.apart _ _ _ _ gy gp ne q hqy hqp
    rw [overlay_outside ninf]
    apply hw.view.plain q low
    rintro (⟨area, marea, wr, harea⟩ | ⟨_, herr⟩)
    · exact due_d.2 m finds area marea wr q harea y my blk
    · exact not_err herr

theorem length_ne_cons_of_suffix {c : Call} {k h : History} (hs : k <:+ h) : k ≠ c :: h := by
  intro eq
  have le : k.length ≤ h.length := hs.length_le
  rw [eq] at le
  simp at le
  omega

end BothToldProof

/-- `BothTold`, as stated in `JointClaimTold.lean`. -/
theorem both_told : BothTold := by
  classical
  intro H load k models allowed stack handed sound fair ex bound
  obtain ⟨base, plan, E, s, own, hid, m_held, ready, a, x, how, h, v, may, align,
    ⟨pick, nz, ⟨d_off, md, u_pre, passed, here, go, stays⟩, owed, owes⟩, ans, out_eq, canDeal⟩ := ex
  have mem : a ∈ H.assumed := List.mem_of_getElem? pick.get
  obtain ⟨entry, room, cs, js, ins, ks, out_o, says, lends⟩ := a
  change out_o = .system (.told may align) at out_eq
  subst out_eq
  cases says with
  | library _ => exact False.elim canDeal
  | described _ => exact False.elim canDeal
  | dealing d may' =>
    have may_eq : may = may' := by
      have ok := sound _ mem
      simp only [Assumption.sound, Bool.and_eq_true] at ok
      exact eq_of_beq ok.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    subst may'
    let a : Assumption := ⟨entry, room, cs, js, ins, ks, .system (.told may align), .dealing d may, lends⟩
    have mem_a : a ∈ H.assumed := mem
    have sound_a : Assumption.sound H a = true := sound a mem_a
    have fair_a : Says.Fair (.dealing d may) x := fair.pick pick
    have bound_own : Bounded H own := bounded_of_heap ready.heap ready.starts
    have fh_h : FollowsHistory H models base E s own h := ans.followsHistory
    have tidy_h : own.Tidy h := Following.tidy_suffix fh_h ready.heap.tidy (List.suffix_refl h)
    have err_h : ∀ i < 4, own.bytes h (own.errno + BitVec.ofNat 64 i) :=
      Following.errno_suffix fh_h ready.errno (List.suffix_refl h)
    have bound_h : ∀ p m, own.given h p m → own.whole p → p.toNat + m ≤ 2^55 :=
      Following.bound_suffix fh_h mem_a rfl bound_own (List.suffix_refl h)
    have prot_h : PossibleReturn.Protected own h := by
      rintro p due q ⟨m_p, gp, hqp⟩
      rcases due with zero | ⟨n_p, gn, whole⟩
      · exact absurd zero (tidy_h.pos _ _ gp).1
      have wp := whole p ⟨0, (tidy_h.pos _ _ gn).2, by simp⟩
      constructor
      · have bd := bound_h p m_p gp wp
        obtain ⟨i, hi, rfl⟩ := hqp
        unfold IsaWitness.Release.Export.KitMem.Untagged
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rintro ⟨i, hi, rfl⟩
        exact tidy_h.out _ _ gp _ hqp (err_h i hi)
    obtain ⟨m_in, out, gone, finds, yes, fit, nonempty⟩ := canDeal
    obtain ⟨g, z, W', nd, places, view, deals, fresh_present, kept_may⟩ :=
      BothToldProof.dealing_views_can (a := a) (x := x) mem_a sound_a rfl rfl fair_a owes tidy_h prot_h finds yes fit
    let r₂ : Dealt := ⟨out.fresh.map fun f => (f.at_, f.bytes.length), gone⟩
    have sys_a : a.outside ≠ .quiet := by nofun
    have build : ∃ t₂, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t₂ ∧
        Walks (seeReset v) (seeReset t₂) ∧
        d.Deals x base own h v t₂ r₂ ∧
        (∀ fr ∈ out.fresh, Usable t₂ fr.at_ fr.bytes.length) ∧
        (∀ y ∈ may, y.address v ∉ gone → ∀ q, own.Block h (y.address v) q → memory t₂ q = memory v q) ∧
        ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
          Kept a.outside H.signs how' (a.contract x H.caller base own h) E a.room v t₂ own h := by
      have make : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
          ∃ t₂, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t₂ ∧
            Walks (seeReset v) (seeReset t₂) ∧
            d.Deals x base own h v t₂ r₂ ∧
            (∀ fr ∈ out.fresh, Usable t₂ fr.at_ fr.bytes.length) ∧
            (∀ y ∈ may, y.address v ∉ gone → ∀ q, own.Block h (y.address v) q → memory t₂ q = memory v q) ∧
            Kept a.outside H.signs how' (a.contract x H.caller base own h) E a.room v t₂ own h := by
        intro how' o'
        obtain ⟨t₂, u⟩ := state_can ready.safe o' view.writable (g := g) view.saved (some z)
        have low : t₂.regs._Z[0].extractLsb' 0 64 = z := by simpa [lane] using u.v0
        refine ⟨t₂, u.returned, u.walk, deals t₂ u.regs low u.mem, ?_, ?_,
          .of_quiet a.outside u.returned u.kernel
            (view.kept u.returned u.atHome u.walk u.regs low u.fpcr u.enabled u.thread u.float (fun _ _ => u.key) u.mem)⟩
        · intro fr mfr
          have fe := fit.each (fr.at_, fr.bytes.length) (List.mem_map.mpr ⟨fr, mfr, rfl⟩)
          refine Giving.carry fe.2.2.2.2.1 u.walk fun i hi => ?_
          rw [u.mem _ (Library.untagged_at fe.2.2.1 hi)]
          exact fresh_present fr mfr i hi
        · intro y my ng q blk
          obtain ⟨untag_q, eq_q⟩ := kept_may y my ng q blk
          exact (u.mem q untag_q).trans eq_q
      by_cases call : ∃ how', how' ≠ .last ∧ Owed E s a.entry how' (a.entry.start base s) a.room v
      · obtain ⟨how', ne, o'⟩ := call
        obtain ⟨t₂, ret, walk, dl, us, km, kp⟩ := make how' o'
        exact ⟨t₂, ret, walk, dl, us, km, fun _ _ => kp.how sys_a ne⟩
      · have last : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v → how' = .last :=
          fun how' o' => Classical.byContradiction fun ne => call ⟨how', ne, o'⟩
        obtain ⟨t₂, ret, walk, dl, us, km, kp⟩ := make how owed
        exact ⟨t₂, ret, walk, dl, us, km, fun how' o' => by rw [last how' o', ← last how owed]; exact kp⟩
    obtain ⟨t₂, ret₂, walk₂, deals₂, usable₂, kept_may₂, kept₂⟩ := build
    let c₂ : Call := ⟨k, v, t₂, r₂⟩
    let bs : List (BitVec 64 × Nat × Nat) := out.fresh.map fun f => (f.at_, f.bytes.length, f.bytes.length)
    let own₁ : Own := { own with
      bytes := fun k' q =>
        if k' = c₂ :: h then
          (own.bytes h q ∨ ∃ p ∈ gone, own.Block h p q) ∧ ¬ ∃ b ∈ bs, Claim.bytes b.1 b.2.2 q
        else own.bytes k' q
      given := fun k' p m =>
        if k' = c₂ :: h then
          (own.given h p m ∧ p ∉ gone) ∨ ∃ b ∈ bs, b.1 = p ∧ b.2.2 = m
        else own.given k' p m }
    have own₁_suf : ∀ k', k' <:+ h → own₁.bytes k' = own.bytes k' ∧ own₁.given k' = own.given k' := by
      intro k' hk'
      have ne : k' ≠ c₂ :: h := BothToldProof.length_ne_cons_of_suffix hk'
      exact ⟨funext fun q => by simp [own₁, ne], funext fun p => funext fun m => by simp [own₁, ne]⟩
    have h_ne : h ≠ c₂ :: h := BothToldProof.length_ne_cons_of_suffix (List.suffix_refl h)
    have ans₁ : H.Answered models base E s own₁ h :=
      Header.Answered.congr (own := own) (own' := own₁) rfl rfl
        (fun k' hk' => ⟨(own₁_suf k' hk').1.symm, (own₁_suf k' hk').2.symm⟩) ans
    have own₁_goes : own₁.GoesOn h c₂ a.outside := by
      have hb_h : own₁.bytes h = own.bytes h := (own₁_suf h (List.suffix_refl h)).1
      have hg_h : own₁.given h = own.given h := (own₁_suf h (List.suffix_refl h)).2
      have hblk_h : own₁.Block h = own.Block h := Following.block_eq hg_h
      refine ⟨nd, places, ⟨bs, ?_, ?_, ?_, ?_, ?_⟩, .ofWalks walk₂, ?_⟩
      · simp [bs, r₂, List.map_map]
        rfl
      · intro blk mblk
        obtain ⟨fr, mfr, rfl⟩ := List.mem_map.mp mblk
        have fe := fit.each (fr.at_, fr.bytes.length) (List.mem_map.mpr ⟨fr, mfr, rfl⟩)
        refine ⟨fe.1, fe.2.1, Nat.le_refl _, fe.2.2.1, fe.2.2.2.1, ?_, usable₂ fr mfr⟩
        intro q hq
        rw [hb_h, hblk_h]
        exact ⟨(fe.2.2.2.2.2 q hq).1, (fe.2.2.2.2.2 q hq).2.1⟩
      · have ap := List.pairwise_map.mp fit.apart
        exact List.pairwise_map.mpr ap
      · intro q
        change (if c₂ :: h = c₂ :: h then _ else _) ↔ _
        rw [ite_eq_left rfl, hb_h, hblk_h]
      · intro p m
        change (if c₂ :: h = c₂ :: h then _ else _) ↔ _
        rw [ite_eq_left rfl, hg_h]
      · intro y my ng
        rw [hblk_h]
        exact fun q blk _ => kept_may₂ y my ng q blk
    have fh₁ : FollowsHistory H models base E s own₁ (c₂ :: h) := by
      have hb_h : own.bytes h = own₁.bytes h := (own₁_suf h (List.suffix_refl h)).1.symm
      have hg_h : own.given h = own₁.given h := (own₁_suf h (List.suffix_refl h)).2.symm
      have ctr_eq : a.contract x H.caller base own h = a.contract x H.caller base own₁ h :=
        Following.contract_eq a x H.caller base rfl rfl hb_h hg_h
      refine ⟨ans₁.followsHistory, a, x, pick, ⟨how, owed⟩, ?_, own₁_goes, ?_⟩
      · intro _ how' o'
        rw [← ctr_eq]
        exact Following.kept_congr (own₁ := own) (own₂ := own₁) rfl hb_h hg_h (kept₂ how' o')
      · exact Following.fits_congr (own₁ := own) (own₂ := own₁) rfl hb_h deals₂
    have hb0 : own₁.bytes [] = own.bytes [] := (own₁_suf [] List.nil_suffix).1
    have hg0 : own₁.given [] = own.given [] := (own₁_suf [] List.nil_suffix).2
    have bound₁ : Bounded H own₁ := fun a' ma' t' p m g w => bound_own a' ma' t' p m (hg0 ▸ g) w
    have tidy₁ : own₁.Tidy [] := ready.heap.tidy.congr (fun q => by rw [hb0]) (fun p m => by rw [hg0])
    have err₁ : ∀ i < 4, own₁.bytes [] (own₁.errno + BitVec.ofNat 64 i) := by
      rw [hb0]; exact ready.errno
    obtain ⟨own', he', hw', hsuf', hcomes', _, _, holds', htold'⟩ :=
      own_follows_steps H models base own₁ E s (c₂ :: h) sound fair ready.safe
        (fun a' ma' _ => ready.there a' ma') bound₁ ready.distinct (fun _ => tidy₁) err₁ fh₁
        (fun c m b' hb => by
          rcases List.mem_cons.mp m with rfl | m
          · cases Option.some.inj (pick.get.symm.trans hb)
            exact .of_blocks (.inr rfl)
          · exact passed.called c m b' hb)
    have he'_own : own'.errno = own.errno := he'
    have hw'_eq : own'.whole = own.whole := funext fun q => propext (hw' q)
    have h_suf_c₂ : h <:+ c₂ :: h := List.suffix_cons c₂ h
    have same_on_h : ∀ k', k' <:+ h → own'.bytes k' = own.bytes k' ∧ own'.given k' = own.given k' := by
      intro k' hk'
      obtain ⟨hb_k, hg_k⟩ := hsuf' k' (List.IsSuffix.trans hk' h_suf_c₂)
      obtain ⟨hb1, hg1⟩ := own₁_suf k' hk'
      exact ⟨(funext fun q => propext (hb_k q)).trans hb1,
        (funext fun p => funext fun m => propext (hg_k p m)).trans hg1⟩
    have hb'_0 : own'.bytes [] = own.bytes [] := (same_on_h [] List.nil_suffix).1
    have hg'_0 : own'.given [] = own.given [] := (same_on_h [] List.nil_suffix).2
    have hb'_h : own'.bytes h = own.bytes h := (same_on_h h (List.suffix_refl h)).1
    have hg'_h : own'.given h = own.given h := (same_on_h h (List.suffix_refl h)).2
    have owes' : (a.contract x H.caller base own' h).Owes a.room E v := by
      rw [Following.contract_eq (own₁ := own') (own₂ := own) a x H.caller base he'_own hw'_eq hb'_h hg'_h]
      exact owes
    have leaves_eq : own'.leaves = own.leaves := by
      unfold Own.leaves
      rw [hw'_eq, he'_own]
    have passed' : Passed (H.fars base own' s) E s h u_pre :=
      passed.follows (List.suffix_refl h) fun c k' hck' b hget sys =>
        hcomes' c k' (List.IsSuffix.trans hck' h_suf_c₂) b hget sys
    have comes' : H.ComesTo models base E s own' k a x how h v :=
      ⟨pick, nz, ⟨d_off, md, u_pre, passed', here, go, by rw [leaves_eq]; exact stays⟩, owed, owes'⟩
    have ans' : H.Answered models base E s own' h :=
      Header.Answered.congr (own := own) (own' := own') he'_own.symm hw'_eq.symm
        (fun k' hk' => ⟨(same_on_h k' hk').1.symm, (same_on_h k' hk').2.symm⟩) ans
    have ans_none (stays : a.says.mayEnd = false) : ∃ t r, Returns a.outside E v t r own' h ∧ r.new = [] :=
      htold' k a x pick nz how h v owed owes' stays may align rfl
    have ret₂' : Returns a.outside E v t₂ r₂ own' h :=
      ⟨ret₂, hcomes' c₂ h (List.suffix_refl _) a pick.get sys_a, trivial⟩
    have nonempty' : r₂.new ≠ [] ∨ r₂.gone ≠ [] ∧ a.says.NeverGives x := by
      rcases nonempty with hne | ⟨hgne, ng⟩
      · refine .inl fun emp => hne ?_
        exact List.map_eq_nil_iff.mp emp
      · exact .inr ⟨hgne, ng⟩
    exact ⟨base, plan, E, s, own', hid, m_held, ready.move he' hw'_eq hb'_0 hg'_0 (by unfold Header.fills; rw [bound]; trivial), holds',
      a, x, how, h, v, comes', ans', by split <;> first | trivial | exact ans_none ‹_›, ⟨t₂, r₂, ret₂', nonempty'⟩⟩

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
