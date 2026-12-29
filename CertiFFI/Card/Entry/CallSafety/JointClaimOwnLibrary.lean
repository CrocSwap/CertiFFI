/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimOwn
import CertiFFI.Card.Entry.CallSafety.LibraryCFacts
/-! A possible return for each library contract. Allocation always fails.
This constructs states only. It says nothing about runs of the real functions. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (Untagged InFootX)
set_option autoImplicit false
namespace PossibleReturn

variable {s v t : State} {E : Env} {room : Nat} {c : Library.Contract}
variable {b : Blocks} {own : Own} {h : History}

def ReplyOK (v t : State) : Blocks → Prop
  | .gives _ => arg 64 t 0 = 0
  | .moves .. => arg 64 t 0 = 0 ∧ memory t = memory v ∧ Walks (seeReset v) (seeReset t)
  | _ => True

def Plan (c : Library.Contract) (b : Blocks) (E : Env) (v : State) : Prop :=
  ∃ (x : BitVec 64) (W : Bytes), Writable E v W ∧
    (∀ q, Untagged q → ¬ c.Changes v q → W q = memory v q) ∧
    ∀ t : State, t.regs.gpr[0] = x → (∀ q, Untagged q → memory t q = W q) →
      (W = memory v → memory t = memory v) → Walks (seeReset v) (seeReset t) →
      c.Gives v t ∧ ReplyOK v t b

theorem unchanged (x : BitVec 64)
    (ok : ∀ t : State, t.regs.gpr[0] = x → memory t = memory v → Walks (seeReset v) (seeReset t) →
      c.Gives v t ∧ ReplyOK v t b) : Plan c b E v :=
  ⟨x, memory v, fun _ _ ne => absurd rfl ne, fun _ _ _ => rfl, fun t eq _ same => ok t eq (same rfl)⟩

theorem malloc : Plan (Known.malloc.contract own h) Known.malloc.blocks E v :=
  unchanged 0 fun _ eq _ _ => ⟨trivial, eq⟩

theorem strlen {L : Library.C.Bytes} (due : (Library.C.strlen L).Owes room E v) :
    Plan (Library.C.strlen L) .none E v := by
  obtain ⟨xs, nx, lent⟩ := due
  apply unchanged (BitVec.ofNat 64 xs.length)
  intro t eq _ _
  refine ⟨?_, trivial⟩
  intro ys ny area
  rw [Library.C.string_one ny nx area lent.area.none]
  exact eq

open ReturnState IsaWitness.Release.Export IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Realloc must preserve all readable bytes, including reads through tagged addresses. -/
theorem all_bytes {u : State} (m : (seeReset u).mem = paint v (memory v))
    (cfg : ∀ q, cfgAt (seeReset u) q = cfgAt (seeReset v) q) : memory u = memory v := by
  have same : (seeReset u).mem = (seeReset v).mem := by
    rw [m]
    apply Std.ExtHashMap.ext_getElem?
    intro p
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    refine Classical.byContradiction fun diff => ?_
    obtain ⟨_, hit⟩ := changed diff
    exact hit.2.1 rfl
  funext q
  have phys : memOf (seeReset u) = memOf (seeReset v) := by
    funext a
    simp only [memOf, same]
  simp only [memory, el0ReadByte?, cfg, phys, same]

theorem realize {e : Entry} {how : How} {target : BitVec 64}
    (safe : E.Safe) (o : Owed E s e how target room v)
    {W : Bytes} (w : Writable E v W) {g : Gprs} (high : PreservesHigh v g) :
    ∃ t, Realizes E how v t W g none ∧ (W = memory v → memory t = memory v) := by
  let u := finish v (paint v W) g (vectors v none)
  have key : Pac.SameKey v u := keys
  have hp : Step.Hop (seeReset v) (seeReset u) :=
    hop o w rfl rfl (S3RebuildCfg.cfgAt_of_agree key.1)
  have mem : ∀ x, Untagged x → memory u x = W x := fun _ l => view o w rfl hp l
  refine ⟨u, ⟨⟨rfl, rfl⟩, mem, rfl, high, rfl, result, rfl, simd, .snoc (.refl _) hp,
    floats, key, key.2, rfl, fun back => ?_⟩, ?_⟩
  · obtain ⟨_, _, _, _, _, img⟩ := o.image
    exact cursorAt safe o hp (codeKept safe w hp mem img) (home o back)
  · intro eq
    apply all_bytes _ hp.2
    exact congrArg (paint v) eq


def Plans : Prop := ∀ (f : Known) (own : Own) (h : History) (room : Nat) (E : Env) (v : State),
  (∀ i < 4, own.bytes h (own.errno + BitVec.ofNat 64 i)) →
  (f.contract own h).Owes room E v → Plan (f.contract own h) f.blocks E v

theorem one (plans : Plans) (H : Header) (a : Assumption) (x : a.says.Model)
    (base : BitVec 64) (how : How) (mem : a ∈ H.assumed)
    (sound : Assumption.sound H a = true) (fair : a.says.Fair x)
    (safe : E.Safe) (sys : a.outside = .system b)
    (err : ∀ i < 4, own.bytes h (own.errno + BitVec.ofNat 64 i))
    (o : Owed E s a.entry how (a.entry.start base s) a.room v)
    (due : (a.contract x H.caller base own h).Owes a.room E v) :
    ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧
      Kept a.outside H.signs how (a.contract x H.caller base own h) E a.room v t own h ∧ ReplyOK v t b := by
  obtain ⟨e, room, cs, js, ins, ks, out, says⟩ := a
  change out = .system b at sys
  subst out
  cases says with
  | described d =>
    obtain ⟨t, ret, kept⟩ := never_contradicts H _ x base own E s v how h mem sound rfl fair safe o due
    refine ⟨t, ret, kept, ?_⟩
    cases b with
    | none | takes => trivial
    | gives | moves => simp [Assumption.sound] at sound
  | library f =>
    have facts := Bool.and_eq_true_iff.mp sound
    have blocks : f.blocks = b := by
      have eq : (f.blocks == b) = true := (Bool.and_eq_true_iff.mp facts.2).2
      exact eq_of_beq eq
    have avoids : ∀ r ∈ ks, r ≠ 0 := by
      have all : ks.all (fun r => decide (r < 19) && ![0].contains r) = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp facts.1).1).1).2
      intro r hr eq
      subst r
      have bad := List.all_eq_true.mp all 0 hr
      cases bad
    obtain ⟨x0, W, writes, allowed, gives⟩ := plans f own h room E v err due.1
    let g := v.regs.gpr.set 0 x0
    have high : PreservesHigh v g := by
      intro j hj ge
      simp [g, show 0 ≠ j by omega]
    obtain ⟨t, r, same⟩ := realize safe o writes high
    have first : t.regs.gpr[0] = x0 := by rw [r.regs]; simp [g]
    obtain ⟨ok, answer⟩ := gives t first r.mem same r.walk
    refine ⟨t, r.returned, .of_quiet _ r.returned r.kernel
      (r.kept_quiet ?_ ?_ H.signs own h room), blocks ▸ answer⟩
    · exact fun q low no => allowed q low fun ch => no (.inl ch)
    · refine ⟨ok, ?_, vector_control r.fpcr r.enabled H.vectors⟩
      intro j hj lt
      rw [r.regs]
      simp [g, Ne.symm (avoids j hj)]


theorem calloc : Plan (Known.calloc.contract own h) Known.calloc.blocks E v :=
  unchanged 0 fun _ eq _ _ => ⟨Or.inl eq, eq⟩

theorem realloc : Plan (Known.realloc.contract own h) Known.realloc.blocks E v :=
  unchanged 0 fun _ eq mem walk => ⟨trivial, eq, mem, walk⟩

theorem free : Plan (Known.free.contract own h) Known.free.blocks E v :=
  unchanged v.regs.gpr[0] fun _ _ _ _ => ⟨trivial, trivial⟩

variable {L : Library.C.Bytes}

theorem errnoLocation {p : BitVec 64} (err : ∀ i < 4, L (p + BitVec.ofNat 64 i)) :
    Plan (Library.C.errnoLocation L p) .none E v := by
  apply unchanged p
  intro t eq _ _
  refine ⟨⟨eq, ?_⟩, trivial⟩
  rintro _ ⟨i, hi, rfl⟩
  exact err i hi

theorem strchr (due : (Library.C.strchr L).Owes room E v) :
    Plan (Library.C.strchr L) .none E v := by
  obtain ⟨xs, nx, lent⟩ := due
  apply unchanged (Library.C.firstAt v.regs.gpr[0] (v.regs.gpr[1].setWidth 8) (xs ++ [0#8]))
  intro t eq _ _
  refine ⟨?_, trivial⟩
  intro ys ny area
  rw [Library.C.string_one ny nx area lent.area.none]
  exact eq

theorem no_self (xs : List (BitVec 8)) : ¬ List.Lex (fun a b => a.toNat < b.toNat) xs xs := by
  induction xs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel lt => exact Nat.lt_irrefl _ lt
    | cons lt => exact ih lt

theorem comparison (xs ys : List (BitVec 8)) :
    ∃ x : BitVec 64, ∀ t : State, t.regs.gpr[0] = x → Library.Order t xs ys := by
  by_cases eq : xs = ys
  · subst ys
    refine ⟨0, fun t h => ⟨?_, ?_⟩⟩
    · rw [h]
      exact iff_of_true (by decide) rfl
    · rw [h]
      exact iff_of_false (by decide) (no_self xs)
  by_cases lt : List.Lex (fun a b => a.toNat < b.toNat) xs ys
  · refine ⟨-1, fun t h => ⟨?_, ?_⟩⟩
    · rw [h]
      exact iff_of_false (by decide) eq
    · rw [h]
      exact iff_of_true (by decide) lt
  · refine ⟨1, fun t h => ⟨?_, ?_⟩⟩
    · rw [h]
      exact iff_of_false (by decide) eq
    · rw [h]
      exact iff_of_false (by decide) lt

theorem strcmp (due : (Library.C.strcmp L).Owes room E v) :
    Plan (Library.C.strcmp L) .none E v := by
  obtain ⟨xs, ys, nx, ny, ax, ay⟩ := due
  obtain ⟨x, ok⟩ := comparison xs ys
  apply unchanged x
  intro t eq _ _
  refine ⟨?_, trivial⟩
  intro us ws nu nw au aw
  rw [Library.C.string_one nu nx au ax.area.none, Library.C.string_one nw ny aw ay.area.none]
  exact ok t eq

theorem area_eq {p : BitVec 64} {xs ys : List (BitVec 8)}
    (a : Library.Area 0 v p xs) (d : Library.Area room v p ys)
    (len : xs.length = ys.length) : xs = ys := by
  apply List.ext_getElem len
  intro i hi hj
  exact Option.some.inj ((a.byte hi).symm.trans (d.byte hj))

theorem memcmp (due : (Library.C.memcmp L).Owes room E v) :
    Plan (Library.C.memcmp L) .none E v := by
  obtain ⟨xs, ys, lx, ly, ax, ay⟩ := due
  obtain ⟨x, ok⟩ := comparison xs ys
  apply unchanged x
  intro t eq _ _
  refine ⟨?_, trivial⟩
  intro us ws au aw lu lw
  rw [area_eq au ax.area (lu.trans lx.symm), area_eq aw ay.area (lw.trans ly.symm)]
  exact ok t eq

theorem write_target {p : BitVec 64} {n : Nat} (space : Library.Space room E v p n)
    (source : Nat → Option (BitVec 8)) (total : ∀ i < n, (source i).isSome) :
    ∃ W : Bytes, Writable E v W ∧ (∀ q, ¬ InFootX p n q → W q = memory v q) ∧
      ∀ t : State, (∀ q, Untagged q → memory t q = W q) →
        ∀ i < n, memory t (p + BitVec.ofNat 64 i) = source i := by
  classical
  let W : Bytes := fun q => if InFootX p n q then source (q.toNat - p.toNat) else memory v q
  have outside (q) (no : ¬ InFootX p n q) : W q = memory v q := ite_eq_right no
  have inside (i) (hi : i < n) : W (p + BitVec.ofNat 64 i) = source i := by
    have hit : InFootX p n (p + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
    have low := space.low
    unfold W
    rw [ite_eq_left hit, BitVec.toNat_add, BitVec.toNat_ofNat]
    congr 1
    omega
  refine ⟨W, ?_, outside, fun t mem i hi =>
    (mem _ (Library.untagged_at space.low hi)).trans (inside i hi)⟩
  intro q low diff
  have hit : InFootX p n q := Classical.byContradiction fun no => diff (outside q no)
  obtain ⟨i, hi, rfl⟩ := hit
  have ok := space.write i hi
  refine ⟨by rw [inside i hi]; exact total i hi, p + BitVec.ofNat 64 i, 1,
    ⟨⟨?_, ok.normal⟩, ?_, ok.inW⟩, ⟨0, by decide, by simp⟩⟩
  · unfold Untagged at low
    omega
  · intro j hj
    obtain rfl : j = 0 := by omega
    simpa using ok.access

theorem copy (due : (Library.C.memmove L).Owes room E v) :
    Plan (Library.C.memmove L) .none E v := by
  obtain ⟨⟨xs, len, lent⟩, dest⟩ := due
  have read (i) (hi : i < v.regs.gpr[2].toNat) :
      (memory v (v.regs.gpr[1] + BitVec.ofNat 64 i)).isSome := by
    rw [lent.area.byte (show i < xs.length by rw [len]; exact hi)]
    rfl
  obtain ⟨W, writes, same, result⟩ := write_target dest.space
    (fun i => memory v (v.regs.gpr[1] + BitVec.ofNat 64 i)) read
  exact ⟨v.regs.gpr[0], W, writes, fun q _ no => same q fun hit => no (.inl hit),
    fun t eq mem _ _ => ⟨⟨eq, result t mem⟩, trivial⟩⟩

theorem memset (due : (Library.C.memset L).Owes room E v) :
    Plan (Library.C.memset L) .none E v := by
  obtain ⟨W, writes, same, result⟩ := write_target due.space
    (fun _ => some (v.regs.gpr[1].setWidth 8)) (fun _ _ => rfl)
  exact ⟨v.regs.gpr[0], W, writes, fun q _ no => same q fun hit => no (.inl hit),
    fun t eq mem _ _ => ⟨⟨eq, result t mem⟩, trivial⟩⟩

theorem plans : Plans := by
  intro f own h room E v err due
  cases f with
  | malloc => exact malloc
  | calloc => exact calloc
  | realloc => exact realloc
  | free => exact free
  | errnoLocation => exact errnoLocation err
  | strlen => exact strlen due
  | strcmp => exact strcmp due
  | strchr => exact strchr due
  | memcmp => exact memcmp due
  | memmove => exact copy due
  | memcpy => exact copy (L := own.bytes h) (room := room) due.1
  | memset => exact memset due

end PossibleReturn
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
