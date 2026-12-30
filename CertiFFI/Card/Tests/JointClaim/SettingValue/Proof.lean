/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SettingValue.Entry
import CertiFFI.Card.Entry.CallSafety.StructRules
import CertiFFI.Card.Entry.CallSafety.WorksRules
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
/-! What the claim supplies (`StructsGiven`, `ArrayGiven`, areas that lie apart) in the words of the proof, and the theorem. CONDITIONAL on `strcmp`. -/
noncomputable section
namespace CertiFFI.Card.Tests.SettingValue
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Joint (Rest CallSite Far History Comes Owed Behaves Known Own)
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Library
open IsaWitness.Release.Export.Entry.CallSafety.Claim.Library (Frame)
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
open Steps.setting_value

/-! ## 1. Areas -/
theorem apart_first {a b : BitVec 64} {n m : Nat} (small : n ≤ 2^55) (h : Versions.Apart a n b m) : ∀ q, bytes b m q → ¬ InFootX a n q := by
  rintro q ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
  have far := h i hi
  rw [e, BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at far
  omega
/-- The first area is written: every other one lies apart from it. -/
theorem apart_all {a : BitVec 64} {n : Nat} {all : List Area} (h : ApartAll [] (⟨true, a, n⟩ :: all)) {b : Area} (mem : b ∈ all) : Versions.Apart a n b.start b.size := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  rcases h 0 (i + 1) (by simp) (by simpa using hi) (by omega) with x | x | x | x
  · exact absurd x.1 (by simp)
  · simpa using x
  · exact absurd x.1 (by simp)
  · exact absurd x (by simp)

/-! ## 2. A text -/
/-- A text in the words of the claim: its last byte is the 0. -/
theorem str_of {L : BitVec 64 → Prop} {E : Env} {s : State} {pl : Place} {xs : List (BitVec (1 * 8))} (g : ArrayGiven ⟨1, pl, .upTo [(0, 0)] none, .read⟩ E s xs) (there : pl.address s ≠ 0)
    (clear : ∀ q, bytes (pl.address s) xs.length q → ¬ Library.Stack 544 s q ∧ ¬ L q) :
    ∃ ys : List (BitVec 8), xs = ys ++ [0#8] ∧ Str L s (pl.address s) ys := by
  obtain ⟨before, last, eq, inner, ends⟩ := g.count
  cases last with
  | none => exact absurd ends (by simp)
  | some z =>
    have zero : z = 0#8 := by
      rcases ends with h | ⟨r, h, _, le⟩
      · exact absurd h (by simp)
      · obtain rfl : r = (0, 0) := by simpa using h
        exact BitVec.eq_of_toNat_eq (Nat.le_zero.mp le)
    have whole : xs = before ++ [0#8] := by rw [eq, zero]; rfl
    subst whole
    obtain ⟨grant, words⟩ := g.read (Or.inl rfl)
    have low := g.low
    refine ⟨before, rfl, ⟨fun b mem z => inner b mem (Or.inr ⟨(0, 0), by simp, by simp, by rw [z]; exact Nat.le_refl 0⟩), there, by simpa using low, fun i h => ?_, fun i h => clear _ ⟨i, h, rfl⟩⟩⟩
    have r := (grant.sub i 1 (by simp at h ⊢; omega)).readOK (V := memory s) (d := (before ++ [0#8])[i]) (by have w := StoreLoop.Words.get words h; rwa [Nat.one_mul] at w)
    exact r

/-! ## 3. The entries -/
def ptrOf (e : StructRow settings) : BitVec 64 := (show Vector (BitVec 64) 1 from e.fields.1)[0]
/-- One struct in the words of the proof. -/
def item (e : StructRow settings) : Item := ⟨ptrOf e, valueOf e, (show List (BitVec 8) from e.texts.headD []).dropLast⟩

theorem first_pick (name : List (BitVec 8)) : (rows : List (StructRow settings)) → (∀ e ∈ rows, ∃ ys : List (BitVec 8), e.texts = [ys ++ [0#8]]) →
    first (name ++ [0#8]) rows = pick name (rows.map item)
  | [], _ => rfl
  | e :: more, h => by
    obtain ⟨ys, hy⟩ := h e (by simp)
    have text : (item e).text = ys := by unfold item; rw [hy]; exact List.dropLast_concat
    have rest := first_pick name more fun e he => h e (by simp [he])
    show (if e.texts = [name ++ [0#8]] then valueOf e else first (name ++ [0#8]) more) = if (item e).text = name then valueOf e else pick name (more.map item)
    rw [rest, text, hy]
    by_cases same : ys = name
    · rw [ite_eq_left same, ite_eq_left (by rw [same])]
    · rw [ite_eq_right same, ite_eq_right fun z => same (List.append_cancel_right (List.cons.inj z).1)]

variable {E : Env} {s : State} {rows : List (StructRow settings)}

theorem base_eq (s : State) : settings.first.base s = s.regs.gpr[0] := arg_64 s 0 (by decide)
/-- The two numbers of struct `i`. -/
theorem fields_of (g : StructsGiven settings E s rows) (there : s.regs.gpr[0] ≠ 0#64) (i : Nat) (h : i < rows.length) :
    ReadOK s (memory s) (s.regs.gpr[0] + BitVec.ofNat 64 (16 * i)) 8 (ptrOf rows[i]) ∧ ReadOK s (memory s) (s.regs.gpr[0] + BitVec.ofNat 64 (16 * i + 8)) 8 (valueOf rows[i]) := by
  have b := g.each i h
  have at_ : (settings.at i).base s = s.regs.gpr[0] + BitVec.ofNat 64 (16 * i) := by
    rw [settings.at_base s i (by rw [base_eq]; exact there), base_eq]
  obtain ⟨grant, holds, _⟩ := b.read (Or.inl rfl)
  rw [at_] at grant holds
  have one := holds.1 0 (by decide)
  have two := holds.2.1 0 (by decide)
  have r1 := (grant.sub 0 8 (show 0 + 8 ≤ 16 by decide)).readOK (V := memory s) (d := ptrOf rows[i]) one
  have r2 := (grant.sub 8 8 (show 8 + 8 ≤ 16 by decide)).readOK (V := memory s) (d := valueOf rows[i]) two
  rw [BitVec.add_zero] at r1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at r2
  exact ⟨r1, r2⟩
/-- Where the text of struct `i` stands. -/
theorem text_at (g : StructsGiven settings E s rows) (there : s.regs.gpr[0] ≠ 0#64) (i : Nat) (h : i < rows.length) : (settings.text i 0).place.address s = ptrOf rows[i] := by
  have at_ : (settings.at i).base s = s.regs.gpr[0] + BitVec.ofNat 64 (16 * i) := by
    rw [settings.at_base s i (by rw [base_eq]; exact there), base_eq]
  have some := (g.each i h).some
  show (if (settings.at i).base s = 0 then 0 else number (memory s) ((settings.at i).base s + BitVec.ofNat 64 0) 8) = _
  rw [ite_eq_right some, at_, BitVec.add_zero]
  exact number_of_view (fields_of g there i h).1.bytes
theorem not_null (g : StructsGiven settings E s rows) (there : s.regs.gpr[0] ≠ 0#64) (i : Nat) (h : i < rows.length) : ptrOf rows[i] ≠ 0#64 := by
  have at_ : (settings.at i).base s = s.regs.gpr[0] + BitVec.ofNat 64 (16 * i) := by
    rw [settings.at_base s i (by rw [base_eq]; exact there), base_eq]
  have c := g.count.1 i h
  rw [at_, BitVec.add_zero, number_of_view (fields_of g there i h).1.bytes] at c
  exact fun z => c (Or.inr ⟨(0, 0), by simp, by simp, by rw [z]; exact Nat.le_refl 0⟩)
/-- The first field of the end entry is 0 and can be read. -/
theorem last_of (g : StructsGiven settings E s rows) (there : s.regs.gpr[0] ≠ 0#64) : ReadOK s (memory s) (s.regs.gpr[0] + BitVec.ofNat 64 (16 * rows.length)) 8 (0#64 : BitVec 64) := by
  have at_ : (settings.at rows.length).base s = s.regs.gpr[0] + BitVec.ofNat 64 (16 * rows.length) := by
    rw [settings.at_base s _ (by rw [base_eq]; exact there), base_eq]
  obtain ⟨_, stop, grant⟩ := g.count
  rw [at_, BitVec.add_zero] at stop grant
  have zero : number (memory s) (s.regs.gpr[0] + BitVec.ofNat 64 (16 * rows.length)) 8 = 0#64 := by
    rcases stop with h | ⟨r, h, _, le⟩
    · exact absurd h (by simp)
    · obtain rfl : r = (0, 0) := by simpa using h
      exact BitVec.eq_of_toNat_eq (Nat.le_zero.mp le)
  refine grant.readOK ?_
  rw [← zero]
  exact Versions.View.packWord fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (grant.present i hi)
    show memory s _ = some ((memory s _).getD 0)
    rw [show memory s (s.regs.gpr[0] + BitVec.ofNat 64 (16 * rows.length) + BitVec.ofNat 64 i) = some b from hb]; rfl

/-- The area of the text of struct `i` is one of the areas. -/
theorem text_area (g : StructsGiven settings E s rows) (there : s.regs.gpr[0] ≠ 0#64) (i : Nat) (h : i < rows.length) {xs : List (BitVec 8)} (tx : rows[i].texts = [xs]) :
    (⟨false, ptrOf rows[i], xs.length⟩ : Area) ∈ textAreas s [settings] (rows, ()) := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr h, List.mem_map.mpr ⟨0, by simp, ?_⟩⟩)
  rw [List.getElem?_eq_getElem h]
  show (⟨false, (settings.text i 0).place.address s, (rows[i].texts.getD 0 []).length⟩ : Area) = _
  rw [text_at g there i h, tx]; rfl

/-! ## 4. The premises of the claim -/
theorem given_of {own : Own} {P : BitVec 64 → Prop} {xs : List (BitVec (1 * 8))} {all : List Area} (stack : StackGiven 544 E s) (n0 : s.regs.gpr[0] ≠ 0#64) (n1 : s.regs.gpr[1] ≠ 0#64)
    (name : ArrayGiven key E s xs) (g : StructsGiven settings E s rows) (apart : ApartAll [] (⟨true, below s 544, 544⟩ :: all)) (away : ∀ a ∈ (⟨true, below s 544, 544⟩ : Area) :: all, ∀ q, bytes a.start a.size q → ¬ own.whole q)
    (scope : ∀ a ∈ (⟨true, below s 544, 544⟩ : Area) :: all, ∀ q, bytes a.start a.size q → P q)
    (m1 : (⟨false, arg 64 s 1, 1 * xs.length⟩ : Area) ∈ all) (m2 : ∀ a ∈ Memory.structAreas s [settings] (rows, ()), a ∈ all) (m3 : ∀ a ∈ textAreas s [settings] (rows, ()), a ∈ all) :
    ∃ ys : List (BitVec 8), xs = ys ++ [0#8] ∧ (∀ e ∈ rows, ∃ zs : List (BitVec 8), e.texts = [zs ++ [0#8]]) ∧ Given own.whole P E s (rows.map item) ys := by
  have clear : ∀ a ∈ all, ∀ q, bytes a.start a.size q → ¬ Library.Stack 544 s q ∧ ¬ own.whole q :=
    fun a mem q in_ => ⟨apart_first (by decide) (apart_all apart mem) q in_, away a (by simp [mem]) q in_⟩
  have x1 : arg 64 s 1 = s.regs.gpr[1] := arg_64 s 1 (by decide)
  obtain ⟨ys, hy, strn⟩ := str_of (L := own.whole) name (by show arg 64 s 1 ≠ 0; rw [x1]; exact n1) (fun q in_ => clear _ m1 q (by rw [Nat.one_mul]; exact in_))
  have texts : ∀ i (h : i < rows.length), ∃ zs : List (BitVec 8), rows[i].texts = [zs ++ [0#8]] ∧ Str own.whole s (ptrOf rows[i]) zs := by
    intro i h
    obtain ⟨len, each⟩ := g.texts i h
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp len
    have a := each 0 (by decide) (by rw [ht]; exact Nat.one_pos)
    simp only [ht, List.getElem_cons_zero] at a
    have at_ := text_at g n0 i h
    obtain ⟨zs, hz, str⟩ := str_of (L := own.whole) (pl := (settings.text i 0).place) a (by rw [at_]; exact not_null g n0 i h)
      (fun q in_ => clear _ (m3 _ (text_area g n0 i h ht)) q (by rw [at_] at in_; exact in_))
    exact ⟨zs, by rw [ht, hz], at_ ▸ str⟩
  have inList : ∀ q, ListBytes s.regs.gpr[0] (rows.map item) q → ∃ a ∈ Memory.structAreas s [settings] (rows, ()), bytes a.start a.size q := by
    rintro q ⟨j, hj, rfl⟩
    rw [List.length_map] at hj
    by_cases lt : j < 16 * rows.length
    · exact ⟨⟨false, settings.first.base s, 16 * rows.length⟩, List.mem_append_left _ (by simp [StructArray.areas, Use.writes]), j, lt, by rw [base_eq]⟩
    · refine ⟨⟨false, (settings.at rows.length).base s + BitVec.ofNat 64 0, 8⟩, List.mem_append_left _ (by simp [StructArray.areas]), j - 16 * rows.length, by show _ < 8; omega, ?_⟩
      show _ = (settings.at rows.length).base s + BitVec.ofNat 64 0 + _
      rw [settings.at_base s _ (by rw [base_eq]; exact n0), base_eq, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      show j = 16 * rows.length + _
      omega
  have low := g.low
  rw [base_eq] at low
  have al := g.aligned
  rw [base_eq] at al
  have fr : ∀ q, Frame 32 s q → bytes (below s 544) 544 q := fun q f => Library.frame_stack (F := 32) (room := 512) f
  refine ⟨ys, hy, fun e he => ?_, stack, fun q f => scope _ (List.mem_cons_self ..) q (fr q f), fun q lb => ?_, fun q f => away _ (List.mem_cons_self ..) q (fr q f), ⟨?_, al, fun i h => ?_, fun i h => ?_, fun i h => ?_, ?_, fun q lb => ?_⟩, fun i h => ?_, x1 ▸ strn⟩
  · obtain ⟨i, h, rfl⟩ := List.getElem_of_mem he
    exact ⟨_, (texts i h).choose_spec.1⟩
  · obtain ⟨a, mem, in_⟩ := inList q lb
    exact scope a (by simp [m2 a mem]) q in_
  · rw [List.length_map]
    have : settings.first.size * (rows.length + 1) = 16 * rows.length + 16 := rfl
    omega
  · rw [List.length_map] at h; rw [List.getElem_map]; exact (fields_of g n0 i h).1
  · rw [List.length_map] at h; rw [List.getElem_map]; exact (fields_of g n0 i h).2
  · rw [List.length_map] at h; rw [List.getElem_map]; exact not_null g n0 i h
  · rw [List.length_map]; exact last_of g n0
  · obtain ⟨a, mem, in_⟩ := inList q lb
    exact clear a (m2 a mem) q in_
  · rw [List.length_map] at h
    obtain ⟨zs, tx, str⟩ := texts i h
    rw [List.getElem_map]
    have text : (item rows[i]).text = zs := by unfold item; rw [tx]; exact List.dropLast_concat
    rw [text]; exact str

/-! ## 5. The theorem -/
open CertiFFI.Card.Entry.CallSafety.Claim.Joint (WorksJoint exactly Header Assumption follows_none)
/-- All areas of the claim, written out. -/
theorem ours (s : State) (own : Own) (h : Joint.Hidden header.guard) (m : header.Held) : header.allAreas 0 s h 544 m ++ header.errnoArea own =
    ⟨true, below s 544, 544⟩ :: ⟨false, arg 64 s 1, 1 * m.arrays.1.length⟩ :: (Memory.structAreas s [settings] (m.structs.1, ()) ++ textAreas s [settings] (m.structs.1, ())) := by
  have e : header.allAreas 0 s h 544 m ++ header.errnoArea own =
    (⟨true, below s 544, 544⟩ :: ⟨false, arg 64 s 1, 1 * m.arrays.1.length⟩ :: ((Memory.structAreas s [settings] (m.structs.1, ()) ++ textAreas s [settings] (m.structs.1, ())) ++ [])) ++ [] := rfl
  rw [e, List.append_nil, List.append_nil]

theorem works : WorksJoint header ((), ()) 0 allowed (fun _ _ => 544) none (exactly value) := by
  refine ⟨by intro e he; simp at he, ?_⟩
  intro plan E s l good det start own h m hs pre
  obtain ⟨_, ⟨asm, _⟩, _, given, ⟨n0, n1⟩, stack, apart, lib, away, _⟩ := pre
  have n0 : s.regs.gpr[0] ≠ 0#64 := by have z := n0; change arg 64 s 0 ≠ 0 at z; rwa [arg_64 s 0 (by decide)] at z
  have n1 : s.regs.gpr[1] ≠ 0#64 := by have z := n1; change arg 64 s 1 ≠ 0 at z; rwa [arg_64 s 1 (by decide)] at z
  obtain ⟨_, _, _, _, _, _, ⟨name, _⟩, _, _, _, ⟨structs, _⟩, _⟩ := given
  obtain ⟨lasting, starts⟩ := lib rfl
  have away := away rfl
  have stack : StackGiven 544 E s := stack (show (544 : Nat) ≠ 0 by decide)
  have same : ∀ h q, own.bytes h q ↔ own.whole q := fun h q => ((lasting rfl [] h).1 q).trans (starts q).symm
  obtain ⟨code, _, assume⟩ := asm (show (0 + BitVec.ofNat 64 0x10008880 : BitVec 64) ≠ 0#64 by decide)
  have apart : ApartAll [] (header.allAreas 0 s h 544 m ++ header.errnoArea own) := apart
  have away : ∀ a ∈ header.allAreas 0 s h 544 m ++ header.errnoArea own, ∀ q, bytes a.start a.size q → ¬ own.whole q :=
    fun a mem => away a (by rw [show header.errnoArea own = [] from rfl, List.append_nil] at mem; exact mem)
  rw [ours] at apart away
  obtain ⟨ys, hy, texts, given⟩ := given_of (own := own) (P := InAreas (header.allAreas 0 s h 544 m ++ header.errnoArea own)) stack n0 n1 name structs apart away
    (fun a mem q in_ => ⟨a, by rw [ours]; exact mem, in_⟩) (List.mem_cons_self ..) (fun a mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem)) (fun a mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem))
  refine Rest.ends (far := Assumption.far 0 own s strcmp) (more := []) (out := initial s) start (startSnap s) fun low link => ?_
  refine from_entry l good det given same (fun hist v c o w => ?_) (fun out sp => ?_) (fun hist out e => ?_)
  · have b := (assume .call 0x1000081c (List.mem_singleton.mpr rfl) hist v c o ⟨w, trivial⟩ nofun).1
    exact ⟨b.1, fun t r ret => ⟨{ (b.2 t r ret).1 with gives := (b.2 t r ret).1.gives.1, same := fun q u no far => (b.2 t r ret).1.same q u (fun c => c.elim no False.elim) far }, (b.2 t r ret).2⟩⟩
  · have small := stack.low
    have r := Library.Site.of (F := 32) (room := 512) (library := [strcmpPC]) (target := strcmpPC) (i := 11) (out := out) l good (by decide +kernel) code (List.mem_singleton.mpr rfl) stack sp (by decide) (by decide) (by decide)
    have at11 : Layout.pc image.setting_valuePC listing 11 = callPC := by decide +kernel
    exact ⟨⟨_, rfl, rfl, rfl, rfl, by show callPC ∈ [(0 + BitVec.ofNat 64 0x1000081c : BitVec 64)]; decide⟩, at11 ▸ r.row, at11 ▸ r.resume, r.stack, r.below, r.level⟩
  · refine Rest.finish good det (Layout.checkedRet l (i := 16) (by decide +kernel)) low link e.link fun t pc floats snap => ?_
    have x0 : reg 64 out.g 0 = first m.arrays.1 m.structs.1 := by
      rw [reg_low out.g 0 (by decide) (by decide), BitVec.extractLsb'_eq_self]
      exact e.x0.trans (by rw [show m.arrays.1 = ys ++ [0#8] from hy]; exact (first_pick ys _ texts).symm)
    refine ⟨fun _ => follows_none rfl _ _ _ _ _ _ _, _, rfl, fun _ => ⟨pc, floats⟩, out.g, out.V, rfl, ⟨snap.1, snap.2.1, snap.2.2.1.trans e.sp, trivial, snap.2.2.2.2⟩,
      fun j hj ge ne => e.kept j hj (by have : 18 ≤ j := ge; omega), rfl, ?_, by simp, trivial, trivial, ?_, ?_⟩
    · exact x0
    · intro q far no
      exact e.mem q (fun st => far ⟨true, below s 544, 544⟩ (by show _ ∈ header.allAreas 0 s h 544 m ++ header.errnoArea own; rw [ours]; exact List.mem_cons_self ..) rfl st) no
    · exact ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
end CertiFFI.Card.Tests.SettingValue
end
