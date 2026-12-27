/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointWrite

/-! A callee with ANY number of structs. Each comes from one struct of the caller, all of it or a part (`Hand`). Two of them may come from the same
struct of the caller if they do not overlap there, or if the callee writes neither (`NoMeet`, which Lean computes). `callHandsAt` is the call; the lemmas
about `Hand` supply its premises. What a struct of the caller holds afterwards: `Mid.start`, one `Mid.step` for each part that the callee wrote, `Mid.finish`. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Release.Export.KitMem (Untagged)
open Claim (Code Loaded only)
open Claim.Memory PathCall
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {base target pc next : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i F N most kept : Nat}
  {f : Code} {reaches fs : List Code} {s u v : State} {out w : StateSnap} {rest : List Area} {bs cs : List Block}
  {inputs : List RegBits} {answer : Answer} {results : List RegBits} {Regs : StateSnap → Prop}

/-- The callee's struct `c`, which it finds in x`r`, is the caller's struct `b` from byte `off` on. `b` is the `m`-th area behind the caller's stack.
`x` is what `b` holds at the call, `y` the same in the fields of `c`. -/
structure Hand (E : Env) (s : State) (rest : List Area) (Regs : StateSnap → Prop) (c b : Block) (r off m : Nat) (x : Contents b.parts)
    (y : Contents c.parts) : Prop where
  place : c.place = .reg r
  ne : r ≠ 30
  tight' : c.loose = false
  given : ∃ x₀, BlockGiven b E s x₀
  use : b.use = .read ∨ b.use = .update
  may : c.use ≠ .read → b.use ≠ .read
  tight : b.loose = false
  area : rest[m]? = some (areaOf s b)
  part : off + c.size ≤ b.size
  unit : b.align % c.align = 0
  lane : off % c.align = 0
  insideB : Inside b.size b.parts
  inside : Inside c.size c.parts
  fields : FieldsOf off b.parts c.parts
  valid : Valid c.parts y
  holds : ∀ V, Claim.Memory.Holds V (b.base s) b.parts x → Claim.Memory.Holds V (b.base s + BitVec.ofNat 64 off) c.parts y
  reg : ∀ out, Regs out → Claim.reg 64 out.g r = b.base s + BitVec.ofNat 64 off

section
variable {c b : Block} {r off m : Nat} {x : Contents b.parts} {y : Contents c.parts}

theorem Hand.start (h : Hand E s rest Regs c b r off m x y) (known : Regs out) (enter : Entry E target pc s out v) :
    c.base v = b.base s + BitVec.ofNat 64 off := by
  rw [Block.base, h.place]
  exact (enter.argAt h.ne 64).trans (h.reg out known)

/-- The callee may rely on its struct. -/
theorem Hand.pass (h : Hand E s rest Regs c b r off m x y) (known : Regs out) (enter : Entry E target pc s out v) (now : BlockHolds s b out.V x) :
    BlockGiven c (only E fs next) v y := by
  obtain ⟨x₀, given⟩ := h.given
  exact passNow enter given h.use now h.tight h.may h.place h.ne (h.reg out known) h.part h.unit h.lane h.inside (h.holds _ now.parts) h.valid

/-- Where an area of the callee lies: in the caller's area number `p.1`, from byte `p.2.1` on, `p.2.2` bytes. -/
def Lies (rest : List Area) (a : Area) (p : Nat × Nat × Nat) : Prop := ∃ hm : p.1 < rest.length, (a.written = true → rest[p.1].written = true) ∧
  a.start = rest[p.1].start + BitVec.ofNat 64 p.2.1 ∧ a.size = p.2.2 ∧ p.2.1 + p.2.2 ≤ rest[p.1].size ∧ rest[p.1].size ≤ 2^55

theorem Lies.within {a : Area} {p : Nat × Nat × Nat} (h : Lies rest a p) : ∃ hm : p.1 < rest.length, Within a rest[p.1] := by
  obtain ⟨hm, wr, start, size, fit, _⟩ := h
  refine ⟨hm, wr, ?_⟩
  rintro q ⟨k, hk, rfl⟩
  exact ⟨p.2.1 + k, by omega, by rw [start, BitVec.add_assoc, ← BitVec.ofNat_add]⟩

/-- Two areas of the callee in one area of the caller that do not overlap there. -/
theorem Lies.apart {a c : Area} {p q : Nat × Nat × Nat} (h : Lies rest a p) (g : Lies rest c q) (one : p.1 = q.1)
    (far : p.2.1 + p.2.2 ≤ q.2.1 ∨ q.2.1 + q.2.2 ≤ p.2.1) : Versions.Apart a.start a.size c.start c.size := by
  obtain ⟨hm, _, start, size, fit, small⟩ := h
  obtain ⟨hm', _, start', size', fit', _⟩ := g
  obtain ⟨m, o, n⟩ := p
  obtain ⟨m', o', n'⟩ := q
  dsimp only at *
  subst one
  refine apart_iff.mpr fun k hk near => ?_
  obtain ⟨i, hi, e⟩ : Claim.bytes a.start a.size _ := near
  rw [start, start'] at e
  have e := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
  omega

theorem Hand.lies (h : Hand E s rest Regs c b r off m x y) (known : Regs out) (enter : Entry E target pc s out v) :
    Lies rest ⟨c.use.writes, c.base v, c.size⟩ (m, off, c.size) := by
  obtain ⟨hm, area⟩ := List.getElem?_eq_some_iff.mp h.area
  obtain ⟨x₀, given⟩ := h.given
  have low := given.low
  have part := h.part
  refine ⟨hm, fun wr => ?_, ?_, rfl, ?_, ?_⟩
  · have := h.may (by intro e; rw [show (⟨c.use.writes, c.base v, c.size⟩ : Area).written = c.use.writes from rfl, e] at wr; exact absurd wr (by decide))
    rw [area]
    show b.use.writes = true
    rcases h.use with e | e
    · exact absurd e this
    · rw [e]; rfl
  · rw [area]; exact h.start known enter
  · rw [area]; exact part
  · rw [area]; show b.size ≤ 2^55; omega
end

/-- The same bundle; `rest` and `Regs` are read off the cut. For the generator. -/
theorem Hand.at' {c b : Block} {r off m : Nat} {x : Contents b.parts} {y : Contents c.parts} {xs : AllContents bs} {a : Area}
    (_ : CutAll E s bs (a :: rest) pc xs Regs u) (h : Hand E s rest Regs c b r off m x y) : Hand E s rest Regs c b r off m x y := h

/-! ## Spots: for each area of the callee the place in the caller's areas -/

abbrev spot (ps : List (Nat × Nat × Nat)) (j : Nat) : Nat × Nat × Nat := ps.getD j (0, 0, 0)

def Owns (rest : List Area) : List Area → List (Nat × Nat × Nat) → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: ds, p :: ps => Lies rest a p ∧ Owns rest ds ps

theorem owns_get : (ds : List Area) → (ps : List (Nat × Nat × Nat)) → Owns rest ds ps → ∀ j (hj : j < ds.length), Lies rest ds[j] (spot ps j)
  | _ :: _, _ :: _, h, 0, _ => h.1
  | _ :: ds, _ :: ps, h, j + 1, hj => owns_get ds ps h.2 j (Nat.lt_of_succ_lt_succ hj)

/-- Two areas in one area of the caller are both only read, or do not overlap. `ws` says which areas of the callee are written. -/
def NoMeet (ws : List Bool) (ps : List (Nat × Nat × Nat)) : Prop :=
  ∀ a ∈ List.range ws.length, ∀ b ∈ List.range ws.length, a ≠ b → (spot ps a).1 = (spot ps b).1 → (ws.getD a true = false ∧ ws.getD b true = false) ∨
    (spot ps a).2.1 + (spot ps a).2.2 ≤ (spot ps b).2.1 ∨ (spot ps b).2.1 + (spot ps b).2.2 ≤ (spot ps a).2.1
instance (ws : List Bool) (ps : List (Nat × Nat × Nat)) : Decidable (NoMeet ws ps) := by unfold NoMeet; infer_instance
/-- All that the callee writes in the caller's area `k` is in `done`. -/
def Settled (ws : List Bool) (ps : List (Nat × Nat × Nat)) (k : Nat) (done : List (Nat × Nat)) : Prop :=
  ∀ j ∈ List.range ws.length, (spot ps j).1 = k → ws.getD j true = true → (spot ps j).2 ∈ done
instance (ws : List Bool) (ps : List (Nat × Nat × Nat)) (k : Nat) (done : List (Nat × Nat)) : Decidable (Settled ws ps k done) := by
  unfold Settled; infer_instance

theorem flag_get {ds : List Area} {ws : List Bool} (flags : ds.map (·.written) = ws) {j : Nat} (hj : j < ds.length) :
    j < ws.length ∧ ws.getD j true = ds[j].written := by
  subst flags
  simp [hj]

/-- What is known about the caller's areas after the call: only what the callee writes has changed. -/
structure Changed (rest ds : List Area) (ws : List Bool) (ps : List (Nat × Nat × Nat)) (V U : Bytes) : Prop where
  flags : ds.map (·.written) = ws
  owned : Owns rest ds ps
  same : ∀ m (hm : m < rest.length) q, Claim.bytes rest[m].start rest[m].size q →
    (∀ j (hj : j < ds.length), (spot ps j).1 = m → ds[j].written = true → ¬ Claim.bytes ds[j].start ds[j].size q) → U q = V q

/-! ## A struct of the caller, one part after the other -/

/-- `z` is what `b` holds if of all that has changed between `V` and `W` only the ranges `done` (first byte, size) count. -/
def Mid (s : State) (b : Block) (V W : Bytes) (done : List (Nat × Nat)) (z : Contents b.parts) : Prop :=
  ∃ U, BlockHolds s b U z ∧ ∀ j < b.size,
    ((∃ d ∈ done, d.1 ≤ j ∧ j < d.1 + d.2) → U (b.base s + BitVec.ofNat 64 j) = W (b.base s + BitVec.ofNat 64 j)) ∧
    ((∀ d ∈ done, j < d.1 ∨ d.1 + d.2 ≤ j) → U (b.base s + BitVec.ofNat 64 j) = V (b.base s + BitVec.ofNat 64 j))

theorem Mid.start {b : Block} {V W : Bytes} {x : Contents b.parts} (now : BlockHolds s b V x) : Mid s b V W [] x :=
  ⟨V, now, fun _ _ => ⟨fun ⟨_, h, _⟩ => (nomatch h), fun _ => rfl⟩⟩

/-- The callee has written `b`'s bytes from `off` on as its struct `c`. -/
theorem Mid.step {c b : Block} {r off m : Nat} {x x' z : Contents b.parts} {y y' : Contents c.parts} {V : Bytes} {done : List (Nat × Nat)}
    (mid : Mid s b out.V w.V done x') (h : Hand E s rest Regs c b r off m x y) (known : Regs out) (enter : Entry E target pc s out v)
    (eq : ∀ q, Untagged q → w.V q = V q) (after : WrittenBlock v c V y') (fresh : ∀ d ∈ done, d.1 + d.2 ≤ off ∨ off + c.size ≤ d.1)
    (patch : Patched off c.size c.parts y' b.parts x' z) : Mid s b out.V w.V ((off, c.size) :: done) z := by
  classical
  obtain ⟨U, holds, bytes⟩ := mid
  obtain ⟨x₀, given⟩ := h.given
  have low := given.low
  have part := h.part
  have begin : (b.base s + BitVec.ofNat 64 off).toNat = (b.base s).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨fields, padding⟩ := wrote enter after eq (h.start known enter) (by rw [begin]; omega) h.inside h.tight'
  -- the memory in which this part, too, is as the callee left it
  let U' : Bytes := fun q => if Claim.bytes (b.base s + BitVec.ofNat 64 off) c.size q then w.V q else U q
  have here : ∀ j < c.size, U' (b.base s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = w.V (b.base s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
    fun j hj => ite_eq_left ⟨j, hj, rfl⟩
  have away : ∀ j < b.size, (j < off ∨ off + c.size ≤ j) → U' (b.base s + BitVec.ofNat 64 j) = U (b.base s + BitVec.ofNat 64 j) := by
    intro j hj far
    refine ite_eq_right ?_
    rintro ⟨i, hi, e⟩
    have e := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    omega
  have inner : ∀ j, off ≤ j → j < off + c.size → U' (b.base s + BitVec.ofNat 64 j) = w.V (b.base s + BitVec.ofNat 64 j) := by
    intro j lo hi
    have e := here (j - off) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, (by omega : off + (j - off) = j)] at e
  refine ⟨U', ⟨patched_holds away (Holds.carry here c.parts y' h.inside fields) b.parts x' z h.insideB holds.parts patch, fun whole j hj pad => ?_⟩, fun j hj => ⟨?_, ?_⟩⟩
  · refine Eq.trans ?_ (holds.padding whole j hj pad)
    by_cases far : j < off ∨ off + c.size ≤ j
    · exact away j hj far
    · have e := padding (j - off) (by omega) fun field => pad (by
        obtain ⟨q, mem, lo, hi⟩ := field
        obtain ⟨p, mem', at', len⟩ := h.fields q mem
        exact ⟨p, mem', by omega, by omega⟩)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, (by omega : off + (j - off) = j)] at e
      rw [inner j (by omega) (by omega), e]
      refine ((bytes j hj).2 fun d hd => ?_).symm
      have := fresh d hd
      omega
  · rintro ⟨d, hd, lo, hi⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact inner j lo hi
    · have := fresh d hd
      exact (away j hj (by omega)).trans ((bytes j hj).1 ⟨d, hd, lo, hi⟩)
  · intro no
    have far : j < off ∨ off + c.size ≤ j := no _ List.mem_cons_self
    exact (away j hj far).trans ((bytes j hj).2 fun d hd => no d (List.mem_cons_of_mem _ hd))

/-- All that the callee wrote in `b` is in `done`: this is what `b` holds after the call. -/
theorem Mid.finish {b : Block} {x₀ z : Contents b.parts} {V W : Bytes} {ds : List Area} {ws : List Bool} {ps : List (Nat × Nat × Nat)} {done : List (Nat × Nat)}
    (mid : Mid s b V W done z) (k : Nat) (changed : Changed rest ds ws ps V W) (given : BlockGiven b E s x₀) (area : rest[k]? = some (areaOf s b))
    (inside : Inside b.size b.parts) (settled : Settled ws ps k done) : BlockHolds s b W z := by
  obtain ⟨U, holds, bytes⟩ := mid
  obtain ⟨hk, area⟩ := List.getElem?_eq_some_iff.mp area
  have low := given.low
  refine holdsSame holds (fun j hj => ?_) inside
  by_cases known : ∃ d ∈ done, d.1 ≤ j ∧ j < d.1 + d.2
  · exact ((bytes j hj).1 known).symm
  · refine Eq.trans ?_ ((bytes j hj).2 fun d hd => ?_).symm
    · refine changed.same k hk _ (by rw [area]; exact ⟨j, hj, rfl⟩) fun a ha own wr near => known ?_
      obtain ⟨la, e⟩ := flag_get changed.flags ha
      obtain ⟨hm, _, start, size, fit, _⟩ := owns_get _ _ changed.owned a ha
      refine ⟨_, settled a (List.mem_range.mpr la) own (e.trans wr), ?_⟩
      have home : rest[(spot ps a).1] = areaOf s b := by simp only [own]; exact area
      rw [home] at start fit
      have fit : (spot ps a).2.1 + (spot ps a).2.2 ≤ b.size := fit
      obtain ⟨i, hi, e⟩ := near
      rw [start] at e
      have e := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
      omega
    · by_cases lo : d.1 ≤ j
      · exact Or.inr (Nat.le_of_not_lt fun hi => known ⟨d, hd, lo, hi⟩)
      · exact Or.inl (Nat.lt_of_not_le lo)

/-! ## The call -/

/-- One call to a function with the structs `cs`. For `structs` use `Hand.pass`, for `owned` `Hand.lies`, for `after` `Mid`. -/
theorem callHandsAt {more : List Area} {xs zs : AllContents bs} {ws : List Bool} (ps : List (Nat × Nat × Nat))
    {allowed : State → Ins cs → Rows [] → Prop} {stack : State → Ins cs → Rows [] → Nat}
    {value : State → Ins cs → Rows [] → answer.Value × Outs cs × Results []}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (ret : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : ∀ out v, Regs out → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      WorksAt more f reaches cs [] inputs [] false kept answer results allowed stack none value plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (still : ∀ c ∈ more, c.written = false ∧ c ∈ rest) (saves : kept ≤ 30)
    (sep : ApartAll [] (⟨true, below s N, N⟩ :: rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (sp : ∀ out, Regs out → out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) (ys : Ins cs)
    (permitted : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      (∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v ys () ∧ stack v ys () ≤ most ∧ stack v ys () % 16 = 0)
    (structs : ∀ out v, Regs out → Now s out.V bs xs → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V →
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → All (only E (f :: reaches) (Layout.pc base t i + 4#64)) v cs ys)
    (flags : ∀ v, (calleeData cs [] v ys ()).map (·.written) = ws) (apart : NoMeet ws ps)
    (owned : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → Owns rest (calleeData cs [] v ys ()) ps)
    (after : ∀ (out : StateSnap) (v : State) (w : StateSnap) (V : Bytes), Regs out → Now s out.V bs xs →
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ q, Untagged q → w.V q = V q) →
      BlocksAfter v V cs ys (value v ys ()).2.1 → Changed rest (calleeData cs [] v ys ()) ws ps out.V w.V → Now s w.V bs zs)
    (here : CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i) xs Regs u) :
    ∃ out v d n, Regs out ∧ Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧
      Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i + 4#64) zs (Behind s F kept answer results v (value v ys ()).1 out) d ∧
      ∃ V, BlocksAfter v V cs ys (value v ys ()).2.1 := by
  refine callAllAt (more := more) (F := F) (N := N) (most := most) caller good det loaded live ok ret cert still saves sep room fit whole lane sp ys
    (fun j => (spot ps j).1) (fun _ => zs) ?_ (fun out v w V known now enter eq wrote same =>
      after out v w V known now enter eq wrote ⟨flags v, owned out v known enter, same⟩) here
  intro out v known now others enter
  have spots := owns_get _ _ (owned out v known enter)
  refine ⟨permitted out v known enter, structs out v known now others enter, fun j hj => (spots j hj).within, fun a b ha hb lt own => ?_⟩
  obtain ⟨la, ea⟩ := flag_get (flags v) ha
  obtain ⟨lb, eb⟩ := flag_get (flags v) hb
  rcases apart a (List.mem_range.mpr la) b (List.mem_range.mpr lb) (Nat.ne_of_lt lt) own with ⟨na, nb⟩ | far
  · exact Or.inl ⟨ea.symm.trans na, eb.symm.trans nb⟩
  · exact Or.inr ((spots a ha).apart (spots b hb) own far)

end CertiFFI.Card.Entry.CallSafety.Joint
end
