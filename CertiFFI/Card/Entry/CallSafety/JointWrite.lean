/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointCall

/-! A callee that updates one struct: all of the caller's struct `b`, or the bytes from `off` on. The caller's other structs `others` are as before,
and so are the bytes of `b` that the callee did not get. -/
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

/-- What the callee declares: one struct in x`r` that it updates. -/
abbrev writesAt (r size align : Nat) (parts : List Part) : Block := ⟨.reg r, size, align, parts, .update, false, false⟩

/-! ## The caller's fields afterwards, one lemma for each kind of field. All numbers are given by the generator. -/

/-- A field of the caller that the callee did not get. -/
theorem fieldOld (o size count off n : Nat) {x : Vector (BitVec (size * 8)) count} {Q : (i : Nat) → i < count → Prop}
    (far : o + size * count ≤ off ∨ off + n ≤ o) (i : Nat) (hi : i < count) :
    ((o + size * i + size ≤ off ∨ off + n ≤ o + size * i) ∧ x[i] = x[i]) ∨ Q i hi := by
  have le : size * i + size ≤ size * count := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left size hi
  exact Or.inl ⟨by omega, rfl⟩

/-- A field that the callee got, at its byte `p`. -/
theorem fieldNew {cs : List Part} {y : Contents cs} (o p off size count : Nat) {P : (i : Nat) → i < count → Prop}
    {z : Vector (BitVec (size * 8)) count} (e : o = off + p)
    (h : ∀ (U : Bytes) (b : BitVec 64), Claim.Memory.Holds U b cs y → ∀ j (hj : j < count),
      Versions.wordView U (b + BitVec.ofNat 64 (p + size * j)) size z[j]) (i : Nat) (hi : i < count) :
    P i hi ∨ ∀ (U : Bytes) (b : BitVec 64), Claim.Memory.Holds U (b + BitVec.ofNat 64 off) cs y →
      Versions.wordView U (b + BitVec.ofNat 64 (o + size * i)) size z[i] := by
  refine Or.inr fun U b holds => ?_
  have h := h U _ holds i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc, ← e] at h
  exact h

/-- Every field of the callee lies in ONE field of the caller: it is that field, or some elements or bytes of it. The kernel can check it. -/
def FieldsOf (off : Nat) (mine theirs : List Part) : Prop :=
  ∀ q ∈ theirs, ∃ p ∈ mine, p.offset ≤ off + q.offset ∧ off + q.offset + q.size * q.count ≤ p.offset + p.size * p.count
instance (off : Nat) (mine theirs : List Part) : Decidable (FieldsOf off mine theirs) := by unfold FieldsOf; infer_instance

variable {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i F N most kept : Nat}
  {f : Code} {reaches : List Code} {s u : State} {rest : List Area} {bs others : List Block}
  {inputs : List RegBits} {answer : Answer} {results : List RegBits}

/-- One call to a function that updates one struct. `split` and `join` take the contents of the cut apart into those of `b` and those of the
other structs, and put them together again; `patch` says what `b` holds afterwards. Last: what the callee wrote are permitted values. -/
theorem callWriterAt {more : List Area} {b : Block} {x₀ x : Contents b.parts} {r size align off m : Nat} {parts : List Part}
    {y : Contents parts} {xs : AllContents bs} {os : AllContents others} {z : Contents b.parts} {zs : AllContents bs}
    {Regs : StateSnap → Prop}
    {allowed : State → Ins [writesAt r size align parts] → Rows [] → Prop} {stack : State → Ins [writesAt r size align parts] → Rows [] → Nat}
    {value : State → Ins [writesAt r size align parts] → Rows [] → answer.Value × Outs [writesAt r size align parts] × Results []}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (ret : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : ∀ out v, Regs out → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      WorksAt more f reaches [writesAt r size align parts] [] inputs [] false kept answer results allowed stack none value plan
        (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (still : ∀ c ∈ more, c.written = false ∧ c ∈ rest) (saves : kept ≤ 30)
    (sep : ApartAll [] (⟨true, below s N, N⟩ :: rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (given : BlockGiven b E s x₀) (use : b.use = .update) (tight : b.loose = false) (area : rest[m]? = some (areaOf s b))
    (split : ∀ V, Now s V bs xs → BlockHolds s b V x ∧ Now s V others os)
    (join : ∀ V, BlockHolds s b V z → Now s V others os → Now s V bs zs)
    (listed : ∀ c ∈ others, (∃ k, k ≠ m ∧ rest[k]? = some (areaOf s c)) ∧ Inside c.size c.parts)
    (ne : r ≠ 30) (part : off + size ≤ b.size) (unit : b.align % align = 0) (lane' : off % align = 0)
    (insideB : Inside b.size b.parts) (inside : Inside size parts) (fields : FieldsOf off b.parts parts) (valid : Valid parts y)
    (holds : ∀ V, Claim.Memory.Holds V (b.base s) b.parts x → Claim.Memory.Holds V (b.base s + BitVec.ofNat 64 off) parts y)
    (patch : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Patched off size parts (value v (y, ()) ()).2.1.1 b.parts x z)
    (regs : ∀ out, Regs out → Claim.reg 64 out.g r = b.base s + BitVec.ofNat 64 off ∧ out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (permitted : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      (∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v (y, ()) () ∧ stack v (y, ()) () ≤ most ∧ stack v (y, ()) () % 16 = 0)
    (here : CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i) xs Regs u) :
    ∃ out v d n, Regs out ∧ Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧
      Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i + 4#64) zs
        (Behind s F kept answer results v (value v (y, ()) ()).1 out) d ∧
      Valid parts (value v (y, ()) ()).2.1.1 := by
  obtain ⟨hm, area⟩ := List.getElem?_eq_some_iff.mp area
  have low := given.low
  have writes : b.use.writes = true := by rw [use]; rfl
  have start (out : StateSnap) (v : State) (known : Regs out) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      (writesAt r size align parts).base v = b.base s + BitVec.ofNat 64 off := (enter.argAt ne 64).trans (regs out known).1
  refine Exists.elim (callAllAt (more := more) (F := F) (N := N) (most := most) caller good det loaded live ok ret cert still saves sep room fit whole lane
    (fun out h => (regs out h).2) (y, ()) (fun _ => m) (fun _ => zs) ?_ ?_ here) ?_
  · intro out v known now _ enter
    have own := (split _ now).1
    refine ⟨permitted out v known enter, ⟨passNow enter given (Or.inr use) own tight (fun _ => by rw [use]; decide) rfl ne (regs out known).1
      part unit lane' inside (holds _ own.parts) valid, trivial⟩, ?_, ?_⟩
    · intro j hj
      have one : j < 1 := hj
      obtain rfl : j = 0 := by omega
      refine ⟨hm, ?_⟩
      show Within ⟨true, (writesAt r size align parts).base v, size⟩ rest[m]
      rw [area]
      refine ⟨fun _ => writes, ?_⟩
      rintro q ⟨a, ha, rfl⟩
      have ha' : a < size := ha
      refine ⟨off + a, (by omega : off + a < b.size), ?_⟩
      show (writesAt r size align parts).base v + BitVec.ofNat 64 a = b.base s + BitVec.ofNat 64 (off + a)
      rw [start out v known enter, BitVec.add_assoc, ← BitVec.ofNat_add]
    · intro a c ha hc lt _
      have one : c < 1 := hc
      omega
  · intro out v w V known now enter eq after same
    obtain ⟨own, theirs⟩ := split _ now
    refine join _ ?_ (now_same (rest := others.map (areaOf s)) (fun k hk q hq => ?_) others os (fun c hc => ⟨List.mem_map_of_mem hc, (listed c hc).2⟩) theirs)
    · refine updatedPart (off := off) (c := writesAt r size align parts) enter own after.1 eq (start out v known enter) low part insideB inside rfl ?_ ?_ (patch out v known enter)
      · rintro _ j hj ⟨q, mem, lo, hi⟩
        obtain ⟨p, mem', at', len⟩ := fields q mem
        exact ⟨p, mem', by omega, by omega⟩
      · intro j hj far
        refine same m hm _ (by rw [area]; exact ⟨j, hj, rfl⟩) fun k hk _ _ near => ?_
        have one : k < 1 := hk
        obtain rfl : k = 0 := by omega
        obtain ⟨a, ha, e⟩ : Claim.bytes ((writesAt r size align parts).base v) size _ := near
        rw [start out v known enter] at e
        have far' : j < off ∨ off + size ≤ j := far
        have n := congrArg BitVec.toNat e
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at n
        omega
    · rw [List.length_map] at hk
      rw [List.getElem_map] at hq
      obtain ⟨⟨k', no, place⟩, _⟩ := listed _ (List.getElem_mem hk)
      obtain ⟨hk', place⟩ := List.getElem?_eq_some_iff.mp place
      exact same k' hk' q (by rw [place]; exact hq) fun _ _ e _ => absurd e.symm no
  · rintro out ⟨v, d, n, known, enter, go, log, cut, V, wrote⟩
    exact ⟨out, v, d, n, known, enter, go, log, cut, wrote.1.2.1⟩

/-- The same for a callee with the certificate `Works`. -/
theorem callWriter {b : Block} {x₀ x : Contents b.parts} {r size align off m : Nat} {parts : List Part}
    {y : Contents parts} {xs : AllContents bs} {os : AllContents others} {z : Contents b.parts} {zs : AllContents bs}
    {Regs : StateSnap → Prop}
    {allowed : State → Ins [writesAt r size align parts] → Rows [] → Prop} {stack : State → Ins [writesAt r size align parts] → Rows [] → Nat}
    {value : State → Ins [writesAt r size align parts] → Rows [] → answer.Value × Outs [writesAt r size align parts] × Results []}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (ret : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches [writesAt r size align parts] [] inputs [] false kept answer results allowed stack none value) (saves : kept ≤ 30)
    (sep : ApartAll [] (⟨true, below s N, N⟩ :: rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (given : BlockGiven b E s x₀) (use : b.use = .update) (tight : b.loose = false) (area : rest[m]? = some (areaOf s b))
    (split : ∀ V, Now s V bs xs → BlockHolds s b V x ∧ Now s V others os)
    (join : ∀ V, BlockHolds s b V z → Now s V others os → Now s V bs zs)
    (listed : ∀ c ∈ others, (∃ k, k ≠ m ∧ rest[k]? = some (areaOf s c)) ∧ Inside c.size c.parts)
    (ne : r ≠ 30) (part : off + size ≤ b.size) (unit : b.align % align = 0) (lane' : off % align = 0)
    (insideB : Inside b.size b.parts) (inside : Inside size parts) (fields : FieldsOf off b.parts parts) (valid : Valid parts y)
    (holds : ∀ V, Claim.Memory.Holds V (b.base s) b.parts x → Claim.Memory.Holds V (b.base s + BitVec.ofNat 64 off) parts y)
    (patch : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Patched off size parts (value v (y, ()) ()).2.1.1 b.parts x z)
    (regs : ∀ out, Regs out → Claim.reg 64 out.g r = b.base s + BitVec.ofNat 64 off ∧ out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (permitted : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      (∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v (y, ()) () ∧ stack v (y, ()) () ≤ most ∧ stack v (y, ()) () % 16 = 0)
    (here : CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i) xs Regs u) :
    ∃ out v d n, Regs out ∧ Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧
      Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i + 4#64) zs
        (Behind s F kept answer results v (value v (y, ()) ()).1 out) d ∧
      Valid parts (value v (y, ()) ()).2.1.1 :=
  callWriterAt (more := []) (z := z) (y := y) caller good det loaded live ok ret (fun _ _ _ _ _ => worksAt cert) (fun _ h => nomatch h) saves sep room fit whole lane
    given use tight area split join listed ne part unit lane' insideB inside fields valid holds patch regs permitted here

end CertiFFI.Card.Entry.CallSafety.Joint
end
