/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointCallBlocks
public import CertiFFI.Card.Entry.CallSafety.JointSecond

/-! A cut point of a caller with several structs, and the call from one cut point to the next. `bs` are the structs that the caller or a
callee writes. The areas of the claim are the caller's own stack, then one area for EVERY struct of the header, `written = false` for those only read.
A struct only read need not be in `bs`: `readNow` gives its contents from what is unchanged.
`Now` says what the structs hold, not that these values are permitted ones (`Valid`). For what a callee wrote, `callAllAt` says it beside the cut (`BlocksAfter`). -/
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

/-- What the structs hold, in order. -/
def AllContents : List Block → Type
  | [] => Unit
  | b :: bs => Contents b.parts × AllContents bs

/-- Each struct holds its contents in `V`. -/
def Now (s : State) (V : Bytes) : (bs : List Block) → AllContents bs → Prop
  | [], _ => True
  | b :: bs, xs => BlockHolds s b V xs.1 ∧ Now s V bs xs.2

/-- `Cut` for a list of structs. -/
def CutAll (E : Env) (s : State) (bs : List Block) (mine : List Area) (pc : BitVec 64) (xs : AllContents bs) (Regs : StateSnap → Prop)
    (u : State) : Prop :=
  ∃ out k, At E pc u ∧ Run E k s u ∧ atSnap s out u ∧ Now s out.V bs xs ∧ OthersUnchanged s mine out.V ∧ Regs out

theorem cut_all {E : Env} {s u : State} {b : Block} {mine : List Area} {pc : BitVec 64} {x : Contents b.parts} {Regs : StateSnap → Prop} :
    Cut E s b mine pc x Regs u ↔ CutAll E s [b] mine pc (x, ()) Regs u :=
  ⟨fun ⟨out, k, cursor, run, snap, now, rest, regs⟩ => ⟨out, k, cursor, run, snap, ⟨now, trivial⟩, rest, regs⟩,
    fun ⟨out, k, cursor, run, snap, now, rest, regs⟩ => ⟨out, k, cursor, run, snap, now.1, rest, regs⟩⟩

variable {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i F N most kept : Nat}
  {f : Code} {reaches : List Code} {s u : State} {rest : List Area} {bs : List Block} {cs : List Block}
  {inputs : List RegBits} {answer : Answer} {results : List RegBits}
  {allowed : State → Ins cs → Rows [] → Prop} {stack : State → Ins cs → Rows [] → Nat}
  {value : State → Ins cs → Rows [] → answer.Value × Outs cs × Results []}

/-- The call step. The callee has the structs `cs`, each inside the caller's area `owner j` of `rest`. `ready` is what the caller shows
before the call, `after` how its structs look behind it: there `same` says that a byte of its area `m` is as before if no written struct of
the callee covers it. Last: what the callee wrote, with `Valid`, at some memory `V`: use it for `Valid` only; `V` need not be the memory of the cut, whose contents `CutAll` gives. Use `PathCall.passNow` for `ready`, and `PathCall.updated`, `updatedPart`, `holdsSame` for `after`. -/
theorem callAllAt {more : List Area} {xs : AllContents bs} {Regs : StateSnap → Prop}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (ret : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : ∀ out v, Regs out → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      WorksAt more f reaches cs [] inputs [] false kept answer results allowed stack none value plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (still : ∀ c ∈ more, c.written = false ∧ c ∈ rest) (saves : kept ≤ 30)
    (sep : ApartAll [] (⟨true, below s N, N⟩ :: rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (sp : ∀ out, Regs out → out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (ys : Ins cs) (owner : Nat → Nat) (next : State → AllContents bs)
    (ready : ∀ out v, Regs out → Now s out.V bs xs → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ((∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v ys () ∧ stack v ys () ≤ most ∧ stack v ys () % 16 = 0) ∧
      All (only E (f :: reaches) (Layout.pc base t i + 4#64)) v cs ys ∧
      (∀ j (hj : j < (calleeData cs [] v ys ()).length),
        ∃ ho : owner j < rest.length, Within (calleeData cs [] v ys ())[j] rest[owner j]) ∧
      ∀ a b (ha : a < (calleeData cs [] v ys ()).length) (hb : b < (calleeData cs [] v ys ()).length), a < b → owner a = owner b →
        ((calleeData cs [] v ys ())[a].written = false ∧ (calleeData cs [] v ys ())[b].written = false) ∨
        Versions.Apart (calleeData cs [] v ys ())[a].start (calleeData cs [] v ys ())[a].size
          (calleeData cs [] v ys ())[b].start (calleeData cs [] v ys ())[b].size)
    (after : ∀ (out : StateSnap) (v : State) (w : StateSnap) (V : Bytes), Regs out → Now s out.V bs xs → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      (∀ q, Untagged q → w.V q = V q) → BlocksAfter v V cs ys (value v ys ()).2.1 →
      (∀ m (hm : m < rest.length) q, Claim.bytes rest[m].start rest[m].size q →
        (∀ j (hj : j < (calleeData cs [] v ys ()).length), owner j = m → (calleeData cs [] v ys ())[j].written = true →
          ¬ Claim.bytes (calleeData cs [] v ys ())[j].start (calleeData cs [] v ys ())[j].size q) → w.V q = out.V q) →
      Now s w.V bs (next v))
    (here : CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i) xs Regs u) :
    ∃ out v d n, Regs out ∧ Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧
      Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i + 4#64) (next v)
        (Behind s F kept answer results v (value v ys ()).1 out) d ∧
      ∃ V, BlocksAfter v V cs ys (value v ys ()).2.1 := by
  obtain ⟨out, k, cursor, path, snap, now, others, known⟩ := here
  obtain ⟨v, d, w, n, enter, run, log, atNext, all, seen, left, others', slots, same⟩ :=
    callBlocksAt (more := more) (F := F) (N := N) (most := most) (rest := rest) caller good det loaded live ok ret (fun v enter => cert out v known others enter) still saves cursor path snap others sep room fit whole lane (sp out known) ys ()
      (fun v enter => (ready out v known now others enter).1) (fun v enter => ⟨(ready out v known now others enter).2.1, trivial⟩) owner
      (fun v enter => (ready out v known now others enter).2.2.1) (fun v enter => (ready out v known now others enter).2.2.2)
  obtain ⟨V, low, blocks, _⟩ := left.written
  exact ⟨out, v, d, n, known, enter, run, log, ⟨w, _, atNext, all, seen, after out v w V known now enter low blocks same, others',
    left.sp, left.result, (fun j hj le ne => left.saved j hj le ne (fun h => nomatch h)), slots, left.ranges⟩, V, blocks⟩

/-- The same for a callee with the certificate `Works`. -/
theorem callAll {xs : AllContents bs} {Regs : StateSnap → Prop}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (ret : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches cs [] inputs [] false kept answer results allowed stack none value) (saves : kept ≤ 30)
    (sep : ApartAll [] (⟨true, below s N, N⟩ :: rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (sp : ∀ out, Regs out → out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (ys : Ins cs) (owner : Nat → Nat) (next : State → AllContents bs)
    (ready : ∀ out v, Regs out → Now s out.V bs xs → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ((∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v ys () ∧ stack v ys () ≤ most ∧ stack v ys () % 16 = 0) ∧
      All (only E (f :: reaches) (Layout.pc base t i + 4#64)) v cs ys ∧
      (∀ j (hj : j < (calleeData cs [] v ys ()).length),
        ∃ ho : owner j < rest.length, Within (calleeData cs [] v ys ())[j] rest[owner j]) ∧
      ∀ a b (ha : a < (calleeData cs [] v ys ()).length) (hb : b < (calleeData cs [] v ys ()).length), a < b → owner a = owner b →
        ((calleeData cs [] v ys ())[a].written = false ∧ (calleeData cs [] v ys ())[b].written = false) ∨
        Versions.Apart (calleeData cs [] v ys ())[a].start (calleeData cs [] v ys ())[a].size
          (calleeData cs [] v ys ())[b].start (calleeData cs [] v ys ())[b].size)
    (after : ∀ (out : StateSnap) (v : State) (w : StateSnap) (V : Bytes), Regs out → Now s out.V bs xs → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      (∀ q, Untagged q → w.V q = V q) → BlocksAfter v V cs ys (value v ys ()).2.1 →
      (∀ m (hm : m < rest.length) q, Claim.bytes rest[m].start rest[m].size q →
        (∀ j (hj : j < (calleeData cs [] v ys ()).length), owner j = m → (calleeData cs [] v ys ())[j].written = true →
          ¬ Claim.bytes (calleeData cs [] v ys ())[j].start (calleeData cs [] v ys ())[j].size q) → w.V q = out.V q) →
      Now s w.V bs (next v))
    (here : CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i) xs Regs u) :
    ∃ out v d n, Regs out ∧ Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧
      Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i + 4#64) (next v)
        (Behind s F kept answer results v (value v ys ()).1 out) d ∧
      ∃ V, BlocksAfter v V cs ys (value v ys ()).2.1 :=
  callAllAt (more := []) caller good det loaded live ok ret (fun _ _ _ _ _ => worksAt cert) (fun _ h => nomatch h) saves sep room fit whole lane sp ys owner next ready after here

/-! ## The usual getter: a callee that only reads one struct -/

abbrev areaOf (s : State) (b : Block) : Area := ⟨b.use.writes, b.base s, b.size⟩

/-- The first struct of a cut, and the others. By name, so that Lean finds the contents before it looks into `Now`. -/
theorem nowHead {s : State} {V : Bytes} {b : Block} {bs : List Block} {xs : AllContents (b :: bs)} (h : Now s V (b :: bs) xs) : BlockHolds s b V xs.1 := h.1
theorem nowTail {s : State} {V : Bytes} {b : Block} {bs : List Block} {xs : AllContents (b :: bs)} (h : Now s V (b :: bs) xs) : Now s V bs xs.2 := h.2

theorem now_same {s : State} {V U : Bytes} {rest : List Area}
    (same : ∀ m (hm : m < rest.length) q, Claim.bytes rest[m].start rest[m].size q → U q = V q) : (bs : List Block) → (xs : AllContents bs) →
    (∀ b ∈ bs, areaOf s b ∈ rest ∧ Inside b.size b.parts) → Now s V bs xs → Now s U bs xs
  | [], _, _, _ => trivial
  | b :: bs, xs, all, h => by
    obtain ⟨mem, inside⟩ := all b List.mem_cons_self
    obtain ⟨m, hm, e⟩ := List.getElem_of_mem mem
    refine ⟨holdsSame h.1 (fun j hj => same m hm _ ?_) inside, now_same same bs xs.2 (fun c hc => all c (List.mem_cons_of_mem _ hc)) h.2⟩
    rw [e]
    exact ⟨j, hj, rfl⟩

/-- One field, seen from the caller's struct (`o` bytes from `base`) and from the callee's (`p` bytes from `base + off`). All numbers are given by the
generator, so that Lean compares numerals and never looks into the contents. -/
theorem fieldView {V : Bytes} {base : BitVec 64} (o p off size count : Nat) {x : Vector (BitVec (size * 8)) count} (e : o = off + p)
    (h : ∀ j (hj : j < count), Versions.wordView V (base + BitVec.ofNat 64 (o + size * j)) size x[j]) (j : Nat) (hj : j < count) :
    Versions.wordView V (base + BitVec.ofNat 64 off + BitVec.ofNat 64 (p + size * j)) size x[j] := by
  have h := h j hj
  rw [e, Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc] at h
  exact h

/-- What the callee declares: one struct in x`r` that it only reads. -/
abbrev readAt (r size align : Nat) (parts : List Part) : Block := ⟨.reg r, size, align, parts, .read, false, false⟩

/-- One call to a function that only reads one struct: all or a part of the caller's struct `b`, from byte `off` on.
`y` is what the CALLEE's fields hold: `holds` shows it from the contents `z` of `b`. These come from the cut (`Now`), or,
if the caller only reads `b`, from what is unchanged (`readNow`); then `b` need not be in `bs`. All structs are as before. -/
theorem callReaderAt {more : List Area} {b : Block} {x₀ z : Contents b.parts} {r size align off : Nat} {parts : List Part} {y : Contents parts}
    {xs : AllContents bs} {Regs : StateSnap → Prop}
    {allowed : State → Ins [readAt r size align parts] → Rows [] → Prop} {stack : State → Ins [readAt r size align parts] → Rows [] → Nat}
    {value : State → Ins [readAt r size align parts] → Rows [] → answer.Value × Outs [readAt r size align parts] × Results []}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (ret : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : ∀ out v, Regs out → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      WorksAt more f reaches [readAt r size align parts] [] inputs [] false kept answer results allowed stack none value plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (still : ∀ c ∈ more, c.written = false ∧ c ∈ rest) (saves : kept ≤ 30)
    (sep : ApartAll [] (⟨true, below s N, N⟩ :: rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (given : BlockGiven b E s x₀) (use : b.use = .read ∨ b.use = .update) (tight : b.loose = false) (mem : areaOf s b ∈ rest)
    (has : ∀ V, Now s V bs xs → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) V → BlockHolds s b V z)
    (listed : ∀ c ∈ bs, areaOf s c ∈ rest ∧ Inside c.size c.parts)
    (ne : r ≠ 30) (part : off + size ≤ b.size) (unit : b.align % align = 0) (lane' : off % align = 0)
    (inside : ∀ q ∈ parts, q.offset + q.size * q.count ≤ size) (valid : Valid parts y)
    (holds : ∀ V, Claim.Memory.Holds V (b.base s) b.parts z → Claim.Memory.Holds V (b.base s + BitVec.ofNat 64 off) parts y)
    (regs : ∀ out, Regs out → Claim.reg 64 out.g r = b.base s + BitVec.ofNat 64 off ∧ out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (permitted : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      (∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v (y, ()) () ∧ stack v (y, ()) () ≤ most ∧ stack v (y, ()) () % 16 = 0)
    (here : CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i) xs Regs u) :
    ∃ out v d n, Regs out ∧ Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧
      Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i + 4#64) xs
        (Behind s F kept answer results v (value v (y, ()) ()).1 out) d := by
  obtain ⟨m, hm, area⟩ := List.getElem_of_mem mem
  refine Exists.elim (callAllAt (more := more) (F := F) (N := N) (most := most) caller good det loaded live ok ret cert still saves sep room fit whole lane
    (fun out h => (regs out h).2) (y, ()) (fun _ => m) (fun _ => xs) ?_ ?_ here) ?_
  · intro out v known now others enter
    have start : (readAt r size align parts).base v = b.base s + BitVec.ofNat 64 off := (enter.argAt ne 64).trans (regs out known).1
    refine ⟨permitted out v known enter, ⟨passNow enter given use (has _ now others) tight (fun no => absurd rfl no) rfl ne (regs out known).1 part unit
      lane' inside (holds _ (has _ now others).parts) valid, trivial⟩, ?_, ?_⟩
    · intro j hj
      have one : j < 1 := hj
      obtain rfl : j = 0 := by omega
      refine ⟨hm, ?_⟩
      show Within ⟨false, (readAt r size align parts).base v, size⟩ rest[m]
      rw [area]
      refine ⟨fun no => absurd (show false = true from no) (by decide), ?_⟩
      rintro q ⟨a, ha, rfl⟩
      have ha' : a < size := ha
      refine ⟨off + a, (by omega : off + a < b.size), ?_⟩
      show (readAt r size align parts).base v + BitVec.ofNat 64 a = b.base s + BitVec.ofNat 64 (off + a)
      rw [start, BitVec.add_assoc, ← BitVec.ofNat_add]
    · intro a c ha hc lt _
      have one : c < 1 := hc
      omega
  · intro out v w V known now enter _ _ same
    refine now_same (fun k hk q hq => same k hk q hq fun j hj _ no => ?_) bs xs listed now
    have one : j < 1 := hj
    obtain rfl : j = 0 := by omega
    exact absurd (show false = true from no) (by decide)
  · rintro out ⟨v, d, n, known, enter, go, log, cut, _⟩
    exact ⟨out, v, d, n, known, enter, go, log, cut⟩

/-- The same for a callee with the certificate `Works`. -/
theorem callReader {b : Block} {x₀ z : Contents b.parts} {r size align off : Nat} {parts : List Part} {y : Contents parts}
    {xs : AllContents bs} {Regs : StateSnap → Prop}
    {allowed : State → Ins [readAt r size align parts] → Rows [] → Prop} {stack : State → Ins [readAt r size align parts] → Rows [] → Nat}
    {value : State → Ins [readAt r size align parts] → Rows [] → answer.Value × Outs [readAt r size align parts] × Results []}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (ret : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches [readAt r size align parts] [] inputs [] false kept answer results allowed stack none value) (saves : kept ≤ 30)
    (sep : ApartAll [] (⟨true, below s N, N⟩ :: rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (given : BlockGiven b E s x₀) (use : b.use = .read ∨ b.use = .update) (tight : b.loose = false) (mem : areaOf s b ∈ rest)
    (has : ∀ V, Now s V bs xs → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) V → BlockHolds s b V z)
    (listed : ∀ c ∈ bs, areaOf s c ∈ rest ∧ Inside c.size c.parts)
    (ne : r ≠ 30) (part : off + size ≤ b.size) (unit : b.align % align = 0) (lane' : off % align = 0)
    (inside : ∀ q ∈ parts, q.offset + q.size * q.count ≤ size) (valid : Valid parts y)
    (holds : ∀ V, Claim.Memory.Holds V (b.base s) b.parts z → Claim.Memory.Holds V (b.base s + BitVec.ofNat 64 off) parts y)
    (regs : ∀ out, Regs out → Claim.reg 64 out.g r = b.base s + BitVec.ofNat 64 off ∧ out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (permitted : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      (∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v (y, ()) () ∧ stack v (y, ()) () ≤ most ∧ stack v (y, ()) () % 16 = 0)
    (here : CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i) xs Regs u) :
    ∃ out v d n, Regs out ∧ Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧
      Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      CutAll E s bs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i + 4#64) xs
        (Behind s F kept answer results v (value v (y, ()) ()).1 out) d :=
  callReaderAt (more := []) (z := z) (y := y) caller good det loaded live ok ret (fun _ _ _ _ _ => worksAt cert) (fun _ h => nomatch h) saves sep room fit whole lane 
    given use tight mem has listed ne part unit lane' inside valid holds regs permitted here

end CertiFFI.Card.Entry.CallSafety.Joint
end
