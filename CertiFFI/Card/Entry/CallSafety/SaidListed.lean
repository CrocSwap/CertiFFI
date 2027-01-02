/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.WorksRules
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.AccessWindow
import CertiFFI.Card.Entry.CallSafety.SaidFormulas

/-! What a finished proof for `check --joint` says about each listed call of a described function: the memory that the
description names is there to read (`S1`) and to write (`S2`), and the text at x2 is the described one (`S3`).

`fromWorksJoint` leads from `WorksJoint` to `Results` for one listed function. `results`, `listed` and `listedS3` give the
sentences for a history, `one` and `S3one` for a single call. `complete`: no piece of the description is dropped.

It holds at every end of a run, a return or an exit, for the listed calls before it that came back. A run that comes to no
end because a called function doesn't come back isn't covered, not even its earlier calls.

`S1` and `S2` need `NothingMissing` at each of these calls: no block that may be missing is missing. They are proved in
the reading "0 if the place that the number is counted from is NULL" (`guardFieldBase`), and in the plain reading only
if no array takes its length from memory (`NoStored`). `S3` needs neither. It holds only for a text whose address stands
in x2, with no zero byte in it and one behind it. A text that is described as an array is covered only if no array of
the description may be NULL (`nullable`).

`pieces` gives none, and `S1` and `S2` say nothing, if one part of the description is: an array that may be NULL
(`nullable`); a pointer or a number in memory that lies in no described block that is read or updated; a place before or
behind a pointer, or an index from it, without such a block at the pointer itself; a distance above 2^55 or a register
above x30; a length `.given`, a length worked out with divisor or width 0, or one tied to an array that isn't described
to match; a coded text whose length differs from call to call.

The sentences on blocks that are taken back (`S4`, `S5`) have no theorem here. No example goes from a finished
`WorksJoint` proof to a described piece of memory: the function in `Tests/Said/RunCase` describes none. -/

noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Said.Listed
open CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Std (State)
open CertiFFI.Card.Entry.CallSafety.Claim hiding Calls
open CertiFFI.Card.Entry.CallSafety.Claim.Memory (Use BlockGiven All OrNull Ins inPart)
open CertiFFI.Card.Entry.CallSafety.Claim.Joint (Own History Described Held)
set_option autoImplicit false

def snap (E : Env) (_own : Own) (_h : History) (v : State) : Call where
  x i := (arg 64 v i.val).toFin
  sp := v.regs.SP_EL0.toFin
  mem a := ((memory v (.ofFin a)).getD 0).toFin
  readable a := (memory v (.ofFin a)).isSome ∧ Access.ReadGrant v (.ofFin a) 1
  writable a := Access.WriteGrant E v (.ofFin a) 1

def mode : Use → Mode
  | .read => .read
  | .update => .change
  | .fill | .scratch => .write

def reg (n : Nat) : Reg := ⟨n % 31, Nat.mod_lt _ (by decide)⟩

def pos : Memory.Place → Place
  | .reg i => .reg (reg i)
  | .belowSP n => .stack n
  -- A described callee has no PC-relative places and none of the thread. These branches are outside
  -- the domain of locate, including at depth (Path.noStart below).
  | .start _ | .thread _ => .literal (addr 0)
  | .before p n => .offset (pos p) (-(n : Int))
  | .after p n => .offset (pos p) n
  | .stored p n => .deref (pos p) n
  | .plus p q k w => .indexed (pos p) (pos q) k w

def block (b : Memory.Block) : Piece :=
  .bytes (mode b.use) (pos b.place) b.size
    (if b.loose then allBytes else inPart b.parts) b.null

variable {E : Env} {own : Own} {h : History} {v : State} {base : BitVec 64}
    {d : Described} {ds : Description} {b : Memory.Block} {p : BitVec 64}
    {n a : Nat} {u : Use} {g : Bool}

def reading (g : Bool) : Reading := {guardFieldBase := g}

theorem addr_add (p : BitVec 64) (i : Nat) :
    BitVec.ofFin (addr (p.toNat + i)) = p + BitVec.ofNat 64 i := by
  change BitVec.ofNat 64 (p.toNat + i) = _
  simp [BitVec.ofNat_add]

theorem read_byte (r : Access.ReadGrant v p n) (lo : p.toNat ≤ a) (hi : a < p.toNat+n) :
    (snap E own h v).readable (addr a) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le lo
  change (memory v (BitVec.ofFin _)).isSome ∧ Access.ReadGrant v (BitVec.ofFin _) 1
  rw [addr_add]
  exact ⟨r.present i (by omega), r.sub i 1 (by omega)⟩

theorem region (low : p.toNat + n ≤ 2^55)
    (rd : u = .read ∨ u = .update → Access.ReadGrant v p n)
    (wr : u ≠ .read → Access.WriteGrant E v p n)
    (lo : p.toNat ≤ a) (hi : a < p.toNat + n) :
    fits (reading g) a ∧ access (reading g) (snap E own h v) (mode u) (addr a) := by
  refine ⟨Or.inr (by unfold space; omega), fun H => read_byte (rd ?_) lo hi, ?_⟩
  · cases u <;> simp [mode, reading] at *
  · intro H
    have W := wr (by intro e; subst u; exact H rfl)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le lo
    change Access.WriteGrant E v (BitVec.ofFin _) 1
    rw [addr_add]
    exact W.sub i 1 (by omega)

theorem optional {α : Type} {o : Bool} {x : OrNull o α} (e : OrNull.option o x = none) : o = true := by
  cases o <;> simp [OrNull.option] at *

theorem supplied {bs : List Memory.Block} {xs : Ins bs}
    (all : All E v bs xs) (mem : b ∈ bs) :
    (∃ x, BlockGiven b E v x) ∨ (b.null = true ∧ b.place.absent v) := by
  induction bs with
  | nil => contradiction
  | cons c cs ih =>
    rw [All] at all
    rcases List.mem_cons.mp mem with rfl | later
    · have H := all.1
      cases e : OrNull.option b.null xs.1 with
      | some y => rw [e] at H; exact Or.inl ⟨y,H⟩
      | none =>
        rw [e] at H
        exact Or.inr ⟨optional e, H⟩
    · exact ih all.2 later

def Direct (p : Memory.Place) : Prop := ∃ i : Reg, p = .reg i.val
abbrev Input (d : Described) := Held d.blocks d.arrays d.vars d.errno d.coded
variable {m : Input d}

open CertiFFI.Card.Entry.CallSafety.Claim.Memory (ArrayArg ArrayGiven Supply Rows Length)

-- No optional struct is missing at this entry.
def NothingMissing (d : Described) (v : State) : Prop :=
  ∀ b ∈ d.blocks, b.null = true → ¬ b.place.absent v

def Covers (bs : List Memory.Block) (q : Memory.Place) (k z : Nat) : Prop :=
  ∃ b ∈ bs, b.place = q ∧ k+z ≤ b.size ∧ (b.use = .read ∨ b.use = .update)

inductive Path (bs : List Memory.Block) : Memory.Place → Prop
  | reg {i} : i < 31 → Path bs (.reg i)
  | stack {k} : k ≤ 2^55 → Path bs (.belowSP k)
  | back {q k} : Path bs q → Covers bs q 0 0 → k ≤ 2^55 → Path bs (.before q k)
  | ahead {q k} : Path bs q → Covers bs q 0 0 → k ≤ 2^55 → Path bs (.after q k)
  | index {q r k z} : Path bs q → Path bs r → Covers bs q 0 0 → Covers bs r k z →
      Path bs (.plus q r k z)
  | load {q k} : Path bs q → Covers bs q k 8 → Path bs (.stored q k)

theorem Path.noStart {bs : List Memory.Block} {p : Memory.Place} (h : Path bs p) :
    p.hasStart = false := by
  induction h <;> simp_all only [Memory.Place.hasStart, Bool.false_or]

variable {q : Memory.Place} {k z : Nat} {x : Value}

theorem givenBlock (F : d.Finds base own h E v m) (N : NothingMissing d v)
    (hb : b ∈ d.blocks) : ∃ y, BlockGiven b E v y :=
  (supplied F.1 hb).resolve_right fun e => N b hb e.1 e.2

theorem covered (F : d.Finds base own h E v m) (N : NothingMissing d v)
    (C : Covers d.blocks q k z) :
    q.address v ≠ 0 ∧ (q.address v).toNat + k + z ≤ 2^55 ∧
    Access.ReadGrant v (q.address v + BitVec.ofNat 64 k) z := by
  obtain ⟨b,hb,rfl,fit,use⟩ := C
  obtain ⟨_,B⟩ := givenBlock F N hb
  exact ⟨B.some, by change (b.base v).toNat + k + z ≤ _; have := B.low; omega,
    (B.read use).1.sub k z fit⟩

theorem num_succ (s : Image) (a n : Nat) :
    number s a (n+1) = (s.mem (addr (a+n))).val * 2^(n*8) + number s a n := by
  induction n generalizing a with
  | zero => simp [number]
  | succ n ih =>
    rw [number, ih, number, Nat.add_mul, Nat.pow_add, Nat.mul_add]
    rw [show a+1+n = a+(n+1) by omega, Nat.mul_comm 256 (_ * _), Nat.mul_assoc,
      show 2^(1*8) = 256 by decide, Nat.add_left_comm]

theorem unpack (c : Call) (V : CertiFFI.Card.Walk.Bytes) (p : BitVec 64)
    (a : Nat) (M : ∀ i, c.mem (addr (a + i)) = ((V (p + BitVec.ofNat 64 i)).getD 0).toFin)
    (n : Nat) : number c.toImage a n = (Memory.number V p n).toNat := by
  unfold Memory.number
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [num_succ, M, ih, Versions.pack, BitVec.toNat_cast, BitVec.append_eq, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]
    rfl

theorem sumNat {i : Nat} (low : p.toNat + i ≤ 2^55) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]

structure Found (g : Bool) (c : Call) (x : Value) (n : Nat) : Prop where
  eq : x.n = n
  ok : x.ok
  src : ∀ a, x.source a → fits (reading g) a ∧ c.readable (addr a)

theorem field (F : d.Finds base own h E v m) (N : NothingMissing d v)
    (C : Covers d.blocks q k z)
    (P : Found g (snap E own h v) x (q.address v).toNat) :
    Found g (snap E own h v)
      (loadAt (snap E own h v).toImage (shift (reading g) x k) z)
      (Memory.number (memory v) (q.address v + BitVec.ofNat 64 k) z).toNat := by
  obtain ⟨_,L,R⟩ := covered F N C
  have low : 0 ≤ (x.n : Int) + k := by omega
  have hi : (x.n : Int) + k < space := by unfold space; have := P.eq; omega
  have eq : (shift (reading g) x k).n = (q.address v + BitVec.ofNat 64 k).toNat := by
    simp only [shift, Int.emod_eq_of_lt low hi, sumNat (show (q.address v).toNat + k ≤ 2^55 by omega)]
    have := P.eq
    omega
  refine ⟨?_, ⟨P.ok, Or.inr ⟨low,hi⟩⟩, ?_⟩
  · simp only [loadAt, eq]
    apply unpack (snap E own h v)
    intro i
    simp only [snap,addr_add]
  · intro a ha
    simp only [loadAt,eq] at ha
    rcases ha with old | ⟨lo,hi⟩
    · exact P.src a old
    · exact ⟨Or.inr (by unfold space; have := R.low; omega), read_byte R lo hi⟩

theorem absentZero {q : Memory.Place} (abs : q.absent v) : q.address v = 0 := by
  induction q with
  | before p n ih | after p n ih =>
    rw [Memory.Place.address,ite_eq_left (ih abs)]
  | plus p r n z ih _ => rw [Memory.Place.address,ite_eq_left (ih abs)]
  | _ => exact abs

theorem blockLow (F : d.Finds base own h E v m) (hb : b ∈ d.blocks) :
    (b.place.address v).toNat ≤ 2^55 := by
  rcases supplied F.1 hb with ⟨_,G⟩ | ⟨_,M⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) G.low
  · rw [absentZero M]; decide

theorem coverLow (F : d.Finds base own h E v m) (C : Covers d.blocks q k z) :
    (q.address v).toNat ≤ 2^55 := by
  obtain ⟨b,hb,rfl,_⟩ := C
  exact blockLow F hb

theorem subFound {c : Call} (P : Found g c x p.toNat) (K : k ≤ 2^55)
    (L : (p - BitVec.ofNat 64 k).toNat ≤ 2^55) :
    Found g c (shift (reading g) x (-(k:Int))) (p - BitVec.ofNat 64 k).toNat := by
  have hi := p.isLt
  have eq := P.eq
  have R : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have le : k ≤ p.toNat := by
    apply Classical.byContradiction; intro bad
    rw [BitVec.toNat_sub,R,Nat.mod_eq_of_lt (by omega)] at L
    omega
  have low : 0 ≤ (x.n:Int) + -(k:Int) := by omega
  have up : (x.n:Int) + -(k:Int) < space := by unfold space; omega
  refine ⟨?_,⟨P.ok,Or.inr ⟨low,up⟩⟩,P.src⟩
  rw [BitVec.toNat_sub_of_le (show BitVec.ofNat 64 k ≤ p from
    show (BitVec.ofNat 64 k).toNat ≤ p.toNat by omega),R]
  simp only [shift,Int.emod_eq_of_lt low up]
  omega

theorem addFound {c : Call} (P : Found g c x p.toNat) (K : k ≤ 2^55)
    (L : p.toNat ≤ 2^55) :
    Found g c (shift (reading g) x k) (p + BitVec.ofNat 64 k).toNat := by
  have eq := P.eq
  have low : 0 ≤ (x.n:Int) + k := by omega
  have up : (x.n:Int) + k < space := by unfold space; omega
  refine ⟨?_,⟨P.ok,Or.inr ⟨low,up⟩⟩,P.src⟩
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  simp only [shift,Int.emod_eq_of_lt low up]
  omega

theorem indexedFound {c : Call} {y : Value} (P : Found g c x p.toNat) (Q : Found g c y n)
    (L : (Memory.Place.moved p n).toNat ≤ 2^55) :
    let u := shift (reading g) x y.n
    Found g c ⟨u.n,u.ok ∧ y.ok,fun a => u.source a ∨ y.source a⟩ (Memory.Place.moved p n).toNat := by
  have eq := P.eq
  have eq' := Q.eq
  have bound : min (p.toNat + n) 0xffffffffffffffff < 2^64 := by omega
  simp only [Memory.Place.moved,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at L ⊢
  have low : 0 ≤ (x.n:Int) + y.n := by omega
  have up : (x.n:Int) + y.n < space := by unfold space; omega
  refine ⟨?_,⟨⟨P.ok,Or.inr ⟨low,up⟩⟩,Q.ok⟩,fun i h => Or.elim h (P.src i) (Q.src i)⟩
  simp only [shift,Int.emod_eq_of_lt low up]
  omega

theorem locate (F : d.Finds base own h E v m) (N : NothingMissing d v)
    (D : Path d.blocks q) (low : (q.address v).toNat ≤ 2^55) :
    Found g (snap E own h v) (place (reading g) (snap E own h v).toImage (pos q))
      (q.address v).toNat := by
  induction D with
  | @reg i hi =>
    have e : (reg i).val = i := Nat.mod_eq_of_lt hi
    refine ⟨?_,trivial,fun _ H => False.elim H⟩
    change (arg 64 v (reg i).val).toNat = (arg 64 v i).toNat
    rw [e]
  | load _ C ih =>
    rw [Memory.Place.address, ite_eq_right (covered F N C).1, pos, place]
    exact field F N C (ih (coverLow F C))
  | @stack k K =>
    exact subFound (x:={n:=v.regs.SP_EL0.toNat}) (p:=v.regs.SP_EL0)
      ⟨rfl,trivial,fun _ h => False.elim h⟩ K low
  | back _ C K ih =>
    rw [Memory.Place.address,ite_eq_right (covered F N C).1] at low ⊢
    exact subFound (ih (coverLow F C)) K low
  | ahead _ C K ih =>
    rw [Memory.Place.address,ite_eq_right (covered F N C).1]
    exact addFound (ih (coverLow F C)) K (coverLow F C)
  | index _ _ B C ih jh =>
    rw [Memory.Place.address,ite_eq_right (covered F N B).1,
      ite_eq_right (covered F N C).1] at low ⊢
    exact indexedFound (ih (coverLow F B)) (field F N C (jh (coverLow F C))) low

def factor (s : Bool) (a o t : Nat) : Scale := ⟨a,o,t,s⟩

def computed : Memory.Amount → Nat → Nat → Nat → Count
  | .reg i w s,a,o,t => .low (reg i) w (factor s a o t)
  | .stored p k z s,a,o,t => .scaledField (pos p) k z (factor s a o t)

def ScaleOK (bs : List Memory.Block) : Memory.Amount → Prop
  | .reg i _ _ => i < 31
  | .stored p k z _ => Path bs p ∧ Covers bs p k z

theorem intValue {bits : Nat} {val : BitVec bits} {w n : Nat} (s : Bool)
    (eq : w = bits) (num : n % 2^w = val.toNat) :
    integer n w s = (if s then val.toInt else (val.toNat : Int)) := by
  subst w
  cases s
  · simp [integer,num]
  · simp only [integer,num,BitVec.toInt_eq_toNat_cond,Bool.true_and,decide_eq_true_eq]
    by_cases h : 2 * val.toNat < 2 ^ bits
    · simp [h,Nat.not_le_of_lt h]
    · simp [h,Nat.le_of_not_gt h]

theorem regBits (i w : Nat) (v : State) :
    (arg 64 v i).toNat % 2^w = (arg w v i).toNat := by
  by_cases e : w = 64
  · subst w
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · simp [arg,Claim.reg,e,BitVec.extractLsb'_toNat]

theorem scaleFound {c : Call} {w a o t : Nat} {s : Bool} {y : Int}
    (div : 0 < o) (ok : x.ok) (src : ∀ i, x.source i → fits (reading g) i ∧ c.readable (addr i))
    (eq : integer x.n w s = y)
    (nEq : ((y + a) / o * t).toNat = n) :
    Found g c (scaled (reading g) (factor s a o t) x w) n := by
  refine ⟨?_,⟨ok,div⟩,src⟩
  simp only [scaled,factor,reading,Bool.false_eq_true,ite_false,eq,nEq]

theorem reg_eq (i : Nat) (hi : i < 31) :
    ((snap E own h v).x (reg i)).val = (arg 64 v i).toNat := by
  change (arg 64 v (reg i).val).toNat = _
  rw [show (reg i).val = i from Nat.mod_eq_of_lt hi]

def limit : Memory.Limit → Bound
  | .reg i => .reg (reg i)
  | .minus i j => .diff (reg i) (reg j)

def LimitOK : Memory.Limit → Prop
  | .reg i => i < 31
  | .minus i j => i < 31 ∧ j < 31

def NotScan : Length → Prop
  | .upTo .. => False
  | _ => True

theorem limit_eq {l : Memory.Limit} (D : LimitOK l) :
    bound (snap E own h v).toImage (limit l) = l.of v := by
  cases l with
  | reg i => exact reg_eq i D
  | minus i j =>
    simp only [bound,limit,Memory.Limit.of,reg_eq i D.1,reg_eq j D.2]

def count : Length → Count
  | .upTo stop lim => .search stop.has (lim.map limit)
  | .asMany i j w => .shared (.reg (reg i)) w (reg j)
  | .computed x a o t => computed x a o t
  | .fixed n => .fixed n
  | .reg i => .exact (.reg (reg i))
  | .endAt i => .untilAddr (reg i)
  | .sum k ts => .affine k (ts.map fun t => (t.1,reg t.2))
  | .stored p k z => .fieldOrZero (pos p) k z
  | .anywhere n => .fixed (8*n)
  | _ => .fixed 0 -- rejected by LengthOK

def LengthOK (u : Use) (bs : List Memory.Block) (as_ : List ArrayArg) (z : Nat) : Length → Prop
  | .upTo _ lim => (u = .read ∨ u = .update) ∧ ∀ b ∈ lim, LimitOK b
  | .asMany i j w => i < 31 ∧ j < 31 ∧ 0 < w ∧ (⟨w,.reg i,.endAt j,.read⟩ : ArrayArg) ∈ as_
  | .computed x _ o _ => 0 < o ∧ ScaleOK bs x
  | .fixed _ | .anywhere _ => True
  | .reg i => i < 31
  | .endAt i => i < 31 ∧ 0 < z
  | .sum _ ts => ∀ t ∈ ts, t.2 < 31
  | .stored p k w => Path bs p ∧ Covers bs p k w
  | _ => False

def Plain : Length → Prop
  | .stored .. => False
  | _ => True

def NoStored (d : Described) := ∀ a ∈ d.arrays, Plain a.length

def array (a : ArrayArg) := Piece.array (mode a.use) (pos a.place) a.size (count a.length)

theorem sum_eq (ts : List (Nat × Nat)) (k : Nat) (D : ∀ t ∈ ts, t.2 < 31) :
    (ts.map fun t => (t.1,reg t.2)).foldl (fun n t => n + t.1 * ((snap E own h v).x t.2).val) k =
    ts.foldl (fun n t => n + t.1 * (arg 64 v t.2).toNat) k := by
  induction ts generalizing k with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    simp only [reg_eq t.2 (D t (by simp))]
    exact ih _ fun y hy => D y (by simp [hy])

variable {A : ArrayArg} {ys : List (BitVec (A.size * 8))}

theorem row {as_ : List ArrayArg} {xs : Rows as_}
    (all : Supply E v as_ xs) (mem : A ∈ as_) : ∃ y, ArrayGiven A E v y := by
  induction as_ with
  | nil => contradiction
  | cons a as_ ih =>
    rw [Supply] at all
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,all.1⟩
    · exact ih all.2 later

def Included (d : Described) (ds : Description) :=
  ∀ a ∈ d.arrays, array a ∈ ds

theorem companion {i j w : Nat} {ys' : List (BitVec (w*8))} (G : ArrayGiven ⟨w,.reg i,.endAt j,.read⟩ E v ys')
    (lo : i < 31) (hi : j < 31) (pos : 0 < w) :
    (toEnd (reading g) (snap E own h v).toImage
      (place (reading g) (snap E own h v).toImage (.reg (reg i))) w (reg j)).ok := by
  have eq : arg 64 v j = arg 64 v i + BitVec.ofNat 64 (w * ys'.length) := G.count
  have e := reg_eq (E:=E) (own:=own) (h:=h) (v:=v) j hi
  rw [eq,sumNat (p:=arg 64 v i) (i:=w * ys'.length) G.low] at e
  simp only [toEnd,reading,place,Bool.false_eq_true,ite_false,e,reg_eq i lo,
    Nat.add_sub_cancel_left,Nat.mul_mod_right, pos, Nat.le_add_right, or_true,and_self]

theorem shared {i j w : Nat} (F : d.Finds base own h E v m) (non : d.nullable = [])
    (inc : Included d ds)
    (D : i < 31 ∧ j < 31 ∧ 0 < w ∧ (⟨w,.reg i,.endAt j,.read⟩ : ArrayArg) ∈ d.arrays)
    (C : ((arg 64 v j).toNat - (arg 64 v i).toNat) / w = n) :
    Found g (snap E own h v)
      (quantity (reading g) (snap E own h v).toImage ds x z
        (.shared (.reg (reg i)) w (reg j))) n := by
  have R := F.2.1
  rw [non] at R
  obtain ⟨ys',G⟩ := row R D.2.2.2
  rw [quantity]
  refine ⟨?_,⟨companion G D.1 D.2.1 D.2.2.1,inc _ D.2.2.2⟩,fun _ h => False.elim h⟩
  simp only [toEnd,reading,place,Bool.false_eq_true,ite_false,reg_eq i D.1,reg_eq j D.2.1,
    Nat.add_zero,C]

theorem amount (F : d.Finds base own h E v m) (N : NothingMissing d v)
    (non : d.nullable = []) (inc : Included d ds)
    (G : ArrayGiven A E v ys) (D : LengthOK A.use d.blocks d.arrays A.size A.length)
    (guard : g = true ∨ Plain A.length)
    (notScan : NotScan A.length)
    (P : Found g (snap E own h v) x (A.place.address v).toNat) :
    Found g (snap E own h v)
      (quantity (reading g) (snap E own h v).toImage ds x A.size (count A.length)) ys.length := by
  have C := G.count
  cases L : A.length <;> simp only [L, LengthOK,NotScan] at C D guard notScan
  case fixed => exact ⟨C.symm,trivial,fun _ H => False.elim H⟩
  case anywhere => exact ⟨C.symm,trivial,fun _ H => False.elim H⟩
  case reg i => exact ⟨(reg_eq i D).trans C,trivial,fun _ H => False.elim H⟩
  case sum k ts => exact ⟨(sum_eq ts k D).trans C,trivial,fun _ H => False.elim H⟩
  case stored p k w =>
    have e := guard.resolve_right (fun e => e)
    have Q := locate (g:=g) F N D.1 (coverLow F D.2)
    have nz : (p.address v).toNat ≠ 0 := fun e =>
      (covered F N D.2).1 (BitVec.eq_of_toNat_eq e)
    subst g
    rw [count,quantity,ite_eq_left (show (reading true).guardFieldBase = true by rfl),
      ite_eq_right (mt (Eq.trans Q.eq.symm) nz)]
    have B := field F N D.2 Q
    simp only [ite_eq_right (covered F N D.2).1] at C
    exact ⟨B.eq.trans C,B.ok,B.src⟩
  case asMany i j w => exact shared (x:=x) (z:=A.size) F non inc D C
  case computed num a o t =>
    cases num with
    | reg i w sg =>
      have hi : i < 31 := D.2
      simp only [count,computed,quantity]
      refine scaleFound D.1 trivial (fun _ h => False.elim h) ?_ C
      apply intValue (val:=arg w v i) sg rfl
      rw [reg_eq i hi,regBits]
    | stored p k z sg =>
      obtain ⟨P,B⟩ : Path d.blocks p ∧ Covers d.blocks p k z := D.2
      simp only [count,computed,quantity]
      simp only [Memory.Amount.length,Memory.Amount.value] at C
      have Q := field F N B (locate (g:=g) F N P (coverLow F B))
      rw [ite_eq_right (covered F N B).1] at C
      refine scaleFound D.1 Q.ok Q.src ?_ C
      apply intValue (val:=Memory.number (memory v) (p.address v + BitVec.ofNat 64 k) z)
        sg (Nat.mul_comm _ _)
      rw [Q.eq,Nat.mul_comm 8,Nat.mod_eq_of_lt (BitVec.isLt _)]
  case endAt i =>
    have eq := reg_eq (E:=E) (own:=own) (h:=h) (v:=v) i D.1
    change arg 64 v i = _ at C
    rw [C,sumNat G.low] at eq
    simp only [count,quantity,toEnd,reading,Bool.false_eq_true,ite_false,eq,P.eq,
      Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ D.2,Nat.mul_mod_right,Nat.add_zero]
    exact ⟨rfl,⟨P.ok,Or.inr (Nat.le_add_right _ _),D.2,trivial⟩, P.src⟩
  all_goals contradiction

theorem elementNumber {i : Nat} {word : BitVec (z*8)}
    (view : Versions.wordView (memory v) (p + BitVec.ofNat 64 (z * i)) z word) :
    number (snap E own h v).toImage (p.toNat + i*z) z = word.toNat := by
  have eq := Memory.number_of_view view
  rw [← eq]
  apply unpack (snap E own h v)
  intro j
  simp only [snap,Nat.add_assoc,addr_add,BitVec.ofNat_add,BitVec.add_assoc,Nat.mul_comm i z]

-- Either the search encounters an actual hit in the supplied list, or
-- the supplied list fills the bound. This suffices even for repeated hits.
theorem searchEnd {stop : Memory.Ranges} {lim : Option Memory.Limit}
    (G : ArrayGiven A E v ys) (rd : A.use = .read ∨ A.use = .update)
    (L : A.length = .upTo stop lim) (D : ∀ b ∈ lim, LimitOK b) :
    (∃ i < ys.length, stop.has
      (number (snap E own h v).toImage ((A.place.address v).toNat + i*A.size) A.size)) ∨
    ∃ b, lim.map limit = some b ∧ ys.length = bound (snap E own h v).toImage b := by
  have C := G.count
  simp only [L] at C
  obtain ⟨before,last,e,ends⟩ := C
  have tail := ends.2
  cases last with
  | some w =>
    left
    have hit : stop.has w.toNat := by
      cases lim <;> simp only [Option.map] at tail
      · exact tail
      · exact tail.1
    have hi : before.length < ys.length := by rw [e]; simp
    refine ⟨_,hi,?_⟩
    rw [elementNumber ((G.read rd).2.get hi)]
    simpa [e] using hit
  | none =>
    right
    cases lim with
    | none => exact False.elim tail
    | some b =>
      refine ⟨limit b,rfl,?_⟩
      rw [limit_eq (D b rfl),e]
      simpa using tail

theorem scanned {stop : Memory.Ranges} {lim : Option Memory.Limit}
    (G : ArrayGiven A E v ys) (rd : A.use = .read ∨ A.use = .update)
    (L : A.length = .upTo stop lim) (D : ∀ b ∈ lim, LimitOK b)
    (P : Found g (snap E own h v) x (A.place.address v).toNat) :
    available (reading g) (snap E own h v)
      (scan (snap E own h v).toImage (mode A.use) x A.size stop.has (lim.map limit)) := by
  have terminal := searchEnd (E:=E) (own:=own) (h:=h) G rd L D
  refine ⟨⟨P.ok,?_⟩,fun _ => P.src,?_⟩
  · intro no
    rcases terminal with ⟨i,_,hit⟩ | ⟨b,eq,_⟩
    · exact ⟨i,by rw [P.eq]; exact hit⟩
    · rw [no] at eq; contradiction
  · rintro a ⟨i,within,early,lo,hi⟩
    have lt : i < ys.length := by
      rcases terminal with ⟨j,lt,hit⟩ | ⟨b,eq,len⟩
      · by_cases e : j < i
        · exact False.elim (early j e (by rw [P.eq]; exact hit))
        · omega
      · rw [len]; exact within b eq
    have bound := Nat.mul_le_mul_left A.size lt
    rw [Nat.mul_succ,Nat.mul_comm A.size i] at bound
    rw [P.eq] at lo hi
    exact region G.low (fun h => (G.read h).1) G.write (by omega) (by omega)

theorem normalPlan (r : Reading) (s : Image) (ds : Description) (a : ArrayArg) (N : NotScan a.length) :
    plan r s ds (array a) =
    let v := place r s (pos a.place)
    let q := quantity r s ds v a.size (count a.length)
    ⟨mode a.use, v.ok ∧ q.ok, fun i => v.source i ∨ q.source i,
      fun i => v.n ≤ i ∧ i < v.n + a.size*q.n⟩ := by
  unfold array
  cases e : a.length <;> try rfl
  case upTo => rw [e] at N; exact False.elim N
  case computed x _ _ _ => cases x <;> rfl

theorem arrayOK (F : d.Finds base own h E v m) (N : NothingMissing d v)
    (non : d.nullable = []) (inc : Included d ds)
    (G : ArrayGiven A E v ys) (D : Path d.blocks A.place)
    (L : LengthOK A.use d.blocks d.arrays A.size A.length) (guard : g = true ∨ Plain A.length) :
    available (reading g) (snap E own h v)
      (plan (reading g) (snap E own h v).toImage ds (array A)) := by
  have P := locate (g:=g) F N D (Nat.le_trans (Nat.le_add_right _ _) G.low)
  by_cases numericCount : NotScan A.length
  case neg =>
    obtain ⟨stop,lim,e⟩ : ∃ stop lim, A.length = .upTo stop lim := by
      cases e : A.length <;> simp only [e,NotScan] at numericCount <;> try contradiction
      exact ⟨_,_,rfl⟩
    rw [e] at L
    rw [array,e,count,plan]
    exact scanned G L.1 e L.2 P
  have Q := amount (ds:=ds) F N non inc G L guard numericCount P
  rw [normalPlan _ _ _ _ numericCount]
  refine ⟨⟨P.ok,Q.ok⟩,fun _ i h => Or.elim h (P.src i) (Q.src i),?_⟩
  intro i H
  simp only [P.eq,Q.eq] at H
  exact region G.low (fun h => (G.read h).1) G.write H.1 H.2

open CertiFFI.Card.Entry.CallSafety.Claim.Joint (CodedArg Codes CodedGiven CodedAll ErrnoGiven Errno)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory (Variable VariableGiven VariablesGiven Before)

def HasCode (c : CodedArg) (y : List (BitVec 8)) : (cs : List CodedArg) → Codes cs → Prop
  | [], _ => False
  | b :: bs, xs => (c = b ∧ y = xs.1) ∨ HasCode c y bs xs.2

theorem codeEntry {c : CodedArg} {cs : List CodedArg} {xs : Codes cs}
    (mem : c ∈ cs) : ∃ y, HasCode c y cs xs := by
  induction cs with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨xs.1,Or.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨y,H⟩ := ih (xs:=xs.2) later
      exact ⟨y,Or.inr H⟩

theorem codeGiven {c : CodedArg} {cs : List CodedArg} {xs : Codes cs} {y : List (BitVec 8)}
    (all : CodedAll v cs xs) (mem : HasCode c y cs xs) : CodedGiven c v y := by
  induction cs with
  | nil => exact False.elim mem
  | cons b bs ih =>
    rw [HasCode] at mem
    rw [CodedAll] at all
    rcases mem with ⟨rfl,rfl⟩ | later
    · exact all.1
    · exact ih all.2 later

-- Arbitrary decoders have no Count constructor. A fixed complete length
-- can come from the decoder or from the allowed inputs.
def FixedCode (d : Described) (c : CodedArg) : Prop :=
  ∃ n, ∀ s (m : Input d), d.allowed s m → ∀ y, HasCode c y d.coded m.coded →
    c.long y = some y.length → y.length = n

open Classical in
def codeLen (d : Described) (c : CodedArg) :=
  if h : FixedCode d c then Classical.choose h else 0

def coded (d : Described) (c : CodedArg) :=
  Piece.array .read (pos c.place) 1 (.fixed (codeLen d c))

def global (base : BitVec 64) (w : Variable) : Piece :=
  .bytes (mode w.use) (.literal (w.start base).toFin) w.size (inPart w.parts) false

def errorBytes (own : Own) : Piece := .bytes .change (.literal own.errno.toFin) 4 allBytes false

theorem codeOK {c : CodedArg} (F : d.Finds base own h E v m) (N : NothingMissing d v)
    (mem : c ∈ d.coded) (D : Path d.blocks c.place) (L : FixedCode d c) :
    available (reading g) (snap E own h v)
      (plan (reading g) (snap E own h v).toImage ds (coded d c)) := by
  obtain ⟨y,Y⟩ := codeEntry (xs:=m.coded) mem
  have G := codeGiven F.2.2.1 Y
  have eq : y.length = codeLen d c := by
    unfold codeLen
    rw [dite_eq_left L]
    exact Classical.choose_spec L _ m F.2.2.2.2.2 y Y G.complete
  have P := locate (g:=g) F N D (Nat.le_trans (Nat.le_add_right _ _) G.low)
  unfold coded
  rw [plan,quantity] <;> try (intros; contradiction)
  refine ⟨⟨P.ok,trivial⟩,fun _ i h => P.src i (Or.resolve_right h id),?_⟩
  intro i H
  simp only [P.eq,← eq,Nat.one_mul] at H
  exact region (u:=.read) G.low (fun _ => G.read) (fun ne => False.elim (ne rfl)) H.1 H.2

theorem varEntry {ws : List Variable} {xs : Before ws} {w : Variable}
    (all : VariablesGiven base E v ws xs) (mem : w ∈ ws) : ∃ y, VariableGiven base w E v y := by
  induction ws with
  | nil => contradiction
  | cons b bs ih =>
    rw [VariablesGiven] at all
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,all.1⟩
    · exact ih all.2 later

theorem varOK {w : Variable} (F : d.Finds base own h E v m) (mem : w ∈ d.vars) :
    available (reading g) (snap E own h v)
      (plan (reading g) (snap E own h v).toImage ds (global base w)) := by
  obtain ⟨_,G⟩ := varEntry F.2.2.2.1 mem
  refine ⟨trivial,fun _ _ h => False.elim h,?_⟩
  intro i H
  refine region G.read.1.low (fun _ => G.read.1) (fun ne => G.write ?_) H.2.1 H.2.2.1
  cases e : w.written <;> simp [Variable.use,e] at *

theorem errnoOK {e : Bool} {y : Errno e} (G : ErrnoGiven own h E v e y) (yes : e = true) :
    available (reading g) (snap E own h v)
      (plan (reading g) (snap E own h v).toImage ds (errorBytes own)) := by
  subst e
  rw [ErrnoGiven] at G
  exact ⟨trivial,fun _ _ h => False.elim h,fun _ H =>
    region (u:=.update) G.2.1 (fun _ => G.2.2.2.2.1) (fun _ => G.2.2.2.2.2.1) H.2.1 H.2.2.1⟩

structure Supported (d : Described) : Prop where
  nullable : d.nullable = []
  blocks : ∀ b ∈ d.blocks, Path d.blocks b.place
  arrays : ∀ a ∈ d.arrays, Path d.blocks a.place ∧ LengthOK a.use d.blocks d.arrays a.size a.length
  codes : ∀ c ∈ d.coded, Path d.blocks c.place ∧ FixedCode d c

def emit (base : BitVec 64) (own : Own) (d : Described) :=
  d.blocks.map block ++ d.arrays.map array ++ d.coded.map (coded d) ++ d.vars.map (global base)
    ++ (if d.errno then [errorBytes own] else [])

open Classical in
def pieces (base : BitVec 64) (own : Own) (d : Described) : Option Description :=
  if Supported d then some (emit base own d) else none

theorem translate (tr : pieces base own d = some ds) : Supported d ∧ ds = emit base own d := by
  unfold pieces at tr
  split at tr
  · exact ⟨by assumption,(Option.some.inj tr).symm⟩
  · contradiction

theorem included : Included d (emit base own d) := by
  intro a ha
  simp only [emit,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))))

theorem complete (tr : pieces base own d = some ds) :
    ds.length = d.blocks.length + d.arrays.length + d.coded.length + d.vars.length + (if d.errno then 1 else 0) := by
  obtain ⟨S,rfl⟩ := translate tr
  cases e : d.errno <;> simp [emit,e,Nat.add_assoc]

theorem blockOK (F : d.Finds base own h E v m) (N : NothingMissing d v)
    (hb : b ∈ d.blocks) (D : Path d.blocks b.place) :
    available (reading g) (snap E own h v)
      (plan (reading g) (snap E own h v).toImage ds (block b)) := by
  obtain ⟨_,G⟩ := givenBlock F N hb
  have P := locate (g:=g) F N D (Nat.le_trans (Nat.le_add_right _ _) G.low)
  rw [block,plan]
  refine ⟨P.ok,fun _ => P.src,?_⟩
  intro i H
  simp only [P.eq] at H
  exact region G.low (fun h => (G.read h).1) G.write H.2.1 H.2.2.1

theorem one (F : d.Finds base own h E v m) (tr : pieces base own d = some ds)
    (N : NothingMissing d v) (guard : g = true ∨ NoStored d) :
    ∀ p ∈ ds, available (reading g) (snap E own h v)
      (plan (reading g) (snap E own h v).toImage ds p) := by
  obtain ⟨S,rfl⟩ := translate tr
  intro p hp
  simp only [emit,List.mem_append,List.mem_map] at hp
  rcases hp with (((⟨b,hb,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨c,hc,rfl⟩) | ⟨w,hw,rfl⟩) | ep
  · exact blockOK F N hb (S.blocks b hb)
  · have R := F.2.1
    rw [S.nullable] at R
    obtain ⟨_,G⟩ := row R ha
    exact arrayOK F N S.nullable included G (S.arrays a ha).1 (S.arrays a ha).2 (guard.imp_right fun h => h a ha)
  · exact codeOK F N hc (S.codes c hc).1 (S.codes c hc).2
  · exact varOK F hw
  · split at ep
    · obtain rfl := List.mem_singleton.mp ep
      exact errnoOK F.2.2.2.2.1 (by assumption)
    · contradiction


open CertiFFI.Card.Entry.CallSafety.Claim.Joint
  (Header Says Models End WorksJoint Hidden Ends Sure)
open CertiFFI.Card.Entry CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep

-- Newest first. The suffix is precisely the older history of this occurrence.
def Occurs (H : Header) (j : Nat) (older : History) (c : Joint.Call) : History → Prop
  | [] => False
  | b :: bs => (c = b ∧ older = bs ∧ b.number = j ∧ b.number ∈ H.listed) ∨ Occurs H j older c bs

def calls (H : Header) (j : Nat) (E : Env) (own : Own) (h : History) : Calls :=
  fun x => ∃ older c, Occurs H j older c h ∧ x = snap E own older c.first

def Names (w : Says) (d : Described) : Prop :=
  w = .described d ∨ ∃ may, w = .dealing d may

def Captured (H : Header) (j : Nat) (base : BitVec 64) (own : Own) (E : Env)
    (h : History) (d : Described) : Prop :=
  ∀ older c, Occurs H j older c h → ∃ m, d.Finds base own older E c.first m

def PresentAt (H : Header) (j : Nat) (h : History) (d : Described) : Prop :=
  ∀ older c, Occurs H j older c h → NothingMissing d c.first

variable {H : Header} {j : Fin H.assumed.length} {s : State}
    {value : H.Seen → H.Held → End H → Prop} {input : H.Held}

theorem fromAsks {w : Says} {words : w.Words} (name : Names w d)
    (asked : w.Asks base own h E v words) : ∃ y, d.Finds base own h E v y := by
  rcases name with rfl | ⟨may,rfl⟩ <;> rw [Says.Asks] at asked <;>
    obtain ⟨y,F,_⟩ := asked.2.2 <;> exact ⟨y,F⟩

theorem history (name : Names H.assumed[j].says d)
    (all : H.FollowsAll base own E value s input h) :
    Captured H j base own E h d := by
  induction h with
  | nil => exact fun _ _ h => False.elim h
  | cons b bs ih =>
    rw [Header.FollowsAll] at all
    intro older c occ
    rw [Occurs] at occ
    rcases occ with ⟨rfl,rfl,eq,listed⟩ | earlier
    · obtain ⟨i,w,_,num,asked⟩ := all.2 listed
      have e : i = j := Fin.ext (num.symm.trans eq)
      subst i
      exact fromAsks name asked
    · exact ih all.1 older c earlier

theorem follows (name : Names H.assumed[j].says d)
    (fol : H.Follows base own E value s input h) : Captured H j base own E h d := by
  unfold Header.Follows at fol
  split at fol
  · rename_i empty
    intro older c occ
    clear fol
    induction h with
    | nil => exact False.elim occ
    | cons b bs ih =>
      rw [Occurs,empty] at occ
      rcases occ with ⟨_,_,_,bad⟩ | earlier
      · contradiction
      · exact ih earlier
  · exact history name fol

variable {j' : Nat}
theorem listed (C : Captured H j' base own E h d) (tr : pieces base own d = some ds)
    (N : PresentAt H j' h d) (guard : g = true ∨ NoStored d) :
    S1_as (reading g) (calls H j' E own h) ds ∧ S2_as (reading g) (calls H j' E own h) ds := by
  have good : memoryClaim (reading g) (calls H j' E own h) ds := by
    rintro _ ⟨older,c,occ,rfl⟩
    obtain ⟨m,F⟩ := C older c occ
    exact one F tr (N older c occ) guard
  exact ⟨good,good⟩

def Results (H : Header) (j : Nat) (base : BitVec 64) (own : Own) (E : Env)
    (h : History) (d : Described) : Prop :=
  Captured H j base own E h d ∧
  ∀ ds, pieces base own d = some ds → PresentAt H j h d →
    S1_as {guardFieldBase := true} (calls H j E own h) ds ∧
    S2_as {guardFieldBase := true} (calls H j E own h) ds ∧
    (NoStored d → S1 (calls H j E own h) ds ∧ S2 (calls H j E own h) ds)

theorem results (C : Captured H j' base own E h d) : Results H j' base own E h d := by
  refine ⟨C,fun ds tr N => ?_⟩
  have pair := listed (g:=true) C tr N (Or.inl rfl)
  exact ⟨pair.1,pair.2,fun ns => listed (g:=false) C tr N (Or.inr ns)⟩

theorem fullEnds {vectors exits : Bool} {fars : List Joint.Far} {lands : List (BitVec 64)}
    {steps : Option Nat} {ap : AccessPlan} {env : History → Env}
    {scope : History → BitVec 64 → Prop} {D D' : Bool → History → State → Prop}
    (ne : fars ≠ []) (weaken : ∀ h t, D true h t → D' true h t)
    (execution : Ends vectors fars exits lands steps ap env s scope D) :
    Ends vectors fars exits lands steps ap env s scope D' := by
  cases fars with
  | nil => contradiction
  | cons f fs =>
    cases steps with
    | some n => exact False.elim execution
    | none =>
      intro simd low ret
      exact Sure.mono (fun h t ht => ⟨ht.1,weaken h t ht.2⟩) (execution simd low ret)

-- Same execution specification, with the full-history postcondition projected to the sentences.
theorem fromWorksJoint {models : Models H.assumed}
    {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat}
    {steps : Option (H.Seen → H.Held → Nat)}
    {handed : H.Seen → H.Held → List (BitVec 64 × Nat)}
    (name : Names H.assumed[j].says d)
    (W : WorksJoint H models base allowed stack steps value handed)
    (ap : AccessPlan) (E : Env) (s : State) :
    Called (H.code base) (H.reaches base) ap E s <| ∀ (own : Own) (hid : Hidden H.guard) (m : H.Held),
      let hs := H.handed (handed (H.seen s) m)
      H.Premises models base allowed stack ap E s own hid m hs →
      let all := H.allAreas base s hid (stack (H.seen s) m) m ++ H.errnoArea own
      Ends H.vectors.any (H.fars base own s) H.inPieces (H.lands.map (base + BitVec.ofNat 64 ·))
        (steps.map fun k => k (H.seen s) m) ap (fun _ => E) s (H.scopeAll all hs)
        fun full h _ => full = true → Results H j base own E h d := by
  intro load safe det atStart own hid m hs prem all
  have execution := W.2 ap E s load safe det atStart own hid m prem
  have ne : H.fars base own s ≠ [] := by
    have hn : H.assumed ≠ [] := by
      intro e
      exact (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) (congrArg List.length e)
    unfold Header.fars
    cases H.allocates <;> simp [hn]
  exact fullEnds ne (fun _ _ post full => results (follows name (post.1 full))) execution


-- Membership in the dependent list, retaining both the array and its contents.
def HasRow (a : ArrayArg) (y : List (BitVec (a.size * 8))) :
    (as_ : List ArrayArg) → Rows as_ → Prop
  | [], _ => False
  | b :: bs, xs =>
    (Sigma.mk (β:=fun a : ArrayArg => List (BitVec (a.size * 8))) a y = ⟨b,xs.1⟩) ∨
      HasRow a y bs xs.2

theorem rowGiven {as_ : List ArrayArg} {xs : Rows as_}
    (all : Supply E v as_ xs) (mem : HasRow A ys as_ xs) : ArrayGiven A E v ys := by
  induction as_ with
  | nil => exact False.elim mem
  | cons b bs ih =>
    rw [HasRow] at mem
    rw [Supply] at all
    rcases mem with eq | later
    · cases eq
      exact all.1
    · exact ih all.2 later

def textData (t : List Byte) : List (BitVec 8) := (t ++ [0]).map BitVec.ofFin

def TextFixed (d : Described) (t : List Byte) : Prop :=
  (d.nullable = [] ∧ ∃ l u, (u = Use.read ∨ u = .update) ∧
    ∀ s (m : Input d), d.allowed s m →
      HasRow ⟨1,.reg 2,l,u⟩ (textData t) d.arrays m.arrays) ∨
  (∃ c : Joint.CodedArg, c.place = .reg 2 ∧
    ∀ s (m : Input d), d.allowed s m → HasCode c (textData t) d.coded m.coded)

variable {t : List Byte}

theorem textGiven (F : d.Finds base own h E v m) (T : TextFixed d t) :
    Access.ReadGrant v (arg 64 v 2) (textData t).length ∧
    ∀ i (hi : i < (textData t).length),
      memory v (arg 64 v 2 + BitVec.ofNat 64 i) = some (textData t)[i] := by
  have allow := F.2.2.2.2.2
  rcases T with ⟨n,l,u,rd,H⟩ | ⟨c,addr,H⟩
  · have R := F.2.1
    rw [n] at R
    have G := rowGiven R (H _ m allow)
    obtain ⟨r,w⟩ := G.read rd
    change Access.ReadGrant v (arg 64 v 2) (1 * (textData t).length) at r
    rw [Nat.one_mul] at r
    refine ⟨r,?_⟩
    intro i hi
    have B := w.get hi 0 (show 0 < 1 by decide)
    change memory v (arg 64 v 2 + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 0) =
      some ((textData t)[i].extractLsb' 0 8) at B
    simpa using B
  · have G := codeGiven F.2.2.1 (H _ m allow)
    have eq : c.place.address v = arg 64 v 2 := by rw [addr]; rfl
    rw [← eq]
    exact ⟨G.read,G.bytes⟩

theorem S3one (F : d.Finds base own h E v m) (T : TextFixed d t)
    (nz : 0 ∉ t) : S3 (only (snap E own h v)) t := by
  obtain ⟨R,B⟩ := textGiven F T
  have each (i : Nat) (hi : i < (t ++ [0]).length) :
      textByte {} (snap E own h v) i (t ++ [0])[i] := by
    have hi' : i < (textData t).length := by simpa [textData] using hi
    have low := R.low
    change fits {} ((arg 64 v 2).toNat + i) ∧
      (snap E own h v).readable (addr ((arg 64 v 2).toNat + i)) ∧
      ((memory v (BitVec.ofFin (addr ((arg 64 v 2).toNat + i)))).getD 0).toFin = _
    refine ⟨Or.inr (by unfold space; omega),read_byte R (by omega) (by omega),?_⟩
    rw [addr_add,B i hi']
    simp only [textData, List.getElem_map, Option.getD_some]
  rintro c e
  change c = _ at e
  subst c
  constructor
  · intro i hi
    exact ⟨fun _ eq => nz (eq ▸ List.getElem_mem hi),
      by have b := each i (by simp; omega); rw [List.getElem_append_left hi] at b; exact b⟩
  · intro _
    simpa using each t.length (by simp)

theorem listedS3 (C : Captured H j' base own E h d) (T : TextFixed d t)
    (nz : 0 ∉ t) : S3 (calls H j' E own h) t := by
  rintro _ ⟨older,c,occ,rfl⟩
  obtain ⟨_,F⟩ := C older c occ
  exact S3one F T nz _ rfl

end CertiFFI.Card.Entry.CallSafety.Said.Listed
