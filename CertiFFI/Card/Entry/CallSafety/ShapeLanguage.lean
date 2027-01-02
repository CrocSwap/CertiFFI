/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ShapePieces

/-! # Shapes of read-only linked memory

The proofs cover realizability, equivalence with read-only lists, address uniqueness, and doubly linked lists. The axiom reports follow the examples.

A shape description names:
1. Numbered kinds of nodes (`kinds : List NodeKind`). Each kind is a struct layout as in
   `Block` (`size`, `align`, non-link `parts`), together with its 8-byte `links` (each
   giving target kind, anchor offset inside that target node, and low tag-bit count) and
   an optional trailing array of records (`tail`) whose length stands in a fixed field of
   the node or is unconstrained (`.any`).
2. First pointers (`firsts : List FirstPtr`), each in an argument register `x0`..`x7` or in
   an 8-byte field of a read/updated non-null struct in `blocks`.
3. Pure data only: numbers, lists, and constructors — no functions and no proofs.

Contents (`ShapeContents D`) hold the target of each first pointer and, for each kind, a
list of node contents (each node once, so rings, DAGs, and shared nodes in multiple chains
are no special case). A link value separates `to : Option Nat` and `tag : BitVec tagBits`,
so `none` ("leads nowhere") with nonzero tag bits is representable.

Only memory that our function READS is described here. The pure memory-level predicate
`NodesHold` is factored cleanly from `ShapeGiven` so that post-state link updates on the
same node addresses (e.g. doubly-linked list reversal) reuse the same definitions. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk (Bytes)
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-! ## 1. Shape descriptions (pure data: numbers, lists, constructors) -/

/-- One 8-byte link field inside a node or inside a trailing array record.
`offset`: byte offset from node (or record) start, a multiple of 8.
`target`: kind number in `ShapeDesc.kinds` to which this link leads.
`anchor`: byte offset inside the target node (0 for the node start, or an embedded anchor
  such as an intrusive `list_head` inside another struct).
`tagBits`: number of low bits used as inline data (0 for an untagged pointer). -/
structure LinkSpec where
  offset : Nat
  target : Nat
  anchor : Nat := 0
  tagBits : Nat := 0
  deriving DecidableEq

/-- How the length of a node's trailing array is given.
`inField offset size valid`: unsigned `size`-byte integer (1, 2, 4, or 8 bytes) at `offset`
  inside the node's fixed prefix, disjoint from `parts`, `links`, and the trailing array;
  `valid` restricts permitted lengths (empty list permits every length fitting in `size` bytes).
`any`: no length field inside the node; the statement holds for every length. -/
inductive TailLen where
  | inField (offset size : Nat) (valid : Ranges := [])
  | any
  deriving DecidableEq

/-- A trailing array of records (which may contain links and data fields) at the end of a node.
`offset`: byte offset from node start where record 0 begins.
`elemSize`: size of one record in bytes.
`elemAlign`: alignment of one record (1, 2, 4, 8, or 16).
`len`: how the number of records is determined (`inField` or `any`).
`parts`: non-link fields of one record (offsets relative to record start).
`links`: link fields of one record (offsets relative to record start). -/
structure TailSpec where
  offset : Nat
  elemSize : Nat
  elemAlign : Nat
  len : TailLen
  parts : List Part := []
  links : List LinkSpec := []

/-- One kind of node, numbered by its position in `ShapeDesc.kinds`.
`size`, `align`, `parts`: fixed prefix layout as in `Block` (`parts` holds only non-link,
  non-length fields; `parts` may be empty, e.g. for pure link nodes).
`links`: 8-byte link fields in the fixed prefix.
`tail`: optional trailing array of records at the end of the node. -/
structure NodeKind where
  size : Nat
  align : Nat
  parts : List Part := []
  links : List LinkSpec := []
  tail : Option TailSpec := none

/-- Total byte size of a node of kind `k` whose trailing array has `tailLen` records. -/
def NodeKind.totalSize (k : NodeKind) (tailLen : Nat) : Nat :=
  match k.tail with
  | none => k.size
  | some t => max k.size (t.offset + t.elemSize * tailLen)

/-- A first pointer into the shape: either an argument register `.reg r` (`r < 8`), or an
8-byte field `.stored p o` of a read/updated non-null struct in `blocks`. -/
structure FirstPtr where
  place : Place
  target : Nat
  anchor : Nat := 0
  tagBits : Nat := 0
  deriving DecidableEq

/-- Complete description of a read-only linked shape. Pure data only. -/
structure ShapeDesc where
  kinds : List NodeKind
  firsts : List FirstPtr

/-! ## 2. Abstract contents (no addresses, no machine state) -/

/-- Abstract value of one link with `tagBits` low data bits.
`to = none` means "leads nowhere" (upper pointer bits are 0), while `tag` may still be nonzero.
`to = some k` means node number `k` of the link's target kind. -/
structure LinkVal (tagBits : Nat) where
  to : Option Nat
  tag : BitVec tagBits := 0

/-- Values of all link fields in `ls`, in order. -/
def LinkVals : List LinkSpec → Type
  | [] => Unit
  | l :: ls => LinkVal l.tagBits × LinkVals ls

/-- Contents of one record in a trailing array `t`. -/
structure RecordContent (t : TailSpec) where
  parts : Contents t.parts
  links : LinkVals t.links

/-- Contents of a node's optional trailing array. -/
abbrev TailContent : Option TailSpec → Type
  | none => Unit
  | some t => List (RecordContent t)

def TailContent.length : (t : Option TailSpec) → TailContent t → Nat
  | none, _ => 0
  | some _, rs => List.length rs

/-- Contents of one node of kind `k`. -/
structure NodeContent (k : NodeKind) where
  parts : Contents k.parts
  links : LinkVals k.links
  tail : TailContent k.tail

/-- Byte size of a concrete node `nd` of kind `k`. -/
def NodeKind.nodeSize (k : NodeKind) (nd : NodeContent k) : Nat :=
  k.totalSize (TailContent.length k.tail nd.tail)

/-- For each kind in `ks`, the list of all nodes of that kind (each node once). -/
def KindNodes : List NodeKind → Type
  | [] => Unit
  | k :: ks => List (NodeContent k) × KindNodes ks

def KindNodes.kindCount : (ks : List NodeKind) → KindNodes ks → Nat → Nat
  | [], _, _ => 0
  | _ :: _, ns, 0 => ns.1.length
  | _ :: ks, ns, j + 1 => KindNodes.kindCount ks ns.2 j

/-- Values of all first pointers in `fs`, in order. -/
def FirstVals : List FirstPtr → Type
  | [] => Unit
  | f :: fs => LinkVal f.tagBits × FirstVals fs

/-- Abstract contents of a shape `D`: first-pointer targets and per-kind node lists. -/
structure ShapeContents (D : ShapeDesc) where
  firsts : FirstVals D.firsts
  nodes : KindNodes D.kinds

/-! ### Well-formedness, value validity, and reachability on abstract contents -/

def LinkVals.InBounds (ks : List NodeKind) (ns : KindNodes ks) :
    (ls : List LinkSpec) → LinkVals ls → Prop
  | [], _ => True
  | l :: ls, v =>
      (match v.1.to with | none => True | some k => k < KindNodes.kindCount ks ns l.target) ∧
      LinkVals.InBounds ks ns ls v.2

def FirstVals.InBounds (ks : List NodeKind) (ns : KindNodes ks) :
    (fs : List FirstPtr) → FirstVals fs → Prop
  | [], _ => True
  | f :: fs, v =>
      (match v.1.to with | none => True | some k => k < KindNodes.kindCount ks ns f.target) ∧
      FirstVals.InBounds ks ns fs v.2

def TailContent.InBounds (ks : List NodeKind) (ns : KindNodes ks) :
    (t : Option TailSpec) → TailContent t → Prop
  | none, _ => True
  | some t, rs => ∀ r ∈ rs, LinkVals.InBounds ks ns t.links r.links

def TailContent.Fits : (t : Option TailSpec) → TailContent t → Prop
  | none, _ => True
  | some t, rs =>
      match t.len with
      | .any => True
      | .inField _ size _ => List.length rs < 2 ^ (8 * size)

def TailContent.Valid : (t : Option TailSpec) → TailContent t → Prop
  | none, _ => True
  | some t, rs =>
      (match t.len with
       | .any => True
       | .inField _ _ valid => valid.has (List.length rs)) ∧
      ∀ r ∈ rs, Claim.Memory.Valid t.parts r.parts

def NodeContent.WellFormed (ks : List NodeKind) (ns : KindNodes ks)
    (k : NodeKind) (nd : NodeContent k) : Prop :=
  LinkVals.InBounds ks ns k.links nd.links ∧
  TailContent.InBounds ks ns k.tail nd.tail ∧
  TailContent.Fits k.tail nd.tail

def NodeContent.Valid (k : NodeKind) (nd : NodeContent k) : Prop :=
  Claim.Memory.Valid k.parts nd.parts ∧ TailContent.Valid k.tail nd.tail

def KindNodes.WellFormed (all : List NodeKind) (allNs : KindNodes all) :
    (ks : List NodeKind) → KindNodes ks → Prop
  | [], _ => True
  | k :: ks, ns =>
      (∀ nd ∈ ns.1, NodeContent.WellFormed all allNs k nd) ∧
      KindNodes.WellFormed all allNs ks ns.2

def KindNodes.Valid : (ks : List NodeKind) → KindNodes ks → Prop
  | [], _ => True
  | k :: ks, ns => (∀ nd ∈ ns.1, NodeContent.Valid k nd) ∧ KindNodes.Valid ks ns.2

/-- Structural well-formedness of contents: every link index names an existing node of its
target kind, and every trailing array with a length field fits in that field's byte width. -/
def ShapeContents.WellFormed {D : ShapeDesc} (c : ShapeContents D) : Prop :=
  FirstVals.InBounds D.kinds c.nodes D.firsts c.firsts ∧
  KindNodes.WellFormed D.kinds c.nodes D.kinds c.nodes

/-- Range validity of contents: every `Part.valid` and `TailLen.valid` range holds. -/
def ShapeContents.Valid {D : ShapeDesc} (c : ShapeContents D) : Prop :=
  KindNodes.Valid D.kinds c.nodes

def LinkVals.Targets : (ls : List LinkSpec) → LinkVals ls → Nat → Nat → Prop
  | [], _, _, _ => False
  | l :: ls, v, j, k => (l.target = j ∧ v.1.to = some k) ∨ LinkVals.Targets ls v.2 j k

def FirstVals.Targets : (fs : List FirstPtr) → FirstVals fs → Nat → Nat → Prop
  | [], _, _, _ => False
  | f :: fs, v, j, k => (f.target = j ∧ v.1.to = some k) ∨ FirstVals.Targets fs v.2 j k

def TailContent.Targets : (t : Option TailSpec) → TailContent t → Nat → Nat → Prop
  | none, _, _, _ => False
  | some t, rs, j, k => ∃ r ∈ rs, LinkVals.Targets t.links r.links j k

def NodeContent.Targets (k : NodeKind) (nd : NodeContent k) (j idx : Nat) : Prop :=
  LinkVals.Targets k.links nd.links j idx ∨ TailContent.Targets k.tail nd.tail j idx

def KindNodes.HasEdge : (ks : List NodeKind) → KindNodes ks → Nat → Nat → Nat → Nat → Prop
  | [], _, _, _, _, _ => False
  | k :: _, ns, 0, i1, j2, i2 =>
      ∃ (hi : i1 < ns.1.length), NodeContent.Targets k (ns.1[i1]'hi) j2 i2
  | _ :: ks, ns, j1 + 1, i1, j2, i2 => KindNodes.HasEdge ks ns.2 j1 i1 j2 i2

/-- Node `(j, i)` is reachable by following links from some first pointer of `c`. -/
inductive Reaches {D : ShapeDesc} (c : ShapeContents D) : Nat → Nat → Prop where
  | first {j i} : FirstVals.Targets D.firsts c.firsts j i → Reaches c j i
  | step {j1 i1 j2 i2} :
      Reaches c j1 i1 → KindNodes.HasEdge D.kinds c.nodes j1 i1 j2 i2 → Reaches c j2 i2

/-- EVERY NODE OF THE CONTENTS IS REACHED from a first pointer. A part of the premise (`ShapeGivenAt`): without it `allowed` could say "at least five nodes" and be met by nodes
that nobody can reach. It costs no call: if contents with surplus nodes fit a memory, the same contents without them fit, too. With it the memory fixes the addresses.
Not in `ShapeHolds`: a memory for surplus nodes exists as well, and after the call a node that was taken out may stand there unreached. -/
def ShapeContents.Reachable {D : ShapeDesc} (c : ShapeContents D) : Prop :=
  ∀ j i, i < KindNodes.kindCount D.kinds c.nodes j → Reaches c j i

/-! ## 3. Addresses, tagged links, and pure memory-level semantics -/

/-- One list of base addresses per kind in `ks`, parallel to `KindNodes ks`. -/
def AddrTable : List NodeKind → Type
  | [] => Unit
  | _ :: ks => List (BitVec 64) × AddrTable ks

def AddrTable.lookup : (ks : List NodeKind) → AddrTable ks → Nat → Nat → Option (BitVec 64)
  | [], _, _, _ => none
  | _ :: _, a, 0, i => a.1[i]?
  | _ :: ks, a, j + 1, i => AddrTable.lookup ks a.2 j i

def AddrTable.kindAddrs : (ks : List NodeKind) → AddrTable ks → Nat → List (BitVec 64)
  | [], _, _ => []
  | _ :: _, a, 0 => a.1
  | _ :: ks, a, j + 1 => AddrTable.kindAddrs ks a.2 j

/-- Encode a target base address (or `none` for "leads nowhere") with `anchor` and low `tag`
bits into a 64-bit word. When `base = none`, the upper `64 - tagBits` bits are 0 while
`tag` may be nonzero. -/
def encodeLink (base : Option (BitVec 64)) (anchor tagBits : Nat) (tag : BitVec tagBits) : BitVec 64 :=
  match base with
  | none => BitVec.ofNat 64 tag.toNat
  | some a => (a + BitVec.ofNat 64 anchor) ||| BitVec.ofNat 64 tag.toNat

/-- Encode a `LinkVal` against `addrs`. Returns `none` iff `lv.to = some k` is out of bounds. -/
def LinkVal.encode? (ks : List NodeKind) (addrs : AddrTable ks)
    (target anchor tagBits : Nat) (lv : LinkVal tagBits) : Option (BitVec 64) :=
  match lv.to with
  | none => some (encodeLink none anchor tagBits lv.tag)
  | some k => (AddrTable.lookup ks addrs target k).map fun a => encodeLink (some a) anchor tagBits lv.tag

/-- Clear the lowest `tagBits` bits of `w` (the address part of a tagged pointer). -/
def clearLow (tagBits : Nat) (w : BitVec 64) : BitVec 64 :=
  (w >>> tagBits) <<< tagBits

/-- Extract the lowest `tagBits` bits of `w` (the data part of a tagged pointer). -/
def lowTag (tagBits : Nat) (w : BitVec 64) : BitVec tagBits :=
  w.extractLsb' 0 tagBits

/-- Every link field in `ls` stands in memory `V` at `base + l.offset`. -/
def LinksHold (ks : List NodeKind) (V : Bytes) (addrs : AddrTable ks) (base : BitVec 64) :
    (ls : List LinkSpec) → LinkVals ls → Prop
  | [], _ => True
  | l :: ls, v =>
      (∃ w, v.1.encode? ks addrs l.target l.anchor l.tagBits = some w ∧
        Versions.wordView V (base + BitVec.ofNat 64 l.offset) 8 w) ∧
      LinksHold ks V addrs base ls v.2

/-- A trailing array's length field (if `.inField`) and every record stand in `V` from `base`. -/
def TailHolds (ks : List NodeKind) (V : Bytes) (addrs : AddrTable ks) (base : BitVec 64) :
    (t : Option TailSpec) → TailContent t → Prop
  | none, _ => True
  | some t, rs =>
      (match t.len with
       | .any => True
       | .inField offset size _ =>
           List.length rs < 2 ^ (8 * size) ∧
           Versions.wordView V (base + BitVec.ofNat 64 offset) size (BitVec.ofNat (size * 8) (List.length rs))) ∧
      ∀ i (hi : i < List.length rs),
        let recBase := base + BitVec.ofNat 64 (t.offset + t.elemSize * i)
        Holds V recBase t.parts (rs[i]'hi).parts ∧
        LinksHold ks V addrs recBase t.links (rs[i]'hi).links

/-- One node of kind `k` stands in `V` at `base`: parts, links, and trailing array. -/
def NodeHolds (ks : List NodeKind) (V : Bytes) (addrs : AddrTable ks)
    (k : NodeKind) (base : BitVec 64) (nd : NodeContent k) : Prop :=
  Holds V base k.parts nd.parts ∧
  LinksHold ks V addrs base k.links nd.links ∧
  TailHolds ks V addrs base k.tail nd.tail

/-- Every node of every kind in `ks` stands in `V` at its address in `a`: nonzero,
aligned, fitting below `2^55`, distinct per kind (`Nodup`, so each node stands once). -/
def KindNodesHold (all : List NodeKind) (V : Bytes) (allAddrs : AddrTable all) :
    (ks : List NodeKind) → AddrTable ks → KindNodes ks → Prop
  | [], _, _ => True
  | k :: ks, a, ns =>
      a.1.length = ns.1.length ∧
      a.1.Nodup ∧
      (∀ i (ha : i < a.1.length) (hn : i < ns.1.length),
        let p := a.1[i]'ha
        let nd := ns.1[i]'hn
        p ≠ 0 ∧
        p.toNat + k.nodeSize nd ≤ 2 ^ 55 ∧
        p.toNat % k.align = 0 ∧
        NodeHolds all V allAddrs k p nd) ∧
      KindNodesHold all V allAddrs ks a.2 ns.2

/-- All nodes of `D` stand in byte memory `V` at `addrs` as `c` says. -/
def NodesHold (V : Bytes) (D : ShapeDesc) (c : ShapeContents D) (addrs : AddrTable D.kinds) : Prop :=
  KindNodesHold D.kinds V addrs D.kinds addrs c.nodes

/-- Evaluate a `Place` against a register snapshot `g`, stack pointer `sp`, and byte map `V`.
Equals `Place.address s` when `g = s.regs.gpr`, `sp = s.regs.SP_EL0`, and `V = Claim.memory s`, for a place without `.start` and
`.thread`: these are counted from the first instruction and from the thread register, which none of the three knows. Their roots `.file` and `.thread` are refused
(`Root.validReg`), and so is a block with them (`Works.headerSound`), so nothing rests on the 0 here. -/
def Place.eval (g : Vector (BitVec 64) 31) (sp : BitVec 64) (V : Bytes) : Place → BitVec 64
  | .start _ | .thread _ => 0
  | .reg r => Claim.reg 64 g r
  | .belowSP n => sp - BitVec.ofNat 64 n
  | .stored p o =>
      let a := Place.eval g sp V p
      if a = 0 then 0 else number V (a + BitVec.ofNat 64 o) 8
  | .before p n =>
      let a := Place.eval g sp V p
      if a = 0 then 0 else a - BitVec.ofNat 64 n
  | .after p n =>
      let a := Place.eval g sp V p
      if a = 0 then 0 else a + BitVec.ofNat 64 n
  | .plus p q o z =>
      let a := Place.eval g sp V p
      let b := Place.eval g sp V q
      if a = 0 then 0 else Place.moved a (if b = 0 then 0 else (number V (b + BitVec.ofNat 64 o) z).toNat)

/-- Evaluate a `Root` against `(g, sp, V)`. As in `Place.address`, what is counted from a pointer that is 0 is 0, and so is a number read behind such a
pointer. No accepted first pointer has a root `.moved`, `.file` or `.thread` (`noPlus`, `Root.validReg`), so nothing here rests on those cases. -/
def Root.eval (g : Vector (BitVec 64) 31) (sp : BitVec 64) (V : Bytes) : Root → BitVec 64
  | .reg r => Claim.reg 64 g r
  | .sp => sp
  | .file | .thread => 0
  | .stored r o =>
      let a := Root.eval g sp V r
      if a = 0 then 0 else number V (a + BitVec.ofInt 64 o) 8
  | .moved r d q o z =>
      let a := Root.eval g sp V r
      let b := Root.eval g sp V q
      if a = 0 then 0 else Place.moved (a + BitVec.ofInt 64 d) (if b = 0 then 0 else (number V (b + BitVec.ofInt 64 o) z).toNat)

/-- Every first pointer holds its encoded target in `(g, sp, V)`. For `.stored p o`,
requires `p` to evaluate nonzero and all 8 bytes at `p + o` to be present (`wordView`). -/
def FirstPtrsHold (ks : List NodeKind) (g : Vector (BitVec 64) 31) (sp : BitVec 64) (V : Bytes)
    (addrs : AddrTable ks) : (fs : List FirstPtr) → FirstVals fs → Prop
  | [], _ => True
  | f :: fs, v =>
      (∃ w, v.1.encode? ks addrs f.target f.anchor f.tagBits = some w ∧
        match f.place with
        | .reg r => Claim.reg 64 g r = w
        | .stored p o =>
            let base := Place.eval g sp V p
            base ≠ 0 ∧ Versions.wordView V (base + BitVec.ofNat 64 o) 8 w
        | _ => False) ∧
      FirstPtrsHold ks g sp V addrs fs v.2

/-- Full memory-and-register snapshot predicate for `D` at `addrs` (no `State` / `ReadGrant`). -/
structure ShapeHolds (g : Vector (BitVec 64) 31) (sp : BitVec 64) (V : Bytes)
    (D : ShapeDesc) (c : ShapeContents D) (addrs : AddrTable D.kinds) : Prop where
  nodes : NodesHold V D c addrs
  firsts : FirstPtrsHold D.kinds g sp V addrs D.firsts c.firsts

/-! ## 4. Call-level premise, read-only areas, and returned-node results -/

/-- Read-mapping witness (`Access.ReadGrant`) for every node in `ks` at `a`. -/
def KindReadGrants (s : State) : (ks : List NodeKind) → AddrTable ks → KindNodes ks → Prop
  | [], _, _ => True
  | k :: ks, a, ns =>
      (∀ i (ha : i < a.1.length) (hn : i < ns.1.length),
        Access.ReadGrant s (a.1[i]'ha) (k.nodeSize (ns.1[i]'hn))) ∧
      KindReadGrants s ks a.2 ns.2

/-- Call-level first-pointer check using `Place.address s` (matching `ListGiven` / `Chain`).
When `All E s blocks` also holds for a sound header, every `.stored p o` lies in a non-null
readable block, so `f.place.address s = w` is equivalent to `FirstPtrsHold` at `(s.regs.gpr,
s.regs.SP_EL0, Claim.memory s)`. -/
def FirstPtrsAt (ks : List NodeKind) (s : State) (addrs : AddrTable ks) :
    (fs : List FirstPtr) → FirstVals fs → Prop
  | [], _ => True
  | f :: fs, v =>
      (∃ w, v.1.encode? ks addrs f.target f.anchor f.tagBits = some w ∧ f.place.address s = w) ∧
      FirstPtrsAt ks s addrs fs v.2

/-- At call state `s`, shape `D` stands in memory at concrete node addresses `addrs` with
contents `c`: all nodes are readable, nonzero, aligned, `< 2^55`, distinct per kind, hold
their parts/links/trailing arrays, all ranges are valid, and all first pointers match. -/
structure ShapeGivenAt (D : ShapeDesc) (s : State) (c : ShapeContents D)
    (addrs : AddrTable D.kinds) : Prop where
  nodes : NodesHold (Claim.memory s) D c addrs
  grants : KindReadGrants s D.kinds addrs c.nodes
  valid : c.Valid
  reached : c.Reachable
  firsts : FirstPtrsAt D.kinds s addrs D.firsts c.firsts

/-- At call state `s`, there exist node addresses at which shape `D` stands with contents `c`. -/
def ShapeGiven (D : ShapeDesc) (s : State) (c : ShapeContents D) : Prop :=
  ∃ addrs, ShapeGivenAt D s c addrs

def nodeAreas (k : NodeKind) : List (BitVec 64) → List (NodeContent k) → List Area
  | [], _ | _, [] => []
  | a :: as_, nd :: nds => ⟨false, a, k.nodeSize nd⟩ :: nodeAreas k as_ nds

def kindAreas : (ks : List NodeKind) → AddrTable ks → KindNodes ks → List Area
  | [], _, _ => []
  | k :: ks, a, ns => nodeAreas k a.1 ns.1 ++ kindAreas ks a.2 ns.2

/-- Read-only areas of all nodes of `D` at `addrs` (for `JointClaim`'s `allAreas`). -/
def shapeAreas (D : ShapeDesc) (c : ShapeContents D) (addrs : AddrTable D.kinds) : List Area :=
  kindAreas D.kinds addrs c.nodes

/-- A return register `r` points to node `(kind, res.to)` at `anchor` with low bits `res.tag`
(generalizing `Points` in `Works.lean` to arbitrary kinds, anchors, and tag bits). -/
def ShapePoints (ks : List NodeKind) (addrs : AddrTable ks) (kind anchor tagBits : Nat)
    (r : BitVec 64) (res : LinkVal tagBits) : Prop :=
  ∃ w, res.encode? ks addrs kind anchor tagBits = some w ∧ r = w

/-- Helper for Item 3 ("the first node whose field equals this number, or none"):
returns the smallest index `i < xs.length` satisfying `pred xs[i]`, or `none`. -/
def findFirstIndex {α : Type} (pred : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => if pred x then some 0 else (findFirstIndex pred xs).map (· + 1)

/-- Return the first node index along traversal `order` whose node satisfies `pred`, or `none`. -/
def findFirstInOrder {α : Type} (xs : List α) (pred : α → Bool) : List Nat → Option Nat
  | [] => none
  | k :: ks =>
      match xs[k]? with
      | some nd => if pred nd then some k else findFirstInOrder xs pred ks
      | none => findFirstInOrder xs pred ks

/-! ## 5. Header check (computable `Bool` reduced by the Lean kernel) -/

/-- Two unsigned byte spans `[o1, o1 + n1)` and `[o2, o2 + n2)` share no byte. -/
def spanApart (o1 n1 o2 n2 : Nat) : Bool :=
  decide (o1 + n1 ≤ o2) || decide (o2 + n2 ≤ o1)

/-- Two signed byte spans `[o1, o1 + n1)` and `[o2, o2 + n2)` share no byte. -/
def intSpanApart (o1 : Int) (n1 : Nat) (o2 : Int) (n2 : Nat) : Bool :=
  decide (o1 + (n1 : Int) ≤ o2) || decide (o2 + (n2 : Int) ≤ o1)

/-- Check one link target `(target, anchor, tagBits)` against `kinds`:
- `target` is an existing kind with positive alignment;
- `anchor` lies inside `tk.size`. It need NOT be a multiple of `tk.align`: the node itself is aligned, and an anchor at 8 in a kind aligned to 16 is a usual thing;
- `tagBits ≤ 4`, and `2 ^ tagBits` divides both `tk.align` and `anchor` (refuses `d`: a place inside the node that can't leave its low `tagBits` bits free),
  so `(base + anchor)` always has its low `tagBits` bits equal to 0. -/
def linkTargetSound (kinds : List NodeKind) (target anchor tagBits : Nat) : Bool :=
  match kinds[target]? with
  | none => false
  | some tk =>
      decide (0 < tk.align) &&
      decide (anchor < tk.size) &&
      anchor % (2 ^ tagBits) == 0 &&
      decide (tagBits ≤ 4) &&
      tk.align % (2 ^ tagBits) == 0

/-- Check one 8-byte link field inside a struct/record of `size`, `align`, and `parts`:
requires 8-byte alignment, fit inside `size`, sound target, and no overlap with `parts` (`b`). -/
def linkFieldSound (kinds : List NodeKind) (size align : Nat) (parts : List Part)
    (l : LinkSpec) : Bool :=
  decide (8 ≤ align) &&
  l.offset % 8 == 0 &&
  decide (l.offset + 8 ≤ size) &&
  linkTargetSound kinds l.target l.anchor l.tagBits &&
  parts.all fun p => spanApart p.offset (p.size * p.count) l.offset 8

/-- Check all link fields in a struct/record, including pairwise disjointness (`a`, `b`). -/
def linksSound (kinds : List NodeKind) (size align : Nat) (parts : List Part)
    (links : List LinkSpec) : Bool :=
  links.all (linkFieldSound kinds size align parts) &&
  pairwise (fun a b => spanApart a.offset 8 b.offset 8) links

/-- Check the optional length field of a trailing array: valid size 1/2/4/8, naturally aligned,
strictly before `t.offset`, sound range with at least one permitted length whose node fits in
user memory `[k.align, 2^55)` (refuses `e` via impossible tail-length ranges), and disjoint
from all `parts` and `links` (`a`, `b`). -/
def tailLenSound (k : NodeKind) (t : TailSpec) : Bool :=
  match t.len with
  | .any => true
  | .inField offset size valid =>
      [1, 2, 4, 8].contains size &&
      offset % size == 0 &&
      decide (offset + size ≤ t.offset) &&
      valid.sound (8 * size) &&
      (valid.isEmpty || valid.any fun r => decide (k.align + max k.size (t.offset + t.elemSize * r.1) ≤ 2 ^ 55)) &&
      k.parts.all (fun p => spanApart p.offset (p.size * p.count) offset size) &&
      k.links.all (fun l => spanApart l.offset 8 offset size)

/-- Check a trailing array of records at the end of node kind `k`:
- record size `0 < elemSize ≤ 65536`, `elemAlign ∈ [1, 2, 4, 8, 16]` dividing `elemSize`,
  `t.offset`, and `k.align`;
- `t.offset ≤ k.size`, and every fixed part, link, and length field ends at or before
  `t.offset` (refuses `b`: array at the end over another field);
- record `parts` and `links` satisfy `partsSound`, alignment across strides, and `linksSound`. -/
def tailSound (kinds : List NodeKind) (k : NodeKind) (t : TailSpec) : Bool :=
  decide (0 < t.elemSize) &&
  decide (t.elemSize ≤ 65536) &&
  [1, 2, 4, 8, 16].contains t.elemAlign &&
  t.elemSize % t.elemAlign == 0 &&
  k.align % t.elemAlign == 0 &&
  t.offset % t.elemAlign == 0 &&
  decide (t.offset ≤ k.size) &&
  k.parts.all (fun p => decide (p.offset + p.size * p.count ≤ t.offset)) &&
  k.links.all (fun l => decide (l.offset + 8 ≤ t.offset)) &&
  tailLenSound k t &&
  partsSound t.elemSize 0 t.parts &&
  t.parts.all (fun p => t.offset % p.size == 0 && t.elemSize % p.size == 0) &&
  linksSound kinds t.elemSize t.elemAlign t.parts t.links

/-- Check one node kind:
- `0 < size ≤ 65536` (refuses `e`: a kind too large for memory, matching `Block.sound`),
- `align ∈ [1, 2, 4, 8, 16]` dividing `size`,
- `partsSound` (refuses `a`: two fields sharing a byte),
- `linksSound` (refuses `a`, `b`, `d`),
- `tailSound` (refuses `a`, `b`, `d`, `e` for the trailing array and its length field). -/
def nodeKindSound (kinds : List NodeKind) (k : NodeKind) : Bool :=
  decide (0 < k.size) &&
  decide (k.size ≤ 65536) &&
  [1, 2, 4, 8, 16].contains k.align &&
  k.size % k.align == 0 &&
  partsSound k.size 0 k.parts &&
  linksSound kinds k.size k.align k.parts k.links &&
  match k.tail with
  | none => true
  | some t => tailSound kinds k t

/-- Does root `r` equal `q` or appear as an ancestor pointer inside `q`? -/
def Root.occursIn (r : Root) : Root → Bool
  | .stored q o => (r == .stored q o) || r.occursIn q
  | .moved p d q o z => (r == .moved p d q o z) || r.occursIn p || r.occursIn q
  | q => r == q

/-- Every base register underlying `r` is an argument register `x0`..`x7` (or `SP`). A place moved by a number from memory (`Place.plus`)
is refused at any depth, and so is one counted from the first instruction (`Place.start`): so no description with one is sound, and the claims say nothing about it. -/
def Root.validReg : Root → Bool
  | .reg r => decide (r < 8)
  | .sp => true
  | .stored q _ => q.validReg
  | .moved .. | .file | .thread => false

/-- What the comment above says of a first pointer: a place whose root is accepted has no `plus` in it, at any depth. For a block
`Block.sound` asks for this itself. -/
theorem noPlus (p : Place) (h : p.split.1.validReg = true) : p.single = true := by
  induction p with
  | reg | belowSP => rfl
  | stored p o ih | before p n ih | after p n ih => exact ih h
  | plus | start | thread => exact absurd h Bool.false_ne_true

/-- Sum of `.before`/`.after`/`.belowSP` shift magnitudes back to the nearest root. -/
def Place.localShift : Place → Nat
  | .reg _ | .stored _ _ | .plus .. => 0
  | .belowSP n | .start n | .thread n => n
  | .before p n | .after p n => n + p.localShift

/-- Maximum shift magnitude at any level of `p` (bounds `|p.split.2|`, every load offset in
`p.loads`, and every intermediate `.before`/`.after`/`.belowSP` step of `Place.eval`). -/
def Place.maxShift : Place → Nat
  | .reg _ => 0
  | .belowSP n | .start n | .thread n => n
  | .stored p o => max (p.localShift + o) p.maxShift
  | .before p n | .after p n => max (n + p.localShift) p.maxShift
  | .plus p q o _ => max (max p.maxShift q.maxShift) (q.localShift + o)

/-- For `.stored p o`, the `(root, signedOffset)` of its 8-byte memory slot; `none` for `.reg`. -/
def FirstPtr.slot? (f : FirstPtr) : Option (Root × Int) :=
  match f.place with
  | .stored p o => some (p.split.1, p.split.2 + (o : Int))
  | _ => none

/-- Two first pointers occupy disjoint places:
- neither root is an ancestor of the other's (refuses duplicate registers `c`, duplicate
  fields `c`, and `.reg r` colliding with the base of `.stored (.reg r) o`),
- neither's 8-byte memory slot overlaps any load of the other (refuses duplicate or partially
  overlapping struct fields `c`),
- intermediate loads on the same root either coincide (sharing one pointer) or lie apart. -/
def FirstPtr.apart (a b : FirstPtr) : Bool :=
  !a.place.split.1.occursIn b.place.split.1 &&
  !b.place.split.1.occursIn a.place.split.1 &&
  (match a.slot? with
   | none => true
   | some s => b.place.loads.all fun l => s.1 != l.1 || intSpanApart s.2 8 l.2 8) &&
  (match b.slot? with
   | none => true
   | some s => a.place.loads.all fun l => s.1 != l.1 || intSpanApart s.2 8 l.2 8) &&
  (a.place.loads.all fun l1 => b.place.loads.all fun l2 =>
    l1.1 != l2.1 || l1.2 == l2.2 || intSpanApart l1.2 8 l2.2 8)

/-- Check one first pointer against `blocks` and `kinds`:
- sound target/anchor/tagBits (`linkTargetSound`);
- base register is `< 8` (or `SP`), so it is a real argument register (`Root.validReg`);
- place is `.reg r` (`r < 8`) or `.stored p o` inside a read/updated non-null block in
  `blocks` with unrestricted 8-byte field (`Place.sound blocks false`, `p.notBelow`, and
  bounded shifts so neither `Place.eval` nor same-root `Apart.offset` can wrap mod `2^64`);
- does not collide with any block's own root or pointer loads in `blocks`. -/
def firstPtrSound (blocks : List Block) (kinds : List NodeKind) (fp : FirstPtr) : Bool :=
  linkTargetSound kinds fp.target fp.anchor fp.tagBits &&
  fp.place.split.1.validReg &&
  (match fp.place with
   | .reg r => decide (r < 8)
   | .stored p o =>
       fp.place.sound blocks false &&
       p.notBelow &&
       decide (p.maxShift ≤ 65536) &&
       decide (o ≤ 65536)
   | _ => false) &&
  blocks.all (fun b =>
    !fp.place.split.1.occursIn b.place.split.1 &&
    match fp.slot? with
    | none => true
    | some s => b.place.loads.all fun l => s.1 != l.1 || intSpanApart s.2 8 l.2 8)

def kindLinks (D : ShapeDesc) (j : Nat) : List LinkSpec :=
  match D.kinds[j]? with
  | none => []
  | some k => k.links ++ (match k.tail with | none => [] | some t => t.links)

/-- Paths in the description, independent of particular pointer values. -/
inductive KindReached (D : ShapeDesc) : Nat → Prop
  | first (p : FirstPtr) (h : p ∈ D.firsts) : KindReached D p.target
  | step {j : Nat} (r : KindReached D j) (l : LinkSpec) (h : l ∈ kindLinks D j) :
      KindReached D l.target

/-- One expansion for each kind suffices for simple paths. Keep each index once. -/
def seenKinds (D : ShapeDesc) : Nat → List Nat
  | 0 => D.firsts.map FirstPtr.target
  | n+1 =>
    let seen := seenKinds D n
    (List.range D.kinds.length).filter fun i =>
      seen.contains i || seen.any fun j => (kindLinks D j).any fun l => l.target == i

def kindsOK (D : ShapeDesc) : Bool :=
  !D.firsts.isEmpty && (List.range D.kinds.length).all (seenKinds D D.kinds.length).contains

theorem seenReached (D : ShapeDesc) (n i : Nat) (h : i ∈ seenKinds D n) : KindReached D i := by
  induction n generalizing i with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact .first p hp
  | succ n ih =>
    rw [seenKinds] at h
    simp only [List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,
      beq_iff_eq] at h
    rcases h.2 with h | ⟨j,hj,l,hl,rfl⟩
    · exact ih _ h
    · exact .step (ih _ hj) l hl

/-- Computable header check for a shape description against `blocks` (at most 8 blocks,
matching `Works.headerSound`). -/
def shapeSound (blocks : List Block) (D : ShapeDesc) : Bool :=
  decide (blocks.length ≤ 8) &&
  D.kinds.all (nodeKindSound D.kinds) &&
  D.firsts.all (firstPtrSound blocks D.kinds) &&
  pairwise FirstPtr.apart D.firsts && kindsOK D

/-- Full header check beside `blocks`, `arrays`, `inputs`, and `others` in `JointClaim`,
paralleling `listsSound` in `WorksLists.lean`. -/
def shapesSound (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (others : List Place) (D : ShapeDesc) : Bool :=
  shapeSound blocks D &&
  D.firsts.all fun fp =>
    (match fp.place.direct with
     | some r => (registerRows blocks arrays inputs).all fun w => w.1 != r
     | none => true) &&
    arrays.all (fun a => !fp.place.split.1.occursIn a.place.split.1 &&
      (match fp.slot? with
       | none => true
       | some s => a.place.loads.all fun l => s.1 != l.1 || intSpanApart s.2 8 l.2 8) &&
      (match fp.slot?, Length.number a.length with
       | some s, some n => s.1 != n.1 || intSpanApart s.2 8 n.2.1 n.2.2
       | _, _ => true)) &&
    others.all (fun p => !fp.place.split.1.occursIn p.split.1 &&
      match fp.slot? with
      | none => true
      | some s => p.loads.all fun l => s.1 != l.1 || intSpanApart s.2 8 l.2 8)

/-- Answer to the question about (c) when two DIFFERENT first pointers (e.g. `x0` and `x1`)
may be equal in some calls, paralleling `WorksMeet.doubtful`: pairs `(i, j)` (`i < j`) of
first pointers with different target kind, anchor, or tag width. Calls where those two
pointers are equal and nonzero may fail to satisfy both interpretations at once and thus be
silently uncovered; the tool's pass message must warn the reader about each pair here. -/
def doubtfulFirsts (D : ShapeDesc) : List (Nat × Nat) :=
  (List.range D.firsts.length).flatMap fun j => (List.range j).filterMap fun i =>
    match D.firsts[i]?, D.firsts[j]? with
    | some a, some b =>
        if a.target != b.target || a.anchor != b.anchor || a.tagBits != b.tagBits
        then some (i, j) else none
    | _, _ => none

theorem kinds_reached {blocks : List Block} {D : ShapeDesc} (h : shapeSound blocks D = true)
    (i : Nat) (hi : i < D.kinds.length) : KindReached D i := by
  have ok := (Bool.and_eq_true _ _).mp h
  have all := ((Bool.and_eq_true _ _).mp ok.2).2
  exact seenReached D _ i (List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi)))

/-- First pointer number, or link number inside a kind's fixed prefix or tail record. -/
inductive PointerSite
  | first (i : Nat)
  | fixed (kind index : Nat)
  | record (kind index : Nat)
  deriving DecidableEq

structure PointerUse where
  site : PointerSite
  target : Nat
  anchor : Nat
  tagBits : Nat
  deriving DecidableEq

def linkUses (site : Nat → PointerSite) (ls : List LinkSpec) : List PointerUse :=
  ls.mapIdx fun i l => ⟨site i,l.target,l.anchor,l.tagBits⟩

def pointerUses (D : ShapeDesc) : List PointerUse :=
  (D.firsts.mapIdx fun i p => ⟨.first i,p.target,p.anchor,p.tagBits⟩) ++
  (D.kinds.mapIdx fun j k =>
    linkUses (.fixed j) k.links ++
    match k.tail with
    | none => []
    | some t => linkUses (.record j) t.links).flatten

/-- Computation on the description alone. Include both orders. One record site
covers every repetition of that record, and one fixed site covers every node of its kind. -/
def doubtfulPointers (D : ShapeDesc) : List (PointerUse × PointerUse) :=
  let ps := pointerUses D
  ps.flatMap fun a => (ps.filter fun b =>
    a.target != b.target || a.anchor != b.anchor || a.tagBits != b.tagBits).map fun b => (a,b)

/-- Even without assuming equal nonzero untagged addresses, unreported pairs
agree on interpretation. This does not assert that any particular call exists. -/
theorem doubtfulPointers_complete (D : ShapeDesc) {a b : PointerUse}
    (ha : a ∈ pointerUses D) (hb : b ∈ pointerUses D)
    (h : (a,b) ∉ doubtfulPointers D) :
    a.target = b.target ∧ a.anchor = b.anchor ∧ a.tagBits = b.tagBits := by
  by_cases eq : a.target = b.target ∧ a.anchor = b.anchor ∧ a.tagBits = b.tagBits
  · exact eq
  exfalso
  apply h
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,?_⟩,rfl⟩⟩
  simp only [Bool.or_eq_true,bne_iff_ne]
  omega

namespace ReachChecks
def one : NodeKind := {size := 8, align := 8}
theorem empty : shapeSound [] ⟨[one],[]⟩ = false := by decide +kernel
theorem orphan : shapeSound [] ⟨[one,one],[{place := .reg 0,target := 0}]⟩ = false := by decide +kernel
end ReachChecks

/-! ## 6. Theorems -/

/-! ### 6.1 Tagged-link round trip (Requirement 5) -/

namespace Build
abbrev W := BitVec 64
variable {V : Bytes}
theorem packEq {n : Nat} {x y : BitVec (n*8)}
    (h : ∀ i, i < n → x.extractLsb' (8 * i) 8 = y.extractLsb' (8 * i) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (fun z : BitVec 8 => z.getLsbD (j%8)) (h (j/8) (by omega))
  simpa only [BitVec.getLsbD_extractLsb', show j%8 < 8 by omega, decide_true,
    Bool.true_and, show 8*(j/8)+j%8 = j by omega] using e

theorem readWord {n : Nat} {w : BitVec (n*8)} {p : W} (h : Versions.wordView V p n w) :
    number V p n = w := by
  apply packEq
  intro i hi
  unfold number
  rw [Versions.pack_byte _ hi]
  simp only [h i hi, Option.getD_some]

theorem splitBits {n : Nat} (x : W) (t : BitVec n) (hn : n ≤ 4)
    (hx : x.toNat % (2^n) = 0) :
    lowTag n (x ||| BitVec.ofNat 64 t.toNat) = t ∧
    clearLow n (x ||| BitVec.ofNat 64 t.toNat) = x := by
  have lo (i : Nat) (hi : i < n) : x.getLsbD i = false := by
    have e := Nat.testBit_mod_two_pow x.toNat n i
    rw [hx] at e
    change x.toNat.testBit i = false
    simpa [hi] using e.symm
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [lowTag,BitVec.getLsbD_extractLsb',Nat.zero_add,BitVec.getLsbD_or,
      BitVec.getLsbD_ofNat,hi,show i < 64 by omega,lo i hi,decide_true,Bool.true_and,Bool.false_or]
    rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases lt : i < n
    · simp [clearLow,BitVec.getLsbD_shiftLeft,lt,lo i lt]
    · have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le t.isLt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt lt)))
      simp only [clearLow,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,lt,hi,decide_true,decide_false,Bool.not_false,Bool.true_and,Bool.or_false,
        show n+(i-n) = i by omega,BitVec.getLsbD_or,BitVec.getLsbD_ofNat,z]

theorem plusNZ {x : W} {n o : Nat} (nz : x ≠ 0) (sm : x.toNat+n ≤ 2^55) (fit : o < n) :
    x + BitVec.ofNat 64 o ≠ 0 := by
  have ne : x.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
  intro e
  have z := congrArg BitVec.toNat e
  rw [BitVec.toNat_add,BitVec.toNat_ofNat] at z
  change _ = 0 at z
  omega
end Build

/-- Encoding `(base, tag)` and then splitting with `lowTag` / `clearLow` recovers both `tag`
(even when `base = none` and `tag ≠ 0`) and the pointer (`0` iff `base = none`, else
`base + anchor ≠ 0`). -/
theorem encodeLink_decode {base : Option (BitVec 64)} {k : NodeKind} {anchor tagBits : Nat}
    {tag : BitVec tagBits}
    (halign : 0 < k.align)
    (hanch : anchor < k.size) (hanchAl : anchor % (2 ^ tagBits) = 0)
    (htag : tagBits ≤ 4) (hfree : k.align % (2 ^ tagBits) = 0)
    (hbase : ∀ a, base = some a → a ≠ 0 ∧ a.toNat + k.size ≤ 2 ^ 55 ∧ a.toNat % k.align = 0) :
    let w := encodeLink base anchor tagBits tag
    lowTag tagBits w = tag ∧
    clearLow tagBits w = (match base with | none => 0#64 | some a => a + BitVec.ofNat 64 anchor) ∧
    (clearLow tagBits w = 0#64 ↔ base = none) := by
  cases base with
  | none =>
    have h := Build.splitBits 0#64 tag htag (Nat.zero_mod _)
    rw [BitVec.zero_or] at h
    exact ⟨h.1,h.2,iff_of_true h.2 rfl⟩
  | some x =>
    obtain ⟨nz,sm,al⟩ := hbase x rfl
    have z : (x + BitVec.ofNat 64 anchor).toNat % (2^tagBits) = 0 := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show anchor < 2^64 by omega),
        Nat.mod_eq_of_lt (show x.toNat + anchor < 2^64 by omega)]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
        (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hfree) (Nat.dvd_of_mod_eq_zero al))
        (Nat.dvd_of_mod_eq_zero hanchAl))
    have h := Build.splitBits _ tag htag z
    exact ⟨h.1,h.2,fun e => False.elim (Build.plusNZ nz sm hanch (h.2.symm.trans e)),by simp⟩

/-! ### 6.2 SAME AS TODAY: exact equivalence with `ListGiven` for a read-only list -/

/-- Keep the fields other than the exact, unrestricted single next word.
`put w` restores every omitted occurrence as the singleton vector containing w. -/
structure Projection (ps : List Part) where
  rest : List Part
  drop : Contents ps → Contents rest
  put : BitVec 64 → Contents rest → Contents ps

abbrev nextPart (o : Nat) : Part := ⟨o,8,1,[]⟩

def omitHead (o : Nat) {ps : List Part} (t : Projection ps) :
    Projection (nextPart o :: ps) :=
  ⟨t.rest, fun x => t.drop x.2, fun w y => (#v[w], t.put w y)⟩

def keepHead (p : Part) {ps : List Part} (t : Projection ps) :
    Projection (p :: ps) :=
  ⟨p :: t.rest, fun x => (x.1,t.drop x.2), fun w y => (y.1,t.put w y.2)⟩

deriving instance DecidableEq for Part

def project (o : Nat) : (ps : List Part) → Projection ps
  | [] => ⟨[], id, fun _ => id⟩
  | p :: ps => if h : p = nextPart o then h.symm ▸ omitHead o (project o ps)
               else keepHead p (project o ps)

namespace Projection
open Build (W)
variable (o : Nat) (ps : List Part)

theorem roundTrip (w : W) (x : Contents (project o ps).rest) :
    (project o ps).drop ((project o ps).put w x) = x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    revert x
    rw [project]
    by_cases he : p = nextPart o
    · subst p; rw [dite_eq_left rfl]; exact ih
    · rw [dite_eq_right he]; intro x; exact Prod.ext rfl (ih x.2)

theorem valid (x : Contents ps) :
    Valid ps x ↔ Valid (project o ps).rest ((project o ps).drop x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [project]
    by_cases he : p = nextPart o
    ·
      subst p
      rw [dite_eq_left rfl]
      rw [Valid]
      exact (and_iff_right (fun _ _ => Or.inl rfl)).trans (ih x.2)
    · rw [dite_eq_right he]; exact and_congr_right fun _ => ih x.2

theorem singleton (v : Vector W 1) (w : W) : v = #v[w] ↔ v[0] = w := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply Vector.ext
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h

theorem holds (V : Bytes) (b w : W)
    (hw : Versions.wordView V (b + BitVec.ofNat 64 o) 8 w) (x : Contents ps) :
    Holds V b ps x ↔ Holds V b (project o ps).rest ((project o ps).drop x) ∧
      x = (project o ps).put w ((project o ps).drop x) := by
  induction ps with
  | nil => exact iff_of_true trivial ⟨trivial,rfl⟩
  | cons p ps ih =>
    rw [project]
    by_cases he : p = nextPart o
    ·
      subst p
      rw [dite_eq_left rfl]
      rcases x with ⟨v,y⟩
      change ((∀ i (hi : i < 1), Versions.wordView V
        (b + BitVec.ofNat 64 (o + 8 * i)) 8 v[i]) ∧ Holds V b ps y) ↔
        _ ∧ (v,y) = (#v[w],(project o ps).put w ((project o ps).drop y))
      rw [ih y]
      constructor
      · rintro ⟨h,a,c⟩
        exact ⟨a,Prod.ext ((singleton v w).mpr ((Build.readWord (h 0 (by decide))).symm.trans (Build.readWord hw))) c⟩
      · rintro ⟨a,eq⟩
        have h := (singleton v w).mp (Prod.mk.inj eq).1
        have c := (Prod.mk.inj eq).2
        refine ⟨?_,a,c⟩
        intro i hi
        obtain rfl : i = 0 := by omega
        rw [h]
        exact hw
    ·
      rcases x with ⟨v,y⟩
      rw [dite_eq_right he]
      simp only [keepHead,Holds,ih y,and_assoc]
      exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun e => Prod.ext rfl e,fun e => (Prod.mk.inj e).2⟩

theorem sound (size low start : Nat) (le : start ≤ low) (h : partsSound size low ps = true) :
    partsSound size start (project o ps).rest = true := by
  induction ps generalizing low start with
  | nil => rfl
  | cons p ps ih =>
    simp only [partsSound,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨lo,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩ := h
    rw [project]
    by_cases he : p = nextPart o
    ·
      subst p
      rw [dite_eq_left rfl]
      exact ih _ _ (Nat.le_trans (Nat.le_trans le lo) (Nat.le_add_right _ _)) f
    ·
      rw [dite_eq_right he]
      simp only [keepHead,partsSound,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨Nat.le_trans le lo,a⟩,b⟩,c⟩,d⟩,e⟩,ih _ _ (Nat.le_refl _) f⟩
end Projection

abbrev listProjection (l : ListArg) := project (l.chain.back+l.chain.link) l.node.parts
def forget (l : ListArg) := (listProjection l).drop

/-- Reject any part still touching the link after removing exact copies. -/
def listPartsOK (l : ListArg) : Bool :=
  (listProjection l).rest.all fun p =>
    spanApart p.offset (p.size*p.count) (l.chain.back+l.chain.link) 8

/-- Node kind corresponding to a `ListArg` `l`: same `size`, `align`, non-link `parts`, and one `next`
link at offset `back + link` leading to kind 0 with `anchor := back`, `tagBits := 0`. -/
abbrev listKind (l : ListArg) : NodeKind where
  size := l.node.size
  align := l.node.align
  parts := (listProjection l).rest
  links := [{ offset := l.chain.back + l.chain.link, target := 0, anchor := l.chain.back, tagBits := 0 }]
  tail := none

/-- Shape description for one singly-linked list `l : ListArg`. -/
def ofListArg (l : ListArg) : ShapeDesc where
  kinds := [listKind l]
  firsts := [{ place := l.chain.start, target := 0, anchor := l.chain.back, tagBits := 0 }]

def listNodesFrom (l : ListArg) : Nat → List (Contents (listKind l).parts) → List (NodeContent (listKind l))
  | _, [] => []
  | _, [x] => [{ parts := x, links := (⟨none, 0#0⟩, ()), tail := () }]
  | i, x :: y :: rest =>
      { parts := x, links := (⟨some (i + 1), 0#0⟩, ()), tail := () } :: listNodesFrom l (i + 1) (y :: rest)

/-- Canonical linear-list contents `0 → 1 → ... → n - 1 → none` with payload values `ns`. -/
def listContents (l : ListArg) (ns : List (Contents (listKind l).parts)) : ShapeContents (ofListArg l) where
  firsts := (⟨match ns with | [] => none | _ :: _ => some 0, 0#0⟩, ())
  nodes := (listNodesFrom l 0 ns, ())

/-- Pure condition on `c : ShapeContents (ofListArg l)` stating that `c` is a linear chain
`0 → 1 → ... → n - 1 → none` starting at the first pointer (the exact image of `listContents`). -/
def IsLinearList (l : ListArg) (c : ShapeContents (ofListArg l)) : Prop :=
  let ns := c.nodes.1
  c.firsts.1.to = (if ns.isEmpty then none else some 0) ∧
  ∀ i (hi : i < ns.length),
    (ns[i]'hi).links.1.to = (if i + 1 < ns.length then some (i + 1) else none)

namespace Linear
open Build (W)
variable (l : ListArg)
abbrev Payload := Contents (listKind l).parts
abbrev N := NodeContent (listKind l)

theorem cons (x : Payload l) (xs : List (Payload l)) (k : Nat) :
    listNodesFrom l k (x :: xs) =
      ⟨x,(⟨if xs.isEmpty then none else some (k+1),0#0⟩,()),()⟩ ::
        listNodesFrom l (k+1) xs := by
  cases xs <;> rfl

theorem length (xs : List (Payload l)) (k : Nat) :
    (listNodesFrom l k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => rw [cons,List.length_cons,List.length_cons,ih]

theorem nodeAt (xs : List (Payload l)) (k i : Nat) (hi : i < xs.length) :
    (listNodesFrom l k xs)[i]'(by rwa [length]) =
    (⟨xs[i],(⟨if i+1 < xs.length then some (k+ i+1) else none,0#0⟩,()),()⟩ : N l) := by
  induction xs generalizing i k with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [cons]
    cases i with
    | zero => cases xs <;> rfl
    | succ i =>
      simp only [List.getElem_cons_succ,List.length_cons,Nat.succ_lt_succ_iff]
      simpa [show k+1+ i+1 = k+(i+1)+1 by omega] using ih (k+1) i (by simpa using hi)

theorem zeroTag {x : BitVec 0} : x = 0#0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  omega

theorem nodeExt (x y : N l) (p : x.parts = y.parts) (e : x.links.1.to = y.links.1.to) : x = y := by
  rcases x with ⟨a,⟨⟨i,t⟩,⟨⟩⟩,⟨⟩⟩
  rcases y with ⟨b,⟨⟨j,u⟩,⟨⟩⟩,⟨⟩⟩
  change a = b at p
  change i = j at e
  subst b j
  have : t = u := zeroTag.trans zeroTag.symm
  rw [this]

theorem shapeExt (c d : ShapeContents (ofListArg l)) (f : c.firsts.1.to = d.firsts.1.to)
    (n : c.nodes.1 = d.nodes.1) : c = d := by
  rcases c with ⟨⟨⟨i,t⟩,⟨⟩⟩,⟨a,⟨⟩⟩⟩
  rcases d with ⟨⟨⟨j,u⟩,⟨⟩⟩,⟨b,⟨⟩⟩⟩
  change i = j at f
  change a = b at n
  subst b j
  have : t = u := zeroTag.trans zeroTag.symm
  rw [this]

theorem canonical (xs : List (Payload l)) : IsLinearList l (listContents l xs) := by
  constructor
  · cases xs <;> simp [listContents,cons,listNodesFrom]
  · change ∀ i (hi : i < (listNodesFrom l 0 xs).length),
      (listNodesFrom l 0 xs)[i].links.1.to =
        if i+1 < (listNodesFrom l 0 xs).length then some (i+1) else none
    intro i hi
    have h : i < xs.length := by rwa [length] at hi
    simp only [nodeAt l xs 0 i h,length,Nat.zero_add]

theorem reached (xs : List (Payload l)) : (listContents l xs).Reachable := by
  intro j i hi
  cases j with
  | succ j => simp [listContents,ofListArg,KindNodes.kindCount] at hi
  | zero =>
    change i < (listNodesFrom l 0 xs).length at hi
    rw [length] at hi
    induction i with
    | zero =>
      apply Reaches.first
      cases xs with
      | nil => simp at hi
      | cons => exact Or.inl ⟨rfl,rfl⟩
    | succ i ih =>
      have lt : i < xs.length := by omega
      refine Reaches.step (ih lt) ?_
      change ∃ h : i < (listNodesFrom l 0 xs).length,
        NodeContent.Targets _ (listNodesFrom l 0 xs)[i] 0 (i+1)
      refine ⟨by rwa [length],?_⟩
      rw [nodeAt l xs 0 i lt]
      exact Or.inl (Or.inl ⟨rfl,by simp [hi]⟩)

def payload (x : N l) : Payload l := x.parts

theorem rebuild (ys : List (N l))
    (h : ∀ i (hi : i < ys.length),
      ys[i].links.1.to = if i+1 < ys.length then some (i+1) else none) :
    ys = listNodesFrom l 0 (ys.map (payload l)) := by
  apply List.ext_getElem
  · simp [length]
  intro i hi hj
  have m : i < (ys.map (payload l)).length := by simpa using hi
  rw [nodeAt l _ 0 i m]
  exact nodeExt l _ _ (by rw [List.getElem_map]; rfl) (by simpa using h i hi)

variable {l} {s : State} {xs : List (Payload l)}
def bases (l : ListArg) (s : State) (n : Nat) : List W :=
  (List.range n).map fun i => (l.at i).base s
theorem basesLen (n : Nat) : (bases l s n).length = n := by simp [bases]
theorem basesGet {n i : Nat} (hi : i < (bases l s n).length) :
    (bases l s n)[i] = (l.at i).base s := by simp [bases]

theorem baseAdd (i : Nat) (nz : (l.chain.place i).address s ≠ 0) :
    (l.at i).base s + BitVec.ofNat 64 l.chain.back = (l.chain.place i).address s := by
  simp only [ListArg.at,Block.base,Chain.node]
  cases l.chain.back with
  | zero => simp
  | succ n => rw [Place.address,ite_eq_right nz,BitVec.sub_add_cancel]

theorem shift (i j d : Nat) (eq : (l.chain.place i).address s = (l.chain.place j).address s) :
    (l.chain.place (i+d)).address s = (l.chain.place (j+d)).address s := by
  induction d with
  | zero => exact eq
  | succ d ih => rw [Nat.add_succ,Nat.add_succ,Chain.place,Chain.place,Place.address,Place.address,ih]

theorem distinct {n : Nat} (ends : l.chain.Ends s n) : (bases l s n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [basesGet,basesGet]
  rw [basesLen] at hi hj
  intro eq
  have e := baseAdd i (l := l) (s := s) (ends.1 i hi)
  rw [eq,baseAdd j (ends.1 j hj)] at e
  have z := shift (l := l) i j (n-j) e.symm
  rw [show j+(n-j) = n by omega,ends.2] at z
  exact ends.1 _ (by omega) z

def ptr (l : ListArg) (bs : List W) (i : Nat) : W :=
  if h : i < bs.length then bs[i] + BitVec.ofNat 64 l.chain.back else 0

theorem ptrBases {n : Nat} (ends : l.chain.Ends s n) (i : Nat) (hi : i ≤ n) :
    ptr l (bases l s n) i = (l.chain.place i).address s := by
  unfold ptr
  split
  next h =>
    rw [basesGet]
    exact baseAdd _ (ends.1 _ (by rwa [basesLen] at h))
  next h =>
    rw [basesLen] at h
    have : i = n := by omega
    subst i
    exact ends.2.symm

abbrev table (l : ListArg) (bs : List W) : AddrTable (ofListArg l).kinds := (bs,())
abbrev val (n i : Nat) : LinkVal 0 := ⟨if i < n then some i else none,0#0⟩

theorem encode (bs : List W) {n : Nat} (le : bs.length = n) (i : Nat) :
    (val n i).encode? (ofListArg l).kinds (table l bs) 0 l.chain.back 0 =
      some (ptr l bs i) := by
  subst n
  unfold ptr
  split
  next h => simp [LinkVal.encode?,ofListArg,AddrTable.lookup,table,h,encodeLink]
  next h => simp [LinkVal.encode?,h,encodeLink]

theorem firstIff (bs : List W) (le : bs.length = xs.length) :
    FirstPtrsAt (ofListArg l).kinds s (table l bs) (ofListArg l).firsts (listContents l xs).firsts ↔
    (l.chain.place 0).address s = ptr l bs 0 := by
  have f : (listContents l xs).firsts.1 = val xs.length 0 := by cases xs <;> rfl
  change ((∃ w, (listContents l xs).firsts.1.encode? (ofListArg l).kinds (table l bs) 0
    l.chain.back 0 = some w ∧ (l.chain.place 0).address s = w) ∧ True) ↔ _
  rw [f,encode bs le]
  simp

theorem linkIff (bs : List W) (le : bs.length = xs.length) (i : Nat) (hi : i < xs.length)
    (p : W) :
    NodeHolds (ofListArg l).kinds (Claim.memory s) (table l bs) (listKind l)
      p ((listNodesFrom l 0 xs)[i]'(by rwa [length])) ↔
    Holds (Claim.memory s) p (listKind l).parts xs[i] ∧
    Versions.wordView (Claim.memory s) (p + BitVec.ofNat 64 (l.chain.back + l.chain.link)) 8
      (ptr l bs (i+1)) := by
  rw [nodeAt l xs 0 i hi]
  simp only [Nat.zero_add]
  change (_ ∧ ((∃ w, (val xs.length (i+1)).encode? (ofListArg l).kinds (table l bs) 0 l.chain.back 0 =
    some w ∧ Versions.wordView (Claim.memory s) (p + BitVec.ofNat 64 (l.chain.back+l.chain.link)) 8 w)
    ∧ True) ∧ True) ↔ _
  rw [encode bs le]
  simp [listKind]

theorem viewNext (i : Nat) (nz : (l.chain.place i).address s ≠ 0)
    (grant : Access.ReadGrant s ((l.at i).base s) l.node.size)
    (fit : l.chain.back + l.chain.link + 8 ≤ l.node.size) :
    Versions.wordView (Claim.memory s)
      ((l.at i).base s + BitVec.ofNat 64 (l.chain.back + l.chain.link)) 8
      ((l.chain.place (i+1)).address s) := by
  rw [Chain.place,Place.address,ite_eq_right nz,BitVec.ofNat_add,← BitVec.add_assoc,baseAdd i nz]
  apply Versions.View.packWord
  intro j hj
  have present : ((Claim.memory s) ((l.chain.place i).address s + BitVec.ofNat 64 l.chain.link +
      BitVec.ofNat 64 j)).isSome := by
    rw [← baseAdd (l := l) i nz,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact grant.present _ (by omega)
  dsimp only
  cases e : (Claim.memory s) _ with
  | none => rw [e] at present; contradiction
  | some => rfl

structure AtList (l : ListArg) (s : State) (xs : List (Payload l)) (bs : List W) : Prop where
  len : bs.length = xs.length
  nd : bs.Nodup
  first : (l.chain.place 0).address s = ptr l bs 0
  entry : ∀ i (hi : i < xs.length) (hb : i < bs.length),
    bs[i] ≠ 0 ∧ bs[i].toNat + l.node.size ≤ 2^55 ∧ bs[i].toNat % l.node.align = 0 ∧
    Access.ReadGrant s bs[i] l.node.size ∧ Valid (listKind l).parts xs[i] ∧
    Holds (Claim.memory s) bs[i] (listKind l).parts xs[i] ∧
    Versions.wordView (Claim.memory s) (bs[i] + BitVec.ofNat 64 (l.chain.back + l.chain.link)) 8
      (ptr l bs (i+1))

variable {bs : List W}
theorem canonicalValid (i : Nat) (hi : i < xs.length) :
    NodeContent.Valid (listKind l) ((listNodesFrom l 0 xs)[i]'(by rwa [length])) ↔
      Valid (listKind l).parts xs[i] := by
  rw [nodeAt l xs 0 i hi]
  exact and_iff_left trivial

theorem assemble (h : AtList l s xs bs) :
    ShapeGivenAt (ofListArg l) s (listContents l xs) (table l bs) := by
  refine ⟨?_,?_,?_,reached l xs,(firstIff bs h.len).mpr h.first⟩
  · refine ⟨h.len.trans (length l xs 0).symm,h.nd,?_,trivial⟩
    intro i hb hn
    change i < (listNodesFrom l 0 xs).length at hn
    have hi : i < xs.length := by rwa [length] at hn
    obtain ⟨nz,sm,al,_,_,field,word⟩ := h.entry i hi hb
    exact ⟨nz,sm,al,(linkIff bs h.len i hi bs[i]).mpr ⟨field,word⟩⟩
  · exact ⟨fun i hb _ => (h.entry i (by rw [← h.len]; exact hb) hb).2.2.2.1,trivial⟩
  · refine ⟨?_,trivial⟩
    intro x m
    change x ∈ listNodesFrom l 0 xs at m
    obtain ⟨i,hn,rfl⟩ := List.getElem_of_mem m
    have hi : i < xs.length := by rwa [length] at hn
    exact (canonicalValid i hi).mpr (h.entry i hi (by rwa [h.len])).2.2.2.2.1

theorem unpack (h : ShapeGivenAt (ofListArg l) s (listContents l xs) (table l bs)) :
    AtList l s xs bs := by
  have n := h.nodes
  have le : bs.length = xs.length := n.1.trans (length l xs 0)
  refine ⟨le,n.2.1,(firstIff bs le).mp h.firsts,?_⟩
  intro i hi hb
  have hn : i < (listNodesFrom l 0 xs).length := by rwa [length]
  obtain ⟨nz,sm,al,nd⟩ := n.2.2.1 i hb hn
  exact ⟨nz,sm,al,h.grants.1 i hb hn,(canonicalValid i hi).mp
    (h.valid.1 _ (List.getElem_mem hn)), (linkIff bs le i hi bs[i]).mp nd⟩

/-- Each raw row is unchanged by restoring the actual next pointer after projection. -/
def Matches (l : ListArg) (bs : List W) (ns : List (Contents l.node.parts)) : Prop :=
  ∀ i (hi : i < ns.length), ns[i] =
    (listProjection l).put (ptr l bs (i+1)) (forget l ns[i])

variable {ns : List (Contents l.node.parts)}
theorem forward {E : Env} (read : l.node.use = .read)
    (fit : l.chain.back + l.chain.link + 8 ≤ l.node.size)
    (h : ListGiven l E s ns) :
    AtList l s (ns.map (forget l)) (bases l s ns.length) ∧ Matches l (bases l s ns.length) ns := by
  have row (i : Nat) (hi : i < ns.length) :
      Holds (Claim.memory s) ((l.at i).base s) (listKind l).parts (forget l ns[i]) ∧
      ns[i] = (listProjection l).put ((l.chain.place (i+1)).address s) (forget l ns[i]) := by
    have a := h.each i hi
    obtain ⟨g,p,v⟩ := a.read (.inl read)
    have w := viewNext i (h.ends.1 i hi) g fit
    exact (Projection.holds _ _ _ _ _ w ns[i]).mp p
  constructor
  · refine ⟨by simp [basesLen],distinct h.ends,(ptrBases h.ends 0 (Nat.zero_le _)).symm,?_⟩
    intro i hi hb
    have m : i < ns.length := by simpa using hi
    rw [basesGet,ptrBases h.ends (i+1) m,List.getElem_map]
    have a := h.each i m
    obtain ⟨g,_,v⟩ := a.read (.inl read)
    exact ⟨a.some,a.low,a.aligned,g,(Projection.valid _ _ _).mp v,(row i m).1,
      viewNext i (h.ends.1 i m) g fit⟩
  · intro i hi
    rw [ptrBases h.ends (i+1) hi]
    exact (row i hi).2

theorem pointerNZ (h : AtList l s xs bs) (fit : l.chain.back+l.chain.link+8 ≤ l.node.size)
    (i : Nat) (hi : i < xs.length) : ptr l bs i ≠ 0 := by
  have hb : i < bs.length := by rwa [h.len]
  have e := h.entry i hi hb
  rw [ptr,dite_eq_left hb]
  exact Build.plusNZ e.1 e.2.1 (by omega)

theorem walk (h : AtList l s xs bs) (fit : l.chain.back+l.chain.link+8 ≤ l.node.size)
    (i : Nat) (hi : i ≤ xs.length) : (l.chain.place i).address s = ptr l bs i := by
  induction i with
  | zero => exact h.first
  | succ i ih =>
    have hb : i < bs.length := by rw [h.len]; omega
    rw [Chain.place,Place.address,ih (by omega),ite_eq_right (pointerNZ h fit i hi),ptr,
      dite_eq_left hb,BitVec.add_assoc,← BitVec.ofNat_add]
    exact Build.readWord (h.entry i hi hb).2.2.2.2.2.2

theorem addressEq (h : AtList l s xs bs) (fit : l.chain.back+l.chain.link+8 ≤ l.node.size)
    (i : Nat) (hi : i < xs.length) (hb : i < bs.length) : (l.at i).base s = bs[i] := by
  have eq := walk h fit i (Nat.le_of_lt hi)
  have nz : (l.chain.place i).address s ≠ 0 := by rw [eq]; exact pointerNZ h fit i hi
  rw [ptr,dite_eq_left hb,← baseAdd (l := l) i nz] at eq
  simpa only [BitVec.add_sub_cancel] using congrArg (fun x : W => x - BitVec.ofNat 64 l.chain.back) eq

theorem backward (E : Env) (read : l.node.use = .read)
    (fit : l.chain.back+l.chain.link+8 ≤ l.node.size)
    (h : AtList l s (ns.map (forget l)) bs) (eq : Matches l bs ns) : ListGiven l E s ns := by
  have len : (ns.map (forget l)).length = ns.length := List.length_map _
  refine ⟨⟨fun i hi => ?_,?_⟩,?_⟩
  · rw [walk h fit i (by omega)]
    exact pointerNZ h fit i (by omega)
  · rw [walk h fit _ (by omega),ptr,dite_eq_right (by rw [h.len]; omega)]
  · intro i hi
    have hb : i < bs.length := by rw [h.len,len]; exact hi
    have m : i < (ns.map (forget l)).length := by omega
    have a := h.entry i m hb
    rw [← addressEq h fit i m hb,List.getElem_map] at a
    obtain ⟨nz,sm,al,g,v,p,w⟩ := a
    exact ⟨nz,sm,al,fun _ => ⟨g,(Projection.holds _ _ _ _ _ w ns[i]).mpr ⟨p,eq i hi⟩,
      (Projection.valid _ _ _).mpr v⟩,fun n => False.elim (n read)⟩

theorem areas (ds : List (N l)) (le : bs.length = ds.length) :
    nodeAreas (listKind l) bs ds = bs.map fun b => ⟨false,b,l.node.size⟩ := by
  induction bs generalizing ds with
  | nil => rfl
  | cons x xs ih =>
    cases ds with
    | nil => simp at le
    | cons y ys =>
      rw [nodeAreas,List.map_cons,ih ys (by simpa using le)]
      rfl
end Linear

/-- `IsLinearList l c` characterizes the exact image of `listContents l`. -/
theorem linearCanonical (l : ListArg) (c : ShapeContents (ofListArg l)) :
    IsLinearList l c ↔ c = listContents l (c.nodes.1.map (·.parts)) := by
  constructor
  · intro h
    apply Linear.shapeExt
    · rw [h.1]
      generalize c.nodes.1 = ys
      cases ys <;> rfl
    · exact Linear.rebuild l c.nodes.1 h.2
  · intro h
    exact h.symm ▸ Linear.canonical l (c.nodes.1.map (·.parts))

/-- At any table, even when no link field was declared, a linear shape has
raw rows projecting to it with every omitted field equal to the next pointer. -/
theorem isLinearList_iff (l : ListArg) (c : ShapeContents (ofListArg l))
    (addrs : AddrTable (ofListArg l).kinds) :
    IsLinearList l c ↔ ∃ ns : List (Contents l.node.parts),
      c = listContents l (ns.map (forget l)) ∧ Linear.Matches l addrs.1 ns := by
  constructor
  · intro h
    let ys := c.nodes.1.map (Linear.payload l)
    let w := fun i => Linear.ptr l addrs.1 (i+1)
    let ns := ys.mapIdx fun i y => (listProjection l).put (w i) y
    have e : ns.map (forget l) = ys := by
      apply List.ext_getElem
      · simp [ns]
      intro i hi hj
      simp only [ns,List.getElem_map,List.getElem_mapIdx]
      exact Projection.roundTrip _ _ _ _
    refine ⟨ns,by rw [e]; exact (linearCanonical l c).mp h,?_⟩
    intro i hi
    simp only [ns,List.getElem_mapIdx,forget,listProjection,Projection.roundTrip]
    rfl
  · rintro ⟨ns,rfl,_⟩
    exact Linear.canonical _ _

/-- Dropping a link field also requires checking its old value against the
successor address plus back, or zero at the end. -/
theorem same_as_today (l : ListArg) (E : Env) (s : State) (ns : List (Contents l.node.parts))
    (hread : l.node.use = .read) (hfit : l.chain.back + l.chain.link + 8 ≤ l.node.size) :
    ListGiven l E s ns ↔ ∃ addrs,
      ShapeGivenAt (ofListArg l) s (listContents l (ns.map (forget l))) addrs ∧
      Linear.Matches l addrs.1 ns := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := Linear.forward hread hfit h
    exact ⟨_,Linear.assemble a,b⟩
  · rintro ⟨⟨bs,⟨⟩⟩,h,e⟩
    exact Linear.backward E hread hfit (Linear.unpack (bs := bs) h) e

theorem same_as_today_areas (l : ListArg) (s : State) (ns : List (Contents l.node.parts))
    (addrs : AddrTable (ofListArg l).kinds)
    (hread : l.node.use = .read) (hfit : l.chain.back + l.chain.link + 8 ≤ l.node.size)
    (hg : ShapeGivenAt (ofListArg l) s (listContents l (ns.map (forget l))) addrs) :
    shapeAreas (ofListArg l) (listContents l (ns.map (forget l))) addrs = l.areas s ns.length := by
  rcases addrs with ⟨bs,⟨⟩⟩
  have h := Linear.unpack (bs := bs) hg
  have len := h.len.trans (List.length_map _)
  have e : bs = Linear.bases l s ns.length := by
    apply List.ext_getElem
    · rw [Linear.basesLen,len]
    intro i hi hj
    rw [Linear.basesGet]
    exact (Linear.addressEq h hfit i (by rwa [← h.len]) hi).symm
  change nodeAreas (listKind l) bs (listNodesFrom l 0 (ns.map (forget l))) ++ [] = _
  rw [List.append_nil,Linear.areas _ (h.len.trans (Linear.length _ _ _).symm),e]
  simp [Linear.bases,ListArg.areas,List.map_map,Function.comp_def,hread,Use.writes]

namespace Linear
variable {bs : List Block} {b : Block} {p : Place} {o : Nat}

def depth : Place → Nat
  | .reg _ | .belowSP _ | .start _ | .thread _ => 0
  | .stored p _ | .before p _ | .after p _ => depth p + 1
  | .plus p q _ _ => max (depth p) (depth q) + 1

theorem dropBlock (h : p.sound (b::bs) false = true) (le : depth p ≤ depth b.place) :
    p.sound bs false = true := by
  induction p with
  | reg | belowSP => rfl
  | start | thread => exact h
  | before p n ih | after p n ih =>
    simp only [Place.sound,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,ih h.2 (by simp only [depth] at le; omega)⟩
  | stored p o ih =>
    rw [depth] at le
    have ne : b.place ≠ p := fun e => by rw [e] at le; omega
    simp only [Place.sound,Bool.and_eq_true] at h ⊢
    refine ⟨⟨h.1.1,ih h.1.2 (by omega)⟩,?_⟩
    have a := h.2
    simp only [pointerIn,List.any_cons,List.all_cons,Bool.and_eq_true,beq_eq_false_iff_ne.mpr ne,
      Bool.false_and,Bool.false_or] at a ⊢
    exact ⟨a.1,a.2.2⟩
  | plus p q o z hp hq =>
    rw [depth] at le
    have ne : b.place ≠ q := fun e => by rw [e] at le; omega
    simp only [Place.sound,Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,f⟩,i⟩,j⟩,k⟩,m⟩ := h
    simp only [numberIn,List.any_cons,beq_eq_false_iff_ne.mpr ne,Bool.false_and,Bool.false_or] at f
    simp only [List.all_cons,Bool.and_eq_true] at m
    exact ⟨⟨⟨⟨⟨⟨⟨⟨a,c⟩,hp d (by omega)⟩,hq e (by omega)⟩,f⟩,i⟩,j⟩,k⟩,m.2⟩

theorem startSound {l : ListArg} (eq : l.node.place = (l.at 0).place)
    (h : l.node.place.sound (l.node::bs) l.node.null = true) (n : l.node.null = false) :
    l.chain.start.sound bs false = true := by
  rw [n] at h
  have d := dropBlock h (Nat.le_refl _)
  rw [eq] at d
  simp only [ListArg.at,Chain.node,Chain.place] at d
  cases e : l.chain.back <;> rw [e] at d
  · exact d
  · simp only [Place.sound,Bool.and_eq_true] at d
    exact d.2

theorem readable (h : pointerIn bs false p o = true) :
    ∃ b ∈ bs, b.place = p ∧ b.use.reads = true := by
  simp only [pointerIn,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨c,m,a,_⟩ := h.1
  exact ⟨c,m,a.1⟩

theorem rootGood (ok : bs.all (Block.sound bs) = true) (here : bs.all (fun b => !b.place.hasStart) = true) (still : bs.all (fun b => !b.place.hasThread) = true)
    (snd : (p.stored o).sound bs false = true) :
    p.notBelow = true ∧ p.split.1.validReg = true := by
  simp only [Place.sound,Bool.and_eq_true] at snd
  have fromBlock (q : Place) (j : Nat) (h : pointerIn bs false q j = true) :
      (q.notBelow = true ∧ q.single = true) ∧ ∀ r, q.direct = some r → r < 8 := by
    obtain ⟨b,m,e,u⟩ := readable h
    have z := List.all_eq_true.mp ok b m
    simp only [Block.sound,Bool.and_eq_true,e] at z
    refine ⟨⟨z.1.1.1.1.2,z.1.1.1.1.1.1.1.1.1.1.1⟩,?_⟩
    intro r d
    have t := z.2
    have ne : b.use ≠ .fill := by intro eq; simp [eq,Use.reads] at u
    simpa [d,ne] using t
  refine ⟨(fromBlock _ _ snd.2).1.1,?_⟩
  have hs := snd.1.2
  have one := (fromBlock _ _ snd.2).1.2
  have rg := (fromBlock _ _ snd.2).2
  have no : p.hasStart = false := by
    obtain ⟨b,m,e,_⟩ := readable snd.2
    simpa [e] using List.all_eq_true.mp here b m
  have quiet : p.hasThread = false := by
    obtain ⟨b,m,e,_⟩ := readable snd.2
    simpa [e] using List.all_eq_true.mp still b m
  clear snd
  induction p with
  | reg r => simpa [Place.split,Root.validReg] using rg r rfl
  | belowSP => rfl
  | before p n ih | after p n ih =>
    simp only [Place.sound,Bool.and_eq_true] at hs
    exact ih hs.2 one rg no quiet
  | stored p n ih =>
    simp only [Place.sound,Bool.and_eq_true] at hs
    exact ih hs.1.2 one (fromBlock _ _ hs.2).2 no quiet
  | plus => exact absurd one Bool.false_ne_true
  | start => exact absurd no.symm Bool.false_ne_true
  | thread => exact absurd quiet.symm Bool.false_ne_true
end Linear

/-- Header-check compatibility: a read-only `ListArg` accepted by `ListArg.fine` (beside a
sound `blocks` list of length `≤ 8`, no place of them counted from the first instruction or from the thread register) whose non-link `parts` do not overlap the `next` link
bytes, whose start has bounded shifts and
does not collide with `blocks` passes `shapeSound`. -/
theorem ofListArg_sound (blocks : List Block) (l : ListArg)
    (hblen : blocks.length ≤ 8)
    (hblocks : blocks.all (Block.sound blocks) = true)
    (hhere : (!l.chain.start.hasStart && blocks.all fun b => !b.place.hasStart) = true)
    (hstill : (!l.chain.start.hasThread && blocks.all fun b => !b.place.hasThread) = true)
    (hfine : ListArg.fine blocks l = true)
    (hpart : listPartsOK l = true)
    (hblk : blocks.all (fun b =>
      !l.chain.start.split.1.occursIn b.place.split.1 &&
      match ({ place := l.chain.start, target := 0 } : FirstPtr).slot? with
      | none => true
      | some s => b.place.loads.all fun ld => s.1 != ld.1 || intSpanApart s.2 8 ld.2 8) = true)
    (hbound : (match l.chain.start with
      | .stored p o => decide (p.maxShift ≤ 65536) && decide (o ≤ 65536)
      | _ => true) = true) :
    shapeSound blocks (ofListArg l) = true := by
  simp only [ListArg.fine,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true'] at hfine
  rw [Bool.and_eq_true] at hhere hstill
  have first := hhere.1
  have quiet := hstill.1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ep,snd⟩,_⟩,null⟩,_⟩,_⟩,off⟩,al⟩,fit⟩,_⟩,start⟩ := hfine
  simp only [Block.sound,Bool.and_eq_true] at snd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,pos⟩,small⟩,align⟩,dvd⟩,parts⟩,ps⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := snd
  have target : linkTargetSound [listKind l] 0 l.chain.back 0 = true := by
    simp [linkTargetSound,listKind,show 0 < l.node.align by omega,show l.chain.back < l.node.size by omega]
    omega
  have links : linksSound [listKind l] l.node.size l.node.align (listKind l).parts (listKind l).links = true := by
    change linksSound [listKind l] l.node.size l.node.align (listKind l).parts [_] = true
    simp only [linksSound,List.all_cons,List.all_nil,pairwise,linkFieldSound,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨al,off⟩,fit⟩,target⟩,hpart⟩,trivial⟩,by constructor <;> trivial⟩
  have kind : nodeKindSound [listKind l] (listKind l) = true := by
    simp only [nodeKindSound,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨pos,small⟩,align⟩,dvd⟩,Projection.sound _ _ _ _ _ (Nat.le_refl _) parts⟩,links⟩,trivial⟩
  have fp : firstPtrSound blocks [listKind l]
      { place := l.chain.start, target := 0, anchor := l.chain.back } = true := by
    rw [firstPtrSound,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨⟨target,?_⟩,?_⟩,hblk⟩
    all_goals
      have sd := Linear.startSound ep ps null
      cases e : l.chain.start <;> simp only [e,Bool.false_eq_true] at start sd hbound first quiet ⊢
      all_goals try contradiction
      all_goals try exact absurd first Bool.false_ne_true
      all_goals try exact absurd quiet Bool.false_ne_true
      all_goals try exact start
      all_goals try exact (Linear.rootGood hblocks hhere.2 hstill.2 sd).2
      all_goals
        simp only [Bool.and_eq_true] at hbound ⊢
        exact ⟨⟨⟨sd,(Linear.rootGood hblocks hhere.2 hstill.2 sd).1⟩,hbound.1⟩,hbound.2⟩
  have reach : kindsOK (ofListArg l) = true := by rfl
  rw [shapeSound,reach,Bool.and_true]
  simp only [ofListArg,List.all_cons,List.all_nil,pairwise,kind,fp,
    decide_eq_true hblen,Bool.and_true]

namespace ListChecks
def headBlock : Block := ⟨.reg 0, 16, 8, [⟨0,8,1,[]⟩, ⟨8,8,1,[]⟩], .read, false, false⟩
def sample (middle : List Part) : ListArg :=
  ⟨⟨.stored (.reg 0) 0, 8, 0⟩, ⟨.stored (.reg 0) 0, 24, 8,
    [⟨0,8,1,[]⟩] ++ middle ++ [⟨16,8,1,[]⟩], .read, false, false⟩⟩
theorem withLink : shapeSound [headBlock] (ofListArg (sample [⟨8,8,1,[]⟩])) = true := by decide +kernel
theorem withoutLink : shapeSound [headBlock] (ofListArg (sample [])) = true := by decide +kernel
theorem overlap : listPartsOK (sample [⟨8,4,1,[]⟩]) = false ∧
    listPartsOK (sample [⟨8,4,2,[]⟩]) = false := by decide +kernel
/-- A list whose first pointer is a place counted from the first instruction, or stands at one, with a block there or without. -/
def fromHere (p : Place) : ListArg := ⟨⟨p, 8, 0⟩, ⟨p, 24, 8, [⟨0,8,1,[]⟩, ⟨16,8,1,[]⟩], .read, false, false⟩⟩
def hereBlock : Block := ⟨.start 64, 8, 8, [⟨0,8,1,[]⟩], .read, false, false⟩
theorem notFromHere : ([.start 64, .stored (.start 64) 0].all fun p => !shapeSound [] (ofListArg (fromHere p)) && !shapeSound [hereBlock] (ofListArg (fromHere p))) = true ∧
    shapeSound [headBlock] (ofListArg (fromHere (.stored (.reg 0) 0))) = true ∧ Works.headerSound [hereBlock] [] [] [] 18 .void [] 0 = false := by decide +kernel
end ListChecks

/-! ### 6.3 POSSIBLE: once for the whole language -/

def kindSpans (k : NodeKind) : List (BitVec 64) → List (NodeContent k) → List (BitVec 64 × Nat)
  | [], _ | _, [] => []
  | p :: ps, nd :: nds => (p, k.nodeSize nd) :: kindSpans k ps nds

/-- All `(base, nodeSize)` intervals across every kind in `ks`. -/
def allNodeSpans : (ks : List NodeKind) → AddrTable ks → KindNodes ks → List (BitVec 64 × Nat)
  | [], _, _ => []
  | k :: ks, a, ns => kindSpans k a.1 ns.1 ++ allNodeSpans ks a.2 ns.2

/-- Pairwise byte-disjointness of a list of `(base, size)` spans. -/
def PairwiseApart (spans : List (BitVec 64 × Nat)) : Prop :=
  ∀ i j (hi : i < spans.length) (hj : j < spans.length), i ≠ j →
    Versions.Apart (spans[i]'hi).1 (spans[i]'hi).2 (spans[j]'hj).1 (spans[j]'hj).2

/-- Every node address in `a` matches `ns`, is nonzero, fits below `2^55`, and is aligned. -/
def KindAddrsGood : (ks : List NodeKind) → AddrTable ks → KindNodes ks → Prop
  | [], _, _ => True
  | k :: ks, a, ns =>
      a.1.length = ns.1.length ∧
      (∀ i (ha : i < a.1.length) (hn : i < ns.1.length),
        let p := a.1[i]'ha
        let nd := ns.1[i]'hn
        p ≠ 0 ∧
        p.toNat + k.nodeSize nd ≤ 2 ^ 55 ∧
        p.toNat % k.align = 0) ∧
      KindAddrsGood ks a.2 ns.2

/-- Valid non-overlapping node addresses for `D` and `c`: every node address is nonzero,
aligned to its kind, fits below `2^55`, and no two nodes overlap. -/
structure ValidAddrs (D : ShapeDesc) (c : ShapeContents D) (addrs : AddrTable D.kinds) : Prop where
  good : KindAddrsGood D.kinds addrs c.nodes
  apart : PairwiseApart (allNodeSpans D.kinds addrs c.nodes)

/-- All 8-byte memory spans dereferenced while evaluating `p` in `(g, sp, V)`. -/
def Place.loadSpans (g : Vector (BitVec 64) 31) (sp : BitVec 64) (V : Bytes) :
    Place → List (BitVec 64 × Nat)
  | .reg _ | .belowSP _ | .start _ | .thread _ => []
  | .before p _ | .after p _ => Place.loadSpans g sp V p
  | .stored p o =>
      let a := Place.eval g sp V p
      (if a = 0 then [] else [(a + BitVec.ofNat 64 o, 8)]) ++ Place.loadSpans g sp V p
  | .plus p q o z =>
      let b := Place.eval g sp V q
      (if b = 0 then [] else [(b + BitVec.ofNat 64 o, z)]) ++ (Place.loadSpans g sp V p ++ Place.loadSpans g sp V q)

/-- Caller environment `(g0, sp, V0)` for the structs in `blocks` holding `.stored` first
pointers: each such struct evaluates nonzero without intermediate wrap, its 8-byte first-pointer
slot and intermediate loads do not overlap any node, and distinct-root first-pointer slots
(and intermediate loads) do not overlap each other.
NOTE: Same-register and same-root first-pointer separation is NOT assumed here — it is
PROVED from `shapeSound` (`FirstPtr.apart` + `Versions.Apart.offset`). -/
structure ValidFirstEnv (D : ShapeDesc) (c : ShapeContents D) (addrs : AddrTable D.kinds)
    (g0 : Vector (BitVec 64) 31) (sp : BitVec 64) (V0 : Bytes) : Prop where
  storedOk : ∀ f ∈ D.firsts, ∀ p o, f.place = .stored p o →
    let base := Place.eval g0 sp V0 p
    let slot := base + BitVec.ofNat 64 o
    base ≠ 0 ∧
    base = Root.eval g0 sp V0 p.split.1 + BitVec.ofInt 64 p.split.2 ∧
    slot.toNat + 8 ≤ 2 ^ 55 ∧
    (∀ spn ∈ allNodeSpans D.kinds addrs c.nodes, Versions.Apart slot 8 spn.1 spn.2) ∧
    (∀ ld ∈ Place.loadSpans g0 sp V0 p,
      ∀ spn ∈ allNodeSpans D.kinds addrs c.nodes, Versions.Apart spn.1 spn.2 ld.1 ld.2)
  distinctRootsApart : ∀ f1 ∈ D.firsts, ∀ f2 ∈ D.firsts,
    ∀ p1 o1 p2 o2, f1.place = .stored p1 o1 → f2.place = .stored p2 o2 →
    p1.split.1 ≠ p2.split.1 →
    Versions.Apart (Place.eval g0 sp V0 p1 + BitVec.ofNat 64 o1) 8
      (Place.eval g0 sp V0 p2 + BitVec.ofNat 64 o2) 8
  slotVsLoads : ∀ f1 ∈ D.firsts, ∀ f2 ∈ D.firsts,
    ∀ p1 o1 p2 o2, f1.place = .stored p1 o1 → f2.place = .stored p2 o2 →
    ∀ ld ∈ Place.loadSpans g0 sp V0 p2,
    Versions.Apart (Place.eval g0 sp V0 p1 + BitVec.ofNat 64 o1) 8 ld.1 ld.2

namespace Build
abbrev SetW := W → Prop

/-- A specification can be forced by fixing just the bytes in S. -/
def Real (S : SetW) (P : Bytes → Prop) : Prop :=
  ∃ V : Bytes, ∀ U : Bytes, (∀ q, S q → U q = V q) → P U

variable {S T R : SetW} {P Q : Bytes → Prop} {b : W}

theorem pureReal (h : ∀ V, P V) : Real S P :=
  ⟨fun _ => none, fun U _ => h U⟩

theorem Real.mono (h : Real S P) (sub : ∀ q, S q → T q) : Real T P := by
  obtain ⟨V,h⟩ := h
  exact ⟨V,fun U e => h U fun q m => e q (sub q m)⟩

theorem Real.imp (h : Real S P) (f : ∀ V, P V → Q V) : Real S Q := by
  obtain ⟨V,h⟩ := h
  exact ⟨V,fun U e => f U (h U e)⟩

theorem Real.join (h : Real S P) (k : Real T Q) (dis : ∀ q, S q → T q → False)
    (s : ∀ q, S q → R q) (t : ∀ q, T q → R q) : Real R (fun V => P V ∧ Q V) := by
  classical
  obtain ⟨V,h⟩ := h
  obtain ⟨U,k⟩ := k
  refine ⟨fun q => if S q then V q else U q, fun X e => ⟨h X ?_,k X ?_⟩⟩
  · intro q m
    simp only [e q (s q m), m, ↓reduceIte]
  · intro q m
    simp only [e q (t q m), show ¬ S q from fun n => dis q n m, ↓reduceIte]

def region (b : W) (o n : Nat) : SetW :=
  fun q => ∃ i, o ≤ i ∧ i < o + n ∧ q = b + BitVec.ofNat 64 i

theorem cancelB (x y : W) : x + y - x = y := by rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem injOff {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (e : b + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j) : i = j := by
  have h := congrArg (fun x : W => (x - b).toNat) e
  simp only [cancelB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj] at h
  exact h

theorem word (o n : Nat) (w : BitVec (n*8)) (sm : o+n ≤ 2^64) :
    Real (region b o n) (fun V => Versions.wordView V (b + BitVec.ofNat 64 o) n w) := by
  refine ⟨fun q => some (w.extractLsb' (8 * ((q-b).toNat-o)) 8), ?_⟩
  intro U e i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, e _ ⟨o+ i,by omega,by omega,rfl⟩
    ]
  simp only [cancelB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o + i < 2^64), Nat.add_sub_cancel_left]

theorem arrayReal (o n len : Nat) (F : (i : Nat) → i < len → Bytes → Prop)
    (sm : o+n*len ≤ 2^64)
    (h : ∀ i hi, Real (region b (o+n* i) n) (F i hi)) :
    Real (region b o (n*len)) (fun V => ∀ i hi, F i hi V) := by
  induction len with
  | zero => exact pureReal fun _ i hi => by omega
  | succ l ih =>
    rw [Nat.mul_succ] at sm ⊢
    have a := ih (fun i hi => F i (by omega)) (by omega) (fun i hi => h i (by omega))
    refine Real.imp (Real.join (R := region b o (n*l+n)) a (h l (by omega)) ?_ ?_ ?_) ?_
    · rintro q ⟨i,_,hi,rfl⟩ ⟨j,hj,hj',e⟩
      have := injOff (by omega) (by omega) e
      omega
    · rintro q ⟨i,h1,h2,e⟩
      exact ⟨i,h1,by omega,e⟩
    · rintro q ⟨i,h1,h2,e⟩
      exact ⟨i,by omega,by omega,e⟩
    · intro V hv i hi
      by_cases lt : i < l
      · exact hv.1 i lt
      · have : i = l := by omega
        subst i
        exact hv.2

def fields {α : Type} (b : W) (xs : List α) (o n : α → Nat) : SetW :=
  fun q => ∃ x ∈ xs, region b (o x) (n x) q

abbrev parts (b : W) (ps : List Part) := fields b ps Part.offset (fun p => p.size*p.count)
abbrev links (b : W) (ls : List LinkSpec) := fields b ls LinkSpec.offset (fun _ => 8)

theorem separate {o n u m : Nat} (ha : o+n ≤ 2^64) (hb : u+m ≤ 2^64)
    (h : spanApart o n u m = true) (q : W) (x : region b o n q) (y : region b u m q) : False := by
  simp [spanApart] at h
  obtain ⟨i,hi,hi',rfl⟩ := x
  obtain ⟨j,hj,hj',e⟩ := y
  have := injOff (by omega) (by omega) e
  omega

theorem partsBounds {size low : Nat} {ps : List Part} (s : partsSound size low ps = true) :
    ∀ p ∈ ps, low ≤ p.offset ∧ p.offset+p.size*p.count ≤ size := by
  induction ps generalizing low with
  | nil => simp
  | cons p ps ih =>
    simp only [partsSound, Bool.and_eq_true, decide_eq_true_eq] at s
    intro q m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨s.1.1.1.1.1.1,s.1.1.2⟩
    · have := ih s.2 q m
      exact ⟨by omega,this.2⟩

theorem partsReal {size low : Nat} {ps : List Part} (s : partsSound size low ps = true)
    (sm : size ≤ 2^64) (x : Contents ps) : Real (parts b ps) (fun V => Holds V b ps x) := by
  induction ps generalizing low with
  | nil => exact pureReal fun _ => trivial
  | cons p ps ih =>
    simp only [partsSound, Bool.and_eq_true, decide_eq_true_eq] at s
    simp only [Holds]
    refine Real.join (arrayReal (b := b) _ p.size p.count _ (by exact Nat.le_trans s.1.1.2 sm) ?_)
      (ih s.2 x.2) ?_ ?_ ?_
    · intro i hi
      have := Nat.mul_le_mul_left p.size hi
      rw [Nat.mul_succ] at this
      exact word _ _ _ (by omega)
    · rintro q h ⟨r,m,k⟩
      have := partsBounds s.2 r m
      exact separate (by omega) (Nat.le_trans this.2 sm) (by simp [spanApart,this.1]) q h k
    · exact fun _ h => ⟨p,List.mem_cons_self,h⟩
    · rintro q ⟨r,m,h⟩
      exact ⟨r,List.mem_cons_of_mem _ m,h⟩

variable {ks : List NodeKind} {ns : KindNodes ks} {a : AddrTable ks}

theorem lookup (g : KindAddrsGood ks a ns) (j i : Nat) (hi : i < KindNodes.kindCount ks ns j) :
    ∃ p, AddrTable.lookup ks a j i = some p := by
  induction ks generalizing j with
  | nil => simp [KindNodes.kindCount] at hi
  | cons k ks ih =>
    rw [KindAddrsGood] at g
    cases j with
    | zero =>
      rw [KindNodes.kindCount, ← g.1] at hi
      exact ⟨_,List.getElem?_eq_getElem hi⟩
    | succ j => exact ih g.2.2 j hi

theorem encoded (g : KindAddrsGood ks a ns) (j o n : Nat) (v : LinkVal n)
    (h : match v.to with | none => True | some i => i < KindNodes.kindCount ks ns j) :
    ∃ w, v.encode? ks a j o n = some w := by
  unfold LinkVal.encode?
  cases e : v.to with
  | none => exact ⟨_,rfl⟩
  | some i =>
    rw [e] at h
    obtain ⟨p,hp⟩ := lookup g j i h
    simp only [hp]
    exact ⟨_,rfl⟩

variable {size al : Nat} {ps : List Part} {ls : List LinkSpec}
theorem linkBounds (s : linksSound ks size al ps ls = true) (l : LinkSpec) (m : l ∈ ls) :
    l.offset+8 ≤ size ∧ ∀ p ∈ ps, spanApart p.offset (p.size*p.count) l.offset 8 = true := by
  simp only [linksSound, Bool.and_eq_true] at s
  have h := List.all_eq_true.mp s.1 l m
  simp only [linkFieldSound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.2,h.2⟩

theorem linksReal (g : KindAddrsGood ks a ns) (s : linksSound ks size al ps ls = true)
    (sm : size ≤ 2^64) (x : LinkVals ls) (hx : LinkVals.InBounds ks ns ls x) :
    Real (links b ls) (fun V => LinksHold ks V a b ls x) := by
  induction ls with
  | nil => exact pureReal fun _ => trivial
  | cons l ls ih =>
    have bound := (linkBounds s l List.mem_cons_self).1
    simp only [linksSound, List.all_cons, pairwise, Bool.and_eq_true] at s
    have st : linksSound ks size al ps ls = true := by rw [linksSound, Bool.and_eq_true]; exact ⟨s.1.2,s.2.2⟩
    rw [LinkVals.InBounds] at hx
    obtain ⟨w,e⟩ := encoded g _ l.anchor _ x.1 hx.1
    simp only [LinksHold]
    refine Real.join ((word (b := b) l.offset 8 w (by omega)).imp (fun V h => ⟨w,e,h⟩))
      (ih st x.2 hx.2) ?_ ?_ ?_
    · rintro q h ⟨r,m,k⟩
      have := (linkBounds st r m).1
      exact separate (by omega) (by omega) (List.all_eq_true.mp s.2.1 r m) q h k
    · exact fun _ h => ⟨l,List.mem_cons_self,h⟩
    · rintro q ⟨r,m,h⟩
      exact ⟨r,List.mem_cons_of_mem _ m,h⟩

abbrev fixed (b : W) (ps : List Part) (ls : List LinkSpec) : SetW :=
  fun q => parts b ps q ∨ links b ls q

theorem fixedReal (g : KindAddrsGood ks a ns) (sp : partsSound size 0 ps = true)
    (sl : linksSound ks size al ps ls = true) (sm : size ≤ 2^64)
    (x : Contents ps) (y : LinkVals ls) (hy : LinkVals.InBounds ks ns ls y) :
    Real (fixed b ps ls) (fun V => Holds V b ps x ∧ LinksHold ks V a b ls y) := by
  refine Real.join (partsReal sp sm x) (linksReal g sl sm y hy) ?_
    (fun _ => Or.inl) (fun _ => Or.inr)
  rintro q ⟨p,m,h⟩ ⟨l,n,k⟩
  obtain ⟨bd,sep⟩ := linkBounds sl l n
  exact separate (Nat.le_trans (partsBounds sp p m).2 sm) (Nat.le_trans bd sm) (sep p m) q h k

theorem fixedSub {cap : Nat}
    (hp : ∀ p ∈ ps, p.offset+p.size*p.count ≤ cap)
    (hl : ∀ l ∈ ls, l.offset+8 ≤ cap) :
    ∀ q, fixed b ps ls q → region b 0 cap q := by
  rintro q (⟨p,m,i,_,h,e⟩ | ⟨l,m,i,_,h,e⟩)
  · dsimp only at h
    have := hp p m
    exact ⟨i,Nat.zero_le _,by omega,e⟩
  · dsimp only at h
    have := hl l m
    exact ⟨i,Nat.zero_le _,by omega,e⟩

theorem records (g : KindAddrsGood ks a ns) (t : TailSpec) (rs : List (RecordContent t))
    (sp : partsSound t.elemSize 0 t.parts = true)
    (sl : linksSound ks t.elemSize t.elemAlign t.parts t.links = true)
    (small : t.elemSize ≤ 65536) (sm : t.offset+t.elemSize*rs.length ≤ 2^64)
    (hy : ∀ r ∈ rs, LinkVals.InBounds ks ns t.links r.links) :
    Real (region b t.offset (t.elemSize*rs.length)) (fun V => ∀ i (hi : i < rs.length),
      let u := b + BitVec.ofNat 64 (t.offset+t.elemSize * i)
      Holds V u t.parts rs[i].parts ∧ LinksHold ks V a u t.links rs[i].links) := by
  refine arrayReal _ _ _ _ sm ?_
  intro i hi
  refine (fixedReal (b := b + BitVec.ofNat 64 (t.offset+t.elemSize * i))
    g sp sl (by omega) rs[i].parts rs[i].links (hy _ (List.getElem_mem hi))).mono ?_
  intro q h
  obtain ⟨j,_,hj,rfl⟩ := fixedSub (fun p m => (partsBounds sp p m).2)
    (fun l m => (linkBounds sl l m).1) q h
  exact ⟨_,Nat.le_add_right _ j,by omega,by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

theorem lenReal {k : NodeKind} (t : TailSpec) (n : Nat)
    (sound : tailLenSound k t = true)
    (fits : match t.len with | .any => True | .inField _ s _ => n < 2^(8*s))
    (sm : t.offset ≤ 2^64)
    (hp : ∀ p ∈ k.parts, p.offset+p.size*p.count ≤ t.offset)
    (hl : ∀ l ∈ k.links, l.offset+8 ≤ t.offset)
    (h : Real (fixed b k.parts k.links) P) :
    Real (region b 0 t.offset) (fun V => P V ∧ match t.len with
      | .any => True
      | .inField o s _ => n < 2^(8*s) ∧
        Versions.wordView V (b + BitVec.ofNat 64 o) s (BitVec.ofNat (s*8) n)) := by
  unfold tailLenSound at sound
  cases e : t.len <;> simp only [e] at sound fits ⊢
  case any => exact (h.mono (fixedSub hp hl)).imp fun _ v => ⟨v,trivial⟩
  case inField o s v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at sound
    have bd := sound.1.1.1.1.2
    refine h.join ((word (b := b) o s (BitVec.ofNat (s*8) n) (by omega)).imp
      (fun _ hv => ⟨fits,hv⟩)) ?_ (fixedSub hp hl) ?_
    · rintro q (⟨p,m,x⟩ | ⟨l,m,x⟩) y
      · exact separate (Nat.le_trans (hp p m) sm) (by omega) (sound.1.2 p m) q x y
      · exact separate (Nat.le_trans (hl l m) sm) (by omega) (sound.2 l m) q x y
    · rintro q ⟨i,_,hi,e⟩
      exact ⟨i,Nat.zero_le _,by omega,e⟩

theorem nodeReal (g : KindAddrsGood ks a ns) (k : NodeKind) (nd : NodeContent k)
    (s : nodeKindSound ks k = true) (wf : NodeContent.WellFormed ks ns k nd)
    (sm : k.nodeSize nd ≤ 2^64) :
    Real (region b 0 (k.nodeSize nd)) (fun V => NodeHolds ks V a k b nd) := by
  simp only [nodeKindSound, Bool.and_eq_true, decide_eq_true_eq] at s
  have small := s.1.1.1.1.1.2
  have f := fixedReal (b := b) g s.1.1.2 s.1.2 (by omega) nd.parts nd.links wf.1
  obtain ⟨hin,hfit⟩ := wf.2
  have st := s.2
  unfold NodeHolds
  unfold NodeKind.nodeSize NodeKind.totalSize at sm ⊢
  generalize nd.tail = rs at hin hfit sm ⊢
  revert hin hfit sm
  revert rs
  generalize ht : k.tail = u at st ⊢
  intro rs hin hfit sm
  cases u with
  | none =>
    simp only [TailHolds]
    exact (f.mono (fixedSub (fun p m => (partsBounds s.1.1.2 p m).2)
      (fun l m => (linkBounds s.1.2 l m).1))).imp fun _ h => ⟨h.1,h.2,trivial⟩
  | some t =>
    simp only [TailHolds, TailContent.InBounds, TailContent.Fits, TailContent.length,
      tailSound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at st hin hfit sm ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,smallE⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hp⟩,hl⟩,hLen⟩,sp⟩,_⟩,sl⟩ := st
    have len := lenReal t (List.length rs) hLen hfit (by omega) hp hl f
    have recs := records (b := b) g t rs sp sl smallE (by omega) hin
    refine Real.imp (Real.join (R := region b 0 _) len recs
      (separate (by omega) (by omega) (by simp [spanApart])) ?_ ?_) ?_
    · rintro q ⟨i,_,hi,e⟩
      exact ⟨i,Nat.zero_le _,by omega,e⟩
    · rintro q ⟨i,_,hi,e⟩
      exact ⟨i,Nat.zero_le _,by omega,e⟩
    · exact fun _ h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

abbrev Span := W × Nat
def spans (xs : List Span) : SetW := fun q => ∃ x ∈ xs, region x.1 0 x.2 q
def apart (x y : Span) := Versions.Apart x.1 x.2 y.1 y.2

theorem apartDis {x y : Span} (h : apart x y) (q : W)
    (hx : region x.1 0 x.2 q) (hy : region y.1 0 y.2 q) : False := by
  obtain ⟨i,_,hi,rfl⟩ := hx
  obtain ⟨j,_,hj,e⟩ := hy
  have hv := h j (by omega)
  rw [← e, cancelB, BitVec.toNat_ofNat] at hv
  have := Nat.mod_le i (2^64)
  omega

theorem merge {xs ys : List Span} (h : Real (spans xs) P) (k : Real (spans ys) Q)
    (dis : ∀ x ∈ xs, ∀ y ∈ ys, apart x y) :
    Real (spans (xs ++ ys)) (fun V => P V ∧ Q V) := by
  refine h.join k ?_ ?_ ?_
  · rintro q ⟨x,m,hx⟩ ⟨y,n,hy⟩
    exact apartDis (dis x m y n) q hx hy
  · rintro q ⟨x,m,hx⟩
    exact ⟨x,List.mem_append_left _ m,hx⟩
  · rintro q ⟨y,n,hy⟩
    exact ⟨y,List.mem_append_right _ n,hy⟩

theorem memKind {k : NodeKind} {bs : List W} {ds : List (NodeContent k)}
    (le : bs.length = ds.length) {p : W} (m : p ∈ bs) :
    ∃ d, (p,k.nodeSize d) ∈ kindSpans k bs ds := by
  induction bs generalizing ds with
  | nil => simp at m
  | cons x xs ih =>
    cases ds with
    | nil => simp at le
    | cons y ys =>
      rw [kindSpans]
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨y,List.mem_cons_self⟩
      obtain ⟨d,h⟩ := ih (ds := ys) (by simpa using le) m
      exact ⟨d,List.mem_cons_of_mem _ h⟩

theorem chainReal (g : KindAddrsGood ks a ns) (k : NodeKind) (s : nodeKindSound ks k = true)
    (bs : List W) (ds : List (NodeContent k))
    (hw : ∀ d ∈ ds, NodeContent.WellFormed ks ns k d)
    (le : bs.length = ds.length)
    (hg : ∀ i (hi : i < bs.length) (hj : i < ds.length),
      bs[i] ≠ 0 ∧ bs[i].toNat + k.nodeSize ds[i] ≤ 2^55 ∧ bs[i].toNat % k.align = 0)
    (ha : (kindSpans k bs ds).Pairwise apart) :
    Real (spans (kindSpans k bs ds)) (fun V => bs.Nodup ∧
      ∀ i (hi : i < bs.length) (hj : i < ds.length),
      bs[i] ≠ 0 ∧ bs[i].toNat + k.nodeSize ds[i] ≤ 2^55 ∧ bs[i].toNat % k.align = 0 ∧
      NodeHolds ks V a k bs[i] ds[i]) := by
  induction bs generalizing ds with
  | nil => exact pureReal fun _ => ⟨List.nodup_nil, fun i hi => by simp at hi⟩
  | cons p bs ih =>
    cases ds with
    | nil => simp at le
    | cons d ds =>
      simp only [List.length_cons, Nat.succ.injEq] at le
      rw [kindSpans, List.pairwise_cons] at ha
      rw [kindSpans]
      have good := hg 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at good
      have tail := ih ds (fun r m => hw r (List.mem_cons_of_mem _ m)) le
        (fun i hi hj => hg (i+1) (by simpa using hi) (by simpa using hj)) ha.2
      have pos (x : NodeContent k) : 0 < k.nodeSize x := by
        simp only [nodeKindSound, Bool.and_eq_true, decide_eq_true_eq] at s
        have := s.1.1.1.1.1.1
        unfold NodeKind.nodeSize NodeKind.totalSize
        split <;> omega
      have fresh : p ∉ bs := by
        intro m
        obtain ⟨x,mem⟩ := memKind le m
        have bad := ha.1 _ mem 0 (pos x)
        simp at bad
        exact (Nat.ne_of_gt (pos d)) bad
      have head := nodeReal (b := p) g k d s (hw d List.mem_cons_self) (by omega)
      have one : Real (spans [(p,k.nodeSize d)]) (fun V => NodeHolds ks V a k p d) :=
        head.mono fun _ h => ⟨_,List.mem_cons_self,h⟩
      refine (merge one tail (by simpa using ha.1)).imp ?_
      rintro V ⟨h,nd,rest⟩
      refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,?_⟩
      intro i hi hj
      cases i with
      | zero => exact ⟨good.1,good.2.1,good.2.2,h⟩
      | succ i => exact rest i (by simpa using hi) (by simpa using hj)

theorem kindsReal (g : KindAddrsGood ks a ns) (ls : List NodeKind) (bs : AddrTable ls)
    (ds : KindNodes ls) (s : ls.all (nodeKindSound ks) = true)
    (hw : KindNodes.WellFormed ks ns ls ds) (hg : KindAddrsGood ls bs ds)
    (ha : (allNodeSpans ls bs ds).Pairwise apart) :
    Real (spans (allNodeSpans ls bs ds)) (fun V => KindNodesHold ks V a ls bs ds) := by
  induction ls with
  | nil => exact pureReal fun _ => trivial
  | cons k ls ih =>
    rw [allNodeSpans,List.pairwise_append] at ha
    rw [KindNodes.WellFormed] at hw
    rw [KindAddrsGood] at hg
    rw [List.all_cons,Bool.and_eq_true] at s
    rw [allNodeSpans]
    refine (merge (chainReal g k s.1 _ _ hw.1 hg.1 hg.2.1 ha.1)
      (ih _ _ s.2 hw.2 hg.2.2 ha.2.1) ha.2.2).imp ?_
    rintro V ⟨⟨nd,h⟩,t⟩
    exact ⟨hg.1,nd,h,t⟩

theorem nodesReal {blocks : List Block} {D : ShapeDesc} {c : ShapeContents D}
    {ad : AddrTable D.kinds} (s : shapeSound blocks D = true)
    (hw : c.WellFormed) (hg : ValidAddrs D c ad) :
    Real (spans (allNodeSpans D.kinds ad c.nodes)) (fun V => NodesHold V D c ad) := by
  simp only [shapeSound,Bool.and_eq_true] at s
  have s := s.1
  exact kindsReal hg.good _ _ _ s.1.1.2 hw.2 hg.good
    (List.pairwise_iff_getElem.mpr fun i j hi hj lt => hg.apart i j hi hj (by omega))
end Build

/-- **POSSIBLE (node memory)**: for every description accepted by `shapeSound`, every
well-formed contents `c`, and all valid non-overlapping node addresses `addrs`, there is a
byte memory `V` in which every node stands as `c` says. -/
theorem possible_nodes (blocks : List Block) (D : ShapeDesc) (c : ShapeContents D)
    (addrs : AddrTable D.kinds)
    (hsound : shapeSound blocks D = true)
    (hwf : c.WellFormed)
    (haddrs : ValidAddrs D c addrs) :
    ∃ V : Bytes, NodesHold V D c addrs := by
  obtain ⟨V,h⟩ := Build.nodesReal hsound hwf haddrs
  exact ⟨V,h V (fun _ _ => rfl)⟩

namespace Build
abbrev Regs := Vector W 31
variable {blocks : List Block} {ks : List NodeKind} {ns : KindNodes ks} {a : AddrTable ks}
  {g : Regs} {sp : W} {V : Bytes} {fs : List FirstPtr}

theorem regGet {r : Nat} (hr : r < 31) (g : Regs) : Claim.reg 64 g r = g[r] := by
  simp [Claim.reg,hr]

theorem readEq {U : Bytes} {n : Nat} {p : W} (h : ∀ q, region p 0 n q → U q = V q) :
    number U p n = number V p n := by
  apply packEq
  intro i hi
  unfold number
  rw [Versions.pack_byte _ hi, Versions.pack_byte _ hi]
  simp only [h _ ⟨i,Nat.zero_le _,by omega,rfl⟩]

def usesReg (fs : List FirstPtr) (r : Nat) : Prop := ∃ f ∈ fs, f.place = .reg r
def agree (fs : List FirstPtr) (u g : Regs) := ∀ r, usesReg fs r → Claim.reg 64 u r = Claim.reg 64 g r
def stable (g : Regs) (sp : W) (V : Bytes) (fs : List FirstPtr) (u : Regs) (U : Bytes) :=
  ∀ f ∈ fs, ∀ p o, f.place = .stored p o → Place.eval u sp U p = Place.eval g sp V p
def slots (g : Regs) (sp : W) (V : Bytes) (fs : List FirstPtr) : SetW :=
  fun q => ∃ f ∈ fs, ∃ p o, f.place = .stored p o ∧ region (Place.eval g sp V p + BitVec.ofNat 64 o) 0 8 q

abbrev clear (x y : Span) := ∀ q, region x.1 0 x.2 q → region y.1 0 y.2 q → False
def slot (g : Regs) (sp : W) (V : Bytes) (p : Place) (o : Nat) : Span :=
  (Place.eval g sp V p + BitVec.ofNat 64 o,8)
structure Ready (g : Regs) (sp : W) (V : Bytes) (fs : List FirstPtr) (xs : List Span) : Prop where
  ok : ∀ f ∈ fs, ∀ p o, f.place = .stored p o →
    Place.eval g sp V p ≠ 0 ∧
    (∀ x ∈ xs, clear (slot g sp V p o) x) ∧
    (∀ l ∈ Place.loadSpans g sp V p, ∀ x ∈ xs, clear x l)
  diff : ∀ f ∈ fs, ∀ t ∈ fs, FirstPtr.apart f t = true →
    ∀ p o u n, f.place = .stored p o → t.place = .stored u n →
    clear (slot g sp V p o) (slot g sp V u n)
  reservedLoads : ∀ f ∈ fs, ∀ t ∈ fs, ∀ p o u n, f.place = .stored p o → t.place = .stored u n →
    ∀ l ∈ Place.loadSpans g sp V u, clear (slot g sp V p o) l

theorem related {α : Type} {xs : List α} {r : α → α → Bool} (h : pairwise r xs = true)
    {f t : α} (m : f ∈ xs) (n : t ∈ xs) : f = t ∨ r f t = true ∨ r t f = true := by
  induction xs with
  | nil => simp at m
  | cons x xs ih =>
    simp only [pairwise,Bool.and_eq_true,List.all_eq_true] at h
    rcases List.mem_cons.mp m with e|m1 <;> rcases List.mem_cons.mp n with d|n1
    · exact .inl (e.trans d.symm)
    · subst f; exact .inr (.inl (h.1 _ n1))
    · subst t; exact .inr (.inr (h.1 _ m1))
    · exact ih h.2 m1 n1

theorem evalSame (p : Place) {u : Regs} {U : Bytes}
    (rg : ∀ r, (Root.reg r).occursIn p.split.1 = true → Claim.reg 64 u r = Claim.reg 64 g r)
    (ld : ∀ l ∈ Place.loadSpans g sp V p, ∀ q, region l.1 0 l.2 q → U q = V q) :
    Place.eval u sp U p = Place.eval g sp V p := by
  induction p with
  | reg r => exact rg r (by simp [Place.split,Root.occursIn])
  | belowSP | start | thread => rfl
  | before p n ih | after p n ih => simp only [Place.eval,ih rg ld]
  | stored p o ih =>
    rw [Place.loadSpans] at ld
    have eq := ih (fun r h => rg r (by simp [Place.split,Root.occursIn,h]))
      (fun l m => ld l (List.mem_append_right _ m))
    simp only [Place.eval,eq]
    split
    · rfl
    next h =>
      apply readEq
      exact ld (_,8) (List.mem_append_left _ (by rw [ite_eq_right h]; exact List.mem_cons_self))
  | plus p q o z hp hq =>
    rw [Place.loadSpans] at ld
    have ep := hp (fun r h => rg r (by simp [Place.split,Root.occursIn,h]))
      (fun l m => ld l (List.mem_append_right _ (List.mem_append_left _ m)))
    have eq := hq (fun r h => rg r (by simp [Place.split,Root.occursIn,h]))
      (fun l m => ld l (List.mem_append_right _ (List.mem_append_right _ m)))
    simp only [Place.eval,ep,eq]
    by_cases h : Place.eval g sp V q = 0
    · simp only [ite_eq_left h]
    · have same : number U (Place.eval g sp V q + BitVec.ofNat 64 o) z = number V (Place.eval g sp V q + BitVec.ofNat 64 o) z :=
        readEq (ld (_,z) (List.mem_append_left _ (by rw [ite_eq_right h]; exact List.mem_cons_self)))
      rw [same]

theorem noReg {f t : FirstPtr} {r : Nat} {p : Place} {o : Nat}
    (e : f.place = .reg r) (d : t.place = .stored p o)
    (h : (Root.reg r).occursIn p.split.1 = true)
    (rel : f = t ∨ FirstPtr.apart f t = true ∨ FirstPtr.apart t f = true) : False := by
  rcases rel with rfl|a|a
  · simp [e] at d
  · simp [FirstPtr.apart,e,d,Place.split,Root.occursIn,h] at a
  · simp [FirstPtr.apart,e,d,Place.split,Root.occursIn,h] at a

theorem frameRegs (g z : Regs) (fs : List FirstPtr) :
    ∃ u, agree fs u z ∧ ∀ r, ¬usesReg fs r → Claim.reg 64 u r = Claim.reg 64 g r := by
  classical
  refine ⟨Vector.ofFn (fun i => if usesReg fs i.val then z[i] else g[i]),?_,?_⟩
  · intro r h
    simp [Claim.reg]
    split <;> first | rfl | simp [h]
  · intro r h
    simp [Claim.reg]
    split <;> first | rfl | simp [h]

theorem regNext {f : FirstPtr} {r : Nat} (e : f.place = .reg r) (hr : r < 8)
    (h : ∀ t ∈ fs, FirstPtr.apart f t = true) (z : Regs) (w : W) :
    ∃ u, Claim.reg 64 u r = w ∧ agree fs u z := by
  have lt : r < 31 := by omega
  refine ⟨z.set r w lt, by simp [regGet lt],?_⟩
  rintro j ⟨t,m,d⟩
  have ne : j ≠ r := by
    rintro rfl
    have := h t m
    simp [FirstPtr.apart,e,d,Place.split,Root.occursIn] at this
  by_cases hj : j < 31
  · simp [regGet hj,Ne.symm ne]
  · simp [Claim.reg,hj]

variable {xs : List Span}
theorem firstReal (hg : KindAddrsGood ks a ns) (ready : Ready g sp V fs xs)
    (s : fs.all (firstPtrSound blocks ks) = true)
    (pw : pairwise FirstPtr.apart fs = true) (v : FirstVals fs)
    (hw : FirstVals.InBounds ks ns fs v) :
    ∃ z, Real (slots g sp V fs) (fun U => ∀ u, agree fs u z → stable g sp V fs u U →
      FirstPtrsHold ks u sp U a fs v) := by
  induction fs with
  | nil => exact ⟨g,pureReal fun _ _ _ _ => trivial⟩
  | cons f fs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at s
    simp only [pairwise,Bool.and_eq_true,List.all_eq_true] at pw
    rw [FirstVals.InBounds] at hw
    have sub {t} (m : t ∈ fs) := List.mem_cons_of_mem f m
    have rt : Ready g sp V fs xs :=
      ⟨fun t m => ready.ok t (sub m), fun t m r n => ready.diff t (sub m) r (sub n),
        fun t m r n => ready.reservedLoads t (sub m) r (sub n)⟩
    obtain ⟨z,k⟩ := ih rt s.2 pw.2 v.2 hw.2
    obtain ⟨w,ew⟩ := encoded hg _ f.anchor _ v.1 hw.1
    have tail : ∀ q, slots g sp V fs q → slots g sp V (f::fs) q := by
      rintro q ⟨t,m,d⟩
      exact ⟨t,sub m,d⟩
    have sf := s.1
    simp only [firstPtrSound,Bool.and_eq_true] at sf
    have place := sf.1.2
    cases e : f.place <;> simp only [e,decide_eq_true_eq,Bool.false_eq_true] at place
    case reg r =>
      obtain ⟨y,ey,ay⟩ := regNext e place pw.1 z w
      refine ⟨y,(k.mono tail).imp ?_⟩
      intro U h u au st
      rw [FirstPtrsHold]
      refine ⟨⟨w,ew,?_⟩, h u ?_ (fun t m => st t (sub m))⟩
      · simp only [e]
        exact (au r ⟨f,List.mem_cons_self,e⟩).trans ey
      · rintro j ⟨t,m,d⟩
        exact (au j ⟨t,sub m,d⟩).trans (ay j ⟨t,m,d⟩)
    case stored p o =>
      have hd := word (b := (slot g sp V p o).1) 0 8 w (by decide)
      refine ⟨z,(hd.join (R := slots g sp V (f::fs)) k ?_ ?_ tail).imp ?_⟩
      · rintro q h ⟨t,m,r,n,d,l⟩
        exact ready.diff f List.mem_cons_self t (sub m) (pw.1 t m) _ _ _ _ e d q h l
      · exact fun _ h => ⟨f,List.mem_cons_self,p,o,e,h⟩
      · rintro U ⟨view,h⟩ u au st
        rw [FirstPtrsHold]
        refine ⟨⟨w,ew,?_⟩,h u ?_ (fun t m => st t (sub m))⟩
        · simp only [e,st f List.mem_cons_self p o e]
          exact ⟨(ready.ok f List.mem_cons_self p o e).1,by simpa [slot] using view⟩
        · rintro j ⟨t,m,d⟩
          exact au j ⟨t,sub m,d⟩
    all_goals contradiction

theorem realize {D : ShapeDesc} {c : ShapeContents D} {ad : AddrTable D.kinds}
    (s : shapeSound blocks D = true) (hw : c.WellFormed) (hg : ValidAddrs D c ad)
    (env : Ready g sp V D.firsts (allNodeSpans D.kinds ad c.nodes)) :
    ∃ u U, ShapeHolds u sp U D c ad := by
  classical
  have nd := nodesReal s hw hg
  simp only [shapeSound,Bool.and_eq_true] at s
  have s := s.1
  obtain ⟨z,k⟩ := firstReal hg.good env s.1.2 s.2 _ hw.1
  obtain ⟨u,au,fr⟩ := frameRegs g z D.firsts
  let S := slots g sp V D.firsts
  let T := spans (allNodeSpans D.kinds ad c.nodes)
  have dis : ∀ q, S q → T q → False := by
    rintro q ⟨f,m,p,o,e,h⟩ ⟨x,n,d⟩
    exact (env.ok f m p o e).2.1 x n q h d
  obtain ⟨Y,h⟩ := k.join (R := fun q => S q ∨ T q) nd dis (fun _ => Or.inl) (fun _ => Or.inr)
  let U : Bytes := fun q => if S q ∨ T q then Y q else V q
  obtain ⟨first,nodes⟩ := h U (fun q m => by simp [U,m])
  refine ⟨u,U,nodes,first u au ?_⟩
  intro f m p o e
  apply evalSame
  · intro r hr
    apply fr
    rintro ⟨t,n,d⟩
    exact noReg d e hr (related s.2 n m)
  · intro l ml q hq
    have outside : ¬ (S q ∨ T q) := by
      rintro (⟨t,n,r,j,d,k⟩|⟨x,n,k⟩)
      · exact env.reservedLoads t n f m _ _ _ _ d e l ml q k hq
      · exact (env.ok f m p o e).2.2 l ml x n q k hq
    exact ite_eq_right outside

theorem shiftBound (p : Place) :
    -(p.localShift : Int) ≤ p.split.2 ∧ p.split.2 ≤ p.localShift ∧ p.localShift ≤ p.maxShift := by
  induction p <;> simp only [Place.split,Place.localShift,Place.maxShift] <;> omega

abbrev Bounded (o : Int) := -65536 ≤ o ∧ o ≤ 131072
abbrev Key := Root × Int
def key (p : Place) (o : Nat) : Key := (p.split.1,p.split.2 + o)
def cell (b : W) (o : Int) : Span := (b + BitVec.ofInt 64 o,8)

theorem storeInfo {f : FirstPtr} {p : Place} {o : Nat} (s : firstPtrSound blocks ks f = true)
    (e : f.place = .stored p o) :
    (p.stored o).sound blocks false = true ∧ p.split.1.validReg = true ∧
    p.maxShift ≤ 65536 ∧ o ≤ 65536 ∧ Bounded (key p o).2 := by
  simp only [firstPtrSound,e,Place.split,Root.validReg,Bool.and_eq_true,decide_eq_true_eq] at s
  have h := shiftBound p
  exact ⟨s.1.2.1.1.1,s.1.1.2,s.1.2.1.2,s.1.2.2,by unfold Bounded key; dsimp; omega⟩

theorem clearCell {x y : Int} (b : W) (bx : Bounded x) (by' : Bounded y)
    (sep : intSpanApart x 8 y 8 = true) : clear (cell b x) (cell b y) := by
  unfold Bounded at bx by'
  simp only [intSpanApart,Bool.or_eq_true,decide_eq_true_eq] at sep
  rintro q ⟨i,_,hi,e⟩ ⟨j,_,hj,d⟩
  simp only [cell] at hi hj e d
  have eq := e.symm.trans d
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_natCast,
    ← BitVec.ofInt_add,← BitVec.ofInt_add] at eq
  have t := congrArg (fun z : W => (z-b).toNat) eq
  simp only [cancelB,BitVec.toNat_ofInt] at t
  omega

theorem slotEq {p : Place} {b : W} (o : Nat)
    (e : Place.eval g sp V p = b + BitVec.ofInt 64 p.split.2) :
    slot g sp V p o = cell b (key p o).2 := by
  simp [slot,cell,key,e,BitVec.ofInt_add,BitVec.add_assoc]

theorem sepSlots {f t : FirstPtr} {p u : Place} {o n : Nat}
    (h : FirstPtr.apart f t = true) (e : f.place = .stored p o) (d : t.place = .stored u n)
    (eq : p.split.1 = u.split.1) : intSpanApart (key p o).2 8 (key u n).2 8 = true := by
  simp only [FirstPtr.apart,Bool.and_eq_true] at h
  have z := h.1.1.2
  simpa [FirstPtr.slot?,e,d,Place.loads,eq,key] using
    (show ((key p o).1 != (key u n).1 || intSpanApart (key p o).2 8 (key u n).2 8) = true from
      (by simp only [FirstPtr.slot?,e,d,Place.loads,List.all_cons,Bool.and_eq_true] at z; exact z.1))

theorem caller {D : ShapeDesc} {c : ShapeContents D} {ad : AddrTable D.kinds}
    (s : shapeSound blocks D = true) (env : ValidFirstEnv D c ad g sp V) :
    Ready g sp V D.firsts (allNodeSpans D.kinds ad c.nodes) := by
  simp only [shapeSound,Bool.and_eq_true,List.all_eq_true] at s
  have s := s.1
  constructor
  · intro f m p o e
    have h := env.storedOk f m p o e
    exact ⟨h.1,fun x n => apartDis (h.2.2.2.1 x n),fun l n x r => apartDis (h.2.2.2.2 l n x r)⟩
  · intro f m t r h p o u n e d
    by_cases eq : p.split.1 = u.split.1
    · rw [slotEq o (env.storedOk f m p o e).2.1,slotEq n (env.storedOk t r u n d).2.1,eq]
      exact clearCell _ (storeInfo (s.1.2 f m) e).2.2.2.2
        (storeInfo (s.1.2 t r) d).2.2.2.2 (sepSlots h e d eq)
    · exact apartDis (env.distinctRootsApart f m t r _ _ _ _ e d eq)
  · intro f m t r p o u n e d l a
    exact apartDis (env.slotVsLoads f m t r _ _ _ _ e d l a)

/- Assign one high address for each root in the list of caller blocks. -/
def roots (bs : List Block) := bs.map (fun b => b.place.split.1)
def addr (bs : List Block) (r : Root) : W :=
  BitVec.ofInt 64 ((2^56 : Int) + 1048576 * (roots bs).idxOf r)
def loc (bs : List Block) (k : Key) := cell (addr bs k.1) k.2
def legal (bs : List Block) (k : Key) := k.1 ∈ roots bs ∧ Bounded k.2

theorem rootMem {p : Place} {o : Nat} (h : pointerIn blocks false p o = true) :
    p.split.1 ∈ roots blocks := by
  simp only [pointerIn,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨c,m,d,_⟩ := h.1
  exact List.mem_map.mpr ⟨c,m,by rw [d.1.1]⟩

theorem loadLegal (p : Place) (s : p.sound blocks false = true) (b : p.maxShift ≤ 65536) :
    ∀ l ∈ p.loads, legal blocks l := by
  induction p <;> simp only [Place.loads,Place.sound,Place.maxShift,Bool.and_eq_true] at *
  case reg | belowSP | start | thread => simp
  case before ih | after ih => exact ih s.2 (by omega)
  case stored p o ih =>
    intro l m
    rcases List.mem_cons.mp m with rfl|m
    · have := shiftBound p
      exact ⟨rootMem s.2,by unfold Bounded; dsimp; omega⟩
    · exact ih s.1.2 (by omega) _ m
  case plus hp hq =>
    obtain ⟨⟨⟨⟨⟨⟨⟨_,sp⟩,sq⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := s
    intro l m
    rcases List.mem_append.mp m with m | m
    · exact hp sp (by omega) l m
    · exact hq sq (by omega) l m

theorem addrNat (len : blocks.length ≤ 8) (r : Root) (o : Int) (bd : Bounded o) :
    ((addr blocks r + BitVec.ofInt 64 o).toNat : Int) =
      (2^56 : Int) + 1048576 * (roots blocks).idxOf r + o := by
  have h : (roots blocks).idxOf r ≤ 8 :=
    Nat.le_trans List.idxOf_le_length (by simpa [roots] using len)
  unfold addr
  rw [← BitVec.ofInt_add, BitVec.toNat_ofInt]
  unfold Bounded at bd
  omega

theorem addrHigh (len : blocks.length ≤ 8) {k : Key} (bd : Bounded k.2)
    {q : W} (m : region (loc blocks k).1 0 8 q) : 2^55 < q.toNat := by
  obtain ⟨i,_,hi,rfl⟩ := m
  simp only [loc,cell]
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  have a := addrNat len k.1 k.2 bd
  have : (roots blocks).idxOf k.1 ≤ 8 :=
    Nat.le_trans List.idxOf_le_length (by simpa [roots] using len)
  unfold Bounded at bd
  omega

theorem locClear (len : blocks.length ≤ 8) {x y : Key}
    (hx : legal blocks x) (hy : legal blocks y)
    (sep : x.1 ≠ y.1 ∨ intSpanApart x.2 8 y.2 8 = true) :
    clear (loc blocks x) (loc blocks y) := by
  by_cases eq : x.1 = y.1
  · unfold loc
    rw [eq]
    exact clearCell _ hx.2 hy.2 (sep.resolve_left (fun h => h eq))
  have ne : (roots blocks).idxOf x.1 ≠ (roots blocks).idxOf y.1 := by
    intro e
    apply eq
    exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx.1)).symm.trans
      (by simpa only [e] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy.1))
  have l := List.idxOf_lt_length_iff.mpr hx.1
  have r := List.idxOf_lt_length_iff.mpr hy.1
  have a := addrNat len x.1 x.2 hx.2
  have b := addrNat len y.1 y.2 hy.2
  have size : (roots blocks).length ≤ 8 := by simpa [roots] using len
  obtain ⟨_,bx⟩ := hx
  obtain ⟨_,by'⟩ := hy
  unfold Bounded at bx by'
  rintro q ⟨i,_,hi,e⟩ ⟨j,_,hj,d⟩
  have w := congrArg BitVec.toNat (e.symm.trans d)
  simp only [loc,cell] at w hi hj
  rw [BitVec.toNat_add,BitVec.toNat_add (addr blocks y.1 + BitVec.ofInt 64 y.2),BitVec.toNat_ofNat,BitVec.toNat_ofNat] at w
  omega

def depth : Root → Nat
  | .stored r _ => depth r + 1
  | .moved r _ q _ _ => max (depth r) (depth q) + 1
  | _ => 0

theorem shallower (p : Place) : ∀ l ∈ p.loads, depth l.1 < depth p.split.1 := by
  induction p <;> simp only [Place.loads,Place.split,depth,List.forall_mem_cons]
  case reg | belowSP | start | thread => simp
  case before ih | after ih => exact ih
  case stored ih => exact ⟨Nat.lt_succ_self _,fun l m => Nat.lt_succ_of_lt (ih l m)⟩
  case plus hp hq =>
    intro l m
    rcases List.mem_append.mp m with m | m
    · have := hp l m; omega
    · have := hq l m; omega

theorem onePlace (p : Place) (v : p.split.1.validReg = true) {x y : Key} (m : x ∈ p.loads) (n : y ∈ p.loads)
    (eq : x.1 = y.1) : x = y := by
  induction p <;> simp only [Place.loads,List.mem_cons] at m n
  case reg | belowSP | start | thread => simp at m
  case before ih | after ih => exact ih v m n
  case plus => exact absurd v Bool.false_ne_true
  case stored p o ih =>
    rcases m with rfl | m <;> rcases n with rfl | n
    · rfl
    · have := shallower p _ n
      rw [← eq] at this
      exact absurd this (Nat.lt_irrefl _)
    · have := shallower p _ m
      rw [eq] at this
      exact absurd this (Nat.lt_irrefl _)
    · exact ih v m n

def request (fs : List FirstPtr) (x : Key) :=
  ∃ f ∈ fs, ∃ p o, f.place = .stored p o ∧ x ∈ p.loads

theorem crossLoads {f t : FirstPtr} {x y : Key} (rel : FirstPtr.apart f t = true)
    (m : x ∈ f.place.loads) (n : y ∈ t.place.loads) (eq : x.1 = y.1) :
    x = y ∨ intSpanApart x.2 8 y.2 8 = true := by
  simp only [FirstPtr.apart,Bool.and_eq_true,List.all_eq_true] at rel
  have h := rel.2 x m y n
  simp [eq] at h
  exact h.imp (fun z => Prod.ext eq z) id

theorem requestClear (len : blocks.length ≤ 8)
    (s : ∀ f ∈ fs, firstPtrSound blocks ks f = true) (pw : pairwise FirstPtr.apart fs = true)
    {x y : Key} (m : request fs x) (n : request fs y) (ne : x ≠ y) :
    clear (loc blocks x) (loc blocks y) := by
  obtain ⟨f,m,p,o,e,l⟩ := m
  obtain ⟨t,n,u,j,d,r⟩ := n
  have hx := storeInfo (s f m) e
  have hy := storeInfo (s t n) d
  have a := hx.1
  have b := hy.1
  simp only [Place.sound,Bool.and_eq_true] at a b
  apply locClear len (loadLegal p a.1.2 hx.2.2.1 x l) (loadLegal u b.1.2 hy.2.2.1 y r)
  by_cases eq : x.1 = y.1
  · right
    have l' : x ∈ f.place.loads := by rw [e,Place.loads]; exact List.mem_cons_of_mem _ l
    have r' : y ∈ t.place.loads := by rw [d,Place.loads]; exact List.mem_cons_of_mem _ r
    rcases related pw m n with rfl|h|h
    · exact False.elim (ne (onePlace _ (by rw [e]; exact hx.2.1) l' r' eq))
    · exact (crossLoads h l' r' eq).resolve_left ne
    · have rev := (crossLoads h r' l' eq.symm).resolve_left (Ne.symm ne)
      simpa only [intSpanApart,Bool.or_comm] using rev
  · exact .inl eq

def points (blocks : List Block) (fs : List FirstPtr) (V : Bytes) :=
  ∀ k, request fs k → Versions.wordView V (loc blocks k).1 8 (addr blocks (.stored k.1 k.2))

theorem pointerMem (len : blocks.length ≤ 8)
    (s : ∀ f ∈ fs, firstPtrSound blocks ks f = true) (pw : pairwise FirstPtr.apart fs = true) :
    ∃ V, points blocks fs V := by
  classical
  let hit (q : W) (k : Key) := request fs k ∧ region (loc blocks k).1 0 8 q
  refine ⟨fun q => if h : ∃ k, hit q k then
      let k := Classical.choose h
      some ((addr blocks (.stored k.1 k.2)).extractLsb' (8 * (q - (loc blocks k).1).toNat) 8)
    else none,?_⟩
  intro k h i hi
  let q := (loc blocks k).1 + BitVec.ofNat 64 i
  have m : hit q k := ⟨h,i,Nat.zero_le _,by omega,rfl⟩
  have ex : ∃ l, hit q l := ⟨k,m⟩
  have a := Classical.choose_spec ex
  have e : Classical.choose ex = k := by
    apply Classical.byContradiction
    intro ne
    exact requestClear len s pw a.1 h ne q a.2 m.2
  dsimp only
  rw [dite_eq_left ex]
  simp only [e,cancelB,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega)]

def regsFor (bs : List Block) : Regs := Vector.ofFn fun i => addr bs (.reg i.val)
abbrev evalAt (bs : List Block) (V : Bytes) := Place.eval (regsFor bs) (addr bs .sp) V
abbrev loadsAt (bs : List Block) (V : Bytes) := Place.loadSpans (regsFor bs) (addr bs .sp) V

theorem nonzeroAt (len : blocks.length ≤ 8) {p : Place} (bd : p.maxShift ≤ 65536)
    (e : evalAt blocks V p = addr blocks p.split.1 + BitVec.ofInt 64 p.split.2) :
    evalAt blocks V p ≠ 0 := by
  have := shiftBound p
  have h := addrNat len p.split.1 p.split.2 (by unfold Bounded; omega)
  intro z
  rw [← e,z] at h
  change (0:Int) = _ at h
  omega

theorem evalHigh (len : blocks.length ≤ 8) (pt : points blocks fs V) (p : Place)
    (reg : p.split.1.validReg = true) (bd : p.maxShift ≤ 65536)
    (req : ∀ k ∈ p.loads, request fs k) :
    evalAt blocks V p = addr blocks p.split.1 + BitVec.ofInt 64 p.split.2 ∧
    evalAt blocks V p ≠ 0 ∧
    ∀ l ∈ loadsAt blocks V p, ∃ k ∈ p.loads, l = loc blocks k := by
  induction p with
  | reg r =>
    simp only [Place.split,Root.validReg,decide_eq_true_eq] at reg
    have high := addrNat len (.reg r) 0 (by decide)
    simp at high
    have nz : addr blocks (.reg r) ≠ 0#64 := by intro e; rw [e] at high; simp at high; omega
    simp [evalAt,loadsAt,Place.eval,Place.split,Place.loadSpans,regGet (show r < 31 by omega),regsFor,nz]
  | start | thread => exact absurd reg Bool.false_ne_true
  | belowSP n =>
    have eq : evalAt blocks V (.belowSP n) = addr blocks .sp + BitVec.ofInt 64 (-(n:Int)) := by
      simp [evalAt,Place.eval,BitVec.sub_eq_add_neg,BitVec.ofInt_neg]
    exact ⟨eq,nonzeroAt len bd eq,by simp [loadsAt,Place.loadSpans]⟩
  | stored p o ih =>
    have bb := bd
    simp only [Place.maxShift] at bd
    simp only [Place.split,Root.validReg] at reg
    rw [Place.loads] at req
    obtain ⟨e,nz,ls⟩ := ih reg (by omega) (fun k m => req k (List.mem_cons_of_mem _ m))
    have rd := readWord (pt (key p o) (req _ List.mem_cons_self))
    have eq : evalAt blocks V (.stored p o) = addr blocks (.stored p.split.1 (p.split.2+o)) := by
      unfold evalAt at e nz ⊢
      rw [Place.eval,ite_eq_right nz,e]
      simpa only [key,loc,cell,BitVec.ofInt_add,BitVec.ofInt_natCast,BitVec.add_assoc] using rd
    refine ⟨by simp [eq,Place.split],nonzeroAt len bb (by simp [eq,Place.split]),?_⟩
    intro l m
    simp only [loadsAt,Place.loadSpans,ite_eq_right nz,List.singleton_append,List.mem_cons] at m
    rw [Place.loads]
    rcases m with rfl|m
    · exact ⟨_,List.mem_cons_self,slotEq o e⟩
    · obtain ⟨k,a,b⟩ := ls l m
      exact ⟨k,List.mem_cons_of_mem _ a,b⟩
  | plus => exact absurd reg Bool.false_ne_true
  | before p n ih | after p n ih =>
    all_goals
      have bb := bd
      simp only [Place.maxShift] at bd
      obtain ⟨e,nz,ls⟩ := ih reg (by omega) req
      refine ⟨?_,nonzeroAt len bb ?_,ls⟩
    all_goals
      unfold evalAt at e nz ⊢
      rw [Place.eval,ite_eq_right nz,e]
      simp only [Place.split,BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,
        BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.add_assoc]

theorem lowKind (k : NodeKind) (bs : List W) (ds : List (NodeContent k))
    (h : ∀ i (hi : i < bs.length) (hj : i < ds.length), bs[i].toNat + k.nodeSize ds[i] ≤ 2^55) :
    ∀ x ∈ kindSpans k bs ds, x.1.toNat+x.2 ≤ 2^55 := by
  induction bs generalizing ds with
  | nil => simp [kindSpans]
  | cons p ps ih =>
    cases ds with
    | nil => simp [kindSpans]
    | cons d ds =>
      rw [kindSpans,List.forall_mem_cons]
      exact ⟨h 0 (by simp) (by simp), ih ds fun i hi hj => h (i+1) (by simpa) (by simpa)⟩

theorem lowNodes (h : KindAddrsGood ks a ns) :
    ∀ x ∈ allNodeSpans ks a ns, ∀ q, region x.1 0 x.2 q → q.toNat < 2^55 := by
  suffices ∀ x ∈ allNodeSpans ks a ns, x.1.toNat+x.2 ≤ 2^55 by
    rintro x m q ⟨i,_,hi,rfl⟩
    have := this x m
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  induction ks with
  | nil => simp [allNodeSpans]
  | cons k ks ih =>
    rw [KindAddrsGood] at h
    rw [allNodeSpans,List.forall_mem_append]
    exact ⟨lowKind k _ _ (fun i hi hj => (h.2.1 i hi hj).2.1),ih h.2.2⟩

theorem slotLoad {f t : FirstPtr} {p u : Place} {o n : Nat} {y : Key}
    (pw : pairwise FirstPtr.apart fs = true)
    (m : f ∈ fs) (r : t ∈ fs) (e : f.place = .stored p o) (d : t.place = .stored u n)
    (l : y ∈ u.loads) :
    (key p o).1 ≠ y.1 ∨ intSpanApart (key p o).2 8 y.2 8 = true := by
  have l' : y ∈ t.place.loads := by rw [d,Place.loads]; exact List.mem_cons_of_mem _ l
  have aux : ((key p o).1 != y.1 || intSpanApart (key p o).2 8 y.2 8) = true := by
    rcases related pw m r with eq|h|h
    · rw [← eq,e] at d
      cases d
      have z := shallower p y l
      have ne : (key p o).1 ≠ y.1 := fun a => Nat.ne_of_lt z (congrArg depth a.symm)
      simp [ne]
    · simp only [FirstPtr.apart,Bool.and_eq_true] at h
      have z := h.1.1.2
      simp only [FirstPtr.slot?,e,List.all_eq_true] at z
      exact z y l'
    · simp only [FirstPtr.apart,Bool.and_eq_true] at h
      have z := h.1.2
      simp only [FirstPtr.slot?,e,List.all_eq_true] at z
      exact z y l'
  simpa using aux

theorem synthetic (len : blocks.length ≤ 8) (pt : points blocks fs V)
    (s : ∀ f ∈ fs, firstPtrSound blocks ks f = true) (pw : pairwise FirstPtr.apart fs = true)
    (hg : KindAddrsGood ks a ns) :
    Ready (regsFor blocks) (addr blocks .sp) V fs (allNodeSpans ks a ns) := by
  have info (f : FirstPtr) (m : f ∈ fs) (p : Place) (o : Nat) (e : f.place = .stored p o) :
      evalAt blocks V p ≠ 0 ∧
      slot (regsFor blocks) (addr blocks .sp) V p o = loc blocks (key p o) ∧
      legal blocks (key p o) ∧
      ∀ l ∈ loadsAt blocks V p, ∃ k ∈ p.loads, legal blocks k ∧ l = loc blocks k := by
    obtain ⟨snd,rg,bd,_,bo⟩ := storeInfo (s f m) e
    simp only [Place.sound,Bool.and_eq_true] at snd
    obtain ⟨eq,nz,ld⟩ := evalHigh len pt p rg bd (fun k n => ⟨f,m,p,o,e,n⟩)
    refine ⟨nz,slotEq o eq,⟨rootMem snd.2,bo⟩,?_⟩
    intro l ml
    obtain ⟨k,n,h⟩ := ld l ml
    exact ⟨k,n,loadLegal p snd.1.2 bd k n,h⟩
  constructor
  · intro f m p o e
    obtain ⟨nz,eq,b,ld⟩ := info f m p o e
    rw [eq]
    refine ⟨nz,?_,?_⟩
    · intro x n q h y
      exact Nat.lt_asymm (lowNodes hg x n q y) (addrHigh len b.2 h)
    · intro l ml x n
      obtain ⟨k,_,bl,rfl⟩ := ld l ml
      exact fun q y h => Nat.lt_asymm (lowNodes hg x n q y) (addrHigh len bl.2 h)
  · intro f m t r h p o u n e d
    obtain ⟨_,ex,bx,_⟩ := info f m p o e
    obtain ⟨_,ey,by',_⟩ := info t r u n d
    rw [ex,ey]
    apply locClear len bx by'
    by_cases eq : p.split.1 = u.split.1
    · exact .inr (sepSlots h e d eq)
    · exact .inl eq
  · intro f m t r p o u n e d l ml
    obtain ⟨_,ex,bx,_⟩ := info f m p o e
    obtain ⟨k,a,b,rfl⟩ := (info t r u n d).2.2.2 l ml
    rw [ex]
    exact locClear len bx b (slotLoad pw m r e d a)
end Build

/-- **POSSIBLE (whole language, unconditional on `blocks` environment)**: for every
description accepted by `shapeSound`, every well-formed contents `c`, and all valid
non-overlapping node addresses `addrs`, there exist registers `g`, stack pointer `sp`, and
byte memory `V` fitting every node AND every first pointer (both `.reg` and `.stored`). -/
theorem possible_all (blocks : List Block) (D : ShapeDesc) (c : ShapeContents D)
    (addrs : AddrTable D.kinds)
    (hsound : shapeSound blocks D = true)
    (hwf : c.WellFormed)
    (haddrs : ValidAddrs D c addrs) :
    ∃ (g : Vector (BitVec 64) 31) (sp : BitVec 64) (V : Bytes),
      ShapeHolds g sp V D c addrs := by
  have s := hsound
  simp only [shapeSound,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at s
  have s := s.1
  obtain ⟨V,pt⟩ := Build.pointerMem s.1.1.1 s.1.2 s.2
  obtain ⟨g,U,h⟩ := Build.realize hsound hwf haddrs
    (Build.synthetic s.1.1.1 pt s.1.2 s.2 haddrs.good)
  exact ⟨g,_,U,h⟩

/-- **POSSIBLE (caller-chosen `blocks` environment below `2^55`)**: for every description
accepted by `shapeSound`, every well-formed contents `c`, all valid non-overlapping node
addresses `addrs`, and any caller environment `(g0, sp, V0)` placing `.stored` first-pointer
structs away from nodes and (for distinct roots) from each other, there exist registers `g`
and byte memory `V` that fit every node and every first pointer. -/
theorem possible_in_env (blocks : List Block) (D : ShapeDesc) (c : ShapeContents D)
    (addrs : AddrTable D.kinds) (g0 : Vector (BitVec 64) 31) (sp : BitVec 64) (V0 : Bytes)
    (hsound : shapeSound blocks D = true)
    (hwf : c.WellFormed)
    (haddrs : ValidAddrs D c addrs)
    (henv : ValidFirstEnv D c addrs g0 sp V0) :
    ∃ (g : Vector (BitVec 64) 31) (V : Bytes), ShapeHolds g sp V D c addrs := by
  exact Build.realize hsound hwf haddrs (Build.caller hsound henv)

/-! ### 6.4 Uniqueness of addresses for reachable shapes -/

namespace Uniqueness
open Build (W)
variable {ks ls : List NodeKind} {a b : AddrTable ks} {ns : KindNodes ks} {V : Bytes}
  {j i r n o bits : Nat}

def Good (ks : List NodeKind) (a : AddrTable ks) :=
  ∀ j i k x, ks[j]? = some k → AddrTable.lookup ks a j i = some x →
    x ≠ 0 ∧ x.toNat + k.size ≤ 2^55 ∧ x.toNat % k.align = 0

theorem good {u : AddrTable ls} (h : KindNodesHold ls V u ks a ns) : Good ks a := by
  intro j i k x ht hx
  induction ks generalizing j with
  | nil => simp at ht
  | cons t ks ih =>
    rw [KindNodesHold] at h
    cases j with
    | succ j =>
      rw [List.getElem?_cons_succ] at ht
      exact ih h.2.2.2 j ht hx
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ht
      subst k
      rw [AddrTable.lookup] at hx
      by_cases hi : i < a.1.length
      · rw [List.getElem?_eq_getElem hi,Option.some.injEq] at hx
        subst x
        have hn : i < ns.1.length := by rwa [← h.1]
        obtain ⟨nz,sm,al,_⟩ := h.2.2.1 i hi hn
        refine ⟨nz,?_,al⟩
        unfold NodeKind.nodeSize NodeKind.totalSize at sm
        split at sm <;> omega
      · rw [List.getElem?_eq_none (by omega)] at hx
        contradiction

theorem sameLink (ha : Good ks a) (hb : Good ks b)
    (snd : linkTargetSound ks j o bits = true) {v : LinkVal bits} (to : v.to = some i)
    {w : W} (e : v.encode? ks a j o bits = some w) (d : v.encode? ks b j o bits = some w) :
    AddrTable.lookup ks a j i = AddrTable.lookup ks b j i := by
  simp only [LinkVal.encode?,to] at e d
  cases x : AddrTable.lookup ks a j i with
  | none => simp [x] at e
  | some p =>
    cases y : AddrTable.lookup ks b j i with
    | none => simp [y] at d
    | some q =>
      simp only [x,y,Option.map_some,Option.some.injEq] at e d
      unfold linkTargetSound at snd
      cases t : ks[j]? with
      | none => simp [t] at snd
      | some k =>
        simp only [t,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at snd
        obtain ⟨⟨⟨⟨al,fit⟩,anc⟩,bt⟩,free⟩ := snd
        have hp := (encodeLink_decode (base := some p) (tag := v.tag) al fit anc bt free
          (by intro z hz; cases hz; exact ha _ _ _ _ t x)).2.1
        have hq := (encodeLink_decode (base := some q) (tag := v.tag) al fit anc bt free
          (by intro z hz; cases hz; exact hb _ _ _ _ t y)).2.1
        rw [e] at hp
        rw [d] at hq
        apply congrArg some
        simpa only [BitVec.add_sub_cancel] using
          congrArg (fun z : W => z - BitVec.ofNat 64 o) (hp.symm.trans hq)

theorem first {blocks : List Block} {fs : List FirstPtr} {vs : FirstVals fs} {s : State}
    (ha : Good ks a) (hb : Good ks b) (sound : fs.all (firstPtrSound blocks ks) = true)
    (x : FirstPtrsAt ks s a fs vs) (y : FirstPtrsAt ks s b fs vs)
    (target : FirstVals.Targets fs vs j i) :
    AddrTable.lookup ks a j i = AddrTable.lookup ks b j i := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    rw [FirstPtrsAt] at x y
    rw [FirstVals.Targets] at target
    rw [List.all_cons,Bool.and_eq_true] at sound
    rcases target with ⟨rfl,to⟩|h
    · obtain ⟨_,e,rfl⟩ := x.1
      obtain ⟨_,d,rfl⟩ := y.1
      simp only [firstPtrSound,Bool.and_eq_true] at sound
      exact sameLink ha hb sound.1.1.1.1 to e d
    · exact ih sound.2 x.2 y.2 h

theorem links {sp : List LinkSpec} {vs : LinkVals sp} {p : W}
    {z al : Nat} {ps : List Part} (ha : Good ks a) (hb : Good ks b)
    (sound : linksSound ks z al ps sp = true)
    (x : LinksHold ks V a p sp vs) (y : LinksHold ks V b p sp vs)
    (target : LinkVals.Targets sp vs j i) :
    AddrTable.lookup ks a j i = AddrTable.lookup ks b j i := by
  induction sp with
  | nil => contradiction
  | cons l sp ih =>
    rw [LinksHold] at x y
    rw [LinkVals.Targets] at target
    simp only [linksSound,List.all_cons,pairwise,Bool.and_eq_true] at sound
    rcases target with ⟨rfl,to⟩|h
    · obtain ⟨w,e,v⟩ := x.1
      obtain ⟨w',d,v'⟩ := y.1
      have eq := (Build.readWord v).symm.trans (Build.readWord v')
      subst w'
      simp only [linkFieldSound,Bool.and_eq_true] at sound
      exact sameLink ha hb sound.1.1.1.2 to e d
    · exact ih (by rw [linksSound,Bool.and_eq_true]; exact ⟨sound.1.2,sound.2.2⟩) x.2 y.2 h

theorem tail {k : NodeKind} {t : Option TailSpec} {p : W}
    (ha : Good ks a) (hb : Good ks b)
    (sound : (match t with | none => true | some u => tailSound ks k u) = true) {rs : TailContent t}
    (x : TailHolds ks V a p t rs) (y : TailHolds ks V b p t rs)
    (target : TailContent.Targets t rs j i) :
    AddrTable.lookup ks a j i = AddrTable.lookup ks b j i := by
  cases t with
  | none => contradiction
  | some u =>
    simp only [tailSound,Bool.and_eq_true] at sound
    rw [TailHolds] at x y
    rw [TailContent.Targets] at target
    obtain ⟨d,m,h⟩ := target
    obtain ⟨idx,hi,rfl⟩ := List.getElem_of_mem m
    exact links ha hb sound.2 (x.2 idx hi).2 (y.2 idx hi).2 h

theorem edge {u v : AddrTable ls} {ds : KindNodes ls}
    (ha : Good ks a) (hb : Good ks b) (sound : ls.all (nodeKindSound ks) = true)
    (x : KindNodesHold ks V a ls u ds) (y : KindNodesHold ks V b ls v ds)
    (eq : AddrTable.lookup ls u r n = AddrTable.lookup ls v r n)
    (target : KindNodes.HasEdge ls ds r n j i) :
    AddrTable.lookup ks a j i = AddrTable.lookup ks b j i := by
  induction ls generalizing r with
  | nil => contradiction
  | cons k ls ih =>
    rw [KindNodesHold] at x y
    rw [List.all_cons,Bool.and_eq_true] at sound
    cases r with
    | succ r => exact ih sound.2 x.2.2.2 y.2.2.2 eq target
    | zero =>
      rw [KindNodes.HasEdge] at target
      obtain ⟨hi,h⟩ := target
      have hx : n < u.1.length := by rwa [x.1]
      have hy : n < v.1.length := by rwa [y.1]
      rw [AddrTable.lookup,AddrTable.lookup,List.getElem?_eq_getElem hx,
        List.getElem?_eq_getElem hy,Option.some.injEq] at eq
      have pa := (x.2.2.1 n hx hi).2.2.2
      have pb := (y.2.2.1 n hy hi).2.2.2
      rw [eq] at pa
      simp only [nodeKindSound,Bool.and_eq_true] at sound
      rcases h with h|h
      · exact links ha hb sound.1.1.2 pa.2.1 pb.2.1 h
      · exact tail (k := k) (t := k.tail) ha hb sound.1.2 pa.2.2 pb.2.2 h

theorem ext {u v : AddrTable ls} {ds : KindNodes ls}
    (x : KindNodesHold ks V a ls u ds) (y : KindNodesHold ks V b ls v ds)
    (eq : ∀ r n, n < KindNodes.kindCount ls ds r →
      AddrTable.lookup ls u r n = AddrTable.lookup ls v r n) : u = v := by
  induction ls with
  | nil => exact Subsingleton.elim (α := Unit) u v
  | cons k ls ih =>
    rw [KindNodesHold] at x y
    apply Prod.ext
    · apply List.ext_getElem (x.1.trans y.1.symm)
      intro i hi hj
      have h := eq 0 i (by rw [KindNodes.kindCount,← x.1]; exact hi)
      rw [AddrTable.lookup,AddrTable.lookup,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at h
      exact Option.some.inj h
    · exact ih x.2.2.2 y.2.2.2 fun r n => eq (r+1) n
end Uniqueness

/-- If `D` passes `shapeSound`, then any two address
tables witnessing `ShapeGivenAt D s c` are identical. -/
theorem addrs_unique (blocks : List Block) (D : ShapeDesc) (s : State)
    (c : ShapeContents D) (addrs1 addrs2 : AddrTable D.kinds)
    (hsound : shapeSound blocks D = true)
    (hg1 : ShapeGivenAt D s c addrs1)
    (hg2 : ShapeGivenAt D s c addrs2) :
    addrs1 = addrs2 := by
  have ha := Uniqueness.good hg1.nodes
  have hb := Uniqueness.good hg2.nodes
  simp only [shapeSound,Bool.and_eq_true] at hsound
  have hsound := hsound.1
  apply Uniqueness.ext hg1.nodes hg2.nodes
  intro j i hi
  have h := hg1.reached j i hi
  clear hi
  induction h with
  | first m => exact Uniqueness.first ha hb hsound.1.2 hg1.firsts hg2.firsts m
  | step _ m ih => exact Uniqueness.edge ha hb hsound.1.1.2 hg1.nodes hg2.nodes ih m

/-! ### 6.5 Items 1, 2, 3, 4 ("What you will NOT find"): doubly-linked list & search bridge -/

/-- Node kind for a doubly-linked list: `next` at `nextOff`, `prev` at `prevOff`, both
leading to kind 0 at `anchor` with 0 tag bits. -/
def doublyKind (size align : Nat) (parts : List Part) (nextOff prevOff anchor : Nat) : NodeKind where
  size := size
  align := align
  parts := parts
  links := [
    { offset := nextOff, target := 0, anchor := anchor, tagBits := 0 },
    { offset := prevOff, target := 0, anchor := anchor, tagBits := 0 }
  ]
  tail := none

/-- Description of a doubly-linked list with two outer pointers (`head` and `tail`). -/
def doublyDesc (headPlace tailPlace : Place) (size align : Nat) (parts : List Part)
    (nextOff prevOff anchor : Nat) : ShapeDesc where
  kinds := [doublyKind size align parts nextOff prevOff anchor]
  firsts := [
    { place := headPlace, target := 0, anchor := anchor, tagBits := 0 },
    { place := tailPlace, target := 0, anchor := anchor, tagBits := 0 }
  ]

/-- Abstract contents predicate: nodes of `c` form a doubly-linked chain visiting exactly
the node indices in `order` (a permutation of `0 .. n - 1`), with `head` at `order[0]`,
`tail` at the last element (both `none` when empty), `next` forward, and `prev` backward. -/
def DoublyOrder {headPlace tailPlace : Place} {size align nextOff prevOff anchor : Nat}
    {parts : List Part}
    (c : ShapeContents (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor))
    (order : List Nat) : Prop :=
  let ns := c.nodes.1
  order.length = ns.length ∧
  order.Nodup ∧
  (∀ k ∈ order, k < ns.length) ∧
  (order = [] → c.firsts.1.to = none ∧ c.firsts.2.1.to = none) ∧
  (∀ (hne : 0 < order.length),
    c.firsts.1.to = some (order[0]'hne) ∧
    c.firsts.2.1.to = some (order[order.length - 1]'(Nat.sub_lt hne Nat.one_pos))) ∧
  ∀ p (hp : p < order.length) (hk : (order[p]'hp) < ns.length),
    (ns[order[p]'hp]'hk).links.1.to = order[p + 1]? ∧
    (ns[order[p]'hp]'hk).links.2.1.to = (if p = 0 then none else order[p - 1]?)

/-- Item 1 ("The list is in order at the call"): nodes stand in index order `0, 1, ..., n - 1`,
each pointing back to the one before, first back to nothing, `tail` to the last, and both
outer pointers nothing when empty. -/
def DoublyInOrder {headPlace tailPlace : Place} {size align nextOff prevOff anchor : Nat}
    {parts : List Part}
    (c : ShapeContents (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor)) : Prop :=
  DoublyOrder c (List.range c.nodes.1.length)

/-- Memory-level doubly-linked chain: from `headPtr` one walks `nextOff` through exactly
the node addresses `ps` in order and then to `0`; `tailPtr` leads to the last node (both
`0` when `ps = []`); each node's `prevOff` points back to the previous one (and `0` at 0). -/
def DoublyWalk (V : Bytes) (nextOff prevOff anchor : Nat) (headPtr tailPtr : BitVec 64)
    (ps : List (BitVec 64)) : Prop :=
  (ps = [] → headPtr = 0#64 ∧ tailPtr = 0#64) ∧
  (∀ (hne : 0 < ps.length),
    headPtr = (ps[0]'hne) + BitVec.ofNat 64 anchor ∧
    tailPtr = (ps[ps.length - 1]'(Nat.sub_lt hne Nat.one_pos)) + BitVec.ofNat 64 anchor) ∧
  ∀ i (hi : i < ps.length),
    Versions.wordView V ((ps[i]'hi) + BitVec.ofNat 64 nextOff) 8
      (match ps[i + 1]? with | none => 0#64 | some q => q + BitVec.ofNat 64 anchor) ∧
    Versions.wordView V ((ps[i]'hi) + BitVec.ofNat 64 prevOff) 8
      (if i = 0 then 0#64 else
        match ps[i - 1]? with | none => 0#64 | some q => q + BitVec.ofNat 64 anchor)

namespace Double
open Build (W)

theorem extract {x : Nat} {ys : List Nat} (h : x ∈ ys) : ∃ zs, ys.Perm (x::zs) := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,List.Perm.refl _⟩
    obtain ⟨zs,p⟩ := ih h
    exact ⟨y::zs,(p.cons y).trans (List.Perm.swap _ _ _)⟩

theorem perm {xs ys : List Nat} (nd : xs.Nodup) (le : xs.length = ys.length)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons => simp at le
  | cons x xs ih =>
    obtain ⟨zs,p⟩ := extract (sub x List.mem_cons_self)
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    refine (List.Perm.cons x (ih d (by simpa using le.trans p.length_eq) ?_)).trans p.symm
    intro y m
    have h := p.mem_iff.mp (sub y (List.mem_cons_of_mem _ m))
    exact (List.mem_cons.mp h).resolve_left (fun e => ne (e ▸ m))

def get (bs : List W) (k : Nat) := bs[k]?.getD 0

theorem identity (bs : List W) : (List.range bs.length).map (get bs) = bs := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_range]
  simp [get,hj]

def anchored (o : Nat) : Option W → W
  | none => 0#64
  | some a => a + BitVec.ofNat 64 o

theorem value {k : NodeKind} {a : AddrTable [k]} {o : Nat} {v : LinkVal 0} {w : W}
    (h : v.encode? [k] a 0 o 0 = some w) :
    w = anchored o (v.to.map (get a.1)) := by
  obtain ⟨i,t⟩ := v
  have z : t = 0#0 := Linear.zeroTag
  subst t
  cases i with
  | none => simpa [LinkVal.encode?,encodeLink,anchored] using h.symm
  | some i =>
    cases e : a.1[i]? <;>
      simp [LinkVal.encode?,AddrTable.lookup,e,encodeLink,anchored,get] at h ⊢
    exact h.symm

theorem points {k : NodeKind} {a : AddrTable [k]} {o : Nat} {v : LinkVal 0} {w : W}
    (h : ShapePoints [k] a 0 o 0 w v) :
    w = anchored o (v.to.map (get a.1)) := by
  obtain ⟨_,e,rfl⟩ := h
  exact value e

theorem walk {hp tp : Place} {sz al nx pv o : Nat} {ps : List Part} {V : Bytes}
    {c : ShapeContents (doublyDesc hp tp sz al ps nx pv o)}
    {a : AddrTable (doublyDesc hp tp sz al ps nx pv o).kinds}
    {order : List Nat} {head last : W}
    (nodes : NodesHold V (doublyDesc hp tp sz al ps nx pv o) c a)
    (ord : DoublyOrder c order)
    (hh : ShapePoints (doublyDesc hp tp sz al ps nx pv o).kinds a 0 o 0 head c.firsts.1)
    (ht : ShapePoints (doublyDesc hp tp sz al ps nx pv o).kinds a 0 o 0 last c.firsts.2.1) :
    DoublyWalk V nx pv o head last (order.map (get a.1)) := by
  obtain ⟨le,_,bd,empty,nonempty,links⟩ := ord
  have eh := points hh
  have et := points ht
  constructor
  · intro eq
    obtain ⟨x,y⟩ := empty (by simpa using eq)
    rw [x] at eh
    rw [y] at et
    exact ⟨eh,et⟩
  constructor
  · intro h
    obtain ⟨x,y⟩ := nonempty (by simpa using h)
    rw [x] at eh
    rw [y] at et
    simp only [List.getElem_map,List.length_map]
    exact ⟨eh,et⟩
  · intro i hi
    have lt : i < order.length := by simpa using hi
    have hn := bd _ (List.getElem_mem lt)
    have hb : order[i] < a.1.length := by rw [nodes.1]; exact hn
    have nd := (nodes.2.2.1 order[i] hb hn).2.2.2
    obtain ⟨x,y⟩ := links i lt hn
    obtain ⟨⟨wn,en,vn⟩,⟨wp,ep,vp⟩,_⟩ := nd.2.1
    have eqn := value en
    have eqp := value ep
    rw [x] at eqn
    rw [y] at eqp
    rw [eqn] at vn
    rw [eqp] at vp
    rw [List.getElem_map,List.getElem?_map,List.getElem?_map]
    have g : get a.1 order[i] = a.1[order[i]] := by unfold get; rw [List.getElem?_eq_getElem hb]; rfl
    rw [g]
    constructor
    · exact vn
    · split
      next z => rw [ite_eq_left z] at vp; exact vp
      next z => rw [ite_eq_right z] at vp; exact vp

theorem findSpec {α : Type} (p : α → Bool) (xs : List α) :
    match findFirstIndex p xs with
    | none => ∀ j (hj : j < xs.length), p xs[j] ≠ true
    | some i => ∃ hi : i < xs.length, p xs[i] = true ∧
      ∀ j (hj : j < i), p (xs[j]'(Nat.lt_trans hj hi)) ≠ true := by
  induction xs with
  | nil => simp [findFirstIndex]
  | cons x xs ih =>
    by_cases h : p x = true
    · rw [findFirstIndex,ite_eq_left h]
      exact ⟨by simp,h,fun _ hj => by omega⟩
    · rw [findFirstIndex,ite_eq_right h]
      cases e : findFirstIndex p xs with
      | none =>
        rw [e] at ih
        intro j hj
        cases j with
        | zero => exact h
        | succ j => exact ih j (by simpa using hj)
      | some i =>
        rw [e] at ih
        obtain ⟨hi,m,f⟩ := ih
        refine ⟨Nat.succ_lt_succ hi,m,?_⟩
        intro j hj
        cases j with
        | zero => exact h
        | succ j => exact f j (Nat.lt_of_succ_lt_succ hj)

theorem matchKey {V : Bytes} {b : W} {o n : Nat} {ps : List Part}
    {x : Contents (⟨o,n,1,[]⟩ :: ps)} (t : BitVec (n*8))
    (h : Holds V b (⟨o,n,1,[]⟩ :: ps) x) :
    (x.1[0] == t) = true ↔ Versions.wordView V (b + BitVec.ofNat 64 o) n t := by
  have v : Versions.wordView V (b + BitVec.ofNat 64 o) n x.1[0] := by
    have a := h.1 0 Nat.one_pos
    simpa only [Nat.mul_zero,Nat.add_zero] using a
  rw [beq_iff_eq]
  exact ⟨fun e => e ▸ v,fun w => (Build.readWord v).symm.trans (Build.readWord w)⟩
end Double

/-- Item 4 for Item 1 (at the call): if every node stands in memory as `c` says and
`DoublyInOrder c`, then `DoublyWalk` holds of `Claim.memory s` itself at `addrs.1`. -/
theorem doubly_in_order_memory {headPlace tailPlace : Place} {size align nextOff prevOff anchor : Nat}
    {parts : List Part} {s : State}
    {c : ShapeContents (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor)}
    {addrs : AddrTable (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor).kinds}
    (hg : ShapeGivenAt (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor) s c addrs)
    (hord : DoublyInOrder c) :
    DoublyWalk (Claim.memory s) nextOff prevOff anchor
      (headPlace.address s) (tailPlace.address s) addrs.1 := by
  have h := Double.walk hg.nodes hord hg.firsts.1 hg.firsts.2.1
  have le := hg.nodes.1
  rw [← le,Double.identity] at h
  exact h

/-- Item 4 for Item 2 ("the list afterwards"): if in post-state memory `V'` every old node
stands at its SAME old address `addrs` with post-contents `c'` satisfying `DoublyOrder c' order`,
and `newHead` / `newTail` match `c'.firsts` at `addrs`, then:
- `ps := order.map (fun k => addrs.1[k]?.getD 0)` is a permutation of `addrs.1` with no duplicates
  (exact same old nodes — none lost, duplicated, or invented), and
- walking `V'` from `newHead` visits `ps` in that order and then `0`, with `newTail` at the
  last node and each node pointing back to the one before it. -/
theorem doubly_afterwards_memory {headPlace tailPlace : Place} {size align nextOff prevOff anchor : Nat}
    {parts : List Part} {V' : Bytes}
    {c' : ShapeContents (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor)}
    {addrs : AddrTable (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor).kinds}
    {order : List Nat} {newHead newTail : BitVec 64}
    (hnodes : NodesHold V' (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor) c' addrs)
    (hord : DoublyOrder c' order)
    (hhead : ShapePoints (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor).kinds addrs 0 anchor 0 newHead c'.firsts.1)
    (htail : ShapePoints (doublyDesc headPlace tailPlace size align parts nextOff prevOff anchor).kinds addrs 0 anchor 0 newTail c'.firsts.2.1) :
    let ps := order.map fun k => addrs.1[k]?.getD 0
    ps.Perm addrs.1 ∧ ps.Nodup ∧
    DoublyWalk V' nextOff prevOff anchor newHead newTail ps := by
  have le := hord.1.trans hnodes.1.symm
  have p : order.Perm (List.range addrs.1.length) := by
    apply Double.perm hord.2.1 (le.trans List.length_range.symm)
    intro k m
    rw [List.mem_range,hnodes.1]
    exact hord.2.2.1 k m
  have q := p.map (Double.get addrs.1)
  rw [Double.identity] at q
  exact ⟨q,q.symm.nodup hnodes.2.1,Double.walk hnodes hord hhead htail⟩

/-- Item 3 ("the first node whose field equals this number, or none"):
for a list whose first field (at offset `keyOff`, `keySize` bytes) is compared against `target`,
returning `findFirstIndex (fun nd => nd.parts.1[0] == target) c.nodes.1` via `ShapePoints`
means the return register `r` holds `addrs.1[i] + anchor` for the smallest `i` whose in-memory
key equals `target`, or `0#64` if no node's in-memory key equals `target`. "First" is the smallest NUMBER of a node. It is the first node on the way
through the list only together with `DoublyInOrder`, which is not among the premises here. -/
theorem first_matching_memory {headPlace tailPlace : Place} {size align nextOff prevOff anchor keyOff keySize : Nat}
    {moreParts : List Part} {s : State}
    {c : ShapeContents (doublyDesc headPlace tailPlace size align (⟨keyOff, keySize, 1, []⟩ :: moreParts) nextOff prevOff anchor)}
    {addrs : AddrTable (doublyDesc headPlace tailPlace size align (⟨keyOff, keySize, 1, []⟩ :: moreParts) nextOff prevOff anchor).kinds}
    (target : BitVec (keySize * 8)) (r : BitVec 64)
    (hg : ShapeGivenAt (doublyDesc headPlace tailPlace size align (⟨keyOff, keySize, 1, []⟩ :: moreParts) nextOff prevOff anchor) s c addrs)
    (hres : ShapePoints (doublyDesc headPlace tailPlace size align (⟨keyOff, keySize, 1, []⟩ :: moreParts) nextOff prevOff anchor).kinds
      addrs 0 anchor 0 r ⟨findFirstIndex (fun nd => nd.parts.1[0] == target) c.nodes.1, 0#0⟩) :
    match findFirstIndex (fun nd => nd.parts.1[0] == target) c.nodes.1 with
    | none =>
        r = 0#64 ∧
        ∀ j (hj : j < addrs.1.length),
          ¬ Versions.wordView (Claim.memory s) ((addrs.1[j]'hj) + BitVec.ofNat 64 keyOff) keySize target
    | some i =>
        ∃ (hi : i < addrs.1.length),
          r = (addrs.1[i]'hi) + BitVec.ofNat 64 anchor ∧
          Versions.wordView (Claim.memory s) ((addrs.1[i]'hi) + BitVec.ofNat 64 keyOff) keySize target ∧
          ∀ j (hj : j < i),
            ¬ Versions.wordView (Claim.memory s) ((addrs.1[j]'(Nat.lt_trans hj hi)) + BitVec.ofNat 64 keyOff) keySize target := by
  have le := hg.nodes.1
  have key (i : Nat) (ha : i < addrs.1.length) (hn : i < c.nodes.1.length) :
      (c.nodes.1[i].parts.1[0] == target) = true ↔
      Versions.wordView (Claim.memory s) (addrs.1[i] + BitVec.ofNat 64 keyOff) keySize target :=
    Double.matchKey (ps := moreParts) (x := c.nodes.1[i].parts) target
      (hg.nodes.2.2.1 i ha hn).2.2.2.1
  have spec := Double.findSpec (fun nd => nd.parts.1[0] == target) c.nodes.1
  have res := Double.points hres
  dsimp only at res
  cases e : findFirstIndex (fun nd => nd.parts.1[0] == target) c.nodes.1 with
  | none =>
    rw [e] at spec res
    refine ⟨res,?_⟩
    intro j hj h
    have hn : j < c.nodes.1.length := by rwa [← le]
    exact spec j hn ((key j hj hn).mpr h)
  | some i =>
    rw [e] at spec res
    obtain ⟨hi,found,earlier⟩ := spec
    have ha : i < addrs.1.length := by rwa [le]
    refine ⟨ha,?_,(key i ha hi).mp found,?_⟩
    · simpa only [Option.map_some,Double.anchored,Double.get,List.getElem?_eq_getElem ha,
        Option.getD_some] using res
    · intro j hj h
      exact earlier j hj ((key j (Nat.lt_trans hj ha) (Nat.lt_trans hj hi)).mpr h)

/-! ## 7. Examples: good descriptions and wrong descriptions (a–e) -/

namespace ShapeExamples

/-! ### 7.1 Good descriptions (accepted by `shapeSound`) -/

/-- Binary tree with a 1-bit color tag on `left` and `right` links (`x0` is root, also tagged).
Layout: `key : u64` @ 0, `left : Node*` (1 tag bit) @ 8, `right : Node*` (1 tag bit) @ 16. -/
def treeDesc : ShapeDesc where
  kinds := [{
    size := 24, align := 8
    parts := [⟨0, 8, 1, []⟩]
    links := [
      { offset := 8, target := 0, anchor := 0, tagBits := 1 },
      { offset := 16, target := 0, anchor := 0, tagBits := 1 }
    ]
  }]
  firsts := [{ place := .reg 0, target := 0, anchor := 0, tagBits := 1 }]

/-- Circular ring of nodes (`val : u64` @ 0, `next : Node*` @ 8), entry in `x0`.
Because each node stands once in the node list, a ring needs no special constructor. -/
def ringDesc : ShapeDesc where
  kinds := [{
    size := 16, align := 8
    parts := [⟨0, 8, 1, []⟩]
    links := [{ offset := 8, target := 0 }]
  }]
  firsts := [{ place := .reg 0, target := 0 }]

/-- One node in two intrusive doubly-linked chains (`all` anchored at +8, `run` anchored at +24).
Layout: `pid : u64` @ 0, `all.next` @ 8, `all.prev` @ 16, `run.next` @ 24, `run.prev` @ 32.
`x0` holds the `all` head (pointing to +8); `x1` holds the `run` head (pointing to +24). -/
def twoChainsDesc : ShapeDesc where
  kinds := [{
    size := 40, align := 8
    parts := [⟨0, 8, 1, []⟩]
    links := [
      { offset := 8,  target := 0, anchor := 8 },
      { offset := 16, target := 0, anchor := 8 },
      { offset := 24, target := 0, anchor := 24 },
      { offset := 32, target := 0, anchor := 24 }
    ]
  }]
  firsts := [
    { place := .reg 0, target := 0, anchor := 8 },
    { place := .reg 1, target := 0, anchor := 24 }
  ]

/-- Node ending with a variable-length array of records `{ key : u64, child : Node* }`,
whose length stands in a 4-byte field at offset 0 (4 bytes padding at 4..7, array at 8). -/
def varChildrenDesc : ShapeDesc where
  kinds := [{
    size := 8, align := 8
    parts := []
    links := []
    tail := some {
      offset := 8, elemSize := 16, elemAlign := 8
      len := .inField 0 4 []
      parts := [⟨0, 8, 1, []⟩]
      links := [{ offset := 8, target := 0 }]
    }
  }]
  firsts := [{ place := .reg 0, target := 0 }]

/-- Example `blocks` struct (a list header at `x0` holding `head` @ 0 and `tail` @ 8). -/
def listHeadBlock : Block :=
  ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩

/-- Doubly-linked list whose `head` and `tail` first pointers live in `listHeadBlock`. -/
def doublyInBlockDesc : ShapeDesc :=
  doublyDesc (.stored (.reg 0) 0) (.stored (.reg 0) 8) 24 8 [⟨0, 8, 1, []⟩] 8 16 0

/-- A kind aligned to 16 with its list head at offset 8, and a link to a 4-byte field at offset 4. -/
def innerDesc : ShapeDesc where
  kinds := [{
    size := 32, align := 16
    parts := [⟨0, 4, 1, []⟩, ⟨4, 4, 1, []⟩]
    links := [{ offset := 8, target := 0, anchor := 8 }, { offset := 16, target := 0, anchor := 4 }]
  }]
  firsts := [{ place := .reg 0, target := 0, anchor := 8 }]

theorem good_examples_sound :
    shapeSound [] innerDesc = true ∧
    shapeSound [] treeDesc = true ∧
    shapeSound [] ringDesc = true ∧
    shapeSound [] twoChainsDesc = true ∧
    shapeSound [] varChildrenDesc = true ∧
    shapeSound [listHeadBlock] doublyInBlockDesc = true := by
  decide +kernel

/-! ### 7.2 Wrong descriptions that the header check MUST refuse (a–e) -/

/-- (a) Two fields of one kind that share a byte: `[0, 4)` and `[2, 6)` overlap on bytes 2..3. -/
def badA : ShapeDesc where
  kinds := [{ size := 16, align := 8, parts := [⟨0, 4, 1, []⟩, ⟨2, 4, 1, []⟩] }]
  firsts := [{ place := .reg 0, target := 0 }]

/-- (b1) A link over another field: part at `[0, 8)` and link at `[0, 8)`. -/
def badB_link : ShapeDesc where
  kinds := [{
    size := 16, align := 8
    parts := [⟨0, 8, 1, []⟩]
    links := [{ offset := 0, target := 0 }]
  }]
  firsts := [{ place := .reg 0, target := 0 }]

/-- (b2) The array at the end over another field: part at `[0, 8)` and trailing array starting at 0. -/
def badB_tail : ShapeDesc where
  kinds := [{
    size := 16, align := 8
    parts := [⟨0, 8, 1, []⟩]
    tail := some {
      offset := 0, elemSize := 8, elemAlign := 8
      len := .any
      links := [{ offset := 0, target := 0 }]
    }
  }]
  firsts := [{ place := .reg 0, target := 0 }]

/-- (c1) Two first pointers at the same register (`x0`) leading to two kinds (0 and 1).
`doubtfulPointers` lists the case that two DIFFERENT registers `x0` and `x1`
lead to two kinds and are equal in some call. -/
def badC_reg : ShapeDesc where
  kinds := [
    { size := 16, align := 8, parts := [⟨0, 8, 1, []⟩] },
    { size := 16, align := 8, parts := [⟨0, 4, 1, []⟩] }
  ]
  firsts := [
    { place := .reg 0, target := 0 },
    { place := .reg 0, target := 1 }
  ]

/-- (c2) Two first pointers at the same field of a struct in `blocks` leading to two kinds. -/
def badC_field : ShapeDesc where
  kinds := [
    { size := 16, align := 8, parts := [⟨0, 8, 1, []⟩] },
    { size := 16, align := 8, parts := [⟨0, 4, 1, []⟩] }
  ]
  firsts := [
    { place := .stored (.reg 0) 0, target := 0 },
    { place := .stored (.reg 0) 0, target := 1 }
  ]

/-- (d1) A link with 3 low bits of data to a place inside a node (`anchor = 4`) where the third
low bit is never free (`base + 4 ≡ 4 (mod 8)`). Without the data bits it is right, see `innerDesc`. -/
def badD_anchor : ShapeDesc where
  kinds := [{
    size := 16, align := 8
    links := [{ offset := 8, target := 0, anchor := 4, tagBits := 3 }]
  }]
  firsts := [{ place := .reg 0, target := 0 }]

/-- (d2) A tagged link asking for 3 free low bits (8-byte alignment) leading to a kind whose
alignment is only 4 (`align = 4` cannot leave 3 low bits free). -/
def badD_tag : ShapeDesc where
  kinds := [
    { size := 8, align := 4, parts := [⟨0, 4, 1, []⟩] },
    { size := 16, align := 8, links := [{ offset := 0, target := 0, tagBits := 3 }] }
  ]
  firsts := [{ place := .reg 0, target := 1 }]

/-- (e1) A kind so large (`2^55` bytes) that no nonzero address satisfies `base + size ≤ 2^55`. -/
def badE : ShapeDesc where
  kinds := [{ size := 2 ^ 55, align := 8 }]
  firsts := [{ place := .reg 0, target := 0 }]

/-- (e2) A trailing array whose length-field range forces every node to exceed `2^55` bytes. -/
def badE_tail : ShapeDesc where
  kinds := [{
    size := 8, align := 8
    tail := some {
      offset := 8, elemSize := 16, elemAlign := 8
      len := .inField 0 8 [(2 ^ 52, 2 ^ 52)]
      links := [{ offset := 0, target := 0 }]
    }
  }]
  firsts := [{ place := .reg 0, target := 0 }]

theorem bad_examples_refused :
    shapeSound [] badA = false ∧
    shapeSound [] badB_link = false ∧
    shapeSound [] badB_tail = false ∧
    shapeSound [] badC_reg = false ∧
    shapeSound [listHeadBlock] badC_field = false ∧
    shapeSound [] badD_anchor = false ∧
    shapeSound [] badD_tag = false ∧
    shapeSound [] badE = false ∧
    shapeSound [] badE_tail = false := by
  decide +kernel

/-! ### 7.3 Wrong contents: a surplus node -/

/-- A ring to which no pointer leads, and yet one node: not reached, so no call has these contents. -/
def surplus : ShapeContents ringDesc := ⟨(⟨none, 0⟩, ()), ([⟨(#v[7], ()), (⟨none, 0⟩, ()), ()⟩], ())⟩

theorem surplus_refused : ¬ surplus.Reachable := by
  intro h
  have none_ : ∀ j i, ¬ Reaches surplus j i := by
    intro j i r
    induction r with
    | first t => simp [FirstVals.Targets, surplus, ringDesc] at t
    | step _ _ no => exact no
  exact none_ 0 0 (h 0 0 (by decide))

end ShapeExamples

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
