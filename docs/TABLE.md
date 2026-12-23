# Proving a fixed table lookup

Use `roTable` when a straight-line function reads a fixed number of elements from a caller-supplied table. Put tables first in model order, followed by scalar inputs. The register annotations give the machine argument order. The number after `fixed` counts elements.

## Hex digit

Suppose the assembly masks X0 with 15, loads one byte from X1 at that index, and returns the zero-extended byte in X0. Save the following author file for an ELF symbol named `hex_digit` and follow the [matrix instructions](MATRIX.md).

```lean
abbrev U := BitVec 64
abbrev U8 := BitVec 8
layout Demo from image using AAPCS64

def hexDigit (t : List U8) (x : U) : U :=
  (t[(x &&& 15#64).toNat]?.getD 0).setWidth 64

certify Demo.hex_digit (t : roTable U8 @ x1 fixed 16) (x : U @ x0)
  returns x0 frame 0 keeps abi
  models hexDigit
```

For the ASCII bytes of `0123456789ABCDEF`, input `0x2a` reads entry 10 and returns `0x41`. The certificate covers every supplied list of length 16. To guarantee ASCII output, the caller must provide those bytes.

The value proof reduces to the following equality, shown here with the length and index proofs made explicit.

```lean
example (t : List U8) (x : U) (len : t.length = 16) :
    (t[(x &&& 15#64).toNat]'(by
      rw [len]
      exact CertiFFI.Card.Entry.CallSafety.Table.mask_lt _ _ (by decide))).setWidth 64 =
    hexDigit t x := by
  have hi : (x &&& 15#64).toNat < t.length := by
    rw [len]
    exact CertiFFI.Card.Entry.CallSafety.Table.mask_lt _ _ (by decide)
  simp only [hexDigit, List.getElem?_eq_getElem hi, Option.getD_some]
```

The optional lookup makes the model total on shorter lists. The generated lookup uses `t[i]` with a proof that `i < t.length`. The fallback is unreachable. A mask of 31 with a 16-element table fails the bound check even if the model uses a fallback.

## Byte classification

A byte already has a strict upper bound of 256. The model can express that bound with a dependent conditional. Here X0 supplies the low eight bits of the index.

```lean
abbrev U := BitVec 64
abbrev U8 := BitVec 8
layout Demo from image using AAPCS64

def byteClass (t : List U8) (x : U8) : U :=
  if h : x.toNat < t.length then t[x.toNat].setWidth 64 else 0

certify Demo.classify (t : roTable U8 @ x1 fixed 256) (x : U8 @ x0)
  returns x0 frame 0 keeps abi
  models byteClass
```

The instructions must also establish the index bound. For example, masking X0 by 255 discards all untrusted upper bits. A full-register load index taken straight from X0 can exceed 255 even when the scalar declaration uses U8.

## Reading from two regions

For an aligned little-endian word in X0's input region and a byte table at X1, the first load supplies the index for the second. With source word `0x0102` and entry 2 equal to 7, the result is `0x0105`.

```lean
abbrev U := BitVec 64
abbrev U8 := BitVec 8
layout Demo from image using AAPCS64

def combine (src : List U) (t : List U8) : U :=
  let x := src[0]?.getD 0
  x ^^^ (t[(x &&& 255#64).toNat]?.getD 0).setWidth 64

certify Demo.combine (src : roTable U @ x0 fixed 1) (t : roTable U8 @ x1 fixed 256)
  returns x0 frame 0 keeps abi
  models combine
```

The generated proof checks both tables on the same initial memory. Every element needs a read grant. Each base must be aligned to its element width and the entire region must fit below the low address limit. Shared bytes must agree. The concrete witness constructs each list from the linked page bytes, checks its full range, and applies the certificate to that initial state.
