# Linked memory of any shape, only read

Use this if your function follows pointers through nodes and changes none of them: lists, rings, trees, hash tables with chains, nodes with an array at the end. The claim is `Memory.ShapeCertified` in `CertiFFI.Card.Entry.CallSafety.ShapeCertified`. `check` prints the description in words and refuses what it can't read.

The complete example is [table_get](examples/table_get), a hash table with chains. Section 1 is its description. Take [Example.lean](examples/table_get/Example.lean) and [Call.lean](examples/table_get/Call.lean) as the pattern for the certificate and for the example call.

Not possible yet: a function that writes memory, calls others, or uses the stack; a file that is loaded at any address; `--callee`, `--assumed`, `--library`, `--constant`, `--variable`, `--joint` beside it; links that are no plain pointers, such as offsets or two addresses combined with XOR.

## 1. Write the description

`ShapeDesc` is only numbers: the kinds of nodes, and the first pointers.

```lean
def Entry : NodeKind := { size := 24, align := 8, parts := [⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩], links := [{ offset := 0, target := 1 }] }
def Table : NodeKind := { size := 8, align := 8, tail := some { offset := 8, elemSize := 8, elemAlign := 8, len := .inField 0 8 [(1, 2 ^ 64 - 1)], links := [{ offset := 0, target := 1 }] } }
def D : ShapeDesc := ⟨[Table, Entry], [{ place := .reg 0, target := 0 }]⟩
```

- `parts`: data, `⟨offset, bytes of one number, how many, limits⟩`. No limits, `[]`, means every number. Leave out a field that your theorem says nothing about; `check` prints which bytes are in no field.
- `links`: `target` is the number of a kind, counted from 0. `anchor`: the pointer leads to this byte of the node and not to its first one. `tagBits`: so many low bits of the pointer are data.
- `tail`: an array of records behind the node. `.inField offset bytes limits` says where its length stands, `.any` that it stands nowhere.

Compare the numbers with the program before you prove anything: let the C compiler print `offsetof`, `sizeof` and `_Alignof` for each struct. The kernel checks that the description fits together, not that it is yours.

## 2. Write the condition and the model

`allowed`, `steps` and `value` are functions of the start state, of the blocks, and of the contents: the target of each first pointer, and for each kind the list of its nodes. Of the start state they may look only at x0 to x7; the certificate asks for a proof of that (`named`). A link holds the number of a node, or none. The contents hold no addresses, and only nodes to which some way leads from a first pointer.

Every shape that the numbers permit is among the contents: rings, shared nodes, two links to one node. If your function runs forever in a ring, `allowed` must exclude rings. `check` prints `allowed` as you wrote it and doesn't judge it. So keep it short, and name it for what it says. Never exclude a call only because its proof is long. Limit nodes and records with `length`, never with `sizeOf`: that also adds up the numbers in the nodes, and drops a call because one of them is large. `check` warns of it.

## 3. Prove it

| Step | Lemma |
| --- | --- |
| A node with its address | `cell` |
| A field or a link of the node itself | `fieldView`, `edgeView`, then `Cell.load` |
| A record of the array at the end, a field or a link in it | `field`, `link`, `recordLoad` |
| The length of the array and its load, not your limits on it: they are in `ShapeGivenAt.valid` | `count` |
| Where a link leads, and that it is 0 only if it leads nowhere | `decode` |

They stand in the file `CertiFFI.Card.Entry.CallSafety.ShapeTail`; their names begin with `CertiFFI.Card.Entry.CallSafety.TailRead.` `count` and `field` need a node whose alignment is a multiple of the number's size. For the loop itself see [Lists and trees](lists.md).

`result` is the certificate, in Example.lean, and `Example.runs` repeats it. For the hash table:

```lean
theorem result : ShapeCertified code [] [] D inputs false 5 (.bits 0 0 64) none [] [] [] mixed
    (fun _ _ c => allowed c) (fun s _ c => (search s c).2) (fun s _ c => ⟨(search s c).1, none, ()⟩) where ...
```

| Argument | Here | Meaning |
| --- | --- | --- |
| `f`, `reaches` | `code`, `[]` | the function; functions that it calls, always `[]` |
| `blocks` | `[]` | other structs and arrays, only read |
| `D` | `D` | the description |
| `inputs` | `inputs` | numbers in registers: `⟨register, lowest bit, how many bits, limits⟩` |
| `free18`, `kept` | `false`, `5` | x5 to x30 are as before. `true`: nothing is said about x18. `kept` is at most 18 |
| `answer` | `.bits 0 0 64` | the result: register, lowest bit, how many bits |
| `node` | `none` | a returned node: `some (register, kind, anchor)`. Then `value` gives its number as the second part, or none for NULL |
| `results` | `[]` | limits on result registers |
| `anyOf`, `shifts` | `[]`, `[]` | what `check` must tell about the answer and the blocks; `[]` without them |
| `twoWays` | `mixed` | pairs of pointers that may hold one address and read it in two ways |

The proofs beside the claim (`works`):

- `sound`, `aligned`, `shiftsTold` and `twoWaysTold` go with `by decide +kernel`, and `told` with `rfl`.
- If `twoWaysTold` fails, Lean says only that the two lists differ. `#reduce doubtfulPointers D`, in a file of its own beside the proof, shows the pairs. Put them into `twoWays`. A reader will see each one.
- `named`: `allowed`, `steps` and `value` look at x0 to x7 and at nothing else of the state.
- `satisfiable` is one call that you write down. It has at least two nodes, one of each kind, no first pointer NULL, and in each kind whose array can have two records a node with at least two. All nodes lie apart, at 2^32 or above.

`Shaped` alone, without the certificate, is refused: it is true for every function if nobody can meet its condition.

## 4. Say it

Say in your answer: which calls `allowed` leaves out, in plain words; the pairs in `twoWays`; and that nothing is said about damaged data, such as a link that leads elsewhere or a wrong length, even if the function is there to find it.
