# Lists and trees in memory

Import `CertiFFI.Card.Entry.CallSafety.ListMemory` or `CertiFFI.Card.Entry.CallSafety.TreeMemory`. Open `CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked`.

## Follow a list

`ListAt V n p ps xs` says the list at `p` has incoming pointers `ps` and contents `xs`, in walk order. `Piece V n q p ps xs` stops before `q`. A node has a `Block`, a link offset and a `back` displacement. For incoming pointer `a`, the block begins at `a - back` and the link is at `a + link`. Use `Node.slot_eq` to switch to block offsets.

| Step | Lemma |
| --- | --- |
| Start from `Chained` with read or update nodes | `fromCall` |
| Test null, split off the first node | `ListAt.zero`, `Piece.uncons` |
| Split at a loop index, join again | `Piece.cut`, `Piece.append` |
| Find a node and its successor | `Piece.get`, `cursor_eq`, `atNode` |
| Prove distinct bases and the exact stopping point | `ListAt.bases`, `ListAt.terminates` |
| Load a field with scope and permission | `Piece.read` with `Field.here` and `Field.there` |
| Load an entry link even without a named field | `followAt` |
| Repeat a recorded loop body | `advance` |

The link value uses `number` like `Chain.place`. For an instruction, prove the slot fits and is aligned and readable. A missing byte counts as zero in `number` alone.

## Store

For a single store see [list_hit](examples/OpenDoor/list_hit/Proof.lean). Describe the changed contents with `Updated.field` and `Updated.miss`. Prove `Valid` and show the store misses the link. `Piece.patchField` gives the new list and `Effect` outside that field. `clearCall` derives separation from `ApartAll` for written nodes. Different base addresses alone can still give overlapping blocks.

Use `writeCall` for one update or `UpdateAt.start`, `UpdateAt.store` and `UpdateAt.written` for several. Keep the original node order. Strict padding requires an entry snapshot. `UpdateAt` carries that comparison and `OthersUnchanged`. To preserve another object use `Piece.away`, `TreeAt.away`, `structAway` or `arrayAway` with separation from the stored bytes.

To change links, use `prepend`, `bypass`, `insertAfter` or `reverseRound`. Cut before the predecessor for an interior edit. `pointEffect` limits each write to one pointer slot. `Chained` still names output blocks by their entry indices.

## Trees

`TreeAt.children` gives both subtrees. Use `TreeAt.along` for induction. Describe an interior node with `Context.plug` and extract it with `Context.focus`. Use `TreeAt.read`, `TreeAt.patchField`, `TreeAt.replaceLeft` or `TreeAt.replaceRight`. Prove separation from the path and surviving subtrees. The [tree_get round](examples/OpenDoor/tree_get/Proof.lean) handles both null and non-null children.

The examples use `examples/` as their Lean root. Build `OpenDoor/NAME.lean`, then `Paths`, `Goal` and `Proof` in `OpenDoor/NAME/`, and for `list_hit` also `Example` and `Wrong`. See also [list_total](examples/OpenDoor/list_total/Proof.lean), [list_find](examples/OpenDoor/list_find/Proof.lean) and [wrong cases](examples/OpenDoor/list_hit/Wrong.lean).

The three list functions are proved with the claim `Chained`, for every length. [list_hit/Example.lean](examples/OpenDoor/list_hit/Example.lean) shows one concrete call that meets every premise: two nodes, and the second one matches. For the other two no call is shown. `check` was not run on them. For `tree_get` one round of the loop is proved, not the whole function: there is no claim for functions on trees.
