# Tables and addresses in the program file

An `adrp`, mostly with an `add` after it, builds an address in the program file. `listing` says "It starts from a place in the program file", and no claim text of the library takes a table at a fixed address in the program file. You need a statement of your own (chapter 4). Look first at what the code does with the address.

**First look at the load.** Not every load with an index register can be taken: some operands, for example `sp` as base or `xzr` as index, can be refused. `listing` says at once when `paths` does not take an instruction. Do not edit the generated files to get around that. Stop there, or report it.

**A. It loads from it: a table.**
1. **Is it constant?** `readelf -lW F`: the table must lie in ONE `LOAD` segment without `W` in its flags. The same output shows `GNU_RELRO`: the table must not lie in its range, for the startup code writes there. `readelf -SW F`: not in `.data`, `.data.rel.ro`, `.got`, `.bss`. `readelf -rW F`: no relocation inside. Type `EXEC`, not `DYN`. If one of these fails, stop and report it. That is a protection, see chapter 1.
2. **Read it.** `readelf -sW F` gives address and size of a name (a table that gcc made itself has a name such as `CSWTCH.5`). A name can occur several times: go by the address that `adrp` and `add` make. `objdump -s --start-address=A --stop-address=B F` prints the bytes in their order. An entry of 4 bytes `fb ff ff ff` is `0xfffffffb`, lowest byte first.
3. **Write it as a premise**, in exactly this form, directly behind `Claim.Called f [] plan E s <|` and the other premises:
   `Table.InputAt s 0x10000270#64 4 16 4 tab` : address, bytes per entry, number of entries, alignment, and `tab : List (BitVec 32)` with the entries. List ALL entries, and not one more.
   **The number of entries is the size from `readelf -sW` divided by the bytes per entry, never more.** Behind the table other bytes stand in the file. A longer list agrees with the file, too, and would hide that the code reads out of bounds. If the code can read behind the table for an input that you were asked about, stop and report that input. If only inputs that nobody asked about go there, exclude them with a premise, see point 5. If the table has no symbol, say in the letter how you found its end.
4. **The data touched** is `Claim.bytes 0x10000270#64 64`. With a struct: "in the struct or in the table". If the function also writes memory, add a premise that what it writes and the table share no byte. Without it the proof stops at the first load from the table after a store.
5. **The model** says `tab.getD i 0`, and you prove that `i` is below the number of entries. After an `and` with a mask: `Table.mask_lt`. After `cmp` and a branch: from the `guard`. If the index was itself loaded from a table, its limit follows from the entries: prove 'every entry among the first N is below M' with `decide +kernel`, for the list `tab.take N`. If nothing limits the index, the caller must promise it: a premise. Never let `getD`'s 0 stand for what the code reads behind the table.
6. **The proof.** Copy the lemmas that you need from [TableValues.lean](TableValues.lean), with its `import` lines, into your `Proof.lean`; `check` allows no file of your own.

| In Paths.lean | Lemma |
|---|---|
| `adrp`: `addrRelU true …` | `pageValue`: the page, with `by decide +kernel` |
| the `add` after it | `lowValue`: the address |
| `and` with a constant (64 bits) | `maskValue` |
| address of `ldr w, [xB, xI, lsl #k]`, or `[xB, wI, uxtw #k]` | `entryAddress`, `entryAddressW`: `Table.addr place (2^k) i` |
| the model masks 32 bits, the code 64 | `wideMask` |
| `span…` of the load | `Table.Input.span given small …` (bytes per entry = alignment) |
| `perm…` of the load | `given.read _ small`; the value is `tab[i]` |

   `small` is the proof that the index is below `tab.length`.
7. **The example** needs the table in `page`, built from `tab`, and `Platform.Linked.tableInputAt` for the premise. **From about 1000 bytes on** Lean runs out of memory if the whole range is checked in one step: mark `tab` as `@[irreducible]` and prove the range in pieces of 256 bytes, one theorem each, and join them. If the table lies on two 4096-byte pages, the example needs both.

**B. It only compares or stores the address**, for example with a function pointer. Then it is a number, and there is no premise about data. Give it a name in the statement: `def on_write : BitVec 64 := PLACE`, with the address from your program, in hexadecimal and with `#64` at the end. `pageValue` and `lowValue` give it. Lean does not know what stands there.

**What nobody checks.** Lean does not know the program file, and `check` does not compare the table. **With a wrong entry the proof still goes through, and `check` still says `CHECKED`** (tried on two functions). So compare the entries with the file once more at the end, with a second command, not with your own list.

**The letter must also say:**
- address and number of bytes of the table, where the number comes from, and that the check command did not compare them;
- the sha256 of exactly these bytes, with its command, for example `dd if=F bs=1 skip=OFFSET count=64 | sha256sum`, where OFFSET is the table's place in the file (address minus the segment's `VirtAddr` plus its `Offset`);
- how an entry is read: number of bytes, lowest first, signed or not (`0xfffffffb` is -5 for an `int`);
- every input that a premise excludes, in plain words: "Nothing is said for i > 15.";
- that the table must be in memory and readable when the function starts, and that nobody may change it during the call;
- that the theorem says "IF these bytes stand there when the function starts";
- that all these addresses hold for this program file only. After a new link they can change.

**The lemmas above do not fit:** an index with `sxtw`, an `and` of 32-bit registers, `adr`, and a load whose address stands in the instruction itself (literal).

Example: [pick](examples/pick), `return tab[x & 15];`.
