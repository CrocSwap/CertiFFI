# Tables and addresses in the program file

An `adrp`, mostly with an `add` after it, builds an address in the program file. `listing` says "It starts from a place in the program file". Look first at what the code does with the address.

**First look at the load.** Not every load with an index register can be taken: some operands, for example `sp` as base or `xzr` as index, can be refused. `listing` says at once when `paths` does not take an instruction. Do not edit the generated files to get around that. Stop there, or report it.

**A. It loads from it: a table.**
1. **Is it constant?** `readelf -lW F`: the table must lie in ONE `LOAD` segment without `W` in its flags. The same output shows `GNU_RELRO`: the table must not lie in its range, for the startup code writes there. `readelf -SW F`: not in `.data`, `.data.rel.ro`, `.got`, `.bss`. `readelf -rW F`: no relocation inside. If one of these fails, it is no constant table. If it is a variable that the program may change, see [Variables of the program](memory.md#variables-of-the-program). Otherwise stop and report it: that is a protection, see chapter 1. `check --constant` tests this once more. If the type is `DYN`, read [any-address.md](any-address.md#a-table-of-the-file), too: the claim is another one there, and the function may not call others.
2. **Read it.** `readelf -sW F` gives address and size of a name (a table that gcc made itself has a name such as `CSWTCH.5`). A name can occur several times: go by the address that `adrp` and `add` make. `objdump -s --start-address=A --stop-address=B F` prints the bytes in their order. An entry of 4 bytes `fb ff ff ff` is `0xfffffffb`, lowest byte first.
   **Can `memory` describe the function?** Then name the table in the description, see [memory.md](memory.md#a-table-of-the-program-file). `memory` writes the claim, the rules for the loads and the example. The steps below are for the other functions.
3. **Write the claim with the table in it**, so that `check` compares the bytes with the program file:
   `CertifiedWith [] 0#64 [table] code [] blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack steps value`
   and before it `def table : Constant := ⟨0x10000270, [3, 0, 0, 0, …]⟩`: the address and ALL bytes, as `objdump` prints them, no entry of 4 bytes. The first `[]` stays empty, and `0#64` is the load address. The one behind `code` is for called functions: `[OpenDoor.g.code]` if you give `--callee g`, else it stays empty. Then your list of tables also has every table that a called function reads. The rest is as in `Certified`. The example [pick](examples/pick) has the whole statement for a function without structs and arrays. Copy it from there, with the proof of each field.
   Then add `--constant tab` to the check command, with the name from `readelf -sW`. For several tables give the option once for each, in the order of the list. If the file has no name for the table, or two tables have the same name, write `--constant tab=0x10000270:64`: address and number of bytes. Say in the letter how you found them.
   **`check --constant` does not take every case.** Then see "The way without `--constant`" below.
4. **The data touched** is part of the claim: the function reads only its structs, its arrays, its stack and the constants, and no constant shares a byte with what it writes or with its stack.
5. **The model** says `table.word (4 * i) 4`, the entry of 4 bytes at distance `4 * i`, and you prove that `i` is below the number of entries. After an `and` with a mask: `Table.mask_lt`. After `cmp` and a branch: from the `guard`. If the index was itself loaded from a table, its limit follows from the entries: prove 'every entry among the first N is below M' with `decide +kernel`. If nothing limits the index, the caller must promise it: a condition in `allowed`. Never let the 0 that Lean uses behind the end of a list stand for what the code reads behind the table.
6. **The proof.** Copy the lemmas that you need from [TableValues.lean](TableValues.lean), with its `import` lines, into your `Proof.lean`; `check` allows no file of your own.

| In Paths.lean | Lemma |
|---|---|
| `adrp`: `addrRelU true …` | `pageValue`: the page, with `by decide +kernel` |
| the `add` after it | `lowValue`: the address |
| `and` with a constant (64 bits) | `maskValue` |
| address of `ldr w, [xB, xI, lsl #k]`, or `[xB, wI, uxtw #k]` | `entryAddress`, `entryAddressW`: `Table.addr place (2^k) i` |
| the model masks 32 bits, the code 64 | `wideMask` |
| `span…` of the load | `SpanAt.narrow` from the area of the whole table, see `span` in the example |
| `perm…` of the load | `given.entry … small`; the value is `table.word (4 * i) 4` |

   `given` says that the bytes stand in memory. `small` is the proof that the index is below the number of entries.
7. **The example** needs the table in `page`, built from `table.bytes`, and `Platform.Linked.tableInputAt`. It stands in Proof.lean, because `CertifiedWith` contains it (`satisfiable`). **From about 1000 bytes on** Lean runs out of memory if the whole range is checked in one step: mark the table as `@[irreducible]` and prove the range in pieces of 256 bytes, one theorem each, and join them. If the table lies on two 4096-byte pages, the example needs both.

**B. It only compares or stores the address**, for example with a function pointer. Then it is a number, and there is no premise about data. Give it a name in the statement: `def on_write : BitVec 64 := PLACE`, with the address from your program, in hexadecimal and with `#64` at the end. `pageValue` and `lowValue` give it. Lean does not know what stands there.

**What `check --constant` does.** It reads the bytes from the program file itself, and the kernel compares them with those in your statement. One wrong byte, another address or a table too many is refused. It also refuses a table
- in memory that the program can write, or that shares a page of 65,536 bytes with another segment or with memory that the loader writes first. A program linked for pages of 4,096 bytes (`-z max-page-size=4096`) can fail here;
- that lies partly behind the bytes that the file has for its segment, or shares a byte with the function or with one that you name with `--callee`.

**What nobody checks:** that these bytes still stand there when the function is called. The program itself, its start code or a debugger can change the rights of a page and then the bytes. The answer of `check` says so. And nobody compares your model with what the person wants.

**The letter must also say:**
- the name, the address and the number of bytes of each table, and that `check` compared them with the program file. If you gave the address and the length yourself, say so, and where they come from;
- how an entry is read: number of bytes, lowest first, signed or not (`0xfffffffb` is -5 for an `int`);
- every input that a condition excludes, in plain words: "Nothing is said for i > 15.";
- that the theorem speaks only of calls for which these bytes are in memory and can be read when the function starts, and that nobody may change them during the call;
- that all these addresses hold for this program file only. After a new link they can change.

**The way without `--constant`.** Without `--joint`, `check --constant` refuses
- in a file that Linux loads at any address (type `DYN`): a function that calls others or signs its return address, more than 16 tables, and `--never`;
- a function whose proof uses `--assumed` or `--library`, or `--callee` and `--never` at once;
- more than 16,384 bytes in all;
- any claim other than `CertifiedWith`, or for type `DYN` `Claim.Anywhere` with `WorksWith`. So a claim of your own can't have a table there yet. For a function that signs its return address (`paciasp`) take the [joint claim](joint-claim.md), with `--joint`.

For a file with fixed addresses you can then make the table a premise of a statement of your own (chapter 4), directly behind `Claim.Called f [] plan E s <|` and the other premises:
`Table.InputAt s 0x10000270#64 4 16 4 tab` : address, bytes per entry, number of entries, alignment, and `tab : List (BitVec 32)` with the entries. **The number of entries is the size from `readelf -sW` divided by the bytes per entry, never more.** Behind the table other bytes stand in the file. A longer list agrees with the file, too, and would hide that the code reads out of bounds.
- The data touched is `Claim.bytes 0x10000270#64 64`. If the function also writes memory, add a premise that what it writes and the table share no byte.
- The model says `tab.getD i 0`. For the load, `span…` is `Table.Input.span given small …` (bytes per entry = alignment), and `perm…` is `given.read _ small`; the value is `tab[i]`.
- **`check` then does not compare the table. With a wrong entry the proof still goes through, and `check` still says `CHECKED`** (tried on two functions). So compare the entries with the file once more at the end, with a second command, not with your own list.
- The letter must say that the check command did not compare these bytes, that the theorem says "IF these bytes stand there when the function starts", and the sha256 of exactly these bytes, with its command, for example `dd if=F bs=1 skip=OFFSET count=64 | sha256sum`, where OFFSET is the table's place in the file (address minus the segment's `VirtAddr` plus its `Offset`).

**The lemmas above do not fit:** an index with `sxtw`, an `and` of 32-bit registers, `adr`, and a load whose address stands in the instruction itself (literal).

Examples: [pick](examples/pick), `return tab[x & 15];`, checked with `--constant tab`, and [hexdigit](examples/hexdigit), the same in a shared library, checked with `--constant hextab`.
