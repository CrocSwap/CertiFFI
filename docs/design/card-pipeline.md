# Proving a function card in CertiFFI

Start by trying to build two entries for the proposed card. Give them the same public inputs and two distinct valid secrets. Check every entry premise on both states and the public relation between them. Repeat whenever the image, scope or contract changes. This catches impossible premises before several teams prove results that nobody can apply.

The steps below describe dependencies. Run the builder in step 7 as soon as the image and calling convention are available. The signer illustrates the interfaces. A new program supplies its own layout, input representation, meaning and deployment evidence.

## 1. Pin the image

Record the linked image, digest, toolchain and target model revisions. Bind function ranges, entry points, read-only data and relocations to those bytes. Relinking can change a call target or a page-relative address even when the source stays the same.

## 2. Generate the walk

Run `tools/walk_gen` on the pinned listings to generate Lean walks, region skeletons and optional instruction blocks. Split at calls, branches and returns. Generic Lean rules check the generated steps against the machine model. Leave an explicit obligation for any unsupported instruction.

Use the entry descriptor to specialize the generated hypotheses. The proposed next step is to generate contract skeletons and a common hypothesis vocabulary from the listing and descriptor together. A stack store needs a writable span at its computed address. A private spill also needs coverage of every physical destination byte by the secret set. Check these requirements at the actual visit to the store. A public pointer alone says nothing about the value loaded through it.

## 3. Prove the function meaning

The program author supplies the mathematical specification, representation of inputs and outputs, and loop invariants. Relate the walk’s register and memory snapshots to those values. Specify which bytes may change and which registers survive the call.

## 4. Compose calls

Start with leaves. Check the linked target, establish the child’s preconditions and resume at the caller’s continuation using the child’s return facts. Carry saved registers and live memory across the call. At a loop, prove the invariant on entry and every back edge, then justify the exit and iteration count.

## 5. Check constant time per function

For CT0, prove that two runs take equal cycle counts and have equal observations after erasing data values. Include control flow and observed addresses. Carry the public relation through calls and loops. Recover agreement at a join only from proved equalities, such as a pointer restored from an unchanged public slot.

For CT1, check each instruction against the pinned DIT table or a justified architectural rule. For CT2, account for register, flag and memory residue, vector use and restoration of execution controls at actual returns. A wrapper can discharge shared cleanup obligations when the children’s write footprints fit its scrubbed region and declared outputs.

## 6. State the card

Let `X` name the caller and deployment requirements. Let `Y` describe the promised result, allowed writes, preserved state and return behavior. Quantify over executions from every admitted entry. State the initial public relation and allowed exit differences for a two-run claim. Keep mathematical and platform assumptions visible. A proof of return alone does not show that a particular success branch ran.

## 7. Build and exercise a joint instance

The reusable API lives in `CertiFFI.Card.Entry`. A `Descriptor` supplies `pc`, `sp`, a 31-register `gpr` vector and a physical `key` buffer with a natural-number base and byte count. The program binds the pinned image and layout to a mapped source state and prepares the public arguments once.

- `Buffer.install` overlays bytes indexed from zero. `inside` and `outside` describe the half-open range. Prove that each changed byte lies on a writable data page. `HeapEdit.translation` uses backing and page-table separation to preserve descriptor reads.
- `Descriptor.init` sets PC, SP_EL0 and GPRs from the descriptor and fixes DIT = 1, SSBS = 1 and BTYPE = 0. `d.build seed bytes` installs the secret on that initialized state. `regs`, `choiceState`, `choiceOcc`, `readback` and `outside` expose the result.
- `Descriptor.walk` transports the translation facts. `dataBacked` needs the target endianness proof. `accessOK` applies the platform’s access invariant along the extended walk. Each program must supply that invariant and show that its virtual arguments reach the selected physical buffers.
- Apply `Descriptor.pair` to the same seed and descriptor with two byte functions. Supply secret coverage and an index inside the buffer where the bytes differ. Check that the physical secret policies coincide and that every required public location agrees.

In the signer, `Shared.seed` overlays a common zero digest. `Shared.state i` is `Shared.descriptor.build Shared.seed (Shared.keyBytes i)` for `i : Fin 2`. The keys encode 1 and 2. `Shared.range` checks validity. `Shared.keyByte`, `messageByte`, `user`, `resident`, `system` and `env` support `Shared.x`. Supply `Shared.core` and `Shared.acc` alongside it. Exercise each child contract on both entries, using its reached state and the same input index throughout.

## 8. Bound the run and replay it

Derive the run-length bound from the composed walk, including calls, loops and retries. Use one counted path for the bound and replay. Index repeated PCs by visit. At each visit establish the instruction, permissions and replay rule from that prefix. A verifier reached only after a successful attempt needs evidence of that branch on the same path. Record any missing premise explicitly.

## 9. Land the checked result

Regenerate image facts from the pin, merge the current main branch and run a full `lake build` in a real checkout. Run the repository’s soundness and layering checks on the exact candidate and land through the fleet tool. Report the main commit, exercised premises and remaining assumptions. Keep generated image data out of version control.
