# SPDX-License-Identifier: Apache-2.0
"""Prove the private stack accesses of one scalar path.

The analysis in frame_saved selects the slots. Every proof line states the
address, permission and contents that Lean checks at the reached snapshot.
A reloaded value is the value stored before, so no slot reaches the model.
"""
import re

from . import loop_pair
from ..emit_block import _fields_ctor
from .compose import Gap
from .frame import infer
from .frame_saved import analyze
from .transfer import memory, writes

SMALL = "(by decide)"
SUM = "(by decide +kernel)"


def opened(post, *facts):
    """Unfold one snapshot before comparing fields. A plain rfl would compare whole memories."""
    name = post[1:].split()[0]
    return "by dsimp only [" + ", ".join((name, *facts)) + "]"


def adjusts_sp(row):
    return row.tag in ("addImm", "subImm") and row.fields[:3] == (1, 31, 31)


def entry(reg):
    return f"s.regs.gpr[{reg}]"


def check_size(rows, declared, *, index_bound=None):
    """Report the full size, whatever number the header gives."""
    try:
        size = infer(rows, index_bound=index_bound).size
    except Gap:
        if declared:
            raise
        # Without a frame the usual checks name the unsupported instruction.
        return
    if size != declared:
        fix = f"Write frame {size}" if size else "Write frame 0"
        raise Gap(0, "entry", "frame", f"the function uses {size} bytes below SP, the header says {declared}. {fix}.")


def compose_inputs(rows, interface):
    """A framed function also reads SP and the registers that it saves."""
    check_size(rows, interface.frame)
    inputs = dict(interface.scalar_inputs)
    if interface.frame:
        analyze(rows, interface.frame)
        inputs.update({r: entry(r) for r in range(18, 31)})
        inputs[31] = "s.regs.SP_EL0"
    return inputs


def bounded(text):
    """Give each register read its bounds proof. The default search scans the whole context."""
    return re.sub(r"(\.g|\.gpr)\[(\d+)\]", r"\1[\2]'(by decide)", text)


class Slots:
    def __init__(self, rows, size):
        self.plan, _ = analyze(rows, size)
        self.size = size
        self.snaps = ["(initial s)"]
        self.loads = ""
        self.arguments = {}
        self.slots = {}

    def begin(self, index, words, values, read):
        self.index, self.words, self.values, self.read = index, words, values, read

    def _place(self, k):
        return f"(bottom s + BitVec.ofNat 64 {k})"

    def _value(self, reg):
        if reg == 31:
            return "0#64"
        value = self.values.get(reg, entry(reg))
        return value if value.isidentifier() else f"({value})"

    def start(self):
        return [f"have sp0 : {self.snaps[0]}.sp = bottom s + BitVec.ofNat 64 {self.size} :=",
                "  FrameSlots.top _ _",
                f"have mem0 : Versions.Effect (initial s).V {self.snaps[0]}.V (bottom s) {self.size} :=",
                "  fun _ _ => rfl"]

    def _store(self, i, word, access, pre, post, address, k):
        lines, new = [], []
        kit = "IsaWitness.Forms.Impl.LdstKit.storeData 64"
        for j, reg in enumerate(access.lanes):
            value = self._value(reg)
            proof = "by simp [IsaWitness.Forms.Impl.LdstKit.storeData, KitL1.onGpr]"
            if reg != 31:
                lines += [f"have held{i}_{j} : {pre}.g[{reg}] = {value} := {self.read(i, reg)}"]
                proof = f"(Versions.storeReg {pre}.g {reg} {SMALL}).trans held{i}_{j}"
            lines += [f"have data{i}_{j} : {kit} {reg} (KitL1.onGpr {pre}.g) = {value} :=", f"  {proof}"]
            new.append((k + 8*j, value))
        size = 8 * len(access.lanes)
        raw = [f"({kit} {reg} (KitL1.onGpr {pre}.g))" for reg in access.lanes]
        data = f"KitStp.stpLE {raw[0]} {raw[1]}" if len(raw) == 2 else f"Sail.BitVec.castWidth (m := 8 * 8) {raw[0]}"
        lines += [f"have view{i} : {post}.V = patch {pre}.V {address} {size}",
                  f"    (fun j => ({data}).extractLsb' (8 * j) 8) := rfl"]
        if len(new) == 2:
            lines += [f"have new{i} := FrameSlots.storePair (V := {pre}.V) data{i}_0 data{i}_1 loc{i}"]
            facts = [f"new{i}.1", f"new{i}.2"]
        else:
            lines += [f"have new{i} := FrameSlots.storeWord (V := {pre}.V) data{i}_0 loc{i}"]
            facts = [f"new{i}"]
        kept = {}
        for (at, value), fact in zip(new, facts, strict=True):
            kept[at] = value
            lines += self._slot(i+1, at, value, post, f"by rw [view{i}]; exact {fact}")
        for at, value in self.slots.items():
            if at not in kept:
                fact = f"FrameSlots.carry slot{i}_{at} {SMALL} {SMALL} loc{i} _"
                lines += self._slot(i+1, at, value, post, f"by rw [view{i}]; exact {fact}")
                kept[at] = value
        lines += [f"have mem{i+1} : Versions.Effect (initial s).V {post}.V (bottom s) {self.size} :=",
                  f"  by rw [view{i}]; exact FrameSlots.effect mem{i} {SMALL} {SMALL} loc{i} _"]
        self.slots = kept
        return lines

    def _slot(self, i, k, value, snap, proof):
        return [f"have slot{i}_{k} : Saved.Spill {snap}.V {self._place(k)} 8 {value} :=", f"  {proof}"]

    def _carry(self, i, pre, post):
        lines = [f"have view{i} : {post}.V = {pre}.V :=", f"  {opened(post)}"]
        for k, value in self.slots.items():
            lines += self._slot(i+1, k, value, post, f"by rw [view{i}]; exact slot{i}_{k}")
        return [*lines, f"have mem{i+1} : Versions.Effect (initial s).V {post}.V (bottom s) {self.size} :=",
                f"  by rw [view{i}]; exact mem{i}"]

    def _sp(self, i, k, snap, proof):
        return [f"have sp{i+1} : {snap}.sp = {self._place(k)} :=", f"  {proof}"]

    def step(self, i, word, row, mem):
        """Facts at the snapshot after this instruction, and any reloaded registers."""
        pre = self.snaps[i]
        access = self.plan.accesses.get(word)
        if mem and (access is None or access.bound is not None or access.width != 8):
            raise Gap(word, row.tag, "spill", "expected a full 64-bit slot at a fixed offset")
        loaded, lines = [], []
        if access and not access.store:
            k = access.offset + self.size
            names = [f"lo{word}", f"hi{word}"] if len(access.lanes) == 2 else [f"d{word}"]
            for j, (reg, name) in enumerate(zip(access.lanes, names, strict=True)):
                if k + 8*j not in self.slots:
                    raise Gap(word, row.tag, "spill", "slot has no value on this path")
                value = self.slots[k + 8*j]
                self.arguments[name] = value
                self.loads += f" {value}"
                loaded.append((reg, value))
        post = f"(path{self.index}.after{word} img (initial s){self.loads})"
        self.snaps.append(post)
        g = pre + ".g" if i else "s.regs.gpr"
        depth = self.plan.depth[word]
        after = depth
        if adjusts_sp(row):
            amount = row.fields[3] << (12 * row.fields[4])
            down = row.tag == "subImm"
            after = depth + (amount if down else -amount)
            rule = "lower" if down else "move"
            lines += self._sp(i, self.size - after, post,
                              f"(KitL1.addSubImmU_val64 _ _ _ rfl).trans (FrameSlots.{rule} sp{i} {SUM})")
        elif access:
            lines += self._access(i, word, row, access, pre, post)
            wb = memory(row)[4]
            if row.tag.endswith("Pre"):
                after = depth - wb
                lines += self._sp(i, self.size - after, post, f"loc{i}")
            elif wb is not None:
                after = depth - wb
                lines += self._sp(i, self.size - after, post, f"FrameSlots.move sp{i} {SUM}")
        if after == depth:
            lines += self._sp(i, self.size - depth, post, f"{opened(post)}; exact sp{i}")
        # A slot below SP is free again.
        self.slots = {k: v for k, v in self.slots.items() if k >= self.size - after}
        if not (access and access.store):
            lines += self._carry(i, pre, post)
        if access or adjusts_sp(row):
            target = g
            for reg, value in loaded:
                target += f".setIfInBounds {reg} {value}"
                target = f"({target})"
            proof = opened(post, *(["ByteAccess.savePair"] if row.tag == "stpPre" else []), *([] if i else ["initial"]))
            if len(loaded) == 1:
                reg, _ = loaded[0]
                proof = f"congrArg (fun z => {g}.setIfInBounds {reg} z) (Transfer.loadX _)"
            lines += [f"have write{i} : {post}.g = {target} :=", f"  {proof}"]
        saved = {f"({entry(r)})" for r in range(18, 31)}
        return lines, [(reg, None if value in saved else value) for reg, value in loaded]

    def _access(self, i, word, row, access, pre, post):
        k = access.offset + self.size
        lanes = len(access.lanes)
        _, _, _, disp, wb = memory(row)
        lines = []
        if row.tag == "stpPre":
            address = f"({pre}.sp + LoadStore.StpPre.offset {_fields_ctor(row)})"
        elif row.tag.endswith("Post"):
            address = f"{pre}.sp"
        else:
            address = f"({pre}.sp + BitVec.ofInt 64 ({disp}))"
        where = f"sp{i}" if row.tag.endswith("Post") else f"FrameSlots.move sp{i} {SUM}"
        lines += [f"have loc{i} : {address} = {self._place(k)} :=", f"  {where}"]
        align = loop_pair.alignment(row) if lanes == 2 else 8
        lines += [f"have acc{i} := FrameSlots.grantAt grant {k} {8*lanes} {align} {SMALL} {SMALL} {SMALL} loc{i}",
                  f"have span{word} := acc{i}.1"]
        live = self.size - self.plan.depth[word]
        lines += [f"have stack{word} : stackOK {pre}.sp 31 := FrameSlots.aligned grant {live // 16} {SMALL} sp{i}"]
        if access.store:
            return [*lines, f"have perm{word} := acc{i}.2",
                    *self._store(i, word, access, pre, post, address, k)]
        rule = "readPair" if lanes == 2 else "readWord"
        slots = " ".join(f"slot{i}_{k + 8*j}" for j in range(lanes))
        return [*lines, f"have perm{word} := FrameSlots.{rule} grant {SMALL} loc{i} {slots}"]

    def finish(self, program, n):
        """Run the path with the collected facts. Then state what the caller gets back."""
        names = program.arguments(program.paths[self.index])
        given = " ".join(self.arguments.get(name, name) for name in names)
        end = self.snaps[n]
        return ["obtain ⟨u,pathRun,cursor,snap,log⟩ :=",
                f"  path{self.index}.body l good det s (stackScope s) (initial s) {given} s start (startSnap s)",
                f"have spEnd : {end}.sp = s.regs.SP_EL0 := sp{n}.trans (FrameSlots.top _ _).symm",
                f"have memEnd := mem{n}"]

    def restored(self, rows):
        """Cases for the registers whose entry values came back from the frame."""
        n = len(self.words) - 1
        changed = sorted({r for i in self.words for r in writes(rows[i]) if 18 < r < 31})
        lines = []
        for r in changed:
            # The analysis found every one of these restored on this path.
            lines += [f"  by_cases e{r} : j = {r}", f"  · subst e{r}", f"    exact {self.read(n, r)}"]
        return lines
