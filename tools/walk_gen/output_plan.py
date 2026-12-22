# SPDX-License-Identifier: Apache-2.0
"""One inventory for generation, import closure and targeted builds."""
from graphlib import TopologicalSorter
from pathlib import PurePosixPath
import re

from .encodings import require


def checked_path(name):
    require(isinstance(name, str) and re.fullmatch(r"(?:[A-Za-z_]\w*/)*[A-Za-z_]\w*\.lean", name),
            f"invalid generated module {name}")
    return PurePosixPath(name)


class OutputPlan:
    """Render each definition once. A target is a set of roots plus imports.

    Ordinary and incoming groups name outputs requested directly by a caller.
    Support files are included by import. The full registry includes every
    group, even modules used only by the standalone pilot.
    """

    def __init__(self, inputs):
        self.inputs = inputs
        self.files = {}
        self.common = set()
        self.ordinary = {s: set() for s in inputs.roots}
        self.incoming = {s: set() for s in inputs.roots}
        self.children = {s: set() for s in inputs.roots}
        self.expand = set()
        self.leaves = set()
        self.entries = {s: set() for s in inputs.roots}
        self._pilot = set()
        self._deps = None

    def add(self, path, text, *, owner=None, incoming=False, common=False, entry=False):
        checked_path(path)
        require(self._deps is None, "closed output plan")
        require(path not in self.files, f"duplicate module {path}")
        require(isinstance(text, str) and text.strip(), f"empty module {path}")
        require(not (common and owner is not None), "ambiguous output group")
        require(not entry or (owner is not None and not incoming), "invalid entry owner")
        if owner is not None:
            require(owner in self.ordinary, f"unknown output owner {owner}")
            (self.incoming if incoming else self.ordinary)[owner].add(path)
            if entry:
                self.entries[owner].add(path)
        else:
            require(not incoming, "incoming module needs a root")
            if common:
                self.common.add(path)
        self.files[path] = text

    def schedule(self, plans, *, expand=None, leaves=()):
        """Add edges from the validated call schedules, including leaf roots."""
        require(self._deps is None and plans.keys() == self.ordinary.keys(), "incomplete call schedule")
        self.expand = set(plans if expand is None else expand)
        self.leaves = set(leaves)
        require(self.expand | self.leaves <= plans.keys(), "unknown schedule group")
        for sym, plan in plans.items():
            for _, child in plan.calls:
                require(child in plans, f"unknown child {child}")
                self.children[sym].add(child)

    def share(self, path, owners):
        require(self._deps is None and path in self.files, "unknown shared output")
        for owner in owners:
            require(owner in self.ordinary, f"unknown output owner {owner}")
            self.ordinary[owner].add(path)

    def pilot(self, path, text):
        """Only entry and record modules can be shared with the frozen pilot."""
        require(self._deps is None and path not in self._pilot, f"duplicate pilot module {path}")
        self._pilot.add(path)
        if path not in self.files:
            self.add(path, text)
            return
        require(re.fullmatch(r"(?:Card/CTKernel/Standalone/\w+Entry|CTKernel/Gen/\w+Record\d+)\.lean", path)
                and self.files[path] == text, f"conflicting pilot module {path}")

    def close(self, prebuilt=()):
        """Check generated imports against producers, never files left on disk.

        Prebuilt names are supplied by the walk and CT0 producers. Tracked
        hand-written imports remain the responsibility of Lean.
        """
        require(self._deps is None, "closed output plan")
        require(all(self.ordinary.values()), "missing ordinary root")
        prefix = self.inputs.function + "."
        modules = {prefix + path[:-5].replace("/", "."): path for path in self.files}
        external = {prefix + str(checked_path(p))[:-5].replace("/", ".") for p in prebuilt}
        require(modules.keys().isdisjoint(external), "duplicate prebuilt module")
        managed = (self.inputs.card + ".Standalone.", self.inputs.gen + ".")
        deps = {}
        for path, text in self.files.items():
            imports = set()
            for line in text.splitlines():
                if "import" not in line or not re.match(r"\s*(?:public\s+)?import\b", line):
                    continue
                match = re.fullmatch(r"\s*(?:public\s+)?import\s+([\w.]+)\s*", line)
                require(match, f"unsupported generated import in {path}: {line}")
                name = match[1]
                if name in modules:
                    imports.add(modules[name])
                elif name.startswith(managed):
                    require(name in external, f"missing generated import {name} in {path}")
            deps[path] = tuple(sorted(imports))
        self.call_order = tuple(TopologicalSorter(self.children).static_order())
        self.order = tuple(TopologicalSorter(deps).static_order())
        self._deps = deps
        return self

    def select(self, roots, *, incoming=False):
        require(self._deps is not None, "open output plan")
        roots = tuple(roots)
        require(len(set(roots)) == len(roots) and set(roots) <= self.ordinary.keys(),
                "expected distinct registered roots")
        require(roots or not incoming, "incoming sites require roots")
        selected = set(self.common)
        # Every reachable callee contributes its entry and live bounds.
        # Only direct chains, leaf adapters and incoming projections request
        # full callee bodies. Imports below supply any remaining prerequisites.
        active = set(roots)
        wanted = set(roots)
        for sym in reversed(self.call_order):
            if sym not in wanted:
                continue
            wanted.update(self.children[sym])
            selected.update(self.entries[sym])
            if not (incoming or sym in active or sym in self.leaves):
                continue
            if sym in self.expand:
                active.update(self.children[sym])
            selected.update(self.ordinary[sym])
            if incoming:
                selected.update(self.incoming[sym])
        for path in reversed(self.order):
            if path in selected:
                selected.update(self._deps[path])
        return {p: self.files[p] for p in self.order if p in selected}

    def registered(self):
        require(self._deps is not None, "open output plan")
        return {p: self.files[p] for p in self.order}
