# SPDX-License-Identifier: Apache-2.0
"""Kernel listings shared within one generation run, after relocation."""

import json
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path
from typing import Tuple

from .emit_walk import detect_back_edges
from .encodings import Row, decode, require_targets
from .kernel_encodings import ALL_ENCODINGS


@dataclass(frozen=True)
class Decoded:
    rows: Tuple[Row, ...]

    def require_targets(self, symbol):
        require_targets(self.rows, symbol)

    @cached_property
    def loops(self):
        return tuple(detect_back_edges(self.rows))

    @cached_property
    def straight(self):
        return not self.loops and not any(r.flow in ("branch", "jump", "jumpReg", "callReg") for r in self.rows)


class Listings:
    """Decode on demand so each consumer still selects symbols and handles errors.

    Only word decoding is shared. Each route checks the original relocation
    records, including on a cache hit. No results survive the run.
    """

    def __init__(self, data):
        self.functions = data["functions"]
        self._decoded = {}

    @classmethod
    def load(cls, source):
        if isinstance(source, cls):
            return source
        return cls(json.loads(Path(source).read_text(encoding="utf-8")))

    def decoded(self, fn):
        sym, words = fn["name"], fn["words"]
        # Standalone walk and CT0 allow repeated names. A name alone cannot
        # identify a listing, and route's duplicate check is a separate rule.
        previous = self._decoded.get(sym)
        if previous is not None and len(previous.rows) == len(words) and all(
            type(w["word"]) is int and w["word"] == row.word
            for w, row in zip(words, previous.rows)
        ):
            return previous
        rows = tuple(decode(sym, i, w["word"], encodings=ALL_ENCODINGS, allow_dit_sys=True)
                     for i, w in enumerate(words))
        result = Decoded(rows)
        self._decoded[sym] = result
        return result
