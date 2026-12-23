# SPDX-License-Identifier: Apache-2.0
"""Emit the final checked RET for one path from a composed execution."""
from ..encodings import Row, decode, require
from ..kernel_encodings import ALL_ENCODINGS


def emit_exit(rows, ret_index, *, out, run, cursor, snap, log, saved, post, cost,
              loaded="l", good="good", det="det", low="low", lr="lr"):
    """Render a proof in a scope importing CertiFFI.Card.Entry.CallSafety.Finish.

    The index is in the complete listing. Reachability comes from the Lean
    run and cursor, not from the position of a RET in the decoded words.
    All keyword arguments are Lean expressions. The count proof relates
    the reached prefix plus one to the requested (possibly symbolic) cost.
    """
    require(type(ret_index) is int and 0 <= ret_index < len(rows),
            f"word {ret_index}: terminal: missing return site")
    row = rows[ret_index]
    require(isinstance(row, Row) and type(row.word) is int,
            f"word {ret_index}: terminal: missing decoded instruction")
    where = f"word {ret_index} {row.tag}: terminal"
    require(row == decode("terminal", ret_index, row.word, ALL_ENCODINGS),
            f"{where}: decoded row mismatch")
    require(row.tag == "ret" and row.fields == (30,), f"{where}: expected RET X30")
    return f"""exact CertiFFI.Card.Entry.CallSafety.Finish.atRet (i := {ret_index}) (out := {out})
  ({loaded}) ({good}) ({det}) (by decide +kernel)
  ({run}) ({cursor}) ({snap}) ({log}) ({low}) ({lr})
  ({saved}) ({post}) ({cost})"""
