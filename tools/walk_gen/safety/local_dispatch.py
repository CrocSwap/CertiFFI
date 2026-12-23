# SPDX-License-Identifier: Apache-2.0
"""Bind the checked two-word fill/read schedule to a scalar header."""
from . import local_run
from .compose import Gap, compose
from .frame import infer
from .local_array import index_bound


def matches(rows):
    return local_run.matches(rows)


def plan(rows, interface):
    rows = tuple(rows)
    if not matches(rows):
        raise Gap(0, "local", "binding", "expected two-word stack fill and lookup")
    if (interface.length is not None or interface.inputs != (0, 1)
            or interface.result != 0 or interface.input_bits != (64, 64)
            or interface.result_bits != 64):
        raise Gap(0, "local", "binding", "expected two 64-bit inputs x0 x1 and result x0")
    infer(rows, interface.frame, index_bound=index_bound)
    return compose(rows, inputs={**interface.scalar_inputs, 31: "sp"}, local_read=7)
