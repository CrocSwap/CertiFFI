# SPDX-License-Identifier: Apache-2.0
"""An independent owner renders a linked leaf without borrowing Signer names."""
from dataclasses import replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from .ct0_route import analyze, listings, render_routes
from .function_components import render_components
from .function_spec import FunctionSpec
from .program import Program, discover, program

OTHER = Program("CertiFFI.Programs.Example", entry="entry", roots=("leaf",),
                result_x0=("entry",), result_module="Card.Outcome", runtime_module="System")


def listing():
    return {"functions": [
        {"name": "entry", "start_addr": 0, "words": [
            {"word": 0x94000008, "relocs": [{"type": "R_AARCH64_CALL26", "target": "leaf"}]},
            {"word": 0xD65F03C0}]},
        {"name": "leaf", "start_addr": 32, "words": [{"word": 0xD65F03C0}]}]}


class ProgramTests(unittest.TestCase):
    def test_law_namespaces(self):
        from .function_sequence import law_open
        with OTHER.rendering(), self.assertRaisesRegex(ValueError, "missing law namespaces"):
            law_open()
        with replace(OTHER, law_opens=("Demo.Math", "Demo.Table")).rendering():
            self.assertEqual(law_open(), "open Demo.Math Demo.Table\n")
        with self.assertRaises(ValueError):
            replace(OTHER, law_opens=("Demo.Math\nopen Other",))

    def test_second_owner(self):
        table = listings(listing())
        kernel = SimpleNamespace(rows={s: fn.rows for s, fn in table.items()},
                                 frames={"leaf": 0}, edges={("entry", 0): "leaf"})
        self.assertEqual(OTHER.reachable(kernel), {"entry", "leaf"})
        with OTHER.rendering():
            files = render_components(kernel, {"leaf": 32}, [FunctionSpec("leaf", (), 0, ("x0",))],
                                      roots=OTHER.roots, field=(), sources={"leaf": ("Leaf", "Leaf.contract")})
            routes = render_routes(listing())
        self.assertIn(OTHER.card + ".Standalone", files["Card/CTKernel/Standalone/LeafEntry.lean"])
        self.assertIn(OTHER.gen + ".Leaf", routes["LeafDecode"])
        self.assertIn(OTHER.card + ".CT0PlanPayload", routes["EntryRoute"])
        self.assertEqual(render_routes(listing(), inputs=OTHER), routes)
        for text in [*files.values(), *routes.values()]:
            self.assertNotIn("CertiFFI.Programs.Signer", text)
            self.assertNotIn("{program()", text)

    def test_result_register_policy(self):
        table = listings(listing())
        plans = analyze(table, inputs=OTHER)
        self.assertEqual(plans["entry"].public[-1], {0, 30})
        self.assertEqual(plans["leaf"].public[-1], {30})
        self.assertEqual(analyze(table, inputs=replace(OTHER, result_x0=()))["entry"].public[-1], {30})

    def test_closure(self):
        graph = SimpleNamespace(rows={"entry": (), "leaf": ()}, edges={("entry", 0): "leaf"})
        for inputs in (replace(OTHER, roots=()), replace(OTHER, roots=("leaf", "unused")),
                       replace(OTHER, entry="missing")):
            with self.assertRaises(ValueError):
                inputs.reachable(graph)
        del graph.rows["leaf"]
        with self.assertRaisesRegex(ValueError, "missing linked listing"):
            OTHER.reachable(graph)

    def test_nested_exception_restores_owner(self):
        old = program()
        with OTHER.rendering():
            with self.assertRaisesRegex(ValueError, "bad"):
                with old.rendering():
                    self.assertIs(program(), old)
                    raise ValueError("bad render")
            self.assertIs(program(), OTHER)
            self.assertEqual(program().result, OTHER.namespace + ".Function.Card.Outcome")
            self.assertEqual(program().runtime, OTHER.namespace + ".System")
        self.assertIs(program(), old)

    def test_standalone_dispatch(self):
        with TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            with self.assertRaisesRegex(ValueError, "select a program"):
                discover(root)
            path = root / "CertiFFI/Programs/Example/Checks/walk_inputs.json"
            path.parent.mkdir(parents=True)
            path.write_text(json.dumps(dict(namespace="CertiFFI.Programs.Other")))
            with self.assertRaisesRegex(ValueError, "namespace differs"):
                discover(root)
            path.write_text(json.dumps(dict(namespace=OTHER.namespace)))
            self.assertEqual(discover(root).namespace, OTHER.namespace)
            second = root / "CertiFFI/Programs/Other/Checks/walk_inputs.json"
            second.parent.mkdir(parents=True)
            second.write_text(json.dumps(dict(namespace="CertiFFI.Programs.Other")))
            with self.assertRaisesRegex(ValueError, "select a program"):
                discover(root)
            self.assertEqual(Program.read(second).namespace, "CertiFFI.Programs.Other")

    def test_owner_listing_roles(self):
        from .record_body_env import emit_body_env
        with OTHER.rendering(), self.assertRaisesRegex(ValueError, "missing listing role"):
            emit_body_env()
        roles = (("scalar_base", "small_base"), ("field_base", "wide_base"),
                 ("point_base", "point_base"), ("sign", "entry"))
        with replace(OTHER, roles=roles).rendering():
            src = emit_body_env()
            self.assertIn("Gen.Entry.listing", src)
            self.assertIn("Gen.WideBase.listing", src)
            self.assertNotIn("CtEcdsa", src)
            self.assertNotIn("Signer", src)

    def test_profile(self):
        with TemporaryDirectory() as root:
            path = Path(root) / "program.json"
            data = dict(namespace=OTHER.namespace, entry="entry", roots=["leaf"],
                        roles={"table": "leaf"}, fixed={"leaf": [3]})
            path.write_text(json.dumps(data))
            cfg = Program.read(path)
            self.assertEqual(cfg.role("table"), "leaf")
            self.assertEqual(dict(cfg.fixed)["leaf"], (3,))
            for bad in (dict(namespace="Bad\\nimport X"), dict(roots=["x","x"]), dict(roles={"unknown":"x"}),
                        dict(fixed={"x": [True]}), dict(counted=["leaf"]), dict(alignments=[[]]),
                        dict(result_module="../Wrong"), dict(roots="leaf"), dict(unused=[])):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    path.write_text(json.dumps({**data, **bad}))
                    Program.read(path)
            path.write_text('{"namespace":"x","namespace":"y"}')
            with self.assertRaisesRegex(ValueError, "duplicate"):
                Program.read(path)
