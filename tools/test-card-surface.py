#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D2544 graph and table controls. Exercise the same readers used by C-card."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates as g


def check(ok, note):
    if not ok:
        raise SystemExit(note)


def reject(reader, root):
    try:
        reader(root)
    except ValueError:
        return
    raise SystemExit("accepted bad table " + reader.__name__)


def test(root):
    d = Path(root) / "tools"
    d.mkdir()
    public = "IsaWitness.Sample.Export.Access"
    private = "IsaWitness.Sample.Proof.Access"
    head = "module\tkind\tnote\n"
    entry = public + "\troute\tcontrolled surface\n"
    p = d / "card-interface.tsv"
    p.write_text(head + entry)
    check(g.card_routes(root) == {public}, "missing route")
    check(g.read_card_interface(root) == ([], []), "route leaked into vocabulary")
    p.write_text(head + entry + entry)
    reject(g.card_routes, root)
    for mod in [private, "IsaWitness", "IsaWitness.Sample.Exports.A", "CertiFFI.Card.X"]:
        p.write_text(head + entry.replace(public, mod))
        reject(g.card_routes, root)
    p.write_text(head + entry + entry.replace("route", "card"))
    reject(g.read_card_interface, root)
    p = d / "card-data.tsv"
    head = "constant\tmodule\n"
    entry = "Sample.data\t" + private + "\n"
    p.write_text(head + entry)
    check(g.read_card_data(root) == [("Sample.data", private)], "data owner")
    for bad in [entry * 2, entry.replace(private, "CertiFFI.Card.X"),
                entry.replace("Sample", "Bad name"), "Sample.data\n"]:
        p.write_text(head + bad)
        reject(g.read_card_data, root)
    p = d / "card-constants.tsv"
    head = "constant\tmodule\tselector\n"
    entry = "Sample.fact\t" + private + "\t" + public + "\n"
    p.write_text(head + entry)
    check(g.card_selections(root) == [["Sample.fact", private, public]], "selector")
    for invalid in [private, "Sail.Export.Fake", public + "!"]:
        p.write_text(head + entry.replace(public, invalid))
        reject(g.card_selections, root)
    p.write_text(head + entry * 2)
    reject(g.read_card_constants, root)
    for n in (
        "pmuInstSpec_quietChoicePair_discharged",
        "spePre_quietChoicePair_discharged",
        "pmuInstRetired_quietChoicePair_discharged",
        "ct0_chain_fetched",
        "retWord_spair",
        "retWord_hdec",
        "ret_decodeExecute_spair_off",
        "ret_decodeExecute_spair_offR",
        "ret_decodeExecute_spair_offS",
        "ret_decodeExecute_spair_offSR",
        "sret_decode_pair_off",
    ):
        p.write_text(head + entry.replace("Sample.fact", "Sample." + n))
        reject(g.read_card_constants, root)


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        test(root)
    print("Card surface controls passed")
