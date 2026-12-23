#!/usr/bin/env python3
"""leads.py on a small made-up corpus: what becomes a lead, what doesn't, and when its key changes.

    python3 CascadeMemory/consolidation/tests/leads_test.py
"""
import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import integrity  # noqa: E402
import leads  # noqa: E402

FILES = {"Pan": "import CascadeMemory.Stove\nimport CascadeMemory.Lid\nimport CascadeMemory.Salt\n-- was `Old.Pan.pot`\n",
         "Stove": "import CascadeMemory.Base\n", "Lid": "", "Salt": "notation \"salt\" => 1\n", "Base": ""}
IMPORTS = {"Pan": ["Stove", "Lid", "Salt"], "Stove": ["Base"]}
USES = {"Pan": ["Cascade.Base.b"], "Stove": ["Cascade.Base.b"]}


def path(area):
    return f"CascadeMemory/{area}.lean"


def fact(name, area, kind="theorem", refs=("x",), size=20):
    return {"name": name, "kind": kind, "file": path(area), "module": f"CascadeMemory.{area}", "tier": "research",
            "established": "proved" if kind == "theorem" else "-", "refs": {"statement": list(refs), "proof": []},
            "size": [size, 1], "digests": {"statement": name}}


FACTS = [fact("Cascade.Pan.pot", "Pan"), fact("Cascade.Pan.bound", "Pan", refs=()), fact("Cascade.Pan.tiny", "Pan", refs=(), size=3),
         fact("Cascade.Pan.lidOld", "Pan"), fact("Cascade.Pan.threshold", "Pan"), fact("Cascade.Stove.flame", "Stove", "structure"),
         fact("Stove.lost", "Stove"), fact("Cascade.Stove.inst«x»", "Stove", "structure")]


def family(names, status, digest="d1", areas=("Pan", "Stove")):
    return {"id": digest, "class": "definitional_copy", "digest": digest, "standing": {"status": status} if status else None,
            "members": [{"name": n, "file": path(a), "users": 2} for n, a in zip(names, areas)]}


class Leads(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = d = pathlib.Path(tmp.name)
        for a, text in FILES.items():
            (d / path(a)).parent.mkdir(exist_ok=True)
            (d / path(a)).write_text(text)
        for n in ("index", "dump", "facts"):
            (d / n).mkdir()
        (d / "facts/facts.jsonl").write_text("".join(json.dumps(r) + "\n" for r in FACTS))
        units = {f"r:{a}": {"tier": "research", "state": "ok", "file": path(a), "module": f"CascadeMemory.{a}", "dump": f"{a}.jsonl",
                            "imports": [f"r:{i}" for i in IMPORTS.get(a, ())]} for a in FILES}
        units["r:Bad"] = {"tier": "research", "state": "failed", "file": path("Bad"), "first_error": {"text": "unknown id"}}
        (d / "dump/INDEX.json").write_text(json.dumps({"units": units}))
        for a in FILES:
            (d / f"dump/{a}.jsonl").write_text(json.dumps({"name": f"Cascade.{a}.b", "type": {"c": USES.get(a, [])}, "value": None}) + "\n")
        (d / "resolver.json").write_text(json.dumps({"old": {"Old.Pan.pot": [["m", "Cascade.Pan.pot", "m2", "identity", []]],
                                                            "Cascade.Pan.pot": [["m", "Cascade.Pan.pot", "m2", "identity", []]]}}))
        self.decided = {}
        self.families({"a": family(["Cascade.Pan.pot", "Cascade.Stove.kettle"], None)})

    def families(self, doc):
        (self.d / "index/families.000.json").write_text(json.dumps(doc))

    def build(self):
        labels = integrity.Labels(["CE-36"], [])
        with mock.patch.object(leads.tree, "REPO", self.d), mock.patch.object(leads.integrity, "load_labels", lambda *a, **k: (labels, {}, None)), \
                mock.patch.object(leads.account, "load_ledgers", lambda: ([], self.decided)):
            doc = leads.build(self.d / "index", self.d / "facts", self.d / "resolver.json", self.d / "dump")
        out = {}
        for r in doc["leads"]:
            out.setdefault(r["kind"], []).append(r)
        self.assertEqual(doc["counts"], {k: len(v) for k, v in out.items()})
        return out

    def test_what_is_a_lead(self):
        got = self.build()
        self.assertEqual({k: len(v) for k, v in got.items()},
                         {"family": 1, "names": 1, "not_compiled": 1, "import": 1, "only_mathlib": 1, "version": 1, "convention": 2, "retired": 1})
        # Pan reaches Base only through Stove, and Salt declares syntax no term shows, so only Lid is left
        self.assertIn("CascadeMemory.Lid", got["import"][0]["text"])
        self.assertEqual(got["only_mathlib"][0]["names"], ["Cascade.Pan.bound"])
        self.assertEqual(got["version"][0]["names"], ["Cascade.Pan.lidOld"])     # not `threshold`
        self.assertEqual(sorted(r["names"][0] for r in got["convention"]), ["Cascade.Stove.flame", "Stove.lost"])
        self.assertIn(":4 still writes Old.Pan.pot, now Cascade.Pan.pot", got["retired"][0]["text"])
        self.assertIn("unknown id", got["not_compiled"][0]["text"])

    def test_a_waiting_foundation(self):
        two = ["Cascade.Pan.pot", "Cascade.Stove.kettle"]
        for status, want in (("pinned history", set()), ("needs-foundation", {"awaiting"})):
            self.families({"a": family(two, status)})
            self.assertEqual(set(self.build()) & {"family", "names", "awaiting"}, want, status)

    def test_a_family_a_ledger_keeps_apart_is_a_lead_like_any_other_after_them(self):
        """However many use it, it comes after the families nobody has compared, and its line gives no verdict."""
        self.decided = {"big": {"decision": "justified-difference"}, "small": {"decision": None}}
        big = family(["Cascade.Pan.pot", "Cascade.Stove.kettle", "Cascade.Pan.lid"], "not consolidated", "big", ("Pan", "Stove", "Pan"))
        self.families({"big": dict(big, separated_by="Cascade.Pan.differ"),
                       "small": family(["Cascade.Pan.bound", "Cascade.Stove.flame"], "not consolidated", "small")})
        got = self.build()
        for kind in ("family", "names"):
            small, big = got[kind]
            self.assertIn("Cascade.Pan.bound", small["names"])
            self.assertIn("separated by Cascade.Pan.differ", big["text"])
            self.assertNotRegex(small["text"] + big["text"], "justified|examined|compared|kept")

    def test_the_key_follows_what_it_rests_on(self):
        a = self.build()["family"][0]["key"]
        self.assertEqual(a, self.build()["family"][0]["key"])
        self.families({"a": family(["Cascade.Pan.pot", "Cascade.Stove.kettle"], None, "d2")})
        self.assertNotEqual(a, self.build()["family"][0]["key"])


if __name__ == "__main__":
    unittest.main()
