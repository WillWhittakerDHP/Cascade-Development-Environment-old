"""What a call may read (gateway present.py): the present foundation and corpus, and its own commission's work. Any tool,
one added later included, since the arguments are judged and not the name.
    python3 CascadeServer/tests/present_gate_test.py
"""
import asyncio
import json
import os
import sys
import tempfile
from pathlib import Path

T = Path(tempfile.mkdtemp(prefix="present-gate-"))
(T / "VERSIONS.json").write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}, "0.9.0": {"source": "N-r1"}}}}))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"), CASCADE_VERSIONS_JSON=str(T / "VERSIONS.json"), CASCADE_REPO_SNAPSHOT=str(T))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import core as C, inspect as I, present as PR, research as R, trials as TR  # noqa: E402

for d in ("workspaces", "published"):
    (T / "gw" / d).mkdir(parents=True)
OWN, NAMED, OTHER = "a" * 40, "b" * 40, "c" * 40
for ws, m in {"mine": {"commission": "B9-A01"}, "theirs": {"commission": "B9-A02"}, "nobody": {}, "probe": {"system": True}}.items():
    (T / "gw/workspaces" / f"{ws}.json").write_text(json.dumps({"ws": ws, **m}))
(T / "gw/published" / f"{OWN}.json").write_text(json.dumps({"commission": "B9-A01"}))
(T / "gw/published" / f"{OTHER}.json").write_text(json.dumps({"commission": "B9-A02"}))


async def request(method, path, body=None, sock=None):
    return 200, {"commission": {"brief": f"Continue from the Lean at `{NAMED[:12]}`." if body["commission"] == "B9-A01" else "Something else."}}


async def sock(cid):
    return None


R._request, R.commission_sock, R._registry, TR.store_of = request, sock, lambda: {}, lambda x: None
I._source_for, I.sources_registry = lambda *a: "N-r2", lambda: ({"N-r2": {}, "N-r1": {}}, {})
C.ordinary_build_name, C.foundation_identity = lambda: "b1", lambda n: {"build_id": "id1"}
INV, ENG = C.Principal("t", "oauth:Claude", ["lean", "inspect", "source", "experiment"]), C.Principal("e", "eng", ["ops", "lean", "source", "inspect"])
passed = failed = 0


def reads(want, what_, tool, who=INV, **args):
    global passed, failed
    try:
        asyncio.run(PR.gate(tool, args, who)); got = True
    except PR.NotHere:
        got = False
    passed, failed = passed + (got is want), failed + (got is not want)
    print(("PASS " if got is want else "FAIL ") + what_)


for tool in ("file_read", "workspace_status", "a_tool_added_later"):
    reads(True, f"{tool}: its own workspace", tool, workspace="mine", commission="B9-A01")
    reads(False, f"{tool}: another commission's", tool, workspace="theirs", commission="B9-A01")
    reads(False, f"{tool}: a commission's, without naming it", tool, workspace="mine")
    reads(False, f"{tool}: the server's own", tool, workspace="theirs", commission="")
reads(True, "a workspace of no commission", "file_read", workspace="nobody")
reads(True, "engineering reads any workspace", "file_read", ENG, workspace="theirs")
for value, want, what in ((OWN, True, "one its workspaces published"), (NAMED, True, "one its brief names"), (OTHER, False, "another commission's")):
    reads(want, f"base: {what}", "workspace_create", workspace="new", base=value, commission="B9-A01")
    reads(want, f"source: {what}", "source_read", path="A.lean", source="exp:" + value, commission="B9-A01")
    reads(want, f"population: {what}", "search_theorems", query="x", population="revision:" + value, commission="B9-A01")
    reads(want, f"a later tool's source: {what}", "a_tool_added_later", source="exp:" + value, commission="B9-A01")
reads(False, "its own revision, without the commission", "source_read", path="A.lean", source="exp:" + OWN)
reads(False, "population: another commission's workspace", "search_theorems", query="x", population="workspace:theirs", commission="B9-A01")
reads(True, "population: its own", "search_theorems", query="x", population="workspace:mine", commission="B9-A01")
reads(False, "a historical archive", "source_read", path="x", source="archive:sha256:" + "0" * 64)
reads(False, "an earlier release", "source_read", path="x", release="0.9.0")
reads(False, "an earlier foundation, by its source", "source_read", path="x", source="N-r1")
reads(False, "an earlier build", "inspect_definition", name="x", build="b0")
reads(True, "the adopted foundation", "source_read", path="x", source="N-r2", release="1.0.0")
reads(False, "comparing releases", "compare_versions", module_or_path="x")
reads(True, "engineering compares releases", "compare_versions", ENG, module_or_path="x")
reads(True, "engineering reruns a declaration at its receipt's commit", "inspect_experimental", ENG, workspace="mine", source="exp:" + OTHER, path="A.lean", name="x")
reads(False, "and is not given the old files", "source_read", ENG, path="A.lean", source="exp:" + OTHER)
reads(False, "nor the old list", "source_list", ENG, source="archive:sha256:" + "0" * 64)
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
