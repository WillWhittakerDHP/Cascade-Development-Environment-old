"""What check_guidance follows and what it refuses, on a small tree; then the repository itself.

    python3 -I -B scripts/tests/check_guidance_test.py
"""
import json, sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_guidance as G  # noqa: E402

APP = '''
@mcp.tool(annotations=READ)
async def lab_status(): ...

def register(mcp):
    @mcp.tool(
        description="x")
    def bank_draw(families: int, *, casebook: str = ""): ...

    @mcp.tool(name="workspace_list")
    def listing(): ...

@mcp.tool()
def return_file(): ...

@mcp.tool()
def research_on(): ...

def bank_helper(): ...
'''
BLOB = "https://github.com/WillWhittakerDHP/Cascade-Development-Environment/"


class Tree(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name)
        for name, text in {
            "README.md": "[guide](GUIDANCE/A.md#one-heading) and [server](https://example.com/x)",
            "CLAUDE.md": "Start with `README.md`.", "AGENTS.md": "x",
            "GUIDANCE/A.md": "# One heading\n\nUse `lab_status`. Ask cascade-critic.",
            ".claude/agents/cascade-critic.md": "---\ntools: Read, mcp__Cascade_Lab__bank_draw\n---\nSee `../specialists/B.md`.",
            ".claude/skills/phase-a/SKILL.md": "x", ".claude/specialists/B.md": "x",
            "ENGINEERING.md": "[plan](CascadeServer/proposals/P.md)", "CascadeServer/proposals/P.md": "x",
            "COMMISSIONS/X.md": "x", "CascadeServer/gateway/cascade_gateway/app.py": APP}.items():
            self.put(name, text)
        self.register()

    def put(self, name, text):
        p = self.root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def register(self):
        self.put(G.REGISTER, json.dumps(sorted(G.walk(self.root)[0])))

    def problems(self, text, page="GUIDANCE/A.md"):
        """The problems after `page` gets one more line, with the register brought up to date."""
        p = self.root / page
        p.write_text(p.read_text() + "\n" + text)
        self.register()
        return G.check(self.root)[1]

    def refused(self, text, words, page="GUIDANCE/A.md"):
        got = self.problems(text, page)
        self.assertEqual(len(got), 1, got)
        self.assertIn(words, got[0])

    def test_follows_links_names_and_quoted_pages(self):
        reached, problems = G.check(self.root)
        self.assertEqual(problems, [])
        self.assertEqual(set(reached), {"README.md", "CLAUDE.md", "AGENTS.md", "GUIDANCE/A.md",
                                        ".claude/agents/cascade-critic.md", ".claude/skills/phase-a/SKILL.md",
                                        ".claude/specialists/B.md"})

    def test_register_must_match(self):
        self.put("GUIDANCE/New.md", "x")
        (self.root / "GUIDANCE/A.md").write_text("# One heading\n[new](New.md)")
        self.assertTrue(any("New.md: reached from GUIDANCE/A.md, not in" in p for p in G.check(self.root)[1]))
        self.register()
        self.assertEqual(G.check(self.root)[1], [])
        (self.root / "GUIDANCE/A.md").write_text("# One heading\n")
        self.assertTrue(any("not reached" in p for p in G.check(self.root)[1]))

    def test_engineering_is_listed_not_followed(self):
        self.assertEqual(self.problems("[engineering](../ENGINEERING.md)"), [])
        self.assertIn("ENGINEERING.md", G.walk(self.root)[0])

    def test_plan(self):
        self.refused("[plan](../CascadeServer/proposals/P.md)", "not a page for investigators")

    def test_removed_directory(self):
        self.assertTrue(self.problems("[old](../COMMISSIONS/X.md)"))

    def test_removed_directory_named(self):
        self.refused("Read COMMISSIONS/B3-A01.", "removed directory")

    def test_quoted_plan(self):
        self.assertTrue(self.problems("See `CascadeServer/proposals/P.md`."))

    def test_other_branch(self):
        self.refused(f"[a]({BLOB}blob/atlas/README.md)", "another branch")

    def test_past_commit(self):
        self.refused(f"[a]({BLOB}commit/abc123)", "commit")

    def test_main_is_followed(self):
        self.put("GUIDANCE/C.md", "x")
        self.assertEqual(self.problems(f"[a]({BLOB}blob/main/GUIDANCE/C.md)"), [])
        self.assertIn("GUIDANCE/C.md", G.walk(self.root)[0])

    def test_missing_page_and_anchor(self):
        self.refused("[a](Gone.md)", "does not exist")

    def test_missing_anchor(self):
        self.refused("[a](../README.md#nowhere)", "no anchor")

    def test_tools(self):
        self.assertEqual(set(G.allowed_tools(self.root)) - set(G.COMING), {"lab_status", "bank_draw", "workspace_list"})

    def test_unknown_tool(self):
        self.refused("Call `bank_borrow(x)`.", "bank_borrow")

    def test_unknown_argument(self):
        self.assertEqual(self.problems("Call `bank_draw(families=2, casebook=…, commission=…)`."), [])
        self.refused("Call `bank_draw(families=2, population=…)`.", "population")

    def test_unknown_argument_in_what_the_server_says(self):
        self.put("CascadeServer/gateway/cascade_gateway/say.py", 'NEXT = "call bank_draw(purpose=…)"\n')
        self.assertEqual(len(G.check(self.root)[1]), 1, G.check(self.root)[1])

    def test_unknown_argument_in_a_hook(self):
        self.put(".claude/hooks/stop.py", 'NEXT = "call bank_draw(purpose=…)"\n')
        self.assertEqual(len(G.check(self.root)[1]), 1, G.check(self.root)[1])

    def test_removed_tool_though_registered(self):
        self.refused("Then return_file it.", "return_file")

    def test_removed_family(self):
        self.refused("Start with `research_on`.", "research_on")

    def test_tool_list(self):
        self.put(".claude/agents/cascade-critic.md", "---\ntools: mcp__Cascade_Lab__return_file\n---\nx")
        self.register()
        self.assertEqual(len(G.check(self.root)[1]), 1)


class Repository(unittest.TestCase):
    def test_guidance(self):
        self.assertEqual(G.check(Path(__file__).resolve().parents[2])[1], [])


if __name__ == "__main__":
    unittest.main()
