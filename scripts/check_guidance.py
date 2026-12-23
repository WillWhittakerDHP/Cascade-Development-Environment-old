"""What an investigator reaches from the entry points, and whether it all exists.

    python3 -I -B scripts/check_guidance.py            # print the reachable set and check it
    python3 -I -B scripts/check_guidance.py --write    # rewrite GUIDANCE/reachable.json

Starting from README.md, CLAUDE.md, AGENTS.md, every skill and every agent, it follows Markdown links, pages named in
backquotes, and names of agents and skills. It fails when

  * a reachable page isn't in GUIDANCE/reachable.json, or the register lists a page that isn't reached;
  * a link or a named page doesn't exist, or a link's anchor doesn't;
  * a link leads to another branch, a commit, an engineering plan or decision page, or a removed directory, or a page names one;
  * a page or an agent's tool list names a tool the server doesn't register;
  * a call written out, `tool(argument=…)`, gives an argument the tool doesn't have. The server refuses such a call. This
    also reads the engineering pages, the session hooks and the text the gateway itself sends.

BOUNDARY pages belong to engineering. They are listed and must exist, but their own text and links aren't checked.
"""
import ast, json, posixpath, re, sys
from pathlib import Path

REGISTER = "GUIDANCE/reachable.json"
GATEWAY = "CascadeServer/gateway/cascade_gateway"
ENTRY = ("README.md", "CLAUDE.md", "AGENTS.md")
BOUNDARY = {"ENGINEERING.md", "CascadeServer/OPERATIONS.md", "CascadeServer/RECOVERY.md"}
CLOSED = ("RESEARCH/", "COMMISSIONS/", "RECOVERIES/", "CascadeServer/proposals/", "CascadeServer/research/")
CLOSED_NAME = re.compile(r"(^|/)(DECISIONS?|DESIGN)[^/]*\.md$")
REPOSITORY = re.compile(r"https?://(?:github\.com|raw\.githubusercontent\.com)/WillWhittakerDHP/"
                        r"(Cascade(?:-[\w-]+)?)(/[^#?]*)?", re.I)
HERE = "cascade-development-environment"
# Still registered in the gateway, or only just gone; no instruction may name them.
REMOVED = {"return_file", "return_mark", "handoff_post", "commission_transcript", "commission_preservation",
           "commission_covers", "search_history"}
REMOVED_PREFIX = "research_"
# Named by the instructions before the gateway registers them. Delete an entry once it is registered.
COMING = set()
# Words with a tool family's prefix that are fields or arguments, not tools.
FIELDS = {"participant_id",
          "lean_sync"}  # a Lean Beam operation, reached through `beam`
# Pages of a Cascade release, which aren't in this repository.
RELEASE = "NATIVE/"
MENTION = re.compile(r"research/book-iii|(?<![\w/-])(?:RESEARCH|COMMISSIONS|RECOVERIES|proposals)/")
LINK = re.compile(r"\]\(\s*<?([^)\s>]+)>?(?:\s+\"[^\"]*\")?\s*\)")
NAMED_PAGE = re.compile(r"`([\w.][\w./-]*\.md)`")
SNAKE = re.compile(r"(?<![\w./-])(?:mcp__Cascade_[A-Za-z]+__)?([a-z]+(?:_[a-z]+)+)\b(?![./]\w)")


def registered(root):
    """{name: its arguments} of the functions the gateway decorates with `….tool(…)`."""
    names = {}
    for p in sorted((root / GATEWAY).glob("*.py")):
        for node in ast.walk(ast.parse(p.read_text())):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for d in node.decorator_list:
                    f = d.func if isinstance(d, ast.Call) else d
                    if isinstance(f, ast.Attribute) and f.attr == "tool":
                        given = [k.value.value for k in getattr(d, "keywords", [])
                                 if k.arg == "name" and isinstance(k.value, ast.Constant)]
                        a = node.args
                        names[given[0] if given else node.name] = {x.arg for x in (*a.posonlyargs, *a.args, *a.kwonlyargs)}
    return names


ANY_CALL = {"commission", "participant_id"}          # recorded with every call, whatever the tool


def wrong_arguments(text, tools):
    """(tool, argument) of every call written out in `text` with an argument the tool doesn't have."""
    out = []
    for m in re.finditer(r"(?<![\w./-])(?:mcp__Cascade_[A-Za-z]+__)?([a-z]\w*)\(", text):
        if m[1] not in tools:
            continue
        depth, i, given = 1, m.end(), ""
        while i < len(text) and depth and i < m.end() + 2000:
            c = text[i]
            if c in "\"'" and re.match(r"[=(,\[{: ]", text[i - 1]):           # a quoted value is not read
                j = text.find(c, i + 1)
                i = j if j > 0 else i
            depth += (c in "([{") - (c in ")]}")
            given += c if depth == 1 else " "
            i += 1
        out += [(m[1], a) for a in re.findall(r"(?:^|[(,\s])([a-z_]\w*)\s*=(?!=)", given) if not depth and a not in tools[m[1]] | ANY_CALL]
    return out


def said(path):
    """What a Python file says: its string constants."""
    return "\n".join(n.value for n in ast.walk(ast.parse(path.read_text())) if isinstance(n, ast.Constant) and isinstance(n.value, str))


def allowed_tools(root):
    return {t: a for t, a in registered(root).items() if t not in REMOVED and not t.startswith(REMOVED_PREFIX)} | dict.fromkeys(COMING, set())


def anchors(text):
    out, seen = set(re.findall(r"<a\s+(?:id|name)=\"([^\"]+)\"", text)), {}
    for h in re.findall(r"^#{1,6}\s+(.+?)\s*#*$", re.sub(r"^```.*?^```", "", text, flags=re.S | re.M), re.M):
        h = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", h).lower()
        slug = re.sub(r"[^\w\- ]", "", h).replace(" ", "-")
        n = seen.get(slug, 0)
        seen[slug] = n + 1
        out.add(f"{slug}-{n}" if n else slug)
    return out


def closed(path):
    return (path + "/").startswith(CLOSED) or bool(CLOSED_NAME.search(path))


def outside(url):
    """Why a GitHub link to one of Cascade's repositories may not be followed, or None; and the local path it names."""
    m = REPOSITORY.match(url)
    if not m:
        return None, None
    rest = (m[2] or "").strip("/").split("/")
    if "raw.githubusercontent" in url:
        rest = ["blob"] + rest
    if rest[0] in ("commit", "commits", "compare"):
        return "leads to a commit", None
    if rest[0] in ("blob", "tree", "raw", "blame") and len(rest) > 1:
        if rest[1] != "main":
            return f"leads to another branch or a past commit ({rest[1]})", None
        if m[1].lower() == HERE:
            return None, "/".join(rest[2:]) or None
    return None, None


def frontmatter_tools(text):
    m = re.match(r"---\n(.*?)\n---\n", text, re.S)
    return set(re.findall(r"mcp__Cascade_[A-Za-z]+__(\w+)", m[1])) if m else set()


def tool_names(text, tools):
    """Words in `text` that name a Cascade tool: a full MCP name, a removed tool, or a word with a tool family's prefix."""
    families = {t.split("_")[0] for t in tools if "_" in t} & {
        "bank", "commission", "file", "lean", "library", "ops", "release", "workspace", "atlas", "lesson", "participant"}
    found = {n for n in re.findall(r"mcp__Cascade_[A-Za-z]+__([a-z]\w*)", text)}
    for m in SNAKE.finditer(text):
        n = m[1]
        called = text[m.end():m.end() + 1] == "(" or (text[m.start() - 1:m.start()] == "`" and text[m.end():m.end() + 1] == "`")
        if n in REMOVED or n.startswith(REMOVED_PREFIX) and called or n.split("_")[0] in families and called:
            found.add(n)
    if "research_*" in text:
        found.add("research_*")
    return found - FIELDS


def walk(root):
    """(reached pages in order, problems)."""
    root = Path(root)
    tools = allowed_tools(root)
    skills = {p.parent.name: p.relative_to(root).as_posix() for p in root.glob(".claude/skills/*/SKILL.md")}
    agents = {p.stem: p.relative_to(root).as_posix() for p in root.glob(".claude/agents/*.md")}
    names = {**skills, **agents}
    by_name = re.compile(r"(?<![\w/-])(" + "|".join(map(re.escape, sorted(names, key=len, reverse=True))) + r")(?![\w-])") \
        if names else None
    queue = [(e, "an entry point") for e in ENTRY] + [(p, "an entry point") for p in sorted(names.values())]
    reached, problems, texts = {}, [], {}

    def add(target, page, anchor=""):
        target = posixpath.normpath(target)
        if closed(target):
            problems.append(f"{page}: {target} is not a page for investigators")
        elif target.startswith("..") or not (root / target).exists():
            problems.append(f"{page}: {target} does not exist")
        else:
            if anchor and target.endswith(".md"):
                t = texts.setdefault(target, (root / target).read_text())
                if anchor.lower() not in anchors(t):
                    problems.append(f"{page}: {target} has no anchor #{anchor}")
            if target.endswith(".md"):
                queue.append((target, page))

    while queue:
        page, source = queue.pop(0)
        if page in reached:
            continue
        if not (root / page).is_file():
            problems.append(f"{source}: {page} does not exist")
            continue
        reached[page] = source
        if page in BOUNDARY:
            continue
        text = texts.setdefault(page, (root / page).read_text())
        here = posixpath.dirname(page)
        for link in LINK.findall(text):
            if re.match(r"[a-z][a-z+.-]*:", link, re.I):
                why, local = outside(link)
                if why:
                    problems.append(f"{page}: {link} {why}")
                elif local:
                    add(local, page)
                continue
            path, _, anchor = link.partition("#")
            add(posixpath.join(here, path) if path else page, page, anchor)
        for name in NAMED_PAGE.findall(text):
            tries = [posixpath.normpath(posixpath.join(b, name)) for b in (here, "", posixpath.dirname(here))]
            hit = next((t for t in tries if (root / t).is_file()), None)
            if hit or closed(name):
                add(hit or name, page)
            elif "/" in name and not name.startswith(RELEASE):
                problems.append(f"{page}: `{name}` does not exist")
        if by_name:
            for name in by_name.findall(text):
                add(names[name], page)
        for m in sorted(set(MENTION.findall(text))):
            problems.append(f"{page}: names the removed directory {m}")
        for t in sorted((tool_names(text, tools) | frontmatter_tools(text)) - set(tools)):
            problems.append(f"{page}: names the tool {t}, which the server doesn't have")
    code = [p for p in (*root.glob(".claude/hooks/*.py"), *root.glob(GATEWAY + "/*.py"))]
    for page, text in [(p, (root / p).read_text()) for p in sorted(reached)] + [(p.relative_to(root).as_posix(), said(p)) for p in sorted(code)]:
        problems += [f"{page}: {t}({a}=…), and {t} takes no `{a}`" for t, a in wrong_arguments(text, tools)]
    return reached, list(dict.fromkeys(problems))


def check(root):
    reached, problems = walk(root)
    register = Path(root) / REGISTER
    listed = set(json.loads(register.read_text())) if register.is_file() else set()
    problems += [f"{p}: reached from {reached[p]}, not in {REGISTER}" for p in sorted(set(reached) - listed)]
    problems += [f"{p}: in {REGISTER}, not reached" for p in sorted(listed - set(reached))]
    return reached, problems


def main(argv):
    root = Path(__file__).resolve().parents[1]
    if "--write" in argv:
        (root / REGISTER).write_text(json.dumps(sorted(walk(root)[0]), indent=2) + "\n")
    reached, problems = check(root)
    for page in sorted(reached):
        print(page + ("  (engineering: listed, not checked)" if page in BOUNDARY else ""))
    print(f"\n{len(reached)} pages")
    for p in problems:
        print("PROBLEM", p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
