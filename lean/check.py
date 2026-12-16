"""Rebuild the Lean modules in isolation and audit their theorem dependencies."""

from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ENTRY = Path("Ptolemy.lean")
REVISION = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env=None):
    result = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(result.stdout or f"Exit status {result.returncode}")
    return result.stdout.strip()


def toolchain():
    try:
        lean = Path(os.environ["LEAN4_ROOT"]).resolve() / "bin" / "lean"
        mathlib = Path(os.environ["MATHLIB_ROOT"]).resolve()
    except KeyError as exc:
        raise SystemExit(f"Set {exc.args[0]} before running the check.") from None
    version = run([lean, "--version"], ROOT)
    if not version.startswith("Lean (version 4.24.0,"):
        raise SystemExit(f"Expected Lean 4.24.0. Found {version}")
    revision = run(["git", "rev-parse", "HEAD"], mathlib)
    if revision != REVISION:
        raise SystemExit(f"Expected Mathlib {REVISION}. Found {revision}")
    print(version)
    print("Mathlib", revision)
    libraries = [mathlib / ".lake/build/lib/lean"]
    libraries.extend(sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean")))
    return lean, libraries


def sources():
    """Follow local imports, checking for any unreferenced Lean sources."""
    contents = {}
    graph = {}

    def visit(path):
        if path in graph:
            return
        contents[path] = (ROOT / path).read_bytes()
        modules = re.findall(r"^import (Ptolemy[.][\w.]+)$", contents[path].decode(), re.M)
        graph[path] = [Path(*name.split(".")).with_suffix(".lean") for name in modules]
        for dep in graph[path]:
            visit(dep)

    visit(ENTRY)
    disk = {p.relative_to(ROOT) for p in ROOT.rglob("*.lean")}
    if disk != set(graph):
        raise SystemExit(f"Unexpected Lean sources outside the entry graph: {disk - set(graph)}")
    return [(path, contents[path]) for path in TopologicalSorter(graph).static_order()]


def declarations(data):
    """Read the named lemmas and theorems in this package's source format."""
    stack = []
    for line in data.decode().splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end "):
            if stack.pop() != line.split()[1]:
                raise SystemExit(f"Unexpected namespace boundary at {line}")
        else:
            match = re.match(r"^(?:@\[simp\] )?(?:lemma|theorem) ([\w'.]+)", line)
            if match:
                yield ".".join(stack + [match[1]])
    if stack:
        raise SystemExit(f"Unclosed namespace {stack}")


def check():
    lean, libraries = toolchain()
    units = sources()
    names = []
    with TemporaryDirectory(prefix="ptolemy-") as scratch:
        tmp = Path(scratch)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *libraries])))
        command = [lean, "-j1", "-DwarningAsError=true"]
        for path, data in units:
            target = tmp / path
            target.parent.mkdir(exist_ok=True, parents=True)
            target.write_bytes(data)
            names.extend(declarations(data))
            print(sha256(data).hexdigest(), path.as_posix(), flush=True)
            messages = run([*command, "-o", path.with_suffix(".olean"), path], tmp, env)
            if messages:
                raise SystemExit(messages)
        required = {"Ptolemy.odd_cycle", "Ptolemy.sharp", "Ptolemy.exclude",
                    "Ptolemy.Block.Positive.no_five", "Ptolemy.Block.Positive.intermediate",
                    "Ptolemy.Block.Positive.determinant", "Ptolemy.Table.end_means",
                    "Ptolemy.Det.at3", "Ptolemy.Det.at4", "Ptolemy.Det.at5",
                    "Ptolemy.Det.at6", "Ptolemy.Det.at7",
                    "Ptolemy.Partition.checked", "Ptolemy.Large.checked",
                    "Ptolemy.leaf_counts", "Ptolemy.large_peak",
                    "Ptolemy.Display.site_masses", "Ptolemy.Table.bound",
                    "Ptolemy.Table.maximum_exists", "Ptolemy.Table.equality_iff"}
        if not required.issubset(names) or len(names) != len(set(names)):
            raise SystemExit("Incomplete or duplicated declaration list")
        audit = "import Ptolemy\n" + "".join(f"#print axioms {name}\n" for name in names)
        (tmp / "Audit.lean").write_text(audit)
        report = run([*command, "Audit.lean"], tmp, env)
        counts = Counter()
        for name in names:
            match = re.search(
                rf"'{re.escape(name)}' (?:does not depend on any axioms|"
                r"depends on axioms: \[([^\]]*)\])", report)
            if not match:
                raise SystemExit(f"No axiom report for {name}\n{report}")
            deps = set((match[1] or "").split())
            deps = {a.rstrip(",") for a in deps}
            if not deps <= ALLOWED:
                raise SystemExit(f"Unexpected axioms for {name}: {deps - ALLOWED}")
            counts[tuple(sorted(deps))] += 1
            if name in required:
                print(match[0])
        for deps, count in sorted(counts.items()):
            print(count, "with", ", ".join(deps) or "no axioms")
        print(f"Checked {len(units)} modules and {len(names)} named lemmas and theorems.")


if __name__ == "__main__":
    check()
