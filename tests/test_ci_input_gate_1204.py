"""PRF-EFFC-1204: the lean and cargo jobs run only when an input of theirs changed.

Drives the real composite action script (.github/actions/changed-inputs) in a throwaway git
repository, with the pattern the real workflow passes. stdlib only (python-instruments collects
tests/ by disk census and must not need a package install).
"""

import os
import re
import subprocess
import tempfile
import unittest

# weave-cone: .github/actions/changed-inputs/action.yml .github/workflows/ci.yml

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ACTION = os.path.join(REPO, ".github", "actions", "changed-inputs", "action.yml")
WORKFLOW = os.path.join(REPO, ".github", "workflows", "ci.yml")


def _script() -> str:
    lines = open(ACTION, encoding="utf-8").read().split("\n")
    i = next(k for k, l in enumerate(lines) if l.strip() == "run: |")
    out = []
    for l in lines[i + 1 :]:
        if l.strip() and not l.startswith("        "):
            break
        out.append(l[8:])
    return "\n".join(out)


def _pattern(gate: str) -> str:
    text = open(WORKFLOW, encoding="utf-8").read()
    m = re.search(r"gate: " + re.escape(gate) + r"\n\s+pattern: '([^']+)'", text)
    assert m, f"{gate} no longer passes a pattern to changed-inputs"
    return m.group(1)


def _git(cwd, *a):
    return subprocess.run(
        ["git", "-c", "user.email=t@t", "-c", "user.name=t", *a],
        cwd=cwd, check=True, capture_output=True, text=True,
    ).stdout.strip()


def _decide(changed, gate="Lean build", event="push", base_override=None):
    with tempfile.TemporaryDirectory() as d:
        _git(d, "init", "-q", "-b", "main")
        open(os.path.join(d, "seed"), "w").write("s")
        _git(d, "add", "-A")
        _git(d, "commit", "-qm", "base")
        base = _git(d, "rev-parse", "HEAD")
        for c in changed:
            p = os.path.join(d, c)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, "w").write("x")
        _git(d, "add", "-A")
        _git(d, "commit", "-qm", "change")
        out, summ = os.path.join(d, "..", "o.txt"), os.path.join(d, "..", "s.md")
        open(out, "w").close()
        open(summ, "w").close()
        env = {
            **os.environ,
            "PATTERN": _pattern(gate),
            "GATE": gate,
            "EVENT": event,
            "BEFORE": base_override if base_override is not None else base,
            "PR_BASE": base,
            "GITHUB_OUTPUT": out,
            "GITHUB_STEP_SUMMARY": summ,
        }
        subprocess.run(["bash", "-c", _script()], cwd=d, env=env, check=True, capture_output=True)
        run = open(out).read().strip().split("=", 1)[1]
        return run, open(summ).read()


class ChangedInputsGate(unittest.TestCase):
    def test_lean_inputs_run_lean(self):
        for path in ("Navier/Foo/Bar.lean", "Navier.lean", "Main.lean", "scripts/AuditAllAxioms.lean",
                     "lakefile.toml", "lake-manifest.json", "lean-toolchain",
                     "scripts/api_pin_census.py", ".github/native-decide-baseline.json",
                     ".github/workflows/ci.yml", ".private-pkgs/aesop"):
            with self.subTest(path=path):
                self.assertEqual(_decide([path])[0], "true")

    def test_non_lean_inputs_skip_lean_and_say_why(self):
        for path in ("README.md", "docs/x.txt", "reports/r.json", "solver/src/core.rs",
                     "tests/test_x.py", "scripts/proof_graph.py", ".github/dependabot.yml"):
            with self.subTest(path=path):
                run, summary = _decide([path])
                self.assertEqual(run, "false")
                self.assertIn("none of the 1 changed path(s) is an input", summary)

    def test_cargo_inputs(self):
        self.assertEqual(_decide(["solver/src/core.rs"], gate="Solver cargo tests")[0], "true")
        self.assertEqual(_decide(["solver/Cargo.lock"], gate="Solver cargo tests")[0], "true")
        self.assertEqual(_decide(["Navier/A.lean"], gate="Solver cargo tests")[0], "false")
        self.assertEqual(_decide(["docs/a.txt"], gate="Solver cargo tests")[0], "false")

    def test_unknown_base_fails_open(self):
        self.assertEqual(_decide(["docs/x.txt"], base_override="0" * 40)[0], "true")
        self.assertEqual(_decide(["docs/x.txt"], event="workflow_dispatch")[0], "true")

    def test_heavy_jobs_are_gated_and_always_present(self):
        text = open(WORKFLOW, encoding="utf-8").read()
        self.assertIn("if: needs.inputs.outputs.lean == 'true'", text)
        self.assertIn("if: needs.inputs.outputs.cargo == 'true'", text)
        self.assertEqual(text.count("needs: inputs"), 2)


if __name__ == "__main__":
    unittest.main()
