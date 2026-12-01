#!/usr/bin/env python3
# Author: Dave Goel
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
"""Ask Lean which axioms every claim of the paper uses, and check the claim map against the answer.

Run from the `lean` folder after `lake build`:   python3 scripts/audit.py
Self-test of the text handling (no Lean needed):  python3 scripts/audit.py --test
It writes AUDIT.md and exits with status 1 on any disagreement.
"""
import csv
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "GroupMatching"
STATEMENTS = ROOT / LIBRARY / "Paper" / "Statements.lean"
CLAIM_MAP = ROOT / "CLAIM_MAP.tsv"
AUDIT_REPORT = ROOT / "AUDIT.md"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
OPEN_AXIOM = "sorryAx"
OPEN_STATUS = "not proved yet"
BANNED_WORDS = ("admit", "axiom", "native_decide", "unsafe", "extern", "implemented_by",
                "debug.skipKernelTC", "csimp")
AXIOM_LINE = re.compile(
    r"^'(?P<name>.+?)' (?:depends on axioms: \[(?P<axioms>[^\]]*)\]|does not depend on any axioms)",
    re.MULTILINE)


def strip_comments(source):
    """Remove `--` comments and nested `/- -/` comments from Lean source text."""
    kept, depth, position = [], 0, 0
    while position < len(source):
        pair = source[position:position + 2]
        if pair == "/-":
            depth, position = depth + 1, position + 2
        elif pair == "-/" and depth:
            depth, position = depth - 1, position + 2
        elif pair == "--" and not depth:
            end = source.find("\n", position)
            position = len(source) if end < 0 else end
        else:
            if not depth or source[position] == "\n":
                kept.append(source[position])
            position += 1
    return "".join(kept)


def banned_hits(source, words):
    """Banned words that occur as whole words in the code (not in comments) of `source`."""
    code = strip_comments(source)
    return [word for word in words
            if re.search(rf"(?<![A-Za-z0-9_.']){re.escape(word)}(?![A-Za-z0-9_'])", code)]


def theorem_names(source):
    """Names of the theorems stated in the statements file, in order."""
    return re.findall(r"^theorem\s+([A-Za-z0-9_']+)", strip_comments(source), re.MULTILINE)


def parse_axiom_report(report):
    """Map declaration name -> set of axioms, from the output of `#print axioms`."""
    result = {}
    for match in AXIOM_LINE.finditer(report):
        listed = match.group("axioms") or ""
        result[match.group("name")] = {item.strip() for item in listed.split(",") if item.strip()}
    return result


def ask_lean(names):
    """Run `#print axioms` on every name and return the parsed answer."""
    lines = [f"import {LIBRARY}.Paper.Statements", ""]
    lines += [f"#print axioms {name}" for name in names]
    with tempfile.TemporaryDirectory(prefix="audit-", dir=ROOT / ".lake") as folder:
        probe = Path(folder) / "AuditProbe.lean"
        probe.write_text("\n".join(lines) + "\n")
        done = subprocess.run(["lake", "env", "lean", "-j1", str(probe)], cwd=ROOT,
                              check=False, capture_output=True, text=True)
    if done.returncode != 0:
        sys.exit(f"Lean failed on the axiom probe:\n{done.stdout}\n{done.stderr}")
    answer = parse_axiom_report(done.stdout)
    unanswered = sorted(set(names) - set(answer))
    if unanswered:
        sys.exit(f"Lean gave no axiom list for: {unanswered}")
    return answer


def read_claim_map():
    """The rows of the claim map as dictionaries."""
    with CLAIM_MAP.open(newline="") as handle:
        return list(csv.DictReader(handle, delimiter="\t", quoting=csv.QUOTE_NONE))


def row_declarations(row):
    """Declarations named by a row; `NONE` means the row has no Lean statement."""
    return [] if row["lean_decl"] == "NONE" else row["lean_decl"].split()


def expected_status(row, axioms):
    """The status Lean's answer supports for a row, or the recorded one if it has no statement."""
    declarations = row_declarations(row)
    if not declarations:
        return row["status"]
    if any(OPEN_AXIOM in axioms[name] for name in declarations):
        return OPEN_STATUS
    cited = row["cited_hypotheses"]
    return "PROVED" if cited == "NONE" else f"PROVED GIVEN {cited}"


def map_problems(rows, names, axioms):
    """Every disagreement between the claim map, the statements and Lean's answer."""
    mapped = {name for row in rows for name in row_declarations(row)}
    problems = [f"theorem in no row: {name}" for name in names if name not in mapped]
    problems += [f"row names an unknown theorem: {name}" for name in sorted(mapped - set(names))]
    if problems:
        return problems
    for row in rows:
        wanted = expected_status(row, axioms)
        if row["status"] != wanted:
            problems.append(f"{row['claim_id']}: map says {row['status']!r}, Lean supports {wanted!r}")
        if not row_declarations(row) and row["status"].startswith("PROVED"):
            problems.append(f"{row['claim_id']}: a PROVED row without a theorem")
    return problems


def axiom_problems(axioms):
    """Theorems that use an axiom other than the three standard ones (or `sorryAx` when open)."""
    allowed = STANDARD_AXIOMS | {OPEN_AXIOM}
    return [f"{name} uses {sorted(used - allowed)}" for name, used in axioms.items() if used - allowed]


def source_problems():
    """Banned words in code, and `sorry` anywhere but the statements file."""
    problems = []
    files = [ROOT / f"{LIBRARY}.lean"] + sorted((ROOT / LIBRARY).rglob("*.lean"))
    for path in files:
        words = BANNED_WORDS if path == STATEMENTS else BANNED_WORDS + ("sorry",)
        hits = banned_hits(path.read_text(), words)
        if hits:
            problems.append(f"{path.relative_to(ROOT)} contains {hits}")
    return problems


def report_text(rows, axioms):
    """The text of AUDIT.md: one line per claim, from Lean's answer."""
    lines = ["# Audit", "", "Written by `scripts/audit.py` from Lean's answers to `#print axioms`.", "",
             "| Claim | Place in the paper | Status | Lean theorems |", "| --- | --- | --- | --- |"]
    for row in rows:
        declarations = ", ".join(f"`{name}`" for name in row_declarations(row)) or "none"
        lines.append(f"| {row['plain_name']} | {row['paper_ref']} | {row['status']} | {declarations} |")
    return "\n".join(lines) + "\n"


def summary_line(names, axioms):
    """The last line of a successful run."""
    still_open = sum(OPEN_AXIOM in axioms[name] for name in names)
    standard = "propext, Classical.choice and Quot.sound"
    if not still_open:
        return f"Checked {len(names)} Lean theorems: none uses an axiom beyond {standard}."
    return (f"Checked {len(names)} Lean theorems: {len(names) - still_open} use no axiom beyond "
            f"{standard}; {still_open} are not proved yet.")


def main_audit():
    """Run the whole audit."""
    names = [f"{LIBRARY}.{name}" for name in theorem_names(STATEMENTS.read_text())]
    axioms = ask_lean(names)
    rows = read_claim_map()
    problems = source_problems() + axiom_problems(axioms) + map_problems(rows, names, axioms)
    if problems:
        sys.exit("AUDIT FAILED\n" + "\n".join(problems))
    text = report_text(rows, axioms)
    if not AUDIT_REPORT.exists() or AUDIT_REPORT.read_text() != text:
        AUDIT_REPORT.write_text(text)
    print(summary_line(names, axioms))


def main_test():
    """Self-test of the text handling."""
    source = "/- sorry /- axiom -/ admit -/\ntheorem aa : True := by -- native_decide\n  trivial\n"
    assert banned_hits(source, BANNED_WORDS + ("sorry",)) == []
    assert banned_hits("theorem bb : True := by\n  native_decide\n", BANNED_WORDS) == ["native_decide"]
    assert banned_hits("def x := Foo.axiom_free + my_extern", BANNED_WORDS) == []
    assert theorem_names(source) == ["aa"]
    report = ("'A.b' depends on axioms: [propext,\n Quot.sound]\n"
              "'A.c'' does not depend on any axioms\n")
    assert parse_axiom_report(report) == {"A.b": {"propext", "Quot.sound"}, "A.c'": set()}
    row = {"claim_id": "r", "lean_decl": "A.b", "status": "PROVED", "cited_hypotheses": "NONE"}
    assert map_problems([row], ["A.b"], {"A.b": {"propext"}}) == []
    assert map_problems([row], ["A.b"], {"A.b": {OPEN_AXIOM}}) != []
    assert axiom_problems({"A.b": {"Lean.ofReduceBool"}}) != []
    print("self-test passed")


def main():
    if sys.argv[1:] == ["--test"]:
        main_test()
    elif not sys.argv[1:]:
        main_audit()
    else:
        sys.exit("usage: python3 scripts/audit.py [--test]")


if __name__ == "__main__":
    main()
