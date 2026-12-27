"""Reproduce the Lean checks and save logs under logs/recheck/.
Run with Python 3.10+ from any directory. No third-party Python dependencies.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "logs" / "recheck"
ENV = dict(os.environ)
ENV["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + ENV.get("PATH", "")
ENV["PYTHONUTF8"] = "1"
ENV.pop("LEAN_PATH", None)
ENV.pop("LEAN_SRC_PATH", None)
ENV.pop("LEAN_SYSROOT", None)
ENV.pop("ELAN_TOOLCHAIN", None)
LEAN = "leanprover/lean4:v4.32.0"
MATHLIB = "81a5d257c8e410db227a6665ed08f64fea08e997"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
PUBLIC = {"TDA.Paper.theorem_1", "TDA.Paper.corollary_1",
          "TDA.Paper.proposition_1", "TDA.Paper.proposition_2", "TDA.Dyadic.Canonical.step_arcs",
          "TDA.Dyadic.Canonical.char_two_diagonal", "TDA.Dyadic.Canonical.char_two_entries",
          "TDA.bjerkevik_6_10_false",
          "TDA.General.indecomp_iff_unsplit", "TDA.General.barcode_iff_unsplit",
          "TDA.General.ranks_eq_unsplit", "TDA.General.Split.pfd", "TDA.General.split_iff_binarySum",
          "TDA.General.conjecture_6_1_false", "TDA.General.no_distance_bound",
          "TDA.joint_witness", "TDA.Planar.correspondence", "TDA.EndpointExample.endpoint_example"}
STEP_LOG = []


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def run(name, args, *, quiet=False, **overrides):
    display = " ".join("python" if x == sys.executable else x for x in args)
    print(f"> {display}", flush=True)
    started = time.monotonic()
    proc = subprocess.run(args, cwd=ROOT, env={**ENV, **overrides}, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    out = proc.stdout.replace("\r", "\n")
    elapsed = round(time.monotonic() - started, 1)
    (OUTPUT / (name + ".log")).write_text(out, encoding="utf-8")
    if (not quiet or proc.returncode) and out:
        print(out.rstrip(), flush=True)
    require(proc.returncode == 0, f"{display} exited with {proc.returncode}")
    if re.search(r"(?i)(?:^|:\s|\s)(?:warning|error):", out, re.M):
        raise RuntimeError(f"Diagnostic from {display}, see {name}.log")
    STEP_LOG.append(dict(command=display, result="PASS", elapsed_seconds=elapsed, log=name + ".log"))
    print(f"PASS {name} ({elapsed}s)", flush=True)
    return out


def precheck():
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    require((ROOT / "lean-toolchain").read_text().strip() == LEAN, "unexpected toolchain")
    pins = {x["name"]: x["rev"] for x in lock["packages"]}
    require(pins["mathlib"] == MATHLIB, "unexpected mathlib pin")
    require(MATHLIB in (ROOT / "lakefile.toml").read_text(), "lakefile.toml revision mismatch")
    files = [ROOT / "TDA.lean", *sorted((ROOT / "TDA").rglob("*.lean"))]
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in files}
    imports = {}
    for p in files:
        text = p.read_text(encoding="utf-8-sig")
        # Only code is subject to the lexical screen. Dependency auditing below
        # is independent of this check and traverses the imported declarations.
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        bad = re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|"
                        r"ofReduceBool|ofReduceNat|run_tac|run_cmd|elab|set_option|partial\s+def|nolint)\b", code)
        require(not bad, f"source scan in {p.name}: {bad}")
        key = ".".join(p.relative_to(ROOT).with_suffix("").parts)
        imports[key] = re.findall(r"^import (TDA(?:\.\w+)*)\s*$", text, re.M)
    reached, pending = set(), ["TDA"]
    while pending:
        key = pending.pop()
        if key not in reached:
            reached.add(key)
            pending.extend(imports[key])
    require(reached == modules, f"unimported modules: {modules - reached}")
    return pins, modules


def verify_pins(pins):
    revisions = {}
    for package, rev in sorted(pins.items()):
        folder = ROOT / ".lake" / "packages" / package
        got = subprocess.check_output(["git", "-C", str(folder), "rev-parse", "HEAD"],
                                      env=ENV, text=True).strip()
        require(got == rev, f"unexpected local {package} version")
        dirty = subprocess.check_output(["git", "-C", str(folder), "status", "--porcelain=v1",
                                         "--untracked-files=no"], env=ENV, text=True)
        require(not dirty.strip(), f"locally modified tracked files in dependency {package}")
        revisions[package] = got
    return revisions


def verify_audit(out, modules):
    imported = dict(re.findall(r"^MODULE (\S+) (\d+)$", out, re.M))
    require(set(imported) == modules, "module coverage mismatch: " + str(set(imported) ^ modules))
    summary = re.search(r"^AUDIT_OK (\d+) modules (\d+) declarations$", out, re.M)
    require(summary, "missing audit summary")
    total = sum(map(int, imported.values()))
    require((len(modules), total) == tuple(map(int, summary.groups())), "incorrect audit counts")
    names = re.search(r"^DISTINCT (\d+)$", out, re.M)
    require(names and 0 < int(names[1]) <= total, "invalid count of distinct names")
    used = set(re.findall(r"^USED (\S+)$", out, re.M))
    require(used <= ALLOW and bool(used), "unexpected axioms: " + str(used))
    rows = re.findall(r"'(\S+)' (?:depends on axioms:|does not depend on any axioms)", out)
    require(PUBLIC <= set(rows), "missing public declarations: " + str(PUBLIC - set(rows)))
    require("sorryAx" not in out, "sorryAx in audit")
    return {"modules": len(modules), "module_entries_including_helpers": total,
            "distinct_names": int(names[1]),
            "named_axiom_reports": len(rows), "axioms": sorted(used)}


def input_hashes():
    inputs = sorted([ROOT / "TDA.lean", *(ROOT / "TDA").rglob("*.lean"),
                     *(ROOT / "checks").glob("*.lean"), ROOT / "checks" / "finite.py",
                     ROOT / "scripts" / "verify.ps1",
                     ROOT / "manuscript" / "Ren_Lean_revision.pdf",
                     ROOT / "manuscript" / "Ren_Lean_revision.tex",
                     ROOT / "scripts" / "verify.py", ROOT / "scripts" / "source_check.py",
                     ROOT / "lean-toolchain", ROOT / "lakefile.toml", ROOT / "lake-manifest.json"])
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in inputs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", choices=("none", "project", "fresh", "both"), default="none",
                        help="optional Lean kernel replay of project modules and/or the full import closure")
    parser.add_argument("--jobs", choices=("1", "2"), default="1", help="Lean thread limit")
    parser.add_argument("--online", action="store_true", help="verify the original files on Zenodo against the pinned digests")
    args = parser.parse_args()
    ENV["LEAN_NUM_THREADS"] = args.jobs
    OUTPUT.mkdir(parents=True, exist_ok=True)
    status = OUTPUT / "report.json"
    status.write_text('{"result":"INCOMPLETE"}\n', encoding="utf-8")
    for binary in ("git", "lake", "lean"):
        require(shutil.which(binary, path=ENV["PATH"]), "missing " + binary)
    snapshot = input_hashes()
    pins, modules = precheck()
    print(f"Source scan passed for {len(modules)} reachable Lean modules.")
    run("source", [sys.executable, "-X", "utf8", "scripts/source_check.py"]
        + (["--online"] if args.online else []))
    finite = run("finite", [sys.executable, "-X", "utf8", "checks/finite.py"], quiet=True)
    require("PASS 20 finite support checks, 5 integer inverse pairs" in finite, "incomplete support check")
    version = run("lean", ["lean", "--version"]).strip()
    require("version 4.32.0," in version, "wrong Lean executable")
    lake = run("lake", ["lake", "--version"]).strip()
    run("build", ["lake", "build"])
    revisions = verify_pins(pins)
    run("lint-text", ["lake", "lint", "--builtin-only"])
    lint = run("lint-declarations", ["lake", "env", "lean", "checks/Lint.lean"])
    counts = re.search(r"Found 0 errors in (\d+) declarations \(plus (\d+) automatically "
                       r"generated ones\) in TDA with (\d+) linters", lint)
    require(counts is not None and "All linting checks passed!" in lint, "missing lint report")
    named, generated, linters = map(int, counts.groups())
    require(named > 0 and generated > 0 and linters >= 15, "incomplete environment lint coverage")
    run("claims", ["lake", "env", "lean", "checks/Claims.lean"], quiet=True)
    audit = verify_audit(run("axioms", ["lake", "env", "lean", "checks/Audit.lean"], quiet=True), modules)
    audit.update(linters=linters, lint_declarations=named, lint_generated=generated)
    require(audit["distinct_names"] == named + generated, "lint and axiom audit coverage differ")
    print(json.dumps(audit, ensure_ascii=False), flush=True)
    if args.kernel in ("project", "both"):
        out = run("kernel-project", ["lake", "env", "leanchecker", "-v", "TDA"],
                  LEAN_NUM_THREADS="1")
        replayed = re.findall(r"^replaying (\S+)$", out, re.M)
        require(set(replayed) == modules and len(replayed) == len(modules),
                f"kernel module coverage mismatch: {set(replayed) ^ modules}")
    if args.kernel in ("fresh", "both"):
        out = run("kernel-fresh", ["lake", "env", "leanchecker", "--fresh", "-v", "TDA"],
                  LEAN_NUM_THREADS="1")
        require("replaying TDA with --fresh" in out, "fresh kernel replay missing")
    require(input_hashes() == snapshot, "source file changed while checks ran. Please rerun.")
    verify_pins(pins)
    report = dict(result="PASS", lean=version, lake=lake, dependencies=revisions, audit=audit,
                  kernel=args.kernel, jobs=args.jobs, clean_tracked_dependencies=True,
                  checks=STEP_LOG, sha256=snapshot)
    status.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("PASS verification. Report written to logs/recheck/report.json.")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
