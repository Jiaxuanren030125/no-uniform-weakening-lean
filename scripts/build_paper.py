"""Typeset the manuscript with Tectonic. Requires Python 3.10 or later."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1]
TEX = "manuscript/Ren_Lean_revision.tex"
WORK = ROOT / "tmp" / "paper"


def build_env():
    env = os.environ.copy()
    # Timestamp of the 2026-12-27 03:06:16 UTC typesetting snapshot.
    # Users can override this for a later revision.
    env.setdefault("SOURCE_DATE_EPOCH", "1798340776")
    # Supply a local Fontconfig configuration for portable Windows Tectonic
    # installations when no configuration was selected by the caller.
    if os.name == "nt" and not env.get("FONTCONFIG_FILE"):
        paths = [Path(env.get("WINDIR", r"C:\Windows")) / "Fonts"]
        if env.get("LOCALAPPDATA"):
            paths.append(Path(env["LOCALAPPDATA"]) / "Microsoft/Windows/Fonts")
        cache = WORK / "font-cache"
        cache.mkdir(parents=True, exist_ok=True)
        cfg = WORK / "fonts.conf"
        cfg.write_text('<?xml version="1.0"?>\n<fontconfig>\n' +
                       "".join(f"<dir>{escape(p.as_posix())}</dir>\n" for p in paths if p.exists()) +
                       f"<cachedir>{escape(cache.as_posix())}</cachedir>\n</fontconfig>\n",
                       encoding="utf8")
        env["FONTCONFIG_FILE"] = str(cfg)
    return env


def typeset(cached: bool, env: dict):
    source = ROOT / TEX
    out = WORK
    out.mkdir(parents=True, exist_ok=True)
    args = ["tectonic", "--color", "never", "--keep-logs", "--keep-intermediates",
            "--outdir", out.relative_to(ROOT).as_posix()]
    if cached:
        args += ["-C"]
    args += [TEX]
    print("> " + " ".join(args), flush=True)
    proc = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    (out / "console.log").write_text(proc.stdout, encoding="utf8")
    if proc.returncode:
        raise RuntimeError(proc.stdout)
    log = (out / (source.stem + ".log")).read_text(encoding="utf8", errors="replace")
    diagnostics = re.findall(r"(?im)^.*(?:Overfull \\[hv]box|Undefined control sequence|"
                             r"undefined reference|reference .* undefined|undefined citations?|"
                             r"citation .* undefined|Missing character:|multiply defined|^!).*$", log)
    if diagnostics:
        raise RuntimeError("\n".join(diagnostics))
    for line in proc.stdout.splitlines():
        if re.search(r"(?i)warning:|error:", line):
            print(line)
    pdf = out / (source.stem + ".pdf")
    raw = pdf.read_bytes()
    if not (raw.startswith(b"%PDF-") and raw.rstrip().endswith(b"%%EOF")):
        raise RuntimeError("Truncated PDF")
    print(f"PASS {pdf.relative_to(ROOT).as_posix()}  {len(raw)} bytes  SHA256 {hashlib.sha256(raw).hexdigest()}")
    print("Same bytes as the archived PDF:", raw == source.with_suffix(".pdf").read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true", help="use only previously cached TeX resources")
    opts = parser.parse_args()
    if not shutil.which("tectonic"):
        raise RuntimeError("Tectonic is not on PATH")
    print(subprocess.check_output(["tectonic", "--version"], text=True).strip())
    env = build_env()
    print("SOURCE_DATE_EPOCH=" + env["SOURCE_DATE_EPOCH"])
    typeset(opts.cached, env)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf8")
    main()
