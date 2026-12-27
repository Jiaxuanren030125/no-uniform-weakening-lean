"""Audit the newly typeset PDF. Requires pypdf, Pillow and pdftoppm (Poppler).

Run after python scripts/build_paper.py. Rendered page previews and
the JSON report go to tmp/pdf-audit, separate from the archived verification.
"""
from __future__ import annotations

import hashlib
import json
import logging
from pathlib import Path
import re
import subprocess

from PIL import Image, ImageChops
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "tmp" / "pdf-audit"
PAINT = {b"rg", b"RG", b"g", b"G", b"k", b"K", b"cs", b"CS", b"sc", b"scn", b"SC", b"SCN"}


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def embedded_font(font):
    if "/DescendantFonts" in font:
        children = font["/DescendantFonts"]
        return all(embedded_font(f.get_object()) for f in children)
    desc = font.get("/FontDescriptor")
    return bool(desc and any(k in desc.get_object() for k in ("/FontFile", "/FontFile2", "/FontFile3")))


def tex_check(tex):
    src = tex.read_text(encoding="utf8")
    build = ROOT / "tmp/paper"
    log = (build / (tex.stem + ".log")).read_text(encoding="utf8", errors="replace")
    aux = (build / (tex.stem + ".aux")).read_text(encoding="utf8", errors="replace")
    problems = re.findall(r"(?im)^.*(?:Overfull \\[hv]box|Underfull \\[hv]box|"
                          r"^!|undefined references|reference .* undefined|citation .* undefined|"
                          r"multiply defined|Missing character:|Undefined control sequence).*$", log)
    check(not problems, f"{tex.name} diagnostics: {problems}")
    check(not re.search(r"\\(?:textcolor|color|definecolor|pagecolor|colorbox)\b", src),
          f"Unexpected color commands in {tex.name}")
    refs = set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", src))
    labels = re.findall(r"\\label\{([^}]+)\}", src)
    check(len(labels) == len(set(labels)) and refs.issubset(labels), "unresolved TeX label")
    citations = set()
    for group in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", src):
        citations.update(x.strip() for x in group.split(","))
    bib = re.findall(r"\\bibitem\{([^}]+)\}", src)
    check(len(bib) == len(set(bib)) and citations == set(bib), "citation mismatch")
    tags = {k: {"number": int(n), "page": int(p)}
            for k, n, p in re.findall(r"\\newlabel\{([^}]+)\}\{\{(\d+)\}\{(\d+)\}", aux)}
    check(set(tags) == set(labels), f"{tex.name}: unexpected auxiliary labels")
    return tags, len(bib)


def audit(key, rel, n):
    tex = ROOT / rel
    pdf = tex.with_suffix(".pdf")
    tags, bib = tex_check(tex)
    r = PdfReader(pdf)
    check(len(r.pages) == n, f"Unexpected page count for {key}")
    check(digest(pdf) == digest(ROOT / "tmp/paper" / pdf.name),
          "Published file differs from TeX output")
    prefix = DEST / key
    subprocess.run(["pdftoppm", "-png", "-r", "144", str(pdf), str(prefix)], check=True)
    sheets = []
    for i, page in enumerate(r.pages, 1):
        label = f"{key} page {i}"
        check(tuple(page.mediabox) == (0, 0, 612, 792), f"{label}: paper size")
        content = page.get_contents()
        resources = page["/Resources"].get_object()
        check(not resources.get("/XObject"), f"{label}: uninspected XObject")
        fonts = resources["/Font"].get_object()
        check(all(embedded_font(f.get_object()) for f in fonts.values()), f"{label}: external font")
        for operands, op in content.operations:
            if op in PAINT:
                check(op in (b"g", b"G") and list(operands) == [0],
                      f"{label}: non-black paint {op}, {operands}")
        annotations = page["/Annots"] if "/Annots" in page else []
        for annotation in annotations:
            link = annotation.get_object()
            check(link.get("/Subtype") == "/Link", f"{label}: unexpected annotation")
            check(all(x == 0 for x in link.get("/C", [])) and list(link.get("/Border", [])) == [0,0,0],
                  f"{label}: colored link or nonzero border")
        txt = page.extract_text()
        check("??" not in txt and "\ufffd" not in txt, f"{label}: reference or glyph")
        path = prefix.with_name(prefix.name + "-" + str(i).zfill(len(str(n))) + ".png")
        with Image.open(path) as rgb:
            check(rgb.mode == "RGB", "unexpected renderer mode")
            red, green, blue = rgb.split()
            check(not ImageChops.difference(red, green).getbbox() and
                  not ImageChops.difference(green, blue).getbbox(), f"{label}: RGB mismatch")
            check(red.getextrema() == (0, 255), f"{label}: missing white background or black ink")
            bounds = ImageChops.invert(red).getbbox()
            w, h = rgb.size
            margins = [bounds[0]/2, bounds[1]/2, (w-bounds[2])/2, (h-bounds[3])/2]
            check(min(margins) > 20, f"{label}: probable clipping {margins}")
            sheets.append(dict(page=i, links=len(annotations), fonts=len(fonts),
                               ink_margins_pt=margins, pixels=w*h, color_pixels=0))
    print(f"PASS {key}: {n} pages, {len(tags)} labels, {bib} references. Black ink, zero border colors.")
    return {"tex": rel, "pdf": pdf.relative_to(ROOT).as_posix(),
            "tex_sha256": digest(tex), "pdf_sha256": digest(pdf), "page_count": n,
            "labels": tags, "references": bib, "pages": sheets}


def main():
    # No conclusions about embedded fonts are inferred from extracted text.
    # Inspect PDF font resources and rasterized pixels independently.
    logging.getLogger("pypdf").setLevel(logging.ERROR)
    DEST.mkdir(parents=True, exist_ok=True)
    docs = {"main": audit("main", "manuscript/Ren_Lean_revision.tex", 8)}
    pixels = sum(p["pixels"] for row in docs.values() for p in row["pages"])
    pages = sum(row["page_count"] for row in docs.values())
    out = dict(result="PASS", pages=pages, dpi=144, pixels=pixels, color_pixels=0, documents=docs)
    (DEST / "pdf-audit.json").write_text(json.dumps(out, indent=2)+"\n", encoding="utf8")
    print(f"PASS {pages} pages. {pixels:,} pixels at 144 dpi, no channel differences.")


if __name__ == "__main__":
    main()
