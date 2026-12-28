"""Check an isolated build using pypdf and the Poppler command line tools."""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

import pypdf
from pypdf import PdfReader

from build import PAPER, PDF, REBUILT, digest

TITLE = "Sharp growth bounds and signed transfer at spectral crossings"
AUTHOR = "Haibo Lu"
INSTITUTE = "Shanghai Institute of Technology"
DECLARATION = "OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript."
POINTS = 72.0 / 25.4   # PDF points per millimetre
TEX_PT = 72.27 / 25.4


def require(condition, message):
    if not condition:
        raise ValueError(message)


def output(*command):
    return subprocess.check_output(command, text=True, encoding="utf-8")


def normalized(text):
    return " ".join(text.split())


def check_source():
    main = (PAPER / "crossings.tex").read_text()
    require(main.count(DECLARATION) == 1, "the source declaration differs")
    require(AUTHOR in main and INSTITUTE in main, "byline missing")
    abstract = main.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
    words = len(abstract.split())
    require(words <= 150, "abstract longer than 150 whitespace tokens")
    tex = "\n".join(p.read_text() for p in sorted(PAPER.rglob("*.tex")))
    references = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex)
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    require(len(labels) == len(set(labels)), "duplicate labels")
    require(set(references) <= set(labels), "unresolved reference")
    citations = set(re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex))
    items = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    require(citations == set(items) and len(items) == len(citations),
            "unused, duplicate or missing bibliography item")
    aux = (REBUILT / "crossings.aux").read_text()
    records = re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}", aux)
    require(set(lab for lab, _, _ in records) == set(labels), "missing compiled labels")
    statements = [entry for entry in records
                  if entry[0].split(":")[0] in {"thm", "prop", "con", "ex", "cor", "lem"}]
    figures = [entry for entry in records if entry[0].startswith("fig:")]
    require(len(figures) == 3, "incorrect figure count")
    print(f"Abstract {words} whitespace tokens. {len(statements)} numbered statements, "
          f"{len(figures)} figures, {len(labels)} labels, {len(items)} cited works.")
    print("Figure pages " + ", ".join(f"{n} on {p}" for _, n, p in figures) + ".")
    return records


def check_destinations(path, reader, records):
    """Check the printed folios in the auxiliary file against the actual PDF."""
    aux = path.with_suffix(".aux").read_text()
    entries = re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}"
                         r".*\}\{([a-z]+\.[A-Z\d.]+)\}\{\}\}", aux)
    require([x[:3] for x in entries] == records, "unrecognized auxiliary entry")
    names = reader.named_destinations
    pages = [normalized(p) for p in output("pdftotext", "-raw", str(path), "-").split("\f")]
    results = {"thm": "Theorem", "prop": "Proposition", "cor": "Corollary",
               "lem": "Lemma", "ex": "Example", "con": "Construction"}
    heads = {"eq": "equation", "fig": "figure", "sec": "section", "app": "appendix"}
    rows = ["label\tnumber\tpage\tdestination"]
    seen = set()
    for label, number, folio, name in entries:
        short = label.split(":")[0]
        require(name == heads.get(short, "theorem") + "." + number, f"bad anchor {label}")
        require(name not in seen and name in names, f"duplicated or missing anchor {name}")
        seen.add(name)
        index = reader.get_destination_page_number(names[name])
        require(index + 1 == int(folio), f"wrong page for {label}")
        if short in results:
            mark = f"{results[short]} {number}."
        elif short == "eq":
            mark = f"({number})"
        elif short == "fig":
            mark = f"Figure {number}:"
        else:
            require(short in ("sec", "app"), f"unknown label type {label}")
            mark = None
        if mark:
            require(mark in pages[index], f"missing {mark} on page {folio}")
        rows.append("\t".join((label, number, folio, name)))
    (REBUILT / "destinations.tsv").write_text("\n".join(rows) + "\n")
    items = re.findall(r"\\bibcite\{([^}]+)\}\{(\d+)\}", aux)
    require(set("cite." + k for k, _ in items) == {n for n in names if n.startswith("cite.")},
            "bibliography anchor mismatch")
    for key, number in items:
        index = reader.get_destination_page_number(names["cite." + key])
        require(f"[{number}]" in pages[index], f"missing item {number} on bibliography page")
    print(f"{len(entries)} numbered destinations match the auxiliary pages. "
          "Statement headings, equations, captions and bibliography numbers found.")


def check_inputs():
    """Verify that TeX actually opened the expected local manuscript files."""
    fls = (REBUILT / "crossings.fls").read_text().splitlines()
    local = set()
    for line in fls:
        if not (line.startswith("INPUT ") and line.endswith(".tex")):
            continue
        name = Path(line[6:])
        if not name.is_absolute():
            name = PAPER / name
        if name.resolve().is_relative_to(PAPER):
            local.add(name.resolve())
    require(local == set(PAPER.rglob("*.tex")), "TeX files missing from the recorded build")
    print(f"{len(local)} local TeX files accounted for by the recorder.")


def check_geometry():
    log = (REBUILT / "crossings.log").read_text()
    first = log.splitlines()[0].split(" (preloaded")[0]
    print(first)
    for axis, expected in [("h", (28, 154, 28)), ("v", (25, 247, 25))]:
        line = next(row for row in log.splitlines() if row.startswith("* " + axis + "-part:"))
        sizes = [float(x)/TEX_PT for x in re.findall(r"([\d.]+)pt", line)]
        require(len(sizes) == 3 and all(abs(x-y) < .002 for x, y in zip(sizes, expected)),
                f"incorrect {axis} box dimensions")
        print(f"Geometry {axis} in mm " + " + ".join(f"{size:.3f}" for size in sizes))
    for package in ("article", "geometry", "lmodern", "amsmath", "amssymb", "amsthm",
                    "mathtools", "microtype", "xcolor", "tikz", "hyperref"):
        line = next((s for s in log.splitlines() if
                     re.match(r"(Document Class|Package): " + package + r" ", s)), None)
        if line:
            print(line.rstrip())
    require(not re.search(r"Warning:|Overfull |Underfull |Missing character:|^!", log, re.M),
            "inspect final log")
    print("Final compile log clean.")


def check_links(reader):
    n = len(reader.pages)
    targets = reader.named_destinations
    for target in targets.values():
        require(0 <= reader.get_destination_page_number(target) < n, "broken destination")

    def outline_count(entries):
        total = 0
        for entry in entries:
            if isinstance(entry, list):
                total += outline_count(entry)
            else:
                require(0 <= reader.get_destination_page_number(entry) < n, "broken bookmark")
                total += 1
        return total

    links = Counter()
    urls = set()
    for page in reader.pages:
        for ref in page.get("/Annots", []):
            item = ref.get_object()
            require(item["/Subtype"] == "/Link", "unrecognized page annotation")
            x1, y1, x2, y2 = map(float, item["/Rect"])
            require(0 <= x1 <= x2 <= float(page.mediabox.width) and
                    0 <= y1 <= y2 <= float(page.mediabox.height), "annotation outside page")
            action = item["/A"]
            if action["/S"] == "/GoTo":
                require(action["/D"] in targets, "link target missing")
                links["internal"] += 1
            else:
                require(action["/S"] == "/URI" and action["/URI"].startswith("https://"),
                        "unexpected external link")
                links["external"] += 1
                urls.add(action["/URI"])
    print(f"{len(targets)} named destinations and {outline_count(reader.outline)} bookmarks valid.")
    print(f'{links["internal"]} resolved internal links, {links["external"]} external links '
          f"to {len(urls)} distinct HTTPS targets. No network test.")


def check_pages(path, reader, records):
    count = len(reader.pages)
    page_words = ET.fromstring(output("pdftotext", "-bbox", str(path), "-")).findall(".//{*}page")
    require(len(page_words) == count, "page count mismatch")
    require(all(1 <= int(p) <= count for _, _, p in records), "bad label page")
    summary = ["page\twords\tleft_mm\tright_mm\ttop_mm\tbottom_mm\tfolio_y_mm"]
    for i, (page, node) in enumerate(zip(reader.pages, page_words), 1):
        for box in (page.mediabox, page.cropbox):
            require(abs(float(box.width) / POINTS - 210) < .002 and
                    abs(float(box.height) / POINTS - 297) < .002 and
                    float(box.left) == float(box.bottom) == 0, f"bad page box on {i}")
        require(page.rotation == 0, f"unexpected rotation on page {i}")
        words = node.findall(".//{*}word")
        body, footer = [], []
        for word in words:
            bb = [float(word.attrib[key])/POINTS for key in ("xMin", "yMin", "xMax", "yMax")]
            if bb[1] > 277:
                footer.append((word.text, bb))
            else:
                body.append(bb)
        require(len(footer) == 1 and footer[0][0] == str(i), f"bad folio on page {i}")
        rect = footer[0][1]
        require(abs((rect[0]+rect[2])/2-105) < .5 and rect[3] < 289, f"folio placement {i}")
        require(len(body) >= 40, f"sparse page {i}")
        # Word boxes include math descenders and accent extents, unlike the TeX box.
        left = min(z[0] for z in body)
        right = 210 - max(z[2] for z in body)
        top = min(z[1] for z in body)
        bottom = 297 - max(z[3] for z in body)
        require(min(left, right) >= 26.4 and min(top, bottom) >= 22.7,
                f"inspect word extents on page {i}")
        summary.append(f"{i}\t{len(body)}\t{left:.3f}\t{right:.3f}\t{top:.3f}\t{bottom:.3f}\t{rect[1]:.3f}")
    (REBUILT / "page-boxes.tsv").write_text("\n".join(summary) + "\n")
    print(f"{count} upright A4 MediaBox and CropBox pairs, consecutive centred folios, "
          "body word extents checked.")


def run():
    path = REBUILT / PDF
    print("SHA-256", digest(path))
    print("pypdf", pypdf.__version__)
    records = check_source()
    check_inputs()
    check_geometry()
    reader = PdfReader(path, strict=True)
    require(reader.metadata.author == AUTHOR and reader.metadata.title == TITLE, "PDF metadata")
    content = output("pdftotext", "-layout", str(path), "-")
    text = normalized(content)
    require(TITLE + " " + AUTHOR + " " + INSTITUTE in text, "visible title or affiliation")
    require(text.count(DECLARATION) == 1, "PDF declaration differs after whitespace folding")
    require("??" not in text, "unresolved printed reference")
    print("Title, author, affiliation and exact declaration checked in source and PDF.")
    check_pages(path, reader, records)
    check_destinations(path, reader, records)
    check_links(reader)
    fonts = output("pdffonts", str(path)).splitlines()[2:]
    require(fonts and all(line.split()[-5:-2] == ["yes", "yes", "yes"] for line in fonts),
            "font embedding, subsetting or Unicode map")
    require(all("Type 3" not in line for line in fonts), "Type 3 font")
    images = output("pdfimages", "-list", str(path)).splitlines()[2:]
    require(not images, "raster images present")
    print(f"{len(fonts)} embedded subset fonts with Unicode maps, no Type 3 or raster images.")


if __name__ == "__main__":
    run()
