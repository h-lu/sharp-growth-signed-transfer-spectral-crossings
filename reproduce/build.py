"""Compile the paper from its own sources, in an isolated output directory."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
WORK = ROOT / ".work"
REBUILT = WORK / "rebuilt"
PDF = "crossings.pdf"
EPOCH = "1798416000"  # 2026-12-28 00:00 UTC


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_paper() -> Path:
    WORK.mkdir(exist_ok=True)
    REBUILT.mkdir(exist_ok=True)
    env = os.environ.copy()
    env.update(SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC",
               TEXMFVAR=str(WORK / "texmf-var"), XDG_CACHE_HOME=str(WORK / "cache"))
    with tempfile.TemporaryDirectory(dir=WORK, prefix="tex-") as temporary:
        directory = Path(temporary)
        env["TMPDIR"] = temporary
        command = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                   "-halt-on-error", "-file-line-error", "-recorder",
                   f"-output-directory={directory}", "crossings.tex"]
        previous = ()
        for iteration in range(1, 4):
            run = subprocess.run(command, cwd=PAPER, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            (REBUILT / f"pass-{iteration}.txt").write_bytes(run.stdout)
            if run.returncode:
                raise RuntimeError(run.stdout[-2000:].decode("utf-8", "replace"))
            state = tuple((directory / f"crossings.{extension}").read_bytes()
                          for extension in ("aux", "out"))
            if iteration == 3 and state != previous:
                raise RuntimeError("Auxiliary files have not converged after three passes")
            previous = state
        log = (directory / "crossings.log").read_text(errors="replace")
        problems = [line for line in log.splitlines()
                    if re.search(r"Warning:|Overfull |Underfull |Missing character:|^!", line)]
        if problems:
            raise RuntimeError("\n".join(problems))
        for suffix in ("pdf", "log", "aux", "out", "fls"):
            name = "crossings." + suffix
            (REBUILT / name).write_bytes((directory / name).read_bytes())
    print("pdfLaTeX completed three passes. Auxiliary files are stable.")
    print("No final warnings, missing glyphs or box diagnostics.")
    print(digest(REBUILT / PDF), ".work/rebuilt/crossings.pdf")
    return REBUILT / PDF


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true",
                        help="require the rebuilt PDF to equal the delivered file byte for byte")
    args = parser.parse_args()
    result = compile_paper()
    if args.compare:
        if digest(result) != digest(PAPER / PDF):
            raise SystemExit("PDF differs. Check the recorded TeX and font versions.")
        print("The two PDFs are byte-identical.")
