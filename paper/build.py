"""Build the two editions. Run with Python 3 from any directory."""
from __future__ import annotations

import io
import os
from pathlib import Path
import subprocess
import sys

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
BUILD = HERE / "build"
OUT = HERE.parent / "output" / "pdf"
BOOKMARKS = {
    "en": ["The result", "Oriented integrals", "The rectangle argument",
           "The forward comparison", "Near the origin", "The rest of the reverse case",
           "Two consequences and sharpness"],
    "zh": ["主结论", "积分方向与同号情形", "矩形上的最小值",
           "正向积分的比较", "反向积分在原点附近的比较", "反向积分的其余区间",
           "两个推论与常数的最优性"],
}

def font_path(face: str) -> str:
    return subprocess.check_output(
        ["fc-match", "-f", "%{file}", face], text=True
    ).strip()

def furniture(width: float, height: float, lang: str, page: int, total: int) -> PdfReader:
    """One vector layer for identification, running rules and folios."""
    buf = io.BytesIO()
    c = Canvas(buf, pagesize=(width, height), invariant=1)
    ink, accent, line = map(HexColor, ("#445762", "#006C65", "#C3D7D3"))
    left, right = 23 * 72 / 25.4, width - 23 * 72 / 25.4
    c.setStrokeColor(line)
    c.setLineWidth(0.55)
    c.line(left, height-53, right, height-53)
    c.line(left, 53, right, 53)
    c.setFont("OpenBold", 8.2)
    c.setFillColor(accent)
    c.drawString(left, height-42, "EXPONENTIAL INTEGRAL INEQUALITY")
    c.setFont("Open", 8.2)
    c.setFillColor(ink)
    c.drawRightString(right, height-42, "27 DEC 2026    /    " + lang.upper())
    c.drawString(left, 35, "github.com/shenhuang343/exponential-integral-inequality")
    c.linkURL("https://github.com/shenhuang343/exponential-integral-inequality",
              (left, 31, left+228, 46), relative=0, thickness=0)
    c.setFont("OpenBold", 8.5)
    c.drawRightString(right, 35, f"{page:02}    /    {total:02}")
    c.showPage()
    c.save()
    buf.seek(0)
    return PdfReader(buf)

def build(lang: str) -> None:
    assert lang in BOOKMARKS
    job = f"proof-{lang}"
    source = (r"\def\Chinese{1}" if lang == "zh" else "") + r"\input{proof.tex}"
    proc = subprocess.run(
        ["xelatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
         "-file-line-error", f"-output-directory={BUILD}", f"-jobname={job}", source],
        cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        env={**os.environ, "SOURCE_DATE_EPOCH": "1798329600", "FORCE_SOURCE_DATE": "1"},
    )
    (BUILD / f"{job}.stdout").write_text(proc.stdout, encoding="utf8")
    if proc.returncode:
        print(proc.stdout[-2100:], file=sys.stderr)
        proc.check_returncode()
    for row in proc.stdout.splitlines():
        if any(w in row for w in ("Overfull", "Missing character", "Warning")):
            print(row)
    src = PdfReader(BUILD / f"{job}.pdf")
    pdf = PdfWriter()
    pdf.add_metadata({
        "/Title": "带三次项边界的指数积分不等式" if lang == "zh"
        else "An exponential integral inequality with sharp cubic bounds",
        "/Author": "OpenAI Codex",
        "/Subject": "Math Stack Exchange 5159213 and Anders Kaseorg’s conjecture",
    })
    for i, page in enumerate(src.pages):
        w, h = float(page.mediabox.width), float(page.mediabox.height)
        layer = furniture(w, h, lang, i+1, len(src.pages))
        p = pdf.add_page(page)
        p.merge_page(layer.pages[0])
        if i < len(BOOKMARKS[lang]):
            pdf.add_outline_item(BOOKMARKS[lang][i], i)
    with (OUT / f"{job}.pdf").open("wb") as file:
        pdf.write(file)
    print(f"{job}.pdf   {len(src.pages)} pages")

if __name__ == "__main__":
    BUILD.mkdir(exist_ok=True)
    OUT.mkdir(parents=True, exist_ok=True)
    for key, face in [("Open", "Open Sans"), ("OpenBold", "Open Sans:weight=bold")]:
        pdfmetrics.registerFont(TTFont(key, font_path(face)))
    for language in sys.argv[1:] or ["zh", "en"]:
        build(language)
