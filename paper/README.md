# Reading and rebuilding the proof

[中文证明](../output/pdf/proof-zh.pdf) · [English proof](../output/pdf/proof-en.pdf)

Each edition has seven pages. The bottom of each page links to the relevant Lean source. Both editions are typeset from [one bilingual file](proof.tex).

## Algebra checks

From the repository root, run `python3 paper/check.py` with SymPy installed (tested with 1.14.0). This checks the expanded polynomial identities, rational comparisons and the two signs in the sharpness expansion. The result does not depend on floating point evaluations.

The [Lean development](../ExpIntegral/) proves the integral theorem, its equality conditions, and the two corollaries. The last page also explains the original question's necessary condition on cubic terms. This asymptotic argument is outside the formal proof.

## Typesetting

Install XeLaTeX with `fontspec`, `unicode-math`, `mathtools`, `xeCJK`, `tcolorbox` and TikZ. The fonts are TeX Gyre Pagella, TeX Gyre Pagella Math, Open Sans, DejaVu Sans Mono and the Noto CJK SC families. The build uses Fontconfig's `fc-match` and Python with ReportLab and pypdf (tested with 4.4.9 and 6.21.4 respectively).

Run `python3 paper/build.py` from the repository root to create both PDFs in `output/pdf/`. Supply `en` or `zh` to build one edition. Intermediate files go to `paper/build/`.
