# SOP-26 — AlphaXiv pure-math PDF layout fix (Paper A + Paper B)

Date: 2026-12-15 · Engine: Tectonic 0.15.0 (XeTeX + xdvipdfmx, `/var/tmp/tectonic_bin/tectonic`), the
engine both shipped PDFs were built with. BEFORE logs come from rebuilding the untouched `.v1_bak`
sources (they reproduce the shipped page counts: 9 and 13 pages).

## 1. Root cause

1. **Compressed column (A and B).** `\documentclass[11pt]{amsart}` with no `geometry` keeps the class
   default `\textwidth = 360pt` (5.0 in) on a 612 pt letter page. That is 58.8 % of the width, with
   126.7 pt (1.76 in) side margins. Measured column span: **0.586** in both papers.
2. **Right-edge bleed (B only).** B had no `\title[short]{...}`, so amsart put the full 89-character
   title, upper-cased, into the running head on **odd/recto pages** (3, 5, 7, 9, 11, 13). amsart puts
   the author on even pages and the title on odd pages, so the defect was on odd pages, not even.
   That header is an unbreakable `\hbox` 133.87 pt wider than the 360 pt column. The glyphs `MODULO p³`
   end at x = 614.54 > 612, so they are **cut off by the paper edge** (right margin −2.54 pt).
   Separately, 8 body overfulls (1.7–106.4 pt) caused bleeds into the margin on pp. 4 and 10.
3. **Masking effect, found while building the gate.** B's raw text extent (0.759) *looked* full-width.
   That was only because the overflows were stretching it. Measuring raw min-x/max-x would have
   passed B's narrow column. The gate therefore measures the typeset **column** (p10 of line x_min to
   p90 of line x_max). Raw extent is reported alongside and policed by the bleed check.

## 2. Gate: `scripts/pdf_layout_audit.py`

Stdlib-only, 0 `assert`s, exit 0 = PASS / 1 = gate FAIL / 2 = tool or usage error (fail-closed).
- **G1 edge bleed:** every `pdftotext -bbox-layout` word box and every `gs -sDEVICE=bbox` ink box must
  sit ≥ `--min-margin-pt` (36) inside the page on the left and right, and ≥ `--min-vmargin-pt` (18) at
  top and bottom. The vertical threshold is separate because amsart running heads and folios sit about
  51.6 pt from the top edge, inside the 1 in margin, which is correct design.
- **G2 narrow column:** median column-span ratio over pages with ≥ 10 lines must be ≥ `--min-span-ratio` (0.68).
- **G3 log:** max `Overfull \hbox` must be ≤ `--max-overfull-pt` (1.0). Undefined refs or citations also FAIL.
- **G4 tex guard:** amsart without geometry; a `\title` over 55 chars with no short head, or a short
  head over 52 chars; missing `microtype` or `xurl`.
- `--render-dir` runs `pdftoppm -png -r 150`; `--json` gives deterministic machine output.

Two bugs in my own first draft were caught on the BEFORE runs and fixed before any result was trusted:
(a) the line counter matched `<line>` but the tags carry attributes, so every page counted 0 lines and
the span gate failed with `None`; (b) the raw-extent masking effect described in §1.3.

**3× `-I` parity** (script sha256 `e92eff6e5503a3dacbb84f6fd52d670becffef09712f53b2705ca86cf4768406`):
`python3 -I -B`, `-I -O -B` and `-I -B -W error` give byte-identical JSON, identical exit codes and
empty stderr on all 4 inputs:

| input | rc | JSON sha256[:16] |
|---|---|---|
| A before | 1 | fe5714bfd4576a0e |
| A after  | 0 | c370cb38d9176517 |
| B before | 1 | edc8d1fcf0d13ca0 |
| B after  | 0 | 8d423aa6827e7280 |

## 3. BEFORE vs AFTER

| metric | A before | A after | B before | B after |
|---|---|---|---|---|
| gate verdict | **FAIL** | **PASS** | **FAIL** | **PASS** |
| pages | 9 | 8 | 13 | 9 |
| median column span (W = 612 pt) | 0.586 | **0.765** | 0.586 | **0.765** |
| median raw extent | 0.587 | 0.770 | 0.759 (inflated by overflow) | 0.770 |
| min left margin (pt) | 126.29 | 69.98 | 126.29 | 70.28 |
| min right margin (pt) | 126.13 | **69.86** | **−2.54** (off-page) | **67.99** |
| edge bleeds | 0 | 0 | 28 on pp. 3, 5, 7, 9, 10, 11, 13 | 0 |
| Overfull \hbox (count / max pt) | 0 / 0 | 0 / 0 | 14 / 133.87 | **0 / 0** |
| Underfull boxes | 0 | 0 | 10 | 0 |
| undefined refs/cites, LaTeX warnings | 0 | 0 | 0 | 0 |
| PDF Producer / Creator | Ahraz Arifuddin / – | Ahraz Arifuddin / – | `xdvipdfmx (0.1)` / `LaTeX with hyperref` | Ahraz Arifuddin / – |

AFTER also passes the strict acceptance run `--min-span-ratio 0.72 --min-margin-pt 55`. Neither AFTER
PDF contains `/home/` paths or vendor/AI strings. The old 13-page B PDF also leaked the
`xdvipdfmx`/hyperref strings, which are now gone.

## 4. Every BEFORE overfull in B and its fix (A had none)

| log line(s) | pt | offending material | fix |
|---|---|---|---|
| `\output` ×6 | 133.87 | odd-page running head `COMPLETE CLASSIFICATION … MODULO p^{3r}` | `\title[Binomial Supercongruences Modulo $p^{3r}$]` (36 chars) |
| 53 | 16.36 | display `B_s(N,M;c)=…,\qquad v_{m,s}(N;c)=…` | absorbed by 6.5 in measure |
| 113 | 73.83 | display `U_j=…,\qquad T_j=…` | absorbed by 6.5 in measure |
| 127 | 57.57 | display `E_m(c)/p ≡ … ,\qquad h=…,\quad q_k=…` | absorbed by 6.5 in measure |
| 138–139 | 13.49 | paragraph "deformation $c=-27/4$ …" | absorbed (reflow) |
| 157–158 | 1.73 | tuple list `(5,5),(10,2)…` | absorbed (reflow) |
| 179–189 | 8.40 | `tabular` p-columns = 0.94\textwidth **+ 6\tabcolsep** | each column `p{\dimexpr…-2\tabcolsep}` (total exactly 0.94\textwidth), `>{\raggedright\arraybackslash}` (removes the 3 underfull rivers); `+array` |
| 206–207 | 106.39 | `\texttt{BalaSupercongruence.lean}` … paragraph | absorbed (reflow) |
| 221–222 | 30.54 | inline `$F=N_{1234}^2-\prod N_{\widehat i}=…$` | absorbed (reflow) |

New overfulls that appeared at the wider measure, all fixed (line numbers refer to the AFTER source):

| line(s) | pt | cause | fix |
|---|---|---|---|
| 74–75 | 36.31 | `\texttt{Bala.rationalClassification}` (no break points) | `\texttt{Bala.\allowbreak …}` on all 8 `Bala.*` identifiers |
| 167–168 | 12.45 | run of inline tuples `(s,p,m,n,r)=(6,5,5,1,1)…` | `\setlength{\emergencystretch}{2em}` (A already uses this) |
| 232–233 | 85.18 | `$M^*\in[536351384/10^8,\,536351385/10^8)$` | `,\allowbreak\,` inside both bracket intervals |

`\allowbreak` and `\emergencystretch` only add break opportunities; the glyphs are unchanged when no break is taken.

## 5. Preamble changes (both papers)

`\usepackage[letterpaper,margin=1in,headheight=14pt]{geometry}`, `microtype`, `xurl`, and
`\ifPDFTeX [T1]{fontenc} + lmodern \fi`. The guard is a deliberate choice. The build engine is XeTeX,
whose native TU encoding already sets Latin Modern. Forcing 8-bit T1 under XeTeX would break the
literal U+2014 em dash on B line 169. Under the guard the glyphs are identical, and the source still
builds with pdflatex (for example on arXiv). Short heads: A `All-$r$ Fuss--Catalan Quasimodular Tower`
(37 chars; was `The all-$r$ … quasimodular tower`), B as above. B also gains the same
`\hypersetup{pdfauthor=…,pdfcreator={},pdfproducer={}}` and Producer `\special` that A already had.

**Content identity:** the source diffs contain only the preamble lines above, the short titles, the
`\allowbreak` hints and the tabular column spec. I extracted the text of both PDFs, removed headers
and folios, and normalized whitespace and hyphens. Every character of body text is identical. The
only differences are header text and where the first-page `Date:` footnote falls in reading order.

## 6. Visual check (PNG, 150 dpi)

I read A pp. 1, 2, 3, 6 (both tables) and 8 (last), and B pp. 1, 2 (even head + Lean identifiers),
3 (odd head), 6 (locks table), 8 (former 85 pt interval) and 9 (last + references). All have
balanced 1 in margins, no glyph near the right edge, centered running heads with lots of room,
ragged-right table cells with no rivers, and display math that fits. A p. 5 is short (28 lines)
because the source has a `\clearpage` before §7; that was already there and I left it.

## 7. Shared template audit (read-only, not modified)

`repos/math0/templates/paper.tex` (sha256 `a48f299d…fee03e`): **not vulnerable to the root cause**,
because it already loads `geometry` with margin=1.1in (6.3 in measure, 74.1 % span, which passes the
0.68 and 0.72 thresholds). G4 flags two latent issues: (1) `\title{TITLE}` has no `[short]` slot, so
any real title over about 55 chars will overflow the odd-page head exactly as Paper B did; (2) it is
missing `microtype` and `xurl`. Recommended: `\title[SHORT ≤52]{TITLE}` and add both packages.

## 8. Not done / follow-up

- The **live AlphaXiv URLs still serve the old PDFs.** Re-uploading is an outward-facing action and was
  not part of this task. `alphaxiv_allr_fcq_weierstrass/PUBLISH_RECEIPT.json` still records the v1.1
  upload (sha `3fedf1b3…`, 9 pages), which is now the `.v1_bak`.
- Backups: `paper.tex.v1_bak` and `paper.pdf.v1_bak` in each paper directory are byte-identical to the
  shipped files (`cp -p`, original mtimes kept).
- Evidence: `pdf_layout_audit_renders/paper_{a,b}/` holds `audit_{before,after}.json`,
  `paper{,.before}.log` and `page-N.png`.
