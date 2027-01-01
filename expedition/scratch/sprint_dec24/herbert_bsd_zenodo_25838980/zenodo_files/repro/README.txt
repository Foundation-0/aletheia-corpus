CONTINUITY AND THE BIRCH--SWINNERTON-DYER PROBLEM
Roy D. Herbert | 31 December 2026 | editorial revision
Pre-certification research manuscript; general strong BSD is not proved here.

The compiled paper and self-contained LaTeX source include six vector figures
and three tables. Build with a standard TeX Live distribution (Latin Modern,
AMS, amsthm, geometry, microtype, booktabs, xcolor, fancyhdr, TikZ, caption,
float and hyperref), running pdflatex twice to resolve references.

The original five C++20 audit programs and exact recorded output files are
unchanged. To reproduce:
  for f in BSD_*_AUDIT.cpp; do
    c++ -std=c++20 -O2 -Wall -Wextra -pedantic "$f" -o /tmp/bsd_audit
    /tmp/bsd_audit | diff -u "${f%.cpp}.txt" -
  done
The updated SHA256 manifest covers source, paper and prior evidence. Verify:
  sha256sum -c SHA256SUMS.txt

The appended checkpoint section J records the mathematical and editorial review
and distinguishes classical Sha finiteness of E5 from independent continuity-first
recovery. Candidate intake is not a native Lean certification.
