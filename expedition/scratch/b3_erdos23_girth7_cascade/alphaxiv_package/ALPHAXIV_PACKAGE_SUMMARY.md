# alphaXiv package summary (Wave 6 provenance polish)
PR #310 commit: 92341fd1e8456abdf56422e90db7d8ccd876ad71 (prefix 92341fd1; branch study/erdos23-girth9-and-why-peels, PUSHED)
Pentagon multiplier: nu = 3672335/1 > 0 (explicit nu >= 0 check; negative nu rejected). Tamper count: 57 of 57 rejected.
SHA-256: paper.pdf 68f2190343eb88b4787ea845f4b223b6a59fbd3a70b24e2018ac2ebddf893d21
SHA-256: paper.tex 4b05bc009eaa4c3e55023aebb8294d43e7c232e6808611b311b13dcca47ba642
SHA-256: paper.md 79a1f94c6a12a34eb1c2b28d0d16addd13a27b92bb8020b70091a7a9fa6e1b4b
SHA-256: references.bib 3cee53e0df3e40f8a6647c87c32b2af2d999c72cb290c9526a8d175e0c4432c5
SHA-256: probe_erdos23_neighbors.py bd969f16f62327684c96e929b52b91279c248867257eff58fd6aa32e03af01db
SHA-256: ERDOS23_NEIGHBORS_CERT.json f9c071eb5f8baacfbff3a9734a401fd57ef956f83948a254e85d8a53372cc947
Resolved (Waves 1-5): all Report 1 and Report 2 items P0-1, P1-1, P1-2, P2-1..P2-3
Wave 6: [x] P1.1 PR 310 embeds 4 rational inputs; w, P^-1 w, L_t/a_t, ell_0=3,400,719 computed; PR 309 Lean separate (tex, md, METADATA)
Wave 6: [x] 8.4 exploratory 1/81, 1/121 targets labelled weaker | [x] 9 ed(G)/(eps N^2) as \frac
Wave 6: [x] 5.3 shipped +1 acceptance control vs +10^9 rejection; 10^6 claim removed | [x] md Table 7 caption below
Gates: probe in 3 modes (-I -B, -I -O -B, -I -B -W error) x (--check-only, --self-test): all rc=0; 0 bare asserts
Gates: pdflatex+bibtex: 0 Overfull, 0 undefined refs/cites, 0 BibTeX warnings; 15 pages
Gates: pdf_layout_audit 3x bit-identical PASS, bleeds 0; 15 preview PNGs at 150 dpi re-rendered
Gates: verify_apros_gate --dupes paper.md 0 FAIL / 0 WARN; also on the 3 modified PR markdown files
Gates: aletheia audit-check --safety-scan --include-host-hygiene PASS on all 5 package files and 5 PR files
Gates: 0 em/en dashes, 0 /home/ paths, 0 ticket IDs, 0 model or vendor names in prose
PR #310 worktree: /tmp/wt_math0_pr310_fix (clean, committed, push left to coordinator)
Scratch copies of probe and CERT match PR #310 byte-for-byte
