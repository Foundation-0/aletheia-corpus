# CAD vector takeoff · evaluator handoff · 2026-12-12
Synthetic plots only. No client files accessed. Keep the evaluator isolated.
Build with Python 3.11+, C11, Make, pkg-config, PDFio, libdeflate and Lean 4.36.0.
`cd [REDACTED_SECRET:unix_home_path]/Projects/cad-vector-takeoff && make -B`
Smoke fixture · `python3 -I -B run.py generate build/plan.pdf --dense --seed 41 > build/truth.json`
CLI · `python3 -I -B run.py extract build/plan.pdf --page 0 > build/result.json`
For integration replace the PDF argument locally. Pages are zero-based. Use one thread per worker.
Under Python -I, insert the trusted root once with `sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/cad-vector-takeoff")` after importing sys.
`from cad_takeoff import extract`
`r = extract(pdf_path, page=0, wall_weight=0.62)`
Only exit 0 and `r["status"] == "ACCEPTED"` release `r["takeoff"]`. Treat worker failure as review.
Exit 2 means ABSTAIN_NEEDS_REVIEW. Inspect review[].stage, reason and bbox. No partial BOM.
Boxes use unrotated y-up PDF points [left,bottom,right,top]. Unreadable page bounds can be null.
API exact values are Fraction. Parse JSON rational strings with Fraction. Scale is model/paper.
Gross wall_length and room perimeters use centerline inches including openings. Areas use square inches.
Single orthogonal double-rail plan, two witnessed chains per axis, one scale title and a labeled horizontal graphic bar required.
Three original SHX faces share templates with the generator. Vendor font coverage and real-sheet accuracy are unknown.
Lean verifies chain arithmetic, measured coordinates, closure, area and perimeter identities. Visual classification remains empirical.
264/264 clean exact, 54/54 corrupt reviewed, 0 silent errors observed. No universal quote guarantee.
Dense mean 85.868 ms, p95 165.407 ms. 316/318 overall below 200 ms. Worst 340.795 ms.
`make audit` passed all 33 checks in three modes. Reproduce timings with `python3 -I -B -W error run.py benchmark`.
See README.md, SOKO.md, evidence/benchmark.json and evidence/audit.json for scope and results.
