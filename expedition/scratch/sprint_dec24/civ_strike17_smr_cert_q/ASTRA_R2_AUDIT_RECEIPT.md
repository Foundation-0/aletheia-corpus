VERDICT: PASS

- Python 3.14.8 accepted 4/4 certificates in both trust modes under `-I -B`, `-I -O -B` and `-I -B -W error`.
- Each replay checked 72 safe tubes, 69 trip tubes, 148621 slope bounds and 219896 safety inequalities. All 64 cells gained at least 199200/260413.

- Independent bisection checked 5383 decay times and 65 energy brackets. At 492538 s, 310441140 kJ exceeds pool plus primary capacity by at least 376 kJ. The upgrade covers 450744 s.
- Fixed Boolean indices, loose claims, coarse flux rounding, test-created floats and partial verification. Added a fixed-flow safety witness and adjacent-second ceiling checks.

- Replaced broad error matching with exact reasons for 172 certificate edits, 98 engine forgeries and 30 verifier faults. Four omissions surfaced as false acceptances.

- Each run detected 300/300 pinned and 300/300 unpinned mutants, giving 1800/1800 outcomes. All 66 analytic checks, 27 matching-model controls, genuine and alternate proofs and four false-witness controls behaved as required.

- All three builds reproduced every certificate byte. Standalone replay matched. AST and bytecode scans found no inexact arithmetic, assertions or shared function bodies. No cache or absolute home paths remain.

Output SHA-256 values matched across all three runs.
- Pinned verifier `0147d6702a75585033ca6f8e92db150f25c2b33e7b57bdaad20f1aaa54671ccb`
- Unpinned verifier `3bca510c4553ce0c13569eebe89c0ab2f1463f9db6a5160cc297b72f708a3d13`
- Mutation suite `003ff608364eaf03ec5e3b277e95a1c8eaccc6f56025eff9be88581641e05011`

FINDINGS, README and METHODS each passed the strict duplicate gate with 0 failures and 0 warnings. `sha256sum -c SHA256SUMS` verified 10/10 files and exited 0. This verdict covers the lumped model only.
