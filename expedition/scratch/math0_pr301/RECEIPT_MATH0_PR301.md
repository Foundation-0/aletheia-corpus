# PR 301 audit receipt
Status: partial audit; full proof and dependency replay outstanding.
Author: orda-aska; state: OPEN.
Title: abc-improved v2: certificate-driven constants (inner exponent 75 at n = 0).
Head: 7f6d4fa2cfc3b821d74cb5600c6070faa2f46bc5.
Files changed: 8; complete diff and head file snapshots downloaded via gh.
CI: three CodeQL checks passed; package workflow reported disabled.
Axioms: PR reports standard Lean axioms only; not independently replayed.
Python: shipped verifier passed normal, optimized, and warnings-as-errors modes.
Finding: proposed universal rational abc bound has e(0)=75; table optimality is verifier-supported, not Lean-proved.
Recommendations: run package CI, independently review search reductions, add non-vacuity and negative controls.
LPI mapping and proof dependency review remain unverified.
Report SHA-256: 4e9c07e02c66e184db4624f730c3935a1fffa3bc12ba9432d9ef47b2b601192a
Diff SHA-256: 3d562ca169693a7ae48969cd57f61f451ad839fa857718ac429abaf316a19470
em=0 en=0
