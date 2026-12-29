# FIX_QLDPC_HOOK_README_V3 RECEIPT

- Scope: deliverable/README.md lines 14 and 78 only; deliverable/SHA256SUMS regenerated.
- Exact-diff proof: restoring only lines 14 and 78 reproduces the R2 README hash 71985a685e8ed10c171c8e988697d21674a9cf11330dbde59ec70facd61bfa2c, so no other line changed.
- Item 3 (line 14): hook spread now states a matching-type ancilla fault (Pauli type `k` on a type-`k` ancilla: X on an X-ancilla or Z on a Z-ancilla) and that an opposite-type fault such as X on a Z-ancilla leaves data unchanged. Matches `Hook.lean:24,29,60` and `Pauli.lean:95`.
- Item 5 (line 78): now states that `w`, `d`, the effective hook distance and `F` all share one Pauli sector `k`, with X-check weight bounding X-sector distance under X faults on X-ancillas and likewise for Z. Matches `Hook.lean:99,119,249,286`.
- Integrity: 30/30 non-README file hashes byte-identical to the prior manifest; no strays, symlinks, `.lake/` or `__pycache__/` entries.
- Prose gate: `verify_apros_gate.py --dupes --strict deliverable/README.md` exited 0 with 0 failures and 0 warnings.
- Hygiene: 0 em dashes, 0 host paths, 0 usernames, 0 internal IDs; all local file, directory and module references resolve (0 unresolved).
- Manifest: 31 entries, sorted, self-excluding; `cd deliverable && sha256sum -c --strict SHA256SUMS` exited 0 with 31/31 OK.
- Verdict: Items 3 and 5 fixed; Items 1, 2, 4, 6, 7, 8, 9 untouched; zero regressions.
