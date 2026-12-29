# Fix receipt: QldpcHook README round 2

Scope: only `deliverable/README.md` edited; `deliverable/SHA256SUMS` regenerated (31 entries, sorted by path, self-excluding).

Diff summary (README lines after edit):
- Item 3 (line 76): added `Depth τ D` and `t ≤ D` and rounds `t` through `D - 1` to `hook_propagation` with type-k ancilla fault; kept `T.Simple` exact support for `hook_support_eq`.
- Item 4 (line 74): `x_clean_iff` now starts the X error on an X-ancilla and notes a data X error can reach a Z-ancilla as its syndrome.
- Item 5 (line 78): `hook_distance_bound` now gives `d ≤ ⌊w/2⌋ · F.length` for logical fault lists and calls `w` an upper bound on Pauli check weight for simple graphs.
- Item 6 (lines 20, 89, 90): added `Colours` premise inside main result 1; `lp_exact_depth` states the exact depth iff; `lp_label_suffices` states both directions with `Proper`, `Depth D` and `Commutes` on both schedules.
- Item 8 (line 94): `bicycle_exact_depth` states existence at depth bound D iff `m + n + (m * n mod 2) ≤ D`.

Items 1, 2, 7, 9 left untouched.
apros gate: exit 0, 0 failure(s), 0 warning(s) (`--dupes --strict`; script at `Projects/expedition/scripts/verify_apros_gate.py`, as the `.agents/skills/apros/scripts/` path is absent).
Hygiene: 0 em dashes, 0 host paths, 0 usernames, 0 internal IDs, 0 `.lake/` or `__pycache__/`, 0 broken local links (16 resolved).
Integrity: before/after SHA-256 of all 30 non-README files identical (30/30); `sha256sum -c --strict SHA256SUMS` exit 0 (31/31 OK).
New `README.md`: 71985a685e8ed10c171c8e988697d21674a9cf11330dbde59ec70facd61bfa2c
New `SHA256SUMS`: a2754dca6f65ba2b489ca1e3ecbee8a7c47c2901ec93bc2cc9c76a72f6bd1e5d
