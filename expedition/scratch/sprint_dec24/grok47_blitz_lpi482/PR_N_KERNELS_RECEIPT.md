# PR-N Kernels Receipt — RoPE Commutant Table Gauge Study

- PR: https://github.com/Moissanite-Labs/kernels/pull/125 (OPEN)
- Branch: `feat/rope-commutant-table-gauge-mla-qknorm`; commit `87af10490bc7c34a65a672df5323059315611bb5` (headRefOid verified live)
- Folder: `studies/rope_commutant_table_gauge/` (README.md, both verifiers, SHA256SUMS.txt)

## R4 three-mode parity (stdout SHA-256 identical across `-I -B`, `-I -O -B`, `-I -B -W error`; rc=0, stderr 0 bytes)

- verify_rope_commutant_gauge.py: `729c676bad91e7e6eaf55dd0fdb1b8537fc9e690ad865295baa9dea8177c60fd` (40/40)
- independent_oracle_rope_commutant.py: `140543c8bbd4c4b11694bb73b11a480f234819e1ed382a141f904f39ae9b75e3` (32/32)

## sha256sum -c SHA256SUMS.txt

```
README.md: OK
verify_rope_commutant_gauge.py: OK
independent_oracle_rope_commutant.py: OK
```

File SHA-256: README `8c3d1363...ea2c9`, verifier `a3745fdc...102e9`, oracle `ab171286...aeb44`, sums `10a9d5c0...283f`.

## Gates

- Bare asserts in *.py: 0. Hygiene grep `/home/|LPI-|SOP-|grok|astra|mistral|gemini|claude|codex` (both cases): no hits; no unicode dashes/curly quotes; no internal IDs.
- `verify_apros_gate.py --dupes --strict README.md`: PASS, 0 failure(s), 0 warning(s).
- PR body local gate: PASS 0/0. Live read-back (`gh pr view 125 --json body`): PASS 0/0; live body byte-identical to the approved copy except one API trailing newline; automated-posting blockquote present exactly once.

## Math check (column vs row convention)

Column table $H R_i$ / $H^{-T} R_j$ exact to 5.2e-16 (verifier), 3.5e-16 (oracle); row right-multiplication $q(R_i H)$ exact to 4.3e-16; wrong order fails at rel ~1.0 in both. Recorded seed-482 ladder re-executed: 10.437094 raw, 10.418979 weight-only, 6.759184 table, 6.458056 full GL; hybrid MLA 482.844160 -> 5.545411.
