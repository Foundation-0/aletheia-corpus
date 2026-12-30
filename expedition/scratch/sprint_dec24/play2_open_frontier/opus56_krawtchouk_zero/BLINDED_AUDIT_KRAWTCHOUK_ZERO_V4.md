# VERDICT: PASS
SHA256SUMS SHA-256: 149f90964929405c5084780d7b8051c5500aab840b1d8214a7037aff729c83cd
Gate 1 PASS: snap `sha256sum -c --strict SHA256SUMS` exit 0; 21 entries, LC_ALL=C filename-sorted, 0 duplicate names/lines, self-excluding; 22 files total, 0 strays, 0 symlinks, 0 `.lake/`, 0 `__pycache__`.
Gate 1 links: 6 README links (4 external, 2 relative); both relative links resolve inside deliverable; 0 escaping `../` links.
Gate 1 hygiene PASS: 0 hits in deliverable+comment for `/home/`, `/Users/`, Track S, EXP-Q, LPI-, SOP-, CS-, KG-, AUDIT- patterns, secret patterns, em dash.
Gate 2 static PASS: 0 `sorry`/`admit`/custom `axiom`/`native_decide`/`Mathlib`; toolchain `leanprover/lean4:v4.37.1` (runtime 4.37.1).
Gate 2 guarded PASS: one chained guarded command (`lake build --wfail && lake env leanchecker --fresh KrawtchoukZero && KRAWTCHOUK_AUDIT_ALLOW_CHOICE=1 lake env lean AxiomAudit.lean`) exit 0; sandbox required `XDG_CACHE_HOME` inside snapshot for the guard lock only.
Gate 2 axioms: 101 source theorems, 344 theorem constants, 412 package constants; observed `[Quot.sound, Classical.choice, propext]`; 60 source theorems use choice; `AXIOM_AUDIT_OK`.
Gate 2 default PASS: default `lake env lean AxiomAudit.lean` exit 1 with `AXIOM_AUDIT_FAILED: unexpected axioms [Classical.choice]`, as README states.
Gate 3 PASS: Lean signatures match README+comment for m=0 iff odd, m=1 none, m=2 iff A=B even, m=6 odd-A exclusion, families m=3,4,5,6,8; m=7 is Lean Thue/divisor-23296 reduction plus external PARI enumeration; `A,m>=9` stated open.
Gate 4 asserts PASS: 0 AST `Assert` nodes in each of the 4 `search/*.py` files.
Gate 4 oracle/root PASS: in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) oracle exit 0 (`certified=14 crosschecked=18928 box_triples=1673711 box_zeros=0`); root self-test exit 0; grids 9/40/9/3000 (`pairs=95744`) and 8/8/9/50000 (`pairs=49992`) exit 0 with 0 zeros.
Gate 4 Thue PASS: all 3 modes, `gp` absent from PATH: default exit 0 (`PARI_GP_UNAVAILABLE`), `--require-gp` exit 1; with `LD_LIBRARY_PATH`+`--require-gp --gp gp-2.19` exit 0 reproducing witnesses `(2,47,21)` and `(3,14,5)` (`THUE_OK PARI/GP 2.19.1`).
Gate 4 curve PASS: venv SymPy 1.14.0 (system python lacks SymPy); full once `-I -B --a-max 10000 --m-max 10000000` exit 0 in 12s, 0 hits for `9<=A<=10000,9<=m<=20` and `A=8,9<=m<=10000000`.
Gate 4 curve parity PASS: subset `--a-max 100 --m-max 1000` (superset of stated m<=12 subset; CLI has no m-min) exit 0 in all 3 modes with 0 hits; `py_compile` of all 4 scripts exit 0 in all 3 modes.
Gate 5 PASS: README cites MO 515696, Habsieger-Stanton 1993, Krasikov-Litsyn 1996, formal-conjectures#12691 with matching titles/authors/URLs; live checks MO 200, UMN PDF 200, GitHub 200, ScienceDirect 403 (bot block on live URL).
Gate 6 PASS: apros gate `--dupes --strict` exit 0 on README and on comment, each `0 failure(s), 0 warning(s)`.
Gate 7 PASS: `.audit_snap_v4b/` deleted (`chmod -R u+w`, `rm -rf`, exit 0, absent after); source `sha256sum -c --strict SHA256SUMS` re-verified exit 0, 22 files, 0 symlinks/caches, 0 modified/extra files.
