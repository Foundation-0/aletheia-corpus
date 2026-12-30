# Ship Exact 19-Benchmark Fixed-Width Clifford+T Arithmetic Frontier (`qcla_adder_10` 79/20/208, `qcla_com_7` 67/16/120, `adder_8` 79/27/146, `gf2^6..10_mult`) to `Foundation-0/math0`

You are a verified publication shipper running Mistral 5 Flash. Your job is to stage, independently fresh-clone verify, `apros`-gate, and open a clean Pull Request on `Foundation-0/math0` for our verified fixed-width (`U0`: zero extra ancillas, zero measurements, arbitrary $n$-bit inputs, exact absolute phase) Clifford+T arithmetic circuit Pareto frontier across 19 standard benchmarks (639 distinct verified schedules, 55 published QASM circuits, 12 independently replayed prior circuits, 102/102 adversarial mutations rejected, 3× R4 exact Python parity).

## Source Artifacts (READ-ONLY — do not modify source files)
- Source directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra05_quantum_tcount_frontier`
- Read `ASTRA05_QUANTUM_TCOUNT_REPORT.md` and `LEAN_HANDOFF_SPEC.md` first for exact numbers, Law-4 boundaries, and prior-art attribution!
- Study target folder in `Foundation-0/math0`: `studies/clifford-t-fixed-width-arithmetic-frontier/`
- Files to include (clean text/source ONLY — NO compiled binaries like `optimizer`, NO `.zip` archives like `ASTRA05_replay.zip`, NO `*.log` files, NO `__pycache__/`):
  - `verify_quantum_tcount.py` (check for zero internal IDs or host paths; keep exact verification intact!)
  - `optimizer.cpp`, `build.py`, `fetch_refs.py`, `fetch_seeds.py` (if clean text & helpful for full reproducibility — verify zero `/home/` or internal IDs!)
  - `circuits/*.qasm` (all 55 published QASM circuits)
  - `u14/*.qasm`, `door32/*.qasm` (if present and clean, for the 12 independently replayed prior circuits — check directory size first!)
  - `refs/` (exact reference pins & `.v`/`.qc` inputs needed by `verify_quantum_tcount.py` — check what `verify_quantum_tcount.py` reads!)
  - `audit/` (clean text pins, scrubbed of any host paths or internal IDs)
  - `pareto.tsv`, `metrics.json`, `mutations.json`, `lean_handoff_bundle.json`, `LEAN_HANDOFF_SPEC.md` (clean any internal IDs in `LEAN_HANDOFF_SPEC.md` or omit `LEAN_HANDOFF_SPEC.md` if it carries internal run names, keeping `lean_handoff_bundle.json` intact — check SHA-256!)
  - `R4.txt` (regenerated cleanly inside the staged study directory with relative paths only!)
  - `README.md` (newly written in Raz's voice per `apros` skill!)
  - `SHA256SUMS` (generated over ALL committed study files!)

## Hard Constraints & Safety Rules
1. **Stage directory:** Clone `Foundation-0/math0` STRICTLY inside `$HOME/.cache/pr_stage/math0_clifford_t_frontier` (NEVER `/tmp`!). Delete ALL `$HOME/.cache/pr_stage/math0_clifford_t_frontier*` directories after fresh-clone verification.
2. **NO Lean or GPU commands needed** (pure CPU Python 3× R4 exact verification!).
3. **Honest Law-4 Scope (follow `ASTRA05_QUANTUM_TCOUNT_REPORT.md` strictly!):**
   - Headline verified U0 triples `(T-count / T-depth / CNOT, 0 extra ancillas, 0 measurements, arbitrary n-bit inputs, exact global phase)`:
     * `qcla_adder_10` (36 wires): **`79 / 20 / 208`** (`-52 T` vs Wang & Cong GTO Table I `131`; improves depth `-59` and CNOT `-24` at equal T vs `Foundation-0/math0#454` `79/79/232`)
     * `qcla_com_7` (24 wires): **`67 / 16 / 120`** (`-24 T` vs GTO `91`; improves depth `-33` and CNOT `-5` at equal T vs `#454` `67/49/125`)
     * `adder_8` (24 wires): **`79 / 27 / 146`** (`-74 T` vs GTO `153`)
     * `qcla_mod_7` (26 wires): **`187 / 55 / 470`** (`-17 T` vs GTO `204`; plus CNOT-dominating alternatives `187/84/330` and `187/108/298`)
     * `ham15-low` (17 wires): **`85 / 37 / 238`** (`-4 T` vs GTO/MCRC `89`)
     * `ham15-med` (17 wires): **`180 / 82 / 362`** (`-13 T` vs GTO `193`)
     * `mod_mult_55` (9 wires): **`17 / 6 / 41`** (`-3 T` vs GTO `20`, verified by `TT + M512`)
     * `gf2^6_mult` (18w) `69/4/382` (`-8 T`), `gf2^7_mult` (21w) `97/5/580` (`-4 T`), `gf2^8_mult` (24w) **`99/5/712`** (`-24 T` vs Fisher et al. `123`; `-16 T / -109 D / -93 C` vs `#454` `115/114/805`), `gf2^9_mult` (27w) `135/5/1055` (`-4 T`), `gf2^10_mult` (30w) **`139/5/1157`** (`-18 T` vs Fisher et al. `157`).
   - Honestly disclose `FRONTIER_OPEN` misses (`mod_red_21`: `70` vs GTO `64`; `gf2^5_mult`: `59` vs Fisher `49`), note that T-par achieves lower QCLA T-depths (`11` and `12`) at higher T and CNOT counts, note CNOT trade-offs on Hamming/mod_mult where prior `#454` circuits use fewer CNOTs, disclose that GTO (`arXiv:2612.06602`) and Fisher et al. (`arXiv:2603.29894`) are preprint comparisons (with Fisher scoring diagonal signatures at free Clifford completion), and note that pure-`Init` Lean 4.37.1 formalization of the five bundled endpoints (`lean_handoff_bundle.json`) is in progress as a companion follow-up!
4. **Mandatory `apros` Writing Gate (SOP-24):**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Zero internal IDs ANYWHERE in committed files, filenames, commit messages, or PR body: NO `ASTRA`, `ASTRA-5`, `OPUS`, `OPUS-12`, `CLOUD-U14`, `U14`, `Door 32`, `Braid 5`, `SOP-`, `LPI-`, `CS-`, `EXP-Q`, `Track `, `KG-`, `AUDIT-`, model/vendor/CLI names, or `/home/<user>` paths! (Refer to prior local circuits cleanly by their GitHub PR URL `Foundation-0/math0#454` or descriptive names like `prior baseline`, NOT `Door 32` or `CLOUD-U14`!)
   - Zero em dashes (`—`), zero `@`-mentions.
   - End the PR body with exact footer: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` -> `0/0` PASS on:
     (a) `README.md`, (b) staged PR body, AND (c) re-fetched LIVE GitHub PR body (`gh pr view <num> --repo Foundation-0/math0 --json body -q .body`).
   - Run `grep -rnE '/home/|ASTRA|OPUS-|CLOUD-U14|Door 32|Braid 5|SOP-|LPI-|CS-|EXP-Q|claude|codex|mistral|gemini|anthropic|openai' studies/clifford-t-fixed-width-arithmetic-frontier/` and confirm 0 leaks (if `lean_handoff_bundle.json` contains `"astra_adder_exact"` identifiers as data keys, check whether `verify_quantum_tcount.py` checks `lean_handoff_bundle.json` by exact key/hash — if renaming breaks hashes, you may keep `verify_quantum_tcount.py`'s exact data checks cleanly or omit `astra`/`u14` prose references everywhere outside immutable JSON keys and note clearly in receipt!).

## Exact Execution Steps
1. Inspect `verify_quantum_tcount.py` to see exact relative input paths it reads (e.g., `circuits/`, `refs/`, `pareto.tsv`, `metrics.json`, `mutations.json`, `lean_handoff_bundle.json`, etc.) so the staged directory is 100% self-contained!
2. Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/pr_stage/math0_clifford_t_frontier`, checkout branch `feat/clifford-t-fixed-width-arithmetic-frontier`.
3. Stage all required clean text/source/data files into `studies/clifford-t-fixed-width-arithmetic-frontier/` (NO binaries, NO `.zip`, NO `.log`, NO `__pycache__`).
4. Run **3× R4 exact Python parity** INSIDE `studies/clifford-t-fixed-width-arithmetic-frontier/`:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_quantum_tcount.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_quantum_tcount.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_quantum_tcount.py`
   Confirm RC=0, 0-byte stderr, byte-identical stdout SHA-256 across all 3 runs, and 102/102 mutations rejected! Write clean `R4.txt` (relative paths only).
5. Write `README.md` (Raz voice, `apros --dupes --strict` `0/0`), generate `SHA256SUMS` for all committed study files (`sha256sum -c SHA256SUMS` 100% OK), commit, push, and open PR on `Foundation-0/math0` with `apros 0/0` body.
6. **Fresh-clone verification:** Re-clone branch into `$HOME/.cache/pr_stage/math0_clifford_t_fresh`, run `sha256sum -c SHA256SUMS` + 1× `python3 -I -B verify_quantum_tcount.py`, verify live PR body passes `verify_apros_gate.py --dupes --strict` `0/0`.
7. Delete BOTH `$HOME/.cache/pr_stage/math0_clifford_t_frontier` and `$HOME/.cache/pr_stage/math0_clifford_t_fresh`.
8. Write receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra05_quantum_tcount_frontier/MATH0_ASTRA05_PR_RECEIPT.md`.
