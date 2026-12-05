# Worker Brief: `braid-matcher-build` — Typed `LOCK × KEY` Operator Convergence Engine (`tools/braid_matcher.py`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Follow **The Aletheia Method** (`Laws 1-5`, `SOP-12`, `SOP-19`, `SOP-20`, `SOP-22b`, `H4` zero Claude, `$0.00` pure Python stdlib + `fractions.Fraction`, `WEIGHTS=0`).

## 0. Mandatory `SOP-12` Preregistration First
- Append **`EXP-BRAID-MATCHER-V1`** to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and timestamped Preregistration Amendment + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## 1. Build `$HOME/Projects/expedition/tools/braid_matcher.py` (Zero External Deps, Exact-`Q`)
Inspect `$HOME/Projects/expedition/tools/forward_unlock_explorer.py`, `$HOME/Projects/expedition/tools/portal_ingest_interpose.py`, and `$HOME/Projects/expedition/cartography/EMERGENT_BRAID_ATLAS_DEC04.md` READ-ONLY (`rg -n` + `<=120L` slices) to ensure schema alignment (`OPERATOR_CARD_V1` + `epistemic_rag.sqlite` — DO NOT corrupt `epistemic_rag.sqlite`; use read-only queries or a separate non-destructive `operator_cards` table/JSON store `cartography/operator_cards.json`!).

Implement `$HOME/Projects/expedition/tools/braid_matcher.py` with:
1. **Typed `OPERATOR_CARD_V2` Schema (`cartography/operator_cards.json`):**
   - Seed with ALL `14` active expedition threads from `EMERGENT_BRAID_ATLAS_DEC04.md` (with exact domain-stripped primitives!):
     - `state_space` (typed enum/set: e.g., `NONNEGATIVE_CONE`, `PROBABILITY_SIMPLEX`, `SIGNED_LATENT_VEC`, `EXACT_INTEGER_LATTICE`, `BOUNDED_GRAPH_BUS`, `CAUSAL_DAG`, `KERR_QUADRATIC`, `KERR_HIGHER_H4`, `MEMORY_HIERARCHY`)
     - `locks` (list of typed residual obstructions: e.g., `KER_D3_DEG2_RAMP`, `STEALTH_LOW_CURL_POISON`, `PURE_PY_DISPATCH_015TPS`, `BF16_KV_8GB_OOM`, `RANK_DEFICIENT_CHANNEL`, `COLD_MMAP_MAJFLT`, `THERMAL_CLOCK_THROTTLE`, `SYCOPHANTIC_COUNCIL`, `EVAL_AWARENESS_STEALTH`, `ZERO_SUM_SIMPLEX_COLLAPSE`, `H2_KERR_GAIN_FLOOR`, `UNVERIFIED_LEAN_GUARD`)
     - `keys` (list of proved exact operators & invariants: what `locks` each `key` cancels, on WHICH compatible `state_space`s, and what exact `interference_hazards` it carries — e.g., `POST_QUENCH_MASKING_DI2`, `SHARED_LOOP_BLEED_DI1`, `SIMPLEX_CONSERVATION_VIOLATION`!)
     - `ev_num`, `ev_den`, `cost_num`, `cost_den` (exact integer/rational `fractions.Fraction` — ZERO float drift!), `deadline_priority`, `evidence_tag` (`PROVED_LEAN`, `BLIND_15_SEED`, `LIVE_SILICON`, `HONEST_KILLED`).
2. **Exact-`Q` `LOCK × KEY` Matcher + Space-Type Firewall + Destructive-Interference Flagging (`O(N)` indexed lookup!):**
   - CLI subcommands:
     - `--match-all --json`: Finds all compatible pairwise & triplewise `LOCK × KEY` convergences across all cards, automatically **REJECTS** space-mismatched pairings with explicit reason (MUST deterministically reproduce the **MoE zero-sum simplex vs HALO nonnegative bus** rejection and the **`h=2` Kerr gain floor** obstruction!), flags every known `DI` hazard (e.g., requiring Pre-Quench `D³` Tap when combining `QSI + D³` and Orthogonal Internal/Bus Split when combining `QSI + SiliLoop`!), and ranks surviving candidate braids by exact `fractions.Fraction` Smith-rule `EV / cost`!
     - `--query-lock <LOCK_ID>`: Instant `<1s` lookup returning all `KEY`s across the 7 pillars that can cancel an open obstruction (plus compatible spaces and required orthogonal wiring!).
     - `--ingest-card <card.json>`: Validates schema strictly (fail-closed, `type(x) is int`, zero bare `assert`s, `allow_nan=False`), adds to `operator_cards.json`, and prints immediate newly-unlocked braids!
     - `--selftest`: Runs exact-`Q` unit tests + **`>= 8` domain-valid `R5` negative controls** (space-mismatch MUST reject QSI→MoE simplex; `DI` wiring MUST flag unorthogonalized `QSI+D³` & `QSI+SiliLoop`; missing-key lock MUST remain `UNRESOLVED`; malformed/bool-int/NaN card MUST fail closed; exact `Fraction` rank order tie-breaking!).
3. **Run & Discover Unseen Convergences (`SOP-22b`!):**
   - Execute `python3 -I -B $HOME/Projects/expedition/tools/braid_matcher.py --match-all --json` and save output to `$HOME/Projects/expedition/scratch/braid_matcher_report.json` + crisp Markdown summary `$HOME/Projects/expedition/scratch/BRAID_MATCHER_V1_RECEIPT.md` highlighting ANY **newly discovered high-`EV/cost` `LOCK × KEY` convergence** we haven't executed yet!

## 2. Verification & Hygiene
- `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-exact SHA-256 on `tools/braid_matcher.py --selftest` and `--match-all --json`.
- `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check` on `tools/braid_matcher.py`, `cartography/operator_cards.json`, and `scratch/BRAID_MATCHER_V1_RECEIPT.md` (`0` bare `assert`s, `0` leaks, `0` host paths, `WEIGHTS=0`).
- Append verdict + SHA-256s to `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, card count, matched braids, rejected space-mismatches, top newly discovered `LOCK×KEY` braid, `3x -I` + `R5` + `audit-check` verdict, receipt SHA) + `swarm_wait`.
