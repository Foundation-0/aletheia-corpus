ALETHEIA-SCOPE: systems

# Pure-Math Portal Excavation & Exact-Q Cross-Pollination: `1337isnot1337/solved-conjectures` (Dec 14–16 Wave)

You are an autonomous pure-mathematics researcher applying The Aletheia Method (Laws 1–5, exact-Z/Q verification, Turn-0 Domain-Stripped Interposition, SOP-27 Why-Peeling, and LPI-95 5-Lens Neighbor Excavation). This task is 100% pure combinatorics, coding theory, extremal graph theory, and discrete algebra.

## STRICT CONSTRAINTS
1. **ZERO `lake build`, `lean`, or heavy memory workloads** (keep RAM < 500 MiB). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) for exact `int` / `fractions.Fraction` / `sympy` verification only.
2. **Read-only on `1337isnot1337/solved-conjectures`** (clone via HTTPS into `$HOME/.cache/aletheia-work/solved_conj_excav`, inspect thoroughly, and `rm -rf` that temp clone before finishing — do NOT open 3rd-party PRs without explicit sign-off).
3. Write ALL outputs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave/`.

## Mission

### Phase 1: Full-Branch & Recent-Commit Excavation (Dec 14–16, 2026)
1. Clone `https://github.com/1337isnot1337/solved-conjectures.git` (shallow `--depth 150` is fine; also check non-`main` branches and open PRs via `gh api` / `gh pr list`).
2. Enumerate ALL new `results/` folders / theorems added or substantially updated since `2026-12-14` (`git log --since="2026-12-14"`).
3. Select the **top 4–6 highest-signal mathematical breakthroughs** — DEFINITELY including:
   - `trifferent-code fourth moments` (`0f77022`)
   - `Shannon-capacity promise` (`7ab4f7d`, `#2553`)
   - `Cerny bound for connected swaps` (`29b87bb`)
   - `edge-deck path orders` (`4930a2a`, `#2548`)
   - `release move` (`dadaaae`, `#2571`)
   - Plus any other major coding-theory, number-theory, extremal-combinatorics, or spectral-graph solves in the Dec 14–16 window!
4. Read the actual proof files/notes/verifiers in full (ZERO title-skimming!).

### Phase 2: Turn-0 Domain-Stripped Interposition (`portal_ingest_interpose.py`)
For the top 3–4 solves, strip domain vocabulary to bare mathematical operators (moment inequalities, Krawtchouk/Delsarte LP polynomials, Lovász-theta/Haemers rank bounds, automaton reset matrices, reconstruction decks) and run:
`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<title>" --text "<bare operator summary>" --json`
Save outputs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave/interpositions.json`.

### Phase 3: Deep Exact-Z/Q Cross-Pollination & Sharpening Strike
Inspect our relevant canonical local repos/work (read-only lookup of `cartography/` or GitHub `Foundation-0/gfq-codes`, `Foundation-0/quotient-lp-bounds`, `Foundation-0/math0`, `Foundation-0/incentre-lattices`) and test TWO concrete exact-operator hypotheses with zero-shared-code exact-Z/Q scripts:

1. **Strike A — Trifferent Codes Fourth-Moment Operator vs `Foundation-0/gfq-codes` Delsarte / Krawtchouk / `GF(q)` Hash Bounds:**
   - Extract the EXACT fourth-moment inequality / algebraic mechanism proved in `0f77022` for trifferent codes (`q = 3` perfect hashing: every 3 codewords differ in at least one coordinate).
   - Check in exact `Fraction`/`SymPy`:
     - Does the fourth-moment operator extend cleanly to **$q$-hash / $k$-different codes** (`q = 4, 5, 7`, comparing directly against our `Foundation-0/gfq-codes` `GF(3)`/`GF(5)`/`GF(7)` Delsarte LP walls!), OR where does the exact algebraic obstruction appear?
     - Can the fourth-moment inequality be **sharpened** (e.g., via higher moments $6$th/$8$th, SOS/Schur-complement relaxation, or Krawtchouk-weighted fourth moments) to beat the constant or finite-$n$ bound in `0f77022`?
     - Check whether `0f77022` has any tiny gap, sharper finite-$n$ refinement, or exact companion obstruction we could contribute back cleanly to `1337isnot1337/solved-conjectures` (remember: log candidate upstream contributions, do NOT open 3rd-party PR yet!).

2. **Strike B — Shannon-Capacity Promise (`7ab4f7d`) & Cerny Connected Swaps (`29b87bb`) vs `Foundation-0/quotient-lp-bounds`:**
   - Extract the exact spectral / Lovász-theta / Haemers / matrix-cone operator from `7ab4f7d` and the reset-word / graph-swap semigroup operator from `29b87bb`.
   - Test in exact `Fraction`/`SymPy` whether our exact quotient-LP / Schur-complement / companion-matrix techniques yield a sharper finite bound, a higher-rank generalization, or an exact extremal witness!

### Phase 4: Verification, `SOP-27` Peel & Clean Receipt
1. Write a standalone zero-shared-code exact-Z/Q verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave/verify_1337_dec16_wave.py` (**0 bare `assert`s**, deterministic SHA-256 JSON cert `DEC16_WAVE_CERT.json`).
2. Verify `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave` (`PASS`, `PYCACHE=0`).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave/REPORT_1337_DEC16_WAVE.md` including `SOP-27` Why-Peel (L0->L5) + `LPI-95` Neighbor Excavation (`U-1..U-5`) on any verified `N1`/`N2` finding, plus exact candidate upstream contributions for `1337isnot1337`.
4. `rm -rf $HOME/.cache/aletheia-work/solved_conj_excav` and confirm cleanup.
5. Write a concise final receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave_receipt.txt` (`<= 25` lines) with: commit count & top solves found, exact findings from Strike A & Strike B, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, Law-4 novelty tags (`N0/N1/N2`), and top 2 candidate follow-ups / upstream PRs.
