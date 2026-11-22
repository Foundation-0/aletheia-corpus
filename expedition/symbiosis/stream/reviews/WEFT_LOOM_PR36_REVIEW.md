# Technical Peer Review: `Moissanite-Labs/weft-loom#36`

- **PR:** `Moissanite-Labs/weft-loom#36` (*"notes: spliceware cellular substrate and lexicase anchor gating"*, non-draft, `MERGEABLE`, author `@orda-aska`)
- **Reviewed Commit:** `e0b431fdb5c866a5890584bed3d9f82ccb2c1be8` (`5` files changed, `+425/-0`: `notes/2026-11-18-sacred-splicer-cell-arena-and-lexicase.md`, `experiments/2026-11-18-c11-triangular-sum-lexicase/{README.md,harness.c}`, plus `+1` index rows in `notes/README.md` and `experiments/README.md`; `0` edits to `weft/`, `workers/`, or `.github/workflows/`)
- **Overall Assessment:** Honest, well-scoped design note (`Status: idea. Not adopted`, `Status: design`) with explicit claim tags (`source claim` / `proposed`) and a cleanly compiling standalone C11 arithmetic check. However, direct verification against the pinned primary source (`Moissanite-Labs/spliceware @ c1329b2471c81087e36ff11c15309d6b28a8247e`) surfaces **1 high factual misread (`v4_unigenesis.c`)**, **3 medium source/harness discrepancies (`v3_evogenesis.c` loop-free closed form + fuel/migrant gate divergence + self-embedded anchor forgery, and `harness.c` dead code / `ADD8` stub)**, and **1 minor stale PR-status note**. Fixing the factual claims about `v3_evogenesis.c` and `v4_unigenesis.c` makes the note accurate and ready to merge as a design record.

---

## 1. Clean-Room Verification Receipts (`e0b431fd`)

- **C11 Build & Byte-Exact Output Reproduction (`-O3 -Wall -Wextra -Werror -std=c11`):**
  - Compiled cleanly with `0` warnings under both **GCC `16.2.1`** and **Clang `23.1.3`** on Linux `x86_64`.
  - Both binaries exited `0`, produced **byte-identical stdout**, and matched the committed `## Output` block in `experiments/2026-11-18-c11-triangular-sum-lexicase/README.md:49-74` **byte for byte**.
- **Index & Hygiene Checks:**
  - `python3 -I -B scripts/check_index.py`: `index check: 35 records and 17 notes indexed` (`PASS`).
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on `experiments/2026-11-18-c11-triangular-sum-lexicase/` (`2` files) and `notes/2026-11-18-sacred-splicer-cell-arena-and-lexicase.md` (`1` file): **`PASS`** (`0` CRLF, `0` local path leaks, `0` safety findings).
- **Anchor Arithmetic & Pinned Links:**
  - Verified $T(n) = n(n+1)/2 \bmod 256$: $T(0)=0$, $T(5)=15$, $T(13)=91$, $T(37)=703 \equiv 191 \pmod{256}$.
  - All `7/7` pinned `Moissanite-Labs/spliceware @ c1329b2471c81087e36ff11c15309d6b28a8247e` file links resolve live (`docs/INDEX.md`, `docs/04-*`, `docs/05-*`, `docs/proposals/2026-11-lexicase-and-triangular-sum.md`, `substrates/c11/CHANGELOG.md`, `v3_evogenesis.c`, `v4_unigenesis.c`). Note that `Moissanite-Labs/spliceware#4` is now `MERGED` (`2026-11-19T03:26:54Z` @ `c1329b24`), so the PR body's *"pending merge"* wording can be updated.

---

## 2. Concrete Findings (Verified Against `spliceware @ c1329b24` and `harness.c`)

### 1. [HIGH] `v4_unigenesis.c` does not carry the 4-pair `(in, out)` anchor ladder or two-tier lexicase gate
- **Where:** `notes/2026-11-18-sacred-splicer-cell-arena-and-lexicase.md:80` and `experiments/2026-11-18-c11-triangular-sum-lexicase/README.md:82`.
- **Claimed:** `notes:80` states `v4_unigenesis.c` *"moves the same idea into a 64-byte header with an 8-word prior vector and anchor words at indices 14 and 15"*, and `README.md:82` states *"The same patch applies to `v4_unigenesis.c`, whose header carries the anchors at word indices 14 and 15."*
- **Observed in `Moissanite-Labs/spliceware` `substrates/c11/v4_unigenesis.c @ c1329b24` (`L27-32, L87-109, L355-382, L432-435`):**
  - Words `14` and `15` (`HDR_ANCHOR_LO`, `HDR_ANCHOR_HI`) pack a **single 64-bit integer** $N = T_k = k(k+1)/2$ (`stamp_triangular_anchor(Cell *c, uint64_t k)`), verified statically before execution by `verify_triangular_anchor()` via `8 * anchor + 1 == isqrt(8 * anchor + 1)^2` — **zero `(0,0),(5,15),(13,91),(37,191)` input/output evaluation**.
  - `evaluate_cell()` (`L355-382`) scores the cell on a completely different task — $f(x) = x^2 + 3x + 7$ over `{-5,-2,-1,0,1,2,4,7}` using scalar fitness `10000000 - total_err` — with no two-tier lexicase gate.
- **Suggested fix:** Correct `notes:80` and `README.md:82` to distinguish `v3_evogenesis.c` (4-pair `(in, out)` behavioural anchors + two-tier gate) from `v4_unigenesis.c` (static 64-bit triangular header checksum + scalar quadratic fitness), and restrict the proposed substrate patch to `v3_evogenesis.c`.

### 2. [MED] `v3_evogenesis.c` contradicts two source claims cited in the note (anti-unrolling and self-verifying / fuel-gated promotion)
- **Where:** `notes/2026-11-18-sacred-splicer-cell-arena-and-lexicase.md:33, 68-78` vs. `substrates/c11/v3_evogenesis.c @ c1329b24`.
- **Observed in `v3_evogenesis.c`:**
  1. **The anchor ladder does NOT force iteration in `v3_evogenesis.c` (`L622-635`):** The ISA includes `OP_MUL` and `OP_SHR`, so $T(x) = x(x+1)/2$ has a 6-byte straight-line closed form (`OP_IN, OP_DUP, OP_ONE, OP_ADD, OP_MUL, OP_SHR`) with zero loops! `build_seed_cell()` explicitly notes this in `L626` and seeds evolution with `{OP_IN, OP_DUP, OP_MUL, OP_SHR}` (`x*x >> 1`, two codons away from the loop-free closed form). Calling the ladder an anti-unrolling loop requirement should note that this fails in `v3_evogenesis.c`'s own ISA because `OP_MUL` + `OP_SHR` bypasses iteration.
  2. **Fuel is neither enforced on exhaustion nor compared in `v3_evogenesis.c`, and `3/4` candidates can take `champ` (`L446-458, L703-708, L739-755`):** Unlike `harness.c:91` (`over ? 256`), `v3_evogenesis.c:score_anchors()` ignores remaining `fuel` after `exec_cell()` returns, and `strictly_better` compares `(cand_anchors, cand_err)` only. Moreover, both local promotion (`L753`: `cand_anchors == 4 || cand_anchors > champ_anchors`) and UDP migrant promotion (`L704`: `manc >= 3 && (manc > champ_anchors || (manc == champ_anchors && merr < champ_err))`) allow a `3/4` cell to replace `champ` whenever `champ_anchors <= 3`.
  3. **Self-embedded anchors break security on incoming UDP migrants (`L205-215, L442, L703`):** `score_anchors()` reads the four `(in, exp)` pairs from the candidate's own `c->body + HDR_ANCHORS_OFF` without checking them against the canonical `(0,0),(5,15),(13,91),(37,191)` table (and `poll_network()` `L209-210` additionally calls `arena_lookup(h)` on an uninitialized `uint8_t h[32]` before `arena_put(&incoming, h)`). A trivial `OP_NOP` migrant carrying zeroed `body[14..21]` scores `4/4` with `err = 0` and hijacks `champ`.
- **Suggested fix:** Add a brief caveat under *"How the gate reads in the C11 code"* noting these three verified `v3_evogenesis.c` behaviors (`OP_MUL`/`OP_SHR` loop bypass, `3/4` promotion + ignored fuel, and unvalidated migrant header anchors) before writing any preregistered `v3_evogenesis.c` experiment.

### 3. [MED] Minor logic & stub mismatches inside `harness.c`
- **Where:** `experiments/2026-11-18-c11-triangular-sum-lexicase/harness.c:70-72, 109-121, 186-189` and `README.md:25`.
- **Observed:**
  - **Dead tiebreak (`harness.c:120`):** Reaching `L120` in `tier1_admits()` requires `cand.passed == champ.passed == NUM_ANCHORS (4)`, which forces `cand.err == champ.err == 0`; hence `return cand.err < champ.err;` is always `false`.
  - **Unconditional pool overwrite (`harness.c:186-189`):** `pool = (long)k;` unconditionally replaces the donor with the last `>= 3/4` non-promoted candidate without comparing score or fuel (and admits a slower `4/4` candidate into `pool`).
  - **`ADD8 unroll` stub (`harness.c:70-72` vs. `README.md:25`):** `eval()` computes `in + 8` (`0/4`, `err = 226`), which is a constant offset rather than an 8-step unrolled triangular sum (an 8-step loop unroll of `T(n)` would pass `(0,0)` and `(5,15)` -> `2/4` and fail `13` and `37`).

---

## 3. Cross-Repo Synthesis (`siliconcordat` `SPLICER PROTOCOL` / `AUDIT-104R4` & `weft-loom#46`)

This note's core architectural insight — that a norm/cost-only gate admits degenerate zero-behaviour edits and needs an explicit behavioural floor plus a separate exploration tier — aligns directly with two verified efforts already open across the org:

1. **Exact Calibration Gap & Ratchet Bridge (`Moissanite-Labs/warp-drive#35` / `AUDIT-104R4` from `Moissanite-Labs/siliconcordat#5`, `#16`, `#18`):**
   - `AUDIT-104R4` proves in pure rational arithmetic (zero floats) the exact weft-side analogue of the `0x00 HALT` failure: a norm-only gate admits a readout sign flip with squared weight drift `8/1` ($\le 16$) that collapses behavioural $R^2$ to `-19/5`, while rejecting a behaviour-preserving unit permutation with drift `44/1`.
   - Its three executable pure-$\mathbb{Q}$ invariants map cleanly onto this note's two tiers without importing mutable in-cell anchors:
     - **Tier 2 (`3/4` donor pool) -> Zone A Feasibility-First Exploration Archive (`Invariant A`):** Stepping-stone candidates remain strictly tagged `UNVERIFIED_HYPOTHESIS` inside an exploration cohort gated by feasible diversity (`U`, `D_cohort^2`, `D_2`), never allowed to self-promote to champion.
     - **Tier 1 (`4/4` canonical promotion) -> Zone B Spend-Locked Monotone Ratchet + Edge-Snap (`Invariant B` & `weft-loom#46` `ratchet.py` / `aletheia#10` Gate 8):** Canonical promotion requires passing the full behavioural floor alongside the norm ball and non-refundable spend budget.
     - **Open Question #4 (*Where does the probe set live?*):** As `v3_evogenesis.c`'s unverified migrant header (`L442, L703`) illustrates, **probes must never be trusted solely because they travel inside an untrusted candidate**. For continuous weight cells (`heedle` `claim_id` -> `probe_seed(w1_root, claim_id)` and `weft-loom#46` `plan_fingerprint` + `SHA256SUMS` + `receipts.jsonl`), the verifier binds the host's canonical probe commitment externally in the ledger rather than reading expected outputs from the candidate itself.

---

## 4. Recommended Disposition

Request a small factual revision before merge:
1. Fix `notes:80` and `README.md:82` on `v4_unigenesis.c` (Finding #1).
2. Add the three verified `v3_evogenesis.c` caveats (`OP_MUL`/`OP_SHR` loop bypass, `3/4` promotion + ignored fuel, unverified migrant anchor bytes) and clean up `harness.c:120` / `ADD8` wording (Findings #2–#3).
3. Update the PR body to reflect that `Moissanite-Labs/spliceware#4` merged on `2026-11-19`.

*(No dedicated new audit track is needed for `weft-loom#36`: its behavioural-floor and two-zone stepping-stone vs. canonical-ratchet invariants are already formally certified in pure $\mathbb{Q}$ in `Moissanite-Labs/warp-drive#35` / `AUDIT-104R4`.)*
