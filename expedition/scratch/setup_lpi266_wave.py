#!/usr/bin/env python3
"""Setup public prompts (deixiv.org Astra-high + math0#301 Terra) and SOP-12 metadata-only ledger/queue/audit updates."""
from __future__ import annotations

import hashlib
import json
import os
from datetime import datetime, timezone
from pathlib import Path

EXP = Path.home() / "Projects" / "expedition"
SCRATCH = EXP / "scratch"
DEIXIV_DIR = SCRATCH / "portal_deixiv"
MATH0_DIR = SCRATCH / "math0_pr301"
DEIXIV_DIR.mkdir(parents=True, exist_ok=True)
MATH0_DIR.mkdir(parents=True, exist_ok=True)

PROMPT_DEIXIV = r"""# Deep Portal Excavation: https://deixiv.org/ (High-Effort Zero-Skim Audit)

You are conducting a rigorous, zero-skim Aletheia Method deep excavation of the portal `https://deixiv.org/`.

## Mandatory Constraints
1. **Zero-Skim & Nested Links (`SOP-18`):** Fetch `https://deixiv.org/` and systematically traverse its public structure, outbound links, featured papers/entries, APIs/feeds/schemas, linked GitHub repos, datasets, authors, and manifesto/docs (depth 1 -> depth 2+, cycle-safe, public-only; NEVER bypass any CAPTCHA or auth wall -- if blocked, report cleanly). Save the traversed link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_deixiv/deixiv_link_dag.json`.
2. **Domain-Stripped Interposition (`SOP-19`):** Strip all surface branding/vocabulary to bare mathematical/systems operators (Stage A -> Stage B) and run:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "deixiv.org deep portal" --text "<stripped operator summary>" --json`
   Cross-pollinate strictly by exact typed objects/maps/obstructions (Law 5: ZERO vocabulary smuggling!) across our active pillars:
   - `math0` / `quotient-lp` / `incentre-lattices` / `point-charges` (exact arithmetic, formal verification, Lean 4)
   - `Tidepool` (pure CPU C++20 + AVX-512 spherical diffusion, orthogonal bypass, laminar flow)
   - `interp` (transverse interpretability, gating/circuit maps, Plato's key, activation fingerprinting)
   - `quant` / `kernels` / `stack` (mod-64 vs mod-256 MoE quantization, stock `llama.cpp` / MLX, inference optimization)
   - `Aletheia` (epistemic verification, audit gates, swarm/harness research, decentralized/AI-native publishing & peer review)
   - `Bayt al-Hikma` (`SOP-16` historical corpus interposition if mathematically grounded)
3. **Steelman Before Falsifying (`Law 2`) & Honest Novelty (`Law 4`):** Tag every extracted claim/operator with `N0` / `N1` / `N2` and verification scope (`exact` / `sampled` / `anchor` / `unverified`).
4. **SOP-27 Recursive Why-Peel:** For the sharpest structural innovation, anomaly, or architectural surprise you uncover on `deixiv.org` (and any top math/ML papers hosted there!), apply a concrete layer-by-layer Why-Peel + T1-T4 false-bedrock sieve (strip labels -> peel why it exists -> test whether the underlying mechanism is genuine bedrock or coordinate/incentive/platform artifact -> Future-Back Inversion).
5. **Exact Verification (`Law 3`, R4 Parity):** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_deixiv/verify_deixiv_astra.py` (ZERO bare `assert`s, exact `int`/`Fraction`/structural checks, `<=15s/mode`) verifying quantitative/structural claims or bare-operator correspondences extracted from `deixiv.org` (or exact paper claims found inside it). Run 3-mode R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and record exact stdout SHA-256s.
6. **Public Cleanliness:** ZERO em dashes (U+2014) and ZERO en dashes (U+2013) anywhere in any written file! Use `--` or plain commas/colons/parentheses instead. ZERO private repo references.

## Deliverables (Write ALL 3 Files!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_deixiv/REPORT_DEIXIV_ASTRA.md`: Comprehensive zero-skim report covering:
   - What `deixiv.org` actually is (architecture, submission/review/agent model, corpus scale, APIs, authors, repos, governance)
   - Top high-signal papers/artifacts discovered inside `deixiv.org` (especially math, formal proofs, ML interpretability, diffusion, quantization, agentic science)
   - `SOP-18` link DAG summary & author-graph findings (`SOP-10`)
   - `SOP-19` `portal_ingest_interpose.py` hits & Law-5 exact-operator transfers/obstructions (including actionable unlocks for our active campaigns, e.g., publishing/reviewing or concrete paper convergences!)
   - `SOP-27` Why-Peel + T1-T4 sieve on the deepest structural insight found
   - Exact R4 verification results & honest `N0/N1/N2` ledger
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_deixiv/verify_deixiv_astra.py` (3-mode R4 PASS, 0 bare asserts)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_deixiv/RECEIPT_DEIXIV_ASTRA.md` (`<=25` lines): exact SHA-256s of all outputs, URLs crawled, top 5 takeaways, top pillar hits, R4 check count & parity SHA-256, and `em_dash_count=0 en_dash_count=0` check.
"""

PROMPT_MATH0_PR301 = r"""# Full Technical Audit: Foundation-0/math0 PR #301 (ABC Proof Related)

You are auditing peer PR `#301` on public repository `Foundation-0/math0` (`https://github.com/Foundation-0/math0/pull/301`).

## Mandatory Constraints
1. **Read-Only on GitHub:** Inspect via `gh` CLI only; DO NOT post comments, merge, or modify the PR.
2. **Zero-Skim Inspection:**
   - Fetch full PR metadata (`gh pr view 301 --repo Foundation-0/math0 --json number,title,author,state,baseRefName,headRefName,body,commits,files,comments,reviews,statusCheckRollup,createdAt,updatedAt`).
   - Fetch the complete PR diff (`gh pr diff 301 --repo Foundation-0/math0`). Save full diff to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/pr301.diff`.
   - Inspect EVERY changed/added file (Lean, Python, Markdown, configs): check for `sorry`, `admit`, custom `axiom`, `native_decide`, vacuous hypotheses, `#print axioms`, imports, and CI status.
   - Check local `math0` checkout (if present under `[REDACTED_SECRET:unix_home_path]/Projects/math0`) or verify exact mathematical identities via a tiny standalone exact Python script (`0` bare asserts, R4 parity) if needed. Do NOT mutate local `math0` working tree!
3. **Analytical Depth (Laws 2, 3, 4, 5):**
   - Steelman what PR `#301` proves or constructs (exact theorem statements, bare mathematical operators, relation to ABC conjecture / `lsernau/abc-lean` / Szpiro / Frey / elliptic curves / modular forms / `psi^m` amplification / Mahler-Mason / heights).
   - Check honesty & scope (`N0/N1/N2`, proved vs conditional vs axiomatized vs finite witness).
   - Identify any genuine bugs, gaps, vacuity risks, missing guards, or concrete improvements we can offer the peer.
   - Map exact bare-operator cross-pollination with our existing `Foundation-0/math0` theorems and public `LPI-262..265` math invariants (ZERO private repo prose!).
4. **Public Cleanliness:** ZERO em dashes (U+2014) and ZERO en dashes (U+2013) in all outputs!

## Deliverables (Write Both Files!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/REPORT_MATH0_PR301.md`: Complete structured audit (PR metadata, file-by-file inventory, Lean axiom/CI audit, mathematical substance & bare-operator extraction, steelman + flaws/review suggestions, convergence with our public math work).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/RECEIPT_MATH0_PR301.md` (`<=25` lines): PR author/title/state/head SHA, files changed, CI/axiom status, core mathematical finding, key convergence/review recommendations, SHA-256 of report + diff, `em=0 en=0`.
"""

p_deixiv = DEIXIV_DIR / "PROMPT_PORTAL_DEIXIV_ASTRA_HIGH.md"
p_math0 = MATH0_DIR / "PROMPT_MATH0_PR301.md"
p_deixiv.write_text(PROMPT_DEIXIV, encoding="utf-8")
p_math0.write_text(PROMPT_MATH0_PR301, encoding="utf-8")

# Verify 0 em/en dashes
for p in (p_deixiv, p_math0):
    txt = p.read_text(encoding="utf-8")
    if "\u2014" in txt or "\u2013" in txt:
        raise RuntimeError(f"Dash violation in {p}")

def sha12(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()[:12]

now_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

# 1. Update PI_IDEAS_LEDGER.md (SOP-12, metadata-only, 0 private Issue #1 prose, 0 em/en dashes)
ledger_path = EXP / "cartography" / "PI_IDEAS_LEDGER.md"
ledger_txt = ledger_path.read_text(encoding="utf-8")
if "### LPI-266" not in ledger_txt:
    lpi266_entry = f"""
### LPI-266: SOP-27 Recursive Why-Peel on Dual-Arm Operator Survival Filter (Adams + Moving Prime vs 4 Rejected Families) + deixiv.org + math0#301 + Collaborator Sync
- **Logged:** {now_utc}
- **Status:** `ALIVE` (dispatched immediately via `SOP-12`/`CS-33`; strictly air-gapped metadata-only record)
- **Raw PI Insight:**
  1. Apply `SOP-27` Why-peel ("Why-peel" / "LPQ") to the `LPI-265B` operator survival filter across 328 curves x 12 levels: why `Adams + moving prime` PASSES BOTH ARMS (`T_avg` archimedean positivity + `T_int` finite-place integrality) while `Frobenius pullback`, `tensor power`, `dilation`, and `fixed prime` ALL FAIL.
  2. Deep portal `https://deixiv.org/` assigned to `codex/gpt-6.3-astra --thinking high` (zero-skim `SOP-18`/`SOP-19`/`SOP-27`).
  3. Audit peer `Foundation-0/math0` PR `#301` (ABC-related) and inspect collaborator's new post on private coordination repo (strictly air-gapped).
- **Exact Steelman & Falsifiable Core (Laws 2 & 5):**
  1. **Axis 1 (Why Adams?):** Test whether `psi^m` is uniquely forced by commuting ring endomorphisms + rank-1 multiplicativity + Z-integrality + `(Z/2)^k` flip-cone positivity, or a proxy for a deeper universal functor.
  2. **Axis 2 (Structural Refutation of All 4 Rejected Operators):** Prove exact asymptotic/structural obstructions (not mere 328-curve finite-sample failures) for `Frobenius pullback`, `tensor power`, `dilation`, and `fixed prime`.
  3. **Axis 3 (Moving Prime Law & `525` Obstruction):** Peel `p \\nmid m` + Zsigmondy primitive prime divisors; diagnose why levels `15, 35` pass while `525 = 3 * 5^2 * 7` fails.
  4. **Axis 4 (5th-Family Survival Search):** Test alternative operator families (Hecke `T_m`, rank-normalized `Sym^m`, `Alt^k`, `p`-derivations/delta-rings, Dickson polynomials, isogeny `[m]_*`) across both arms in exact `int`/`Fraction` arithmetic.
  5. **Axis 5 (Borger Lambda-Ring / `F_1` Descent Check):** Test exact bare-operator correspondence (Law 5, 0 vocabulary smuggling) between `psi^p(x) = x^p mod p` for moving primes and the parent object architecture.
  6. **Axis 6 (3-Mode R4 Exact Verifier + Lean 4 Target):** Emit standalone `int`/`Fraction` verifier (0 bare asserts, `<=15s/mode`) + pure-`Init` `S6Parent/AdamsSurvival.lean` spec.
- **Dispatched Strikes:** Dual independent blinded frontier runs (`LPI-266A` Opus high pure-lean + `LPI-266B` Qwen4-Max) + Astra high on `deixiv.org` + dual air-gapped Terra audits (`math0#301` public; private peer post air-gapped in `0700 [REDACTED_SECRET:private_org_ref]/`).
- **Kill Gate:** Every peeled claim passes T1-T4 with exact 3-mode R4 bit-exact `int`/`Fraction` witnesses (`0` floats, `0` bare asserts, `<=15s/mode`); any non-Adams 5th survivor immediately falsifies Adams uniqueness and upgrades the parent operator class.
"""
    ledger_path.write_text(ledger_txt.rstrip() + "\n" + lpi266_entry.lstrip(), encoding="utf-8")

# 2. Append to PI_INBOX.jsonl
inbox_path = EXP / "cartography" / "PI_INBOX.jsonl"
inbox_txt = inbox_path.read_text(encoding="utf-8")
if '"LPI-266"' not in inbox_txt:
    rec = {
        "id": "LPI-266",
        "kind": "why_peel_and_portal_wave",
        "ts_utc": now_utc,
        "text": "SOP-27 Why-peel on Adams + moving prime dual-arm survival filter vs Frobenius pullback, tensor power, dilation, fixed prime; deep portal deixiv.org on Astra high; math0 PR #301 audit; private peer post intake.",
        "status": "ALIVE",
        "active_operators": [
            "adams_psi_m_semigroup",
            "moving_prime_zsigmondy_selector",
            "dual_arm_survival_filter",
            "borger_lambda_ring_test",
            "deixiv_portal_interpose",
            "math0_pr301_abc_audit",
        ],
        "pointers": [
            "scratch/portal_deixiv/PROMPT_PORTAL_DEIXIV_ASTRA_HIGH.md",
            "scratch/math0_pr301/PROMPT_MATH0_PR301.md",
            "cartography/PI_IDEAS_LEDGER.md#LPI-266",
        ],
    }
    with inbox_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, ensure_ascii=True) + "\n")

# 3. Update EXPERIMENTATION_QUEUE.md
queue_path = EXP / "cartography" / "EXPERIMENTATION_QUEUE.md"
queue_txt = queue_path.read_text(encoding="utf-8")
additions = []
if "EXP-Q-DEIXIV" not in queue_txt:
    additions.append(
        f"| EXP-Q-DEIXIV | RUNNING | P0 | Deep zero-skim portal excavation of `https://deixiv.org/` (`codex/gpt-6.3-astra --thinking high`, `SOP-18`/`SOP-19`/`SOP-27`) + `Foundation-0/math0` PR `#301` audit (`{now_utc}`). |"
    )
if "EXP-Q-LPI266" not in queue_txt:
    additions.append(
        f"| EXP-Q-LPI266 | RUNNING | P0 | LPI-266: Dual-frontier `SOP-27` Why-Peel + T1-T4 sieve + 5th-operator survival search on `Adams + moving prime` vs Frobenius/tensor/dilation/fixed-prime (`LPI-266A` Opus high + `LPI-266B` Qwen4-Max, air-gapped `0600`) + collaborator sync (`{now_utc}`). |"
    )
if additions:
    queue_path.write_text(queue_txt.rstrip() + "\n" + "\n".join(additions) + "\n", encoding="utf-8")

# Count OPEN/RUNNING rows in queue
open_count = sum(
    1 for line in queue_path.read_text(encoding="utf-8").splitlines()
    if line.startswith("|") and ("| OPEN |" in line or "| RUNNING |" in line)
)

print(json.dumps({
    "status": "OK",
    "ts_utc": now_utc,
    "prompt_deixiv_sha12": sha12(p_deixiv),
    "prompt_math0_sha12": sha12(p_math0),
    "queue_open_or_running": open_count,
}, indent=2))
