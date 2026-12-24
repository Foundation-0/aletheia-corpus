# LPI-261 Zero-Skim Full Portal Excavation, `LPI-239` `Tidepool` Operator Diff & Exact Stage-1 Verification: `arXiv:2606.16140v1`

## Context
The PI flagged `https://arxiv.org/html/2606.16140v1` as closely converging with his own `LPI-239` proposal of performing language conversion externally to the core model (our pure C++20 AVX-512 bare-metal spherical diffusion engine `Tidepool`, where `v2.4` just hit `G1 = 1.276x` faster than AR and `G3..G6` PASS while isolating `G2` to fixed external `GF(16)` codec gradient annihilation: `Eq. 10 R_ret = 0.381105`, losing `61.89%` of CE gradient squared norm!).

## Strict Rules (`Laws 1-5`, `SOP-9/10/18/19/22b/27`, `K-11`, `H4`)
- **ZERO SKIMMING (`K-11`):** Fetch and read the ENTIRE HTML text (or PDF fallback if needed) of `https://arxiv.org/html/2606.16140v1`. Extract exact title, authors, affiliations, date, EVERY equation, architecture diagram description, training objective, external codec/transducer boundary, empirical benchmark tables, and ablations.
- **NESTED LINKS & AUTHOR GRAPH (`SOP-9/10/18`):** Follow all linked GitHub repos, Hugging Face models/datasets, project pages, and companion papers (`depth 1 -> 2`, cycle-safe, public-only). On any linked GitHub repo, inspect ALL non-`main` branches & open PRs (`SOP-9`) and scan key authors' public GitHub repos (`isPrivate==false`, `SOP-10`).
- **STRICT PRIVACY AIR-GAP:** NEVER access `[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/`. Work strictly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi261_external_lang/`.
- **EXACT STAGE-1 VERIFIER:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi261_external_lang/verify_lpi261_external_lang.py` using ONLY exact `int`/`fractions.Fraction` arithmetic (`0` floats, `0` complex literals, `0` bare `assert`s, use `raise ValueError(...)`), verified across all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with identical SHA-256 stdout (`<=10s` runtime).
- **ZERO EM DASHES (`\u2014`)** in ALL markdown deliverables!

## Required Analytical Steps
1. **Full Primary Text + Equations + Benchmarks (`arXiv:2606.16140v1`):**
   - Extract the exact external language-conversion boundary: what lives OUTSIDE the core model vs INSIDE the core model? How are discrete tokens / bytes / language converted into continuous/latent/discrete representations, and how do gradients (or decoupled supervision) flow across the boundary?
2. **Stage A -> Stage B Bare-Operator Extraction & Turn-0 Interposition (`SOP-19`):**
   - Strip vocabulary to bare mathematical operators (encoder/decoder projection, Jacobian/gradient retention `R_ret`, information bottleneck, metric/spherical distortion, invertible vs lossy external codec, training-time vs inference-time separation).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-261: arXiv:2606.16140v1 External Language Conversion" --text "<your stripped Stage-B summary>" --json` and save output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi261_external_lang/turn0_interpose.json`.
3. **Exact Side-by-Side Diff Against `LPI-239` `Tidepool` & `Law 4` Novelty Accounting (`N0`/`N1`/`N2`):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W24_LPI239_TIDEPOOL_V24_PILOT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/RECEIPT_LPI260A_MEMORY_SLEEP_ML.md`.
   - Build an exact operator comparison table:
     - What `arXiv:2606.16140v1` does vs what `Tidepool` (`LPI-239`) does vs what is genuinely NEW (`N2` / orthogonal) in `Tidepool` (pure C++20 bare-metal AVX-512 spherical-resolvent relaminarization + `1.7 us` certified `G5` stability + `Engram`/`onona`!).
     - **THE CRITICAL `G2` QUESTION:** How does `arXiv:2606.16140v1` handle the **external-codec readout gradient bottleneck** (`Eq. 10 R_ret = 0.3811`, `61.89%` gradient annihilation in fixed `GF(16)` readout)? Does it reveal a direct drop-in C++20 upgrade for `Tidepool v2.6` (and Paper 3 v2)?
   - Check braiding (`SOP-22b`) with `LPI-260A` (`OBD` saliency + `MemoryMosaics` NW/Sigsoftmax + `Sleep` `alpha*` consolidation) and `Nemotron-Cascade-3` (`LPI-258`).
4. **Exact Stage-1 Rational Verifier (`verify_lpi261_external_lang.py`):**
   - Model the exact external-codec gradient retention `R_ret`, projection rank / distortion / invertibility identity, and boundary-coupling operator from `arXiv:2606.16140v1` vs `Tidepool`'s fixed `GF(16)` simplex in exact `Fraction` arithmetic, including matched nulls and adversarial counterexamples! Run all 3 R4 modes and record exact check count + matching SHA-256.
5. **`SOP-27` Recursive Why-Peel (`T1-T4` sieve):**
   - Peel why externalizing language conversion works (or hits a wall) down to exact information-theoretic / geometric / Jacobian bedrock, and state the single cleanest concrete upgrade for `Tidepool` + Paper 3 v2!

## Required Deliverables (ALL `0` Em Dashes!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi261_external_lang/REPORT_LPI261_ARXIV_2606_16140.md` (complete zero-skim report, nested link DAG, `SOP-9/10` findings, Turn-0 RAG hits, exact `2606.16140v1` vs `LPI-239` `Tidepool` operator diff, Law 4 `N0/N1/N2` accounting, `SOP-27` Why-Peel, concrete `Tidepool v2.6` & Paper 3 v2 integration plan).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi261_external_lang/verify_lpi261_external_lang.py` (exact `int`/`Fraction` oracle, `<=10s`, 3-mode R4 PASS).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi261_external_lang/RECEIPT_LPI261_ARXIV_2606_16140.md` (`<=25L`, `0` em dashes: exact paper title/authors/date, core external-conversion mechanism, `2606.16140v1` vs `LPI-239` diff & `N0/N1/N2` verdict, `R_ret` / `G2` unlock for `Tidepool`, verifier check count + 3-mode R4 SHA-256).
