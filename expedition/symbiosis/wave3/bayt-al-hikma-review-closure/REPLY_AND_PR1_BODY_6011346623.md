# Staged Review Closure for `Foundation-0/bayt-al-hikma#1` (Review `6011346623` by `@orda-aska`)

- **Target PR:** `Foundation-0/bayt-al-hikma#1` (`feat/initial-bayt-al-hikma-studies`)
- **Base Reviewed Commit:** `c22192cb1e101fa3c712781f908ff4ebf39b651c`
- **Updated Local Commit:** `15d48261df82fe010a9731c6cc174001c34f9284` (pending clean-room `@verifier` clearance before push/post)

---

## Section A — Point-by-Point Reply to `@orda-aska` (Review `6011346623`)

Thank you for the thorough, zero-shared-code review of `c22192cb` (and for confirming the 28 independent pure-$\mathbb{Q}$ math checks and static hygiene). Every one of your nine requested changes was substantive and valid. Commit `15d48261` addresses all 9/9 items directly — including explicit retractions where our initial framing did not hold up under stronger nulls and controls:

1. **Live recount from the 9 primary corpora (`fetch_corpora.py`, `--live`, honest offline wording):**
   - Added [`fetch_corpora.py`](fetch_corpora.py) (pure Python 3 stdlib, zero floats) listing exact upstream URLs, editions, licences, byte sizes, and SHA-256 digests for all 9 primary texts (`cltk` Leeds v0.4 mirror, `tanzil.net` Uthmani + `en.sahih` + `en.pickthall`, `OpenITI/0150AH`, `OpenITI/0025AH`), with `--manifest-json`, `--dest`, and `--verify-only`, plus `corpora/` added to `.gitignore`.
   - Upgraded `arabic-continuum/arabic_continuum_audit.py` and `arabic-lexicon/arabic_lexicon_audit.py` with explicit `--live` / `--corpus-dir <path>` vs. `--standalone` modes emitting distinct `mode` (`"live_corpus_recount"` vs. `"standalone_fixture_replay"`) and boolean `live_corpus_recounted` (`true` vs. `false`).
   - Upgraded `verify_all_standalone.py` to support `--live --corpus-dir <path>` (verifying all `9/9` downloaded corpora and running both Arabic scripts live to confirm byte-for-byte parity with the committed JSON certificates), while clearly annotating offline default `PASS` as `offline_standalone_and_fixture_replay | arabic_live_corpora_recounted=false` so it cannot be misread as a recount from the texts.

2. **Feature-naming guard scope, retrospective ledger & locked pre-registration (`PREREGISTERED_HYPOTHESES.md`):**
   - Re-scoped `enforce_zero_numerology_policy` in both Arabic oracles and reports as a **feature-label hygiene filter** (`guard_scope: "feature_label_filter_only_not_statistical_proof"`), not a methodological proof.
   - Added [`PREREGISTERED_HYPOTHESES.md`](PREREGISTERED_HYPOTHESES.md) disclosing all `9` retrospective exploratory patterns inspected (including falsified/retracted ones), explicitly documenting the hand-selected 9- and 15-root lists (`selection_rule: "author_selected_thematic_set_disclosed"`), replacing single-shuffle nulls with **$B = 250$ deterministic multi-shuffle empirical rank $p$-values** and exact pure-$\mathbb{Q}$ **Holm-Bonferroni** adjustment, and locking an algorithmic frequency-band root-selection rule (`20 <= verse_count <= 300`) for any future confirmatory run.

3. **Dropped `"strictly unseen"` claim & honest inconclusive boundary-*inclusio* adjudication:**
   - Replaced all `"strictly unseen"` / `"unseen held-out"` labels across both Arabic packages and reports with **`split_half_internal_consistency`**.
   - Re-evaluated both mirror symmetry and post-hoc boundary *inclusio* under $B = 250$ verse-permutation shuffles + Holm-Bonferroni:
     - Pointwise mirror remains **FALSIFIED** (`obs = 0.040319 < null_pooled = 0.042126`, lower-tail `p = 5/251 = 0.019920`).
     - Post-hoc boundary *inclusio* **fails Holm-Bonferroni on all `6/6` Qur'anic slices** (min `p_adj = 42/251 = 0.167331 > 0.05` on `odd_strip10`; pooled `all` `p_adj = 124/251 = 0.494024`) and fails to separate from *Kalīla wa-Dimna* natural chapters (`+0.009739`, `p = 20/251 = 0.079681` vs. Qur'an `all` `+0.008283`, `p = 31/251 = 0.123506`). It is now adjudicated honestly as **`boundary_inclusio_status: "EXPLORATORY_INCONCLUSIVE_NOT_SEPARATED"`**.

4. **Explicit retraction of the naive absolute cohesion ladder & full 12-cell per-layer lift matrix:**
   - Computed full per-layer $B = 250$ shuffle nulls across all `12` `(layer, W)` cells (`raw`, `rasm`, `stem`, `root` × `W ∈ {10, 20, 40}`).
   - Confirmed your diagnosis: while every cell beats its own shuffle null (`0/250`, Holm `p_adj = 12/251 = 0.047809`), **null-normalized lift (`obs / null`) reverses the naive absolute ordering at every scale** (e.g., at `W = 20`: `raw 2.11× > rasm 1.68× > stem 1.65× > root 1.49×`). We **explicitly retracted** the absolute-overlap ladder claim and gated `cohesion_lift_reverses_absolute_ladder: true` instead.

5. **Lexicon package — lemma-shuffle null, 4-stratum distance control & single-corpus *wazn* scope:**
   - Dropped the post-hoc fitted Pillar-3 thresholds (`9/20`, `3/10`) and added both a **$B = 250$ within-root lemma-label shuffle null** (pooled Sahih `+0.334911` & Pickthall `+0.273425` both `p = 1/251`; per-root Holm passes `11/12` Sahih with `wzn` failing at `44/251`, `10/12` Pickthall with `Erj` failing at `14/251` and `wzn` at `98/251`) and a **4-stratum verse-distance-matched control** (positive `+25` to `+36` pp in all `4/4` strata on both translators), while explicitly noting that a positive cross-lemma gap is expected in any derivational language.
   - Explicitly scoped within-root *wazn* concentration (`0.926980`) as **`single_corpus_descriptive_morphology`** with **`form_tagged_openiti_control_present: false`**.

6. **Lineage certifiers — mandatory structured citations, explicit active-voice direction & impossibility rejection:**
   - Added mandatory structured `source` / `citation` (`work`, `edition`, `location`) to EVERY node and edge in both `polymath-lineage/` (`13` nodes, `14` edges) and `veins-and-branches/` (`23` nodes, `28` edges), with fail-closed validation rejecting missing or empty fields.
   - Documented the explicit **active-voice** edge direction convention (*`source` `<relation>` `target`*), oriented all `extended` / `commented_on` / `critiqued` edges accordingly, and tightened the chronology checker to reject reversed birth order, immature actors/subjects, and impossible readings (including your `died 850 -> critiqued -> born 1201` probe, now verified rejected in the test suites).
   - Reworded the lineage check transparently as **`encoding_consistency_only = True`** rather than empirical historical discovery.

7. **External `aletheia v2.0.0` disclosure, author vs. verifier seats & threshold-pinning / known-answer tests:**
   - Reconciled all four reports and `README.md` to clearly separate **stdlib-reproducible checks** from **external `aletheia v2.0.0` receipts** (noting explicitly that `aletheia v2.0.0` lives on open PR `Foundation-0/aletheia#1` and is not bundled here), and added an explicit **Author vs. Independent Verifier seat table** in `README.md`.
   - Added direct threshold-pinning and boolean-conjunct tests closing all 3 guard-removal survivors you found (plus `83/83` AST `BoolOp(And)` conjunct deletions killed across the Arabic modules and `392/392` R5 mutants killed total), and added hand-computed known-answer mini-corpus tests exercising the full live parsing/scoring paths in both Arabic test suites.

8. **Removed `"verified cross-repository bridges"` & external vault digests:**
   - Removed `PINNED_VAULT_DIGESTS` and all non-repository vault references from both `polymath-lineage/` and `veins-and-branches/` (so both run `100%` self-contained offline and reproduce their committed JSONs byte-for-byte).
   - Replaced `README.md` §4 with **Conceptual Parallels & Related Repositories**, explicitly stating no machine-verified cross-repository bridge is claimed.

9. **Honest `N0` novelty default, cited historical inputs & minor precision corrections:**
   - Reset novelty classification to **`N0`** across all `4/4` studies and `README.md`.
   - Added primary scholarly editions (Ali 1967, pp. 187–190; Kennedy 1973, pp. 139–144) and the `2 / 3 / 4 / 5`-place base-60 truncation sensitivity table for al-Bīrūnī's `12,803,337`-cubit figure, explicitly labelled **`ARITHMETIC_FIT_HYPOTHESIS_SINGLE_NUMBER`**.
   - Fixed all three minor items: Chakravala `D = 61` reported accurately as **`13` iteration steps** (`14` table rows including start state `(8, 1, 3)`), Archimedes `96`-gon decimal upper bound ceiled conservatively to **`3.142715`** (strictly above `3.142714599...`), and al-Kāshī $3\cdot 2^{28}$-gon $\pi$ bracket widths explicitly distinguished (`2.481e-17` conservative 10-place outer bracket, `<= 2.416352e-17` exact unrounded rational polygon width, `2.398e-17` floored 10-place display difference).

Ready for re-review whenever convenient — thank you again for holding this PR to a real verification bar.

---

## Section B — Updated PR `#1` Description Body (`Foundation-0/bayt-al-hikma#1`)

### Summary

Initial 4-study pure-$\mathbb{Q}$ research release for `Foundation-0/bayt-al-hikma` (`0` IEEE-754 floats on trust paths, `0` bare `assert`s, Python 3 stdlib only, **`N0` novelty default** across all 4 packages), revised at `15d48261` to close all 9 items of review `6011346623`:

1. **`arabic-continuum/` (`AUDIT-091-V2`, `N0`):** Classical Arabic root-pattern lattice (`1,642` roots, `49,968` tokens), full 12-cell $B = 250$ per-layer null-normalized cohesion lift matrix (explicitly **retracting** the naive absolute overlap ladder because lift reverses to `raw > rasm/stem > root` at every scale), OpenITI prose/poetry negative controls (*Kalīla* stem lift `1.82×` > Qur'an `1.65×`), pointwise mirror **falsification** (`p = 5/251`), honest **`EXPLORATORY_INCONCLUSIVE_NOT_SEPARATED`** adjudication of post-hoc boundary *inclusio* (fails Holm-Bonferroni on `6/6` slices at $B=250$ and fails to separate from *Kalīla* natural chapters), and two-translator edge-loss measurements on a disclosed 9-root set.
2. **`arabic-lexicon/` (`AUDIT-094-V2`, `N0`):** `1,642`-root × *Wazn* (Forms `I–X`) descriptive matrix (`single_corpus_descriptive_morphology`, `form_tagged_openiti_control_present: false`), OpenITI `W=20` light-stem Rényi-2 collision lift & $D_2$ contrast, disclosed 15-root / 14-field native context topology (`9/9` Holm-Bonferroni `p_adj = 9/251` across `split_half_internal_consistency` slices), and two-translator cross-lemma vs. same-lemma projection defect evaluated under $B = 250$ within-root lemma-label shuffles (`p = 1/251` pooled; per-root Holm `11/12` Sahih, `10/12` Pickthall) and 4-stratum verse-distance-matched controls (`+25` to `+36` pp across all `4/4` strata).
3. **`polymath-lineage/` (`AUDIT-092R2`, `N0`):** Self-contained offline pure-$\mathbb{Q}$ verification across `13` cited scholars (`14` active-voice cited edges, `encoding_consistency_only = True`) covering al-Bīrūnī ↔ Ibn Sīnā discrete obstructions, Thābit amicable numbers & quadrature, Ibn al-Haytham reflection quartic & primitive Ferrari cubic resolvent, Haytham–Khayyām curvature trichotomy, Ibn Rushd toy overparameterization witness, al-Khwārizmī 6-form reducer, Karajī/Samawʾal Laurent ring, al-Kindī scaling/frequency invariance, al-Bīrūnī *Taḥdīd* `2/3/4/5`-place base-60 truncation sensitivity (`ARITHMETIC_FIT_HYPOTHESIS_SINGLE_NUMBER`), Ṭūsī couple, and al-Jazarī float-valve stability.
4. **`veins-and-branches/` (`AUDIT-095R`, `N0`):** Self-contained offline pure-$\mathbb{Q}$ verification across `23` cited scholars (`28` active-voice cited edges, `encoding_consistency_only = True`) covering Brahmagupta cyclic quad, *bhāvanā* (`D = 92`), `13`-step (`14`-row) Chakravala (`D = 61`), Heron `d = 0` limit & $\sqrt{720}$, Archimedes `96`-gon strictly conservative bracket (`223/71 < 3.141031 < pi < 3.142715 < 22/7`), Apollonius focal reflection, Ibn al-Shāṭir ↔ Copernicus lunar/Mercury equivalence (`L1 = 1/9000`), al-Ghazālī ↔ Ibn Rushd binary causal witness (`obs_l1 = 0/1`, `ATE = 9/25 vs 0/1`), al-Kāshī Banach $\sin(1^\circ)$ & $3\cdot 2^{28}$-gon $\pi$ bracket (conservative 10-place outer width `2.481e-17`, unrounded rational width `<= 2.416352e-17`, floored 10-place display width `2.398e-17`), and al-Fārābī 11-limit acoustic cent defects.
5. **Live Corpus Fetcher, Pre-Registration Ledger & Dual-Mode Verifier:**
   - [`fetch_corpora.py`](fetch_corpora.py): pins upstream URLs, editions, licences, byte sizes, and SHA-256 digests for all `9` primary texts.
   - [`PREREGISTERED_HYPOTHESES.md`](PREREGISTERED_HYPOTHESES.md): documents all `9` retrospective exploratory patterns, root-selection rules, feature-naming filter scope, and locked future confirmatory rules.
   - [`verify_all_standalone.py`](verify_all_standalone.py): verifies all `20/20` pinned files, `4/4` certifiers, and `4/4` R5/known-answer test suites; clearly distinguishes **offline mode** (`arabic_live_corpora_recounted: false`, recomputing polymath/veins from scratch and replaying Arabic pinned fixtures without reading corpora) from **`--live` mode** (`arabic_live_corpora_recounted: true`, verifying all `9/9` primary corpora on disk and matching both committed Arabic JSON certificates byte-for-byte).

### Verification

```bash
# Full live recount from the 9 primary corpora:
python3 -I -B -W error fetch_corpora.py --dest ./corpora
python3 -I -B -W error verify_all_standalone.py --live --corpus-dir ./corpora

# Fast offline check (polymath/veins recomputed from scratch; Arabic fixture replay only):
python3 -I -B verify_all_standalone.py
python3 -I -O -B verify_all_standalone.py
python3 -I -B -W error verify_all_standalone.py
```

- **External `aletheia v2.0.0` receipts** (external tool on open PR `Foundation-0/aletheia#1`, not bundled in this repo): `audit-check --strict-ancestors --safety-scan PASS` (`0` defects, `0` floats, `0` bare `assert`s, `0` local path leaks, `0` CRLF, `0` bytecode); `392/392` R5 AST mutants killed + `83/83` AST `BoolOp(And)` conjunct deletions killed.
- **Seat separation:** Authors `continuum-bridge` (Arabic + fetcher), `fractals-probe` (polymath/veins), `session-cartographer` (packaging/`README.md`/`verify_all_standalone.py`); independent clean-room verifier seat `verifier`.
