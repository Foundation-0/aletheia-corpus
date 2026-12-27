# OpenEvidence / EvidCert-Q Round 3 — Independent Audit, Upstream PR Bundles, SOP-27 Why-Peel & Final Seal

## Context
Round 1 excavated all 28 public `openevidence` repositories (`FULL_EXCAVATION_REPORT.md`, cloned under `/tmp/excavate_openevidence/`).
Round 2 built the complete `deliverable/evid_cert_q/` (including `evidence_binder.py`, `check_evidence_cert.py`, `verify_sharp_inflation.py`, `sharp_search.py`, `mutation_tests.py`, `THEORY.md`, `fixtures/`, `witnesses/`, `results/`), `deliverable/certified_knn/certified_knn_oracle.py`, and `deliverable/run_r4.py`, hitting its time cap right as it started running `pytest` for the upstream PR bundles (`deliverable/upstream_prs/`).

Read `FULL_EXCAVATION_REPORT.md`, `PROMPT_OPUS56_OPENEVIDENCE_R2.md`, and everything under `deliverable/` first!

## Your Mission (Round 3 — Audit, Complete Upstream PRs, Why-Peel, Seal)
1. **Independent Audit & Seal of `deliverable/evid_cert_q/` and `deliverable/certified_knn/`:**
   - Run `deliverable/run_r4.py` and verify:
     - `100%` certificate & witness acceptance by the zero-shared-code independent verifiers (`check_evidence_cert.py`, `verify_sharp_inflation.py`, `certified_knn_oracle.py`).
     - `100%` adversarial mutation kill rate (`0` false accepts, `0` crashes).
     - Hardened JSON/rational parser check (reject floats, exponents, `NaN`/`Inf`, booleans, duplicate keys at any depth, Python-version-drift strings `"1_1/2"`/`"1/ 2"`, huge-exponent DoS).
     - `3× R4` interpreter-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical SHA-256.
   - Fix ANY mathematical, soundness, edge-case, or parser defect you find!
2. **Complete Upstream PR Bundles (`deliverable/upstream_prs/`):**
   - Check `/tmp/excavate_openevidence/meridian` and `/tmp/excavate_openevidence/fulcrum` (or re-clone cleanly from GitHub if `/tmp` cleaned). Also check `/tmp/r2work/` if Round 2 left any partial patch/test work there.
   - **PR Bundle 1 — `deliverable/upstream_prs/meridian/` (`openevidence/meridian`):**
     - Minimal, surgical, upstream-idiomatic fix + regression tests for the verified P0/P1 bugs from `FULL_EXCAVATION_REPORT.md` (e.g., `metrics.py` float cancellation on translated embeddings, `_exact_knn` subset self-exclusion, `megascale.py` Horvitz-Thompson exact `-1/75` bias, `ood.py` append/NaN pad — keep cleanly separated, verify `pytest` passes 100% on upstream test suite + new regression tests!).
     - Generate clean `git diff` / `git format-patch` + `PR_DRAFT.md` (passing `verify_apros_gate.py --dupes --strict` `0/0`, zero internal IDs, zero `/home/` paths, zero em-dashes, honest scoped claims, includes `> Automated posting by agentic team with human oversight.` footer).
   - **PR Bundle 2 — `deliverable/upstream_prs/fulcrum/` (`openevidence/fulcrum`):**
     - Minimal, surgical fix + regression tests / documentation warning for the verified inverse-E average Type-I error inflation (`8/100` at alpha=0.05 or sharper Round 2 witness, plus exact analytic operator check) if applicable to upstream code/docs — verify upstream test suite passes 100% + `PR_DRAFT.md` passing `verify_apros_gate.py --dupes --strict` `0/0`! (Check `CONTRIBUTING.md` and `LICENSE` of both repos!)
3. **SOP-27 Retrodictive Why-Peel (`./SOP27_WHY_PEEL_OPENEVIDENCE_MERIDIAN.md`):**
   - Write a rigorous `SOP27_WHY_PEEL_OPENEVIDENCE_MERIDIAN.md` covering:
     - Stage A -> B bare-operator stripping across `meridian` (`||x-y||^2` translation invariance vs expanded-norm cancellation; Gram non-uniqueness; Horvitz-Thompson inclusion-probability bias), `fulcrum`/`nomos` (the $E(p) = (1-p+p\log p)/(p\log^2 p)$ inverse-E convex-averaging Type-I inflation operator), and `VerifiedText` (UI presentation string-length check vs cryptographic/statement-bound claim verification).
     - Future-Back Inversion (what a mathematically certified clinical/scientific evidence engine looks like in 2030 vs today's string-checked/float-canceled defaults).
     - Recursive "Why?" peeling to certified bedrock with explicit T1-T4 false-bedrock sieve (stopping at exact proved bounds — zero metaphysics!).
     - Exact typed convergences with `blood-continuum-ai`, `OpenStriker`/`SMAT`, `Grid-Cert-Q`, `DoseCert-Q`, and `StructCert-Q`.
4. **Final Seal & Concise `FINDINGS.md`:**
   - Generate and verify `deliverable/SHA256SUMS` (all files inside `deliverable/`, excluding `SHA256SUMS` itself; `0` `__pycache__`).
   - Run `verify_apros_gate.py --dupes --strict` (`0/0` PASS) on `deliverable/evid_cert_q/README.md`, `deliverable/upstream_prs/meridian/PR_DRAFT.md`, and `deliverable/upstream_prs/fulcrum/PR_DRAFT.md`.
   - Write `./FINDINGS.md` (`<=38` lines): exact sharp inflation theorem numbers, `EvidCert-Q` + `certified_knn` acceptance/mutation/R4 SHA-256 results, `meridian` & `fulcrum` pytest pass counts and PR readiness status.
