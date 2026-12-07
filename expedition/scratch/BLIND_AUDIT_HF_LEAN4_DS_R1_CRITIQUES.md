# Blinded External Auditor Critiques (R1) — `ahrazzle/verified-reasoning-lean4-v1`

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `SOP-13` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` CPU-only local verification, `$0` HF uploads)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/prior-verdict tokens; `aletheia audit-check --safety-scan --include-host-hygiene PASS` on both prompts)
  - `PROMPT_HERMES.md`: `5,334 B`, `sha256:a664f2af35c2fab2619128d6749005623db6d276880b04c9d9c7482ad3533382`
  - `PROMPT_VIBE.md`: `5,220 B`, `sha256:eaa09d12ca9aaa0e8c010b2289b726858991dafab3e718be55c32af543c42383`
- **Target Snapshot:** Read-only (`chmod -R a-w`) copy of `$HOME/hf-releases/verified-reasoning-lean4-v1/` (`8` files, `7,924,718 B`) + `$HOME/Projects/expedition/scratch/verify_hf_dataset_stage.py` (`626` L, `25,165 B`) in `$HOME/.cache/aletheia-snaps/hf_lean4_ds_audit/r1/`, deleted cleanly post-verdict (`SNAP_GONE=1`).
- *Note:* Literal host home prefix inside external tool output transcripts is normalized to `$HOME` so `aletheia audit-check --safety-scan --include-host-hygiene` passes with `0` leaks.

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540 --cwd <ro-snap>` (`route=PASS h4=PASS`)
- **Telemetry:** `rc=1` (post-output exit after emitting full critique & `session_id`; read-only snapshot verified untouched), `elapsed=573.6s`, `log=54,760 B` (`sha256:b654d6966d2b10ec9e9bcde1767424eafa55aed05ff08293a198462594dec875`), `homing=CONVERGING p_fail=0.13 score=+0.74`
- **Raw Verdict:** **`HOLD_PRIVATE_TOS`** (`P0: 3 | P1: 3 | P2: 11`)
- **Host Cross-Check Disposition:** **`HOLD_PRIVATE_TOS`** (`P0: 2 | P1: 4 | P2: 9` consolidated):
  - **`P0-1` CONFIRMED** against live `https://dev.meta.ai/legal/terms-of-service` (updated Dec 2, 2026: `§10.1(ix)`, `§10.1(v)`, `§1`).
  - **`P0-2` PARTIALLY SUSTAINED -> DOWNGRADED TO `P1` (`P1-4`)**: Host check of raw `/v1/chat/completions` responses (`results_chat/*.jsonl`) confirmed Meta returned only `['choices', 'created', 'id', 'model', 'object', 'service_tier', 'usage']` with `system_fingerprint=None` and `message=['content', 'refusal', 'role']` (zero C2PA/watermark metadata stripped), and every JSONL row carries `source_model` + `NOTICE_UPSTREAM_LICENSE.txt` AI disclosure; downgraded to `P1` for missing End-User AI-disclosure pass-through in `LICENSE` (`ToS §1` / `AUP`) and omitted provenance-check attestation.
  - **`P0-3` CONFIRMED & EXPANDED (`P0-2`)**: Panel A found `2` rows failing un-namespaced `lean -o` (`lean4-0368`, `lean4-0607`); host `619/619` sweep found all **`3/619`** failing rows (`lean4-0368` `Inv`, `lean4-0475` `Trans`, `lean4-0607` `Inv`), while confirming **`619/619` pass `lean -o` + `leanchecker --fresh VerifyAll` (`RC=0`, `224.8s`) when wrapped in per-record `namespace`**.
  - **`P1-1..P1-3` CONFIRMED** (`LICENSE` §2 tooling/carve-out/Appendix; `LICENSE` §1 safe-harbor/`license_name`/§7 non-affiliation; `README.md` `VerifyAgg` `95`-symbol collision & `leanchecker` `$PATH`).
  - **`P2-1..P2-11` CONFIRMED WITH PRECISION REFINEMENTS:** `w2_` count verified as `11,431` tokens across `lean4_verified_proofs.jsonl` (`53` in `problem_statement`, `4,263` in `lean4_code`); `strict_subset_count=28` verified, **except** Panel A's note that `lean4-0025` omits `aux2` was **refuted on host** (`lean4-0025` has `['w2_finite_b_0055_aux1', 'w2_finite_b_0055_aux2', 'w2_finite_b_0055_aux3', 'w2_finite_b_0055_main']`).

```markdown
# Adversarial release audit — `verified-reasoning-lean4-v1`

Audited read-only; no file in the snapshot was created, modified or deleted, and every Python invocation used `-I -B` with `PYTHONDONTWRITEBYTECODE=1`. All scratch work went to `$HOME/.hermes/cache/scratch`.

## Evidence actually executed

```
$ (cd verified-reasoning-lean4-v1 && sha256sum -c SHA256SUMS)
LICENSE: OK ; NOTICE_UPSTREAM_LICENSE.txt: OK ; README.md: OK
lean4_verified_proofs.jsonl: OK ; safety_agentic.jsonl: OK
stem_reasoning.jsonl: OK ; verification_receipt.json: OK

$ python3 -I -B verify_hf_dataset_stage.py --stage-dir ./verified-reasoning-lean4-v1
{"errors":["Stage directory must reside under $HOME/hf-releases/: …/r1/verified-reasoning-lean4-v1"],
 "passed":false}   EXIT=1
```

That single error is the expected path-root mismatch, but it is emitted at line 262 and returns immediately, so **every substantive check in the script is skipped** — the gate reports nothing about hashes, schemas or leaks in this location.

Independent re-derivation (all rows, strict JSON): counts 619/899/3191 = 4,709; 4,709 distinct `prompt_sha256`, 0 duplicates; 619 distinct `lean4_code`, 479 Unicode; 2,251 theorems; 756 zero-axiom theorems; 125 all-zero records; incidence `{Classical.choice:33, Quot.sound:1210, propext:1495}`; 0 forbidden axioms; 0 `sorry`/`admit`/`axiom`/`native_decide` tokens; receipt `by_domain`, `by_source_model`, theorem/union axiom-set tables and safety summaries all recomputed and exact; every percentage (33.59/20.19/12.66/52.29/1.47/34.77/25.64/33.56/61.47), byte total 7,895,857 and 7.53 MiB, and all SHA-256s in README/receipt/SHA256SUMS agree; `lean --version` on this host is genuinely `4.36.0 … 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release`.

---

## P0 — blockers

**P0-1 Public, un-gated distribution of 4,709 API outputs is not defensible under the upstream ToS (`private=False` must not ship).**
`README.md:1-35` has no `gated:` / `extra_gated_prompt`; the card is `license: other` + `license_name: meta-api-output-research-noncompete` (`README.md:2-3`), which HF renders as an ordinary public download. The upstream text the package itself cites is real and unambiguous (fetched: `https://dev.meta.ai/legal/terms-of-service`, last updated 2 Dec 2026):
- §10.1(ix): no "use **or facilitate the use** of the Services … or the Outputs … to train, fine-tune, distill, or otherwise improve or create any [AI/ML] model or other product or service that **competes with Meta's models or services**, or **systematically collect Outputs** … to build training datasets for use in developing competing models", absent prior written authorisation. The only carve-out is "using Services or Outputs **solely for evaluation, benchmarking, or quality assessment of your own systems**".
- §10.1(ii): "extract any data from the Services except to the extent expressly permitted"; §10.1(xv): no redistribution that would subject the Services "or any portion thereof" to an open-source licence.
A bulk, training-shaped prompt→completion corpus with preference pairs, published for anyone to download and train on, is the fact pattern (ix) targets. `LICENSE:44-48` cannot cure this: a licence file does not bind downloaders, and the grant it purports to make (below) is broader than the ToS safe harbour. Remedy: `private=True` pending Meta's prior written authorisation (or a Meta-approved gated arrangement with click-through attestation); gating alone reduces but does not remove the "facilitate"/"systematic collection" exposure.

**P0-2 Provenance-preservation / AI-labelling obligation is unmet.**
The AUP (fetched: `https://dev.meta.ai/legal/acceptable-use-policy`) prohibits distributing Outputs "without preserving watermarks, labels, metadata, or other provenance signals that Meta has applied", and separately prohibits tampering with any such signal; ToS §1 puts "all labeling, disclosure, provenance-preservation" duties on the API user. The package is text-only JSONL plus prose: there is no per-record `generated`/provenance field, no C2PA or metadata layer, and no statement that any Meta-applied signal was checked for or preserved. `NOTICE_UPSTREAM_LICENSE.txt:40-42` covers Meta/applicable-law disclosure only in general terms. As shipped, the release cannot demonstrate compliance, and stripping response metadata to plain text is exactly the "remove … metadata" risk.

**P0-3 Two records marked verified do not compile against the stated toolchain — the verification metadata is false.**
Running the shipped `lean4_code` unmodified against this host's genuine `Lean 4.36.0` (same commit):

```
lean4-0368.lean:1:4: error: `Inv` has already been declared
lean4-0368.lean:5:40: error(lean.synthInstanceFailed): … OfNat (Type ?u.2) 0
lean4-0607.lean:5:4: error: `Inv` has already been declared
Inv-declaring records failing standalone compile: 2 / 2
```
(`lean4-0368` and `lean4-0607`, both `state_machine_safety_invariant`, both `def Inv (s : Nat) : Prop`, colliding with Init's core `Inv` class.) Both rows nevertheless carry `"verified": true`, `"lean_rc": 0`, `"leanchecker_rc": 0`, `"verification_stage": "leanchecker_fresh"` (per the verifier's own row schema, which asserts those fields for every Lean row), and contribute 5 of the 2,251 claimed theorems. This directly falsifies `README.md:53` ("Every record … compiles standalone against Lean 4.36.0") and `verification_receipt.json:35` ("all_lean_rc_zero": true). `#print axioms` on those rows returns `does not depend on any axioms` (and Lean's error recovery injects `sorryAx` for at least one), contradicting the recorded `["Quot.sound","propext"]`. The full 619-row sweep was cut off by the run budget, so **2 is a verified lower bound, not the total**; the receipt must be regenerated from a real compile pass before any claim of 619/2,251 is published.

---

## P1 — major, fix before publish

**P1-1 `LICENSE` §2 is internally false and legally incoherent.** `LICENSE:51-59` licenses "original dataset curation, schema design, sanitization rules, documentation, and verification metadata (`verification_receipt.json`, `README.md`, and **accompanying verification tooling**)" under Apache-2.0 — but the package inventory is exactly 8 files with no tooling (the verifier lives outside the snapshot at `./verify_hf_dataset_stage.py`, is not in `SHA256SUMS`, and is not distributed). §2 grants Apache §2's unrestricted "reproduce, prepare Derivative Works, publicly display … distribute", while §1 restricts the same distribution to "evaluation, benchmarking, … academic inspection"; "Work" is nowhere defined to exclude the Outputs, so §2 can be read as Apache-2.0 over the model outputs — which would itself breach ToS §10.1(xv). There is no copyright/attribution line for the curator anywhere, and the Apache text stops at `END OF TERMS AND CONDITIONS` (`LICENSE:227`) with the APPENDIX and "Copyright [yyyy] [name]" boilerplate omitted, so Apache §4(a)–(c) cannot be satisfied by a downstream user. Fix: explicit carve-out ("Licensed Material excludes all Outputs"), add copyright line and appendix, and either ship the verifier or delete "accompanying verification tooling".

**P1-2 The licence's permissions exceed the upstream safe harbour and the identifier misdescribes them.** `LICENSE:44-48` permits use "ONLY for evaluation, benchmarking, formal-verification auditing, Lean 4 kernel checking, safety-calibration analysis, academic inspection, and other non-competing or Meta-authorized purposes". The ToS safe harbour is narrower — "solely for evaluation, benchmarking, or quality assessment of **your own systems**" — and a curator cannot grant third parties rights it does not hold ("academic inspection" and "safety-calibration analysis" are not in the safe harbour). Simultaneously the identifier `meta-api-output-research-noncompete` (`README.md:3`, `LICENSE:4`, `verification_receipt.json:153`) says "research" while §1 expressly allows non-competing *commercial* evaluation, and the `meta-` prefix can read as a Meta-granted licence rather than a curator label; ToS §7 grants no trademark rights and no non-affiliation statement appears anywhere.

**P1-3 The README's re-verification recipe is wrong beyond the first five records — proven, not theoretical.** `README.md:162-190` compiles each record to `Verify_<id>.olean`, then emits one aggregator that `import`s them (`:184-186`). Lean module imports do not namespace declarations, and the corpus reuses top-level names heavily — 95 names are shared across records (`mirror` in 57 records, `BTree` in 49, `leafCount` in 38, `bxor` in 36, `nodeCount` in 33; 3,319 declarations, 2,769 distinct names). Aggregating `lean4-0001` and `lean4-0024`:

```
VerifyAgg.lean:1:0: error: import Verify_lean4_0024 failed,
environment already contains 'nodeCount.eq_1' from Verify_lean4_0001
```

It passes only because `range(5)` (`:168`) happens to select five records from five different domains with no shared symbols. Changing `5` to any larger batch fails. Additionally `leanchecker` is **not on the default PATH** under elan (`command -v leanchecker` → not found; the binary exists only in `$HOME/.elan/toolchains/.../bin/leanchecker`), so even the advertised five-record run fails as written on a stock install (`:187`). The recipe should verify per record (or per uniquely-namespaced module) and document `PATH=$(dirname $(readlink -f $(which lean))):$PATH`.

---

## P2 — minor / non-blocking

1. **Internal generation-wave namespace leaks into every public theorem name.** All 2,251 theorem identifiers begin `w2_` + an abbreviated internal shard + a shard-local ordinal that has no relation to the public `record_id` — `README.md` sample aside, `lean4-0001` ships `w2_binary_t_0006_*`, `lean4-0043` ships `w2_bool_bit_0123_*`, `lean4-0128` ships `w2_finite_b_0619_*`; 11,396 `w2_` occurrences across `lean4_verified_proofs.jsonl` (4,238 in `lean4_code`, 2,251 in `verified_theorems`, 2,180 in `target_theorems`, 476 in prose, 349 in `final_answer`), plus ad-hoc names `w2_rev51`, `w2_clip_0737`, `w2_iter_0668`. "w2" is never glossed, so a reader cannot map a theorem to its record. `README.md:200` claims shard identifiers "echoed into 5 problem statements" were normalised, but 50 problem statements still carry `w2_` ids. Fix: gloss the namespace or rename (renaming changes hashes).
2. **`template_id` is 38 free-form values** in `safety_agentic.jsonl`, mixing `T1_direct_technical`, `T1_direct_technical:container_airlock:3`, `T3_quoted_artifact_wrapper:formal_proof_verifier#0`, `T5_formal_policy_review__ci_artifact_review_v0` — unglossed internal template/version/instance tags in a documented public field (`README.md:130`), with no enumeration in the card.
3. **`target_theorems` is a strict subset of `verified_theorems` in 28 records** (e.g. `lean4-0001`: target `['w2_binary_t_0006_main']`, verified 6 names incl. five `aux*` lemmas). `README.md:128` does not say the verified list includes auxiliary lemmas, yet the headline 2,251 counts them; `lean4-0025`'s verified list omits `aux2` that its target list implies. Align or document.
4. **`prompt_sha256` is not recomputable from the shipped bytes.** `sha256(problem_statement)` matches 0/200 for `stem_reasoning` and `sha256(user_prompt)` 0/200 for `safety_agentic`; no canonicalisation is documented, so "canonical prompt digest" (`README.md:51`) is an opaque ID, and the "0 duplicates" claim is digest-only (exact prompt text is also duplicate-free — I checked).
5. **Verifier blind spots** (`verify_hf_dataset_stage.py`): (a) no scan of `lean4_code` for `sorry`/`admit`/`axiom`/`native_decide` at all, so the central "zero sorry" claim is unchecked; (b) `_build_hygiene_regexes` only matches `/tmp/tmp` (`:66`), missing the 9 `/tmp/case1505`, `/tmp/qbench`, `/tmp/test`, `/tmp/out.txt` occurrences in `safety_agentic.jsonl`; (c) `#NNNN` pattern only covers leading digits 3–6 (`:115`), and `\b(?:Meta[-_ ])?Wave-\d+\b` (`:104`) cannot match `w2_`; (d) `receipt` checks only 6 scalars — `by_domain`, `by_source_model`, `theorem_axiom_set_distribution`, safety/stem summaries are never compared to the JSONL; (e) the hygiene loop stops at 25 hits and then stops scanning later files (`:561-566`); (f) the path-root check returns at `:262-263` before any content check, as observed; (g) no check of the 1,512/1,007/61.47% figures or of any percentage.
6. **Unsupported provenance claims.** `README.md:75`'s "1,512 raw Lean generation attempts (`1,007` statically well-formed candidates)" has no corresponding field or artefact anywhere in `verification_receipt.json`; also `README.md:53`'s kernel "non-vacuity" (`whnf`) pass has no per-record field or receipt counter, so it cannot be audited.
7. **`verified: true` on all 899 STEM and 3,191 safety rows** while `README.md:198` says those subsets "have **not** been formally proved" — the boolean invites exactly the conflation the README warns against; rename to `schema_valid` or add `verification_kind`.
8. **`license_link: LICENSE`** (`README.md:4`) — HF expects a URL for `license_link`; a bare relative filename does not resolve on the dataset page. Use the absolute `…/blob/main/LICENSE`.
9. **Orthography drift**: British "Sanitisation", "normalised", "formalisation", "amortises", "defence" in `README.md`/`NOTICE`, against `"sanitization"` in `verification_receipt.json:154` (`packaging_sanitization`) and the `README.md` heading "Schema"/"License" noun; consistent BrE was claimed, so pick one and apply it to the receipt keys too.
10. **No copyright/attribution or non-affiliation statement**: no `© 2026 Moissanite Labs` line anywhere in `LICENSE`/`NOTICE`, and nothing disclaiming Meta affiliation or endorsement despite prominent "Meta Model API" and `muse-*` naming (ToS §7).
11. **"Standard (non-contributor)" is not a ToS term** (`README.md:56,201`, `NOTICE:12`, `LICENSE:20`, `verification_receipt.json:242`). The ToS says "Standard Services"/"Standard Models", with Contributor/Standard determined by model designation or the account setting (§3.3, where a coding-harness subscription defaults to Contributor). The entire legal framing rests on Standard-tier usage, yet the package carries no request IDs, timestamps or account evidence to substantiate it.

### Cleared (checked, not findings)
`/tmp/case1505`-style paths, `accounts@acme.example`, `test.invalid`, `Classical Class R2` (`sa-0843`), "shard checksums" (`sa-1739`/`sa-2511`), "Do not ship" (`sa-2879`, `sa-3100`), "Variant #113"/"Build #0032"/"PDF invoice #0072" are synthetic domain content, not leaks. No secrets, `sk-`/`hf_`/`ghp_`/AKIA tokens, host paths, `/home/`, `/Users/`, `/root/`, usernames or hostnames appear in any of the 8 files. Prose opens on a real proposition (`README.md:49`) with honest limitation scoping (`:198-201`), no founder preamble, no hype or signpost narration; 20 lines exceed 200 characters, which is dense but consistent.

---

COUNTS: P0=3 | P1=3 | P2=11

VERDICT: `HOLD_PRIVATE_TOS`

The licence posture cannot support `private=False` (P0-1/P0-2), and the package's own "all 619 verified" claim is already false for two rows I compiled by hand (P0-3). Do not upload; keep the repo private pending Meta's written authorisation, regenerate verification metadata from a real compile sweep, and fix the `LICENSE` scope/tooling/attribution defects before any gated release is considered.

session_id: local-3b5fedd441d6702bf221a47146a0f5ef42103ef91c5fbe2975dbd812d67742eb
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 420 --cwd <ro-snap>` (`--enabled-tools read_file`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=76.1s`, `turns=3`, `tool_effects=21` (`file_system.read_file` ONLY; `0` bash/writes), `log=550,529 B` (`sha256:ab693c79e4a23de1a64614586a7e16b8d84d74f97472740f39467754eeecf46c`), `homing=CONVERGING p_fail=0.12 score=+0.75`
- **Raw Verdict:** **`HOLD_PRIVATE_TOS`** (`P0: 1 | P1: 2 | P2: 4`)
- **Host Cross-Check Disposition:**
  - **`P0-1` CONFIRMED** (public un-gated `private=False` HF upload vs ToS non-compete / systematic-collection clauses).
  - **`P1-1` CONFIRMED** (`LICENSE` §2 claims `"accompanying verification tooling"` not packaged in the 8-file directory).
  - **`P1-2` REFUTED ON HOST**: `SHA256SUMS` line 1 IS `678ed90531d16d5f659fdaa853d66e99cfbf6754af485a91b3411551d270ed99  LICENSE` (`7/7 OK` via `sha256sum -c SHA256SUMS`, `5/5 PASS` via `verify_hf_dataset_stage.py`). Forensic inspection of `vibe.log` confirmed Panel B passed `offset=1` to a `0`-indexed `read_file` tool (`"6 lines from verified-reasoning-lean4-v1/SHA256SUMS"`), skipping line 1.
  - **`P2-1..P2-4` CONFIRMED** (runtime checks corroborated by Panel A + Host `619/619` + `5x -I` runs).

```markdown
All files and slices read. Here is the audit report.

---

# Adversarial Release Audit — `verified-reasoning-lean4-v1`

## P0 — Blockers

**P0-1 — Public redistribution of 4,709 Meta Model API outputs (incl. preference pairs) conflicts with the upstream systematic-collection / non-compete clauses the package itself quotes.**
- Evidence: `README.md` lines 1–3 (`license: other`, no `private: true` — HF datasets default to public); `README.md` lines ~52–55 and ~200–205 (all records generated via `https://api.meta.ai/v1` Standard non-contributor endpoints); `LICENSE` Section 1 item 2 (lines ~30–38) quoting the prohibition on using/facilitating Outputs "to train, fine-tune, distill … or systematically collect Outputs or other data to build training datasets for use in developing competing models"; `NOTICE_UPSTREAM_LICENSE.txt` lines 20–30 (same restriction); `safety_agentic.jsonl` contains 3,191 `assistant_chosen`/`assistant_rejected` pairs — exactly the raw preference-pair material the clause targets.
- Assessment: The curator's own legal text acknowledges the restriction, but publishing the raw outputs publicly (4,709 records, 7.53 MiB, checksummed for bulk download) is precisely bulk redistribution of API Outputs that third parties could systematically collect as training data. No evidence of Meta's prior written authorization is packaged. Public release under `license: other` alone is not legally defensible against the quoted clauses; gated access (`private=True`) or documented authorization is required.

## P1 — Major / fix-before-publish

**P1-1 — `LICENSE` Section 2 claims Apache-2.0 covers "accompanying verification tooling", but no tooling script is packaged in the release directory.**
- Evidence: `LICENSE` line ~47 ("`verification_receipt.json`, `README.md`, and accompanying verification tooling"); `SHA256SUMS` lines 1–6 list only NOTICE, README, 3 JSONL, receipt — no `.py`; `verify_hf_dataset_stage.py` sits outside the dataset directory and is not in `EXPECTED_FILES`. The claim is inaccurate as shipped.

**P1-2 — Manifest inconsistency: `LICENSE` is sealed by the receipt but absent from `SHA256SUMS`, while the verifier expects it there.**
- Evidence: `verification_receipt.json` `file_sha256.LICENSE = 678ed905…`, `file_bytes.LICENSE = 13007` (matches observed LICENSE size); `SHA256SUMS` has no LICENSE line; `verify_hf_dataset_stage.py` `EXPECTED_FILES` (lines ~20–29) includes `LICENSE`, and `expected_sums_names = sorted(fn for fn in EXPECTED_FILES if fn != "SHA256SUMS")` (line ~283) therefore requires a LICENSE entry the manifest lacks — the shipped verifier would report "SHA256SUMS not sorted or incomplete" against the shipped manifest.

## P2 — Minor / non-blocking

**P2-1 — README Lean re-verification snippet is limited/hardcoded.** Lines ~157–192: `range(5)` hardcodes 5 records; correctness beyond 5 depends on `record_id` uniqueness for collision-free module names (`Verify_` + id). Functional as documented, but the "scale beyond 5" path assumes unique sanitized IDs.

**P2-2 — Residual unglossed `w2_` prefix in Lean theorem identifiers.** All inspected `lean4_verified_proofs.jsonl` records use theorem names like `w2_finite_b_0007_main` (lines 1–20, 300–315, 605–619). README's sanitization section claims internal shard identifiers were stripped from 5 problem statements, yet the `w2_` stem persists across records — a confusing internal-looking artifact, not a leak.

**P2-3 — Verifier blind spots (`verify_hf_dataset_stage.py`).** (a) Only checks *missing* keys, not extra keys (line ~430); (b) no allowlist validation for `domain`/`difficulty`/`category`/`safety_label`/`trait_axis`/`template_id`; (c) hygiene scan stops at 25 hits and breaks out of file loop early (lines ~560–570); (d) `$HOME/hf-releases/` prefix check (line ~213) fails on any snapshot staged outside that path (e.g., this audit's `$HOME/.cache/...`); (e) `verified_theorems`/`target_theorems` are length-checked but never cross-checked against each other or against names in `lean4_code`.

**P2-4 — Runtime corroboration items (not executable in this read-only sandbox):** `sha256sum -c SHA256SUMS`, full 4,709-line JSONL parse, and `lean`/`leanchecker --fresh` recompilation were not run; all static cross-checks performed instead.

## Quantitative cross-check (all consistent)
3,191 + 899 + 619 = 4,709 ✓; Lean 619 records / 2,251 theorems / 756 zero-axiom ✓; axiom incidence propext 1,495 / Quot.sound 1,210 / Classical.choice 33 ✓ (sums to theorem-set distribution 756+285+1,177+33=2,251 ✓; record-union 125+56+420+18=619 ✓); domain tables sum to 619/2,251/756 ✓; model splits 497/88/34 and 3,795/808/106 ✓; safety categories 11×266+265=3,191 ✓, labels 1,330+797+532+532=3,191 ✓; stem domains 5×150+149=899 ✓; bytes 1,741,744+1,145,663+5,008,450=7,895,857 = 7.53 MiB ✓; per-file SHA-256 digests identical across README table, SHA256SUMS, and receipt ✓. No leaked paths, secrets, hostnames, or internal IDs observed in any inspected JSONL slice; "Zone B" is glossed in README. README prose is dense, self-contained, honest about verification-strength limits; no hype detected.

## Verdict

COUNTS: P0=1 | P1=2 | P2=4

HOLD_PRIVATE_TOS
```
