# COLLAB-HERMES-MCPROOF-LOOM-TRIAGE — Independent Cross-Family Security & R12 Triage of `mcproof` PR #3 & `siliconcordat/loom` (`hermes v0.23.4`)

- **Date:** 2026-11-25T08:39Z
- **Collaborator:** Nous Research **Hermes Agent** (`hermes v0.23.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`)
- **Targets:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/mcproof-hardening/` (`HEAD 8695c9e`, PR #3) & `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/siliconcordat-loom/` (`HEAD 0214e87`)
- **Summary Verdict:** **`REQUEST_CHANGES / 8 BLOCKING P0–P1 BUGS + 5 NEW BLIND SPOTS (X-1..X-5) + 6 PRIOR-REPORT CORRECTIONS`** — Verified line-by-line against live source; corrected 6 errors in prior `AUDIT-MCPROOF-PR3-R12-GLMFLASH.md` & `AUDIT-MISSION-LOOM-MCPROOF-GLMFLASH.md`, confirmed `P0-1..P0-6` (`mcproof`) + `P0-7`/`P1-8` (`loom`), uncovered 5 missed blind spots (unscrubbed `_lean_env()`, public-API quadratic `int()` before `10^60` cap, symlink/TOCTOU on `lean-toolchain` & `.resolve()`, untested `elab_rules` bwrap confinement across 6 kernels, soko `exec_module`), and delivered 11 concrete fail-closed mutation-kill tests (`T1..T11`).

---

INDEPENDENT TRIAGE — read-only, PYTHONDONTWRITEBYTECODE=1, no files written.

Verification basis: both reports' line citations were checked against actual sources at
[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/mcproof-hardening/ HEAD 8695c9e (BAR rules :24-74,
LEAN_PATH :185-187, comparator :1821-1834, canonical encoders :68/:97 all match exactly) and
[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/siliconcordat-loom/ HEAD 0214e87 (byte-identical to the
dataset clone — diff -q returned nothing).

REPORT CORRECTIONS (GLM 5.3 Flash errors)

- "mcproof not auditable / only README.md" is false; the full source exists locally. Its "R11/R12
  not auditable" section carries no information.
- :2059 except Exception re-raises after close/rmtree — NOT a silent pass. Close that open item.
- #10 (snapshot Spec.lean 8 sorries) is a false positive: lean/Mcproof/Spec.lean:1-4 labels these
  as challenge statements; every theorem ends in `sorry` by design. 29 in the live spec, 8 in the
  snapshot. Non-blocking unless the snapshot is submitted as a solved candidate.
- #16-18 canonicalization are misclassified "non-blocking": they are the same hash seam as #14/#15
  and break receipt parity. Blocking.
- allow_challenge_sorry is NOT parked: second call site at :2346 passes `rel == challenge_key`
  (True for the challenge file). Report traced only :1472.
- LEAN_PATH is rebuilt at FOUR sites (:1101, :1186, :1561, :2151), not three.

1. BLOCKING BUGS — P0 first

mcproof PR #3

P0-1 Canonical JSON split. lineage.py:68 uses ensure_ascii=True; lineage.py:97 uses
      ensure_ascii=False for the same logical body. Any non-ASCII field → two different hashes.
      Fix: :97 calls canonical_json_bytes(body); add allow_nan=False at :68. No `allow_nan`
      exists anywhere under src/ (grep: zero hits).
P0-2 Non-finite numbers. NaN/Infinity serialize as bare tokens under CPython but are invalid
      strict JSON, so re-derivation diverges. Apply allow_nan=False at lineage.py:68/:97,
      repair_loop.py:348/782/1963. :348 also lacks sort_keys; :782 lacks sort_keys/separators;
      :1963 lacks separators. Route all four through canonical_json_bytes.
P0-3 Caller LEAN_PATH crosses bwrap. lean_harness.py:185-187 appends caller LEAN_PATH to the
      allowlist used by `env -i` and `--setenv`; olean prelude shadowing. Also _lean_env():1354
      is dict(os.environ) with zero scrub. Fix: delete :185-187; pop LEAN_PATH/ELAN_TOOLCHAIN/
      ELAN_HOME in _lean_env; LEAN_PATH only from harness-built lean_path_parts.
P0-4 soko fail-open. lint_lean4_source:1305-1309 reads soko_rep.get("findings", []) but never
      soko_rep["passed"]; a dict with passed=False and a missing/renamed/non-list findings key
      silently passes. Fix: require findings is a list AND (passed is True implies empty list);
      raise RuntimeError when passed=False and no findings.
P0-5 Missing BAR escape rules (all confirmed absent from :25-74):
      dbg_trace/dbgTrace* → no rule;
      @[export ...] → UNSOUND_EXTERN (:29) matches `extern` token only;
      @[builtin_init] → FORBIDDEN_INIT_ATTRIBUTE (:66-67) matches only `attribute [init]`;
      #guard_msgs → missing from regex :72 AND token tuple :1833 (finding_blocks_comparator);
      panic!/panicWithDef/unreachable! → no rule.
      Fix: add FORBIDDEN_DBG, FORBIDDEN_EXPORT_ATTR, FORBIDDEN_PANIC; extend :67 to also match
      `@[`; add guard_msgs to :72 and :1833; add all to COMPILE_BLOCKING_LINT_RULES (:79-86).
P0-6 Short-name hijack. Generated driver :1074-1077 falls back env.find? shortN when fullN is
      missing; a private theorem in another namespace with a colliding short name can satisfy the
      isDefEq check. Fix: delete the `| none => env.find? shortN` branch.

loom

P0-7 verify_lattice.py:230-231 calls rms_norm(r_base, eps=eps) twice with identical arguments.
      perbank_base_bleed (:232) is 0.0 by construction; r_slot_strong (:217) never enters the
      "on" branch. verify_lattice.py:616 asserts == 0.0, so the test is a tautology. Fix:
      perbank_on = rms_norm(r_base, eps=eps, slot_state=r_slot_strong).
P1-8 verify_convergences.py:110 truncates SHA-256 to 16 hex chars (64-bit capability tag,
      comment :102). ~2^32 birthday bound for a KV/recurrent-state bank gate. Fix: [:32], or
      document the 2^32 bound as an accepted constraint. Tests :653/:661 check uniqueness and
      mutation-sensitivity only — width is unpinned.

2. BLIND SPOTS THE GLM PASS MISSED

X-1 Env scrubbing half-done. bwrap drop-all is correct and ELAN_HOME is derived (:174,
     :184), but _lean_env():1354-1358 is unscrubbed and feeds non-bwrap lake paths; the
     sentinel written to parent os.environ at :300 and popped at :316 is a process-global
     side effect with no assertion that the confined probe actually read it.
X-2 Rational conversion ordering. domain_protocol.py:1297 does int(n_str)/int(d_str) BEFORE the
     |v| <= 10^60 cap at :1300. The JSON CLI path is protected by _bounded_int (:1264,
     62-digit precheck), but verify_rational_lp_certificate(cert: Mapping) is a public API
     called directly with dicts throughout tests. With sys.set_int_max_str_digits(0) or
     Python <3.11 a >4300-digit rational is parsed quadratically before rejection. Also
     dual_objective :1418 stringifies an unbounded Fraction numerator/denominator.
     Fix: mirror the 62-digit precheck before int() in :1297-1299 and bound output digits.
X-3 Symlink/TOCTOU defenses exist but GLM never examined them. Good: _read_project_tree
     :1987-2030 and _materialize_trusted_tree :2051-2063 use O_NOFOLLOW + lstat on each
     component; _lake_symlink_finding :1959-1983 handles .lake. Residual defects:
     :2243 `is_file() and not is_symlink()` then _read_toolchain(proj) is check-then-use
     TOCTOU; :2219/:1048/:1162/:1466 call .resolve() on the project root before the
     nofollow fd is opened, so a caller-supplied symlink is followed.
X-4 elab_rules comparator bypass at :1826-1827 is documented intentional but untested across
     the six kernels (:88-95). Assert confinement on all six or drop the claim.
X-5 _load_soko_lean4_auditor:404-411 hard-fails on spec is None, but exec_module exceptions
     and soko-internal swallowed exceptions remain unverified (external dep not readable here).

3. MINIMAL TEST ASSERTIONS FOR 100% KILL / FAIL-CLOSED PARITY

T1  assert canonical_json_bytes({"s":"é"}) == compute_zone_manifest_id-derived bytes; i.e.
    compute_zone_manifest_id({"s":"é"}) == "sha256:"+sha256(canonical_json_bytes({"s":"é"})).hexdigest().
T2  For every dump feeding a hash/receipt (lineage :68/:97, repair_loop :348/:782/:1963):
    assert raises(ValueError) on {"x": float("nan")}; assert byte-identical re-derivation of a
    written JSONL line via canonical_json_bytes(res)+"\n".
T3  Parametrized BAR table: source snippet -> expected rule for dbg_trace, dbgTraceX,
    @[export foo], @[init], @[builtin_init], #guard_msgs, panic!, panicWithDef, unreachable!.
    Assert rep["passed"] is False, expected rule present; for @[init]/@[export] assert rule in
    COMPILE_BLOCKING_LINT_RULES; assert finding_blocks_comparator(#guard_msgs finding) is True.
T4  caller_env={"LEAN_PATH":"/evil"}: assert ("LEAN_PATH","/evil") not in _sandbox_env_pairs(...);
    assert "LEAN_PATH" not in _lean_env(); confined subprocess sees only harness-derived path.
    Assert ELAN_HOME == _toolchain_elan_home() and host ELAN_TOOLCHAIN is absent.
T5  soko monkeypatch: {"passed":False,"findings":[]} -> raises RuntimeError; {"findings":{}}
    -> raises; {"passed":True,"findings":[]} -> passes. Kills the .get-default mutation.
T6  Private-theorem shadow: colliding short name with different type -> pspec emits
    PROMPT_THEOREM_TYPE_MISMATCH or MISSING_PROMPT_THEOREM_NAME, never a pass.
T7  Spy _confine_argv: elab_rules candidate triggers bwrap on all 6 comparator entries.
T8  Rational: with sys.set_int_max_str_digits(0), a 5000-digit string rational -> REJECTED /
    LP_CERT_MALFORMED with no quadratic parse; assert dual_objective digit count capped.
T9  Symlink: symlinked root, symlinked .lake, symlink in parent, and lean-toolchain swapped
    between is_file() and read -> UntrustedProjectPath / no host read.
T10 loom bleed: assert r_slot_strong enters the "on" branch; assert global_bleed > 0.15 and
    matches predicted_bleed; assert perbank_bleed == 0.0 while slot energy > 0; mutation that
    swaps per-bank RMS for global RMS must fail test_1 (currently it cannot).
T11 loom tags: assert len(tag) == 32 after widening (or == 16 with documented bound); keep
    len(set(values)) == 5 and mutation-changes-tag; add a crafted 64-bit-collision pair to kill
    the truncation mutation.

Parity note: mutation.py:19 sets an 80% floor (4/5). For these guards the floor must be 100%:
each of T1-T11 must be in the mutation suite and kill its counterpart mutation, otherwise
"fail-closed parity" is not established.
