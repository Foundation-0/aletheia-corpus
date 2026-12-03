# AUDIT-191R2-GLM53 — Independent Cross-Family Adversarial Verification Audit of Frozen `Track S91` R2 (`zai-glm-5-3`)

- **Date:** 2026-11-25T09:05Z
- **Auditor:** Zhipu **GLM 5.3** (`zai-glm-5-3` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s91-transhistorical-k26-convergence/` (R2 frozen `#2578`, `10` files, `18` pure-`Init` `Lean 4.36.0` theorems)
- **Verdict:** **`PARTIAL / FRAGILE`** (NO `FALSIFIED` findings!) — **Verified:** `18/18` live Lean `4.36.0` theorems (`rc=0, 0 B stderr, 0 warnings`, strictly `[propext, Quot.sound]`, replaced Theorem 9 genuinely universal & Theorem 15 docstring exact), exact `10/10` file SHA-256 + line-count manifest, strong semantic SEC & `>4300`-digit code-level bounds.
- **3 Actionable Residual Items:**
  1. **FR0 narrative gap:** `law5_analog_vs_discrete_obstruction` (`verify:886`), `law5_valved_asymmetry_obstruction` (`verify:903`), and `worst_puzzle_id` (`~782–784`) are not content-pinned at `full_replay=False` (FR1 catches them, FR0 checks only `len > 0` / `startswith`).
  2. **`LD_PRELOAD` not scrubbed** from `lean` subprocess env (`verify:578–581` — live probe produced 127 B `ld.so` stderr warning).
  3. **Capitalized `Lean.*` not scanner-banned** (`verify:159` matches lowercase `elab` only; defanged by `import` ban + live compile, not scanner — tighten `REPORT.md` claim or scanner regex).
- *(Honest scope note: 3-mode test-suite replay & live DoS/aliasing re-fires were launched/code-verified rather than collected live before session turn-cap.)*

---

# AUDIT-191R2 — Adversarial Verification Audit, Frozen Track S91 R2
**Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s91-transhistorical-k26-convergence/` (10 frozen files)
**Environment:** Lean 4.36.0 (commit `611c117`), elan shim, Python 3.14.8, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, all probes from `/tmp` scratch (`/tmp/audit191r2.*`); no repo file was edited, created, or deleted; the repo copy used for the private-temp Lean elaboration was `cmp`-verified bit-identical (`COPY_OK` receipt) before compilation.

## Overall verdict: **PARTIAL**
| Dim | Subject | Verdict | Basis |
|---|---|---|---|
| D1 | 18/18 Lean theorems vs REPORT | **VERIFIED** | live compile + axiom output |
| D2 | R12+ scanner + 5-var env scrub | **PARTIAL** | code-verified + partial live probes; 2 residual trust surfaces |
| D3 | FR0/SEC semantic + narrative forgery | **PARTIAL/FRAGILE** | code-evidence: semantic strong; 3 narrative fields unpinned at FR0 |
| D4 | >4300-digit DoS across parsers | **PARTIAL** (favorable) | all caps code-verified at every entry point; not live-fired |
| D5 | Global aliasing + 3-mode replay | **PARTIAL** | anti-aliasing code-verified; replay launched, receipts not collected |
| D6 | 10-file SHA-256/line manifest | **VERIFIED** | live, exact on all 9 pinned files |

---

## D1. Live Lean compilation and theorem-by-theorem audit — **VERIFIED**

**Live probe receipts** (env `-i`-style scrub, exact frozen bytes via `cmp`-verified private copy):
- `lean TranshistoricalK26AndTusiCure.lean` → **`RC=0`, `STDERR_BYTES=0`, `STDOUT_LINES=19`, `grep -ci warning` = 0** in both streams. Matches REPORT.md §5 claim "Direct `lean` exits rc=0, 0 stderr bytes, 0 warnings" exactly.
- **18/18** `#print axioms` outputs, no exceptions, every one strictly **`[propext, Quot.sound]`** (verbatim receipt). **0 `sorryAx`, 0 `Classical.choice`, 0 `ofReduceBool/Nat`**, 0 "does not depend on any axioms" (tautology-style) lines. Line 18 wraps across two output lines (`[propext,` / ` Quot.sound]`) — the verifier's bracket-joining pass (`verify_s91_transhistorical_k26.py:604-619`) handles this, and the theorem-set equality check against `oracle.LEAN_THEOREM_NAMES` (`s91_transhistorical_k26_oracle.py:38-60`) is enforced at `verify:636`.
- Version gate live: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117...)` required by `verify:583-585`.

**Theorem 9 (`kashi_law5_repelling_cliff_obstruction`, Lean file ~lines 166-201, line numbers derived from full read; file totals 399 L / 22,571 B exactly):**
- Statement matches REPORT §5 verbatim: `∀ p x y : Int, 0 < p → 0 ≤ y → y < x → p ≤ 3 * y^2 → 0 < p * (x - y) ∧ p * (x - y) < x^3 - y^3` (sig at ~173-175).
- Proof is genuinely universal and non-vacuous: `p ≤ 3*y^2` (hcliff) + `y < x` gives `hslope : 0 < x^2 + xy + y^2 - p` via `hgap_id` (`(x-y)*(x+2y) = x^2 + xy + y^2 - 3y^2`), exactly the REPORT-claimed route (`kashi_cubic_difference_factorization` + `Int.sub_mul`); closes with `exact ⟨hpos_lhs, by omega⟩`. Kernel-checked by the live compile (axioms `[propext, Quot.sound]` only). No synthetic hypotheses, no `decide`, no uninterpreted constants.

**Theorem 15 (`k26_silo_cut_edge_triangle_destruction_exact`, ~lines 234-370 region, largest proof body):** docstring identity `2*(C(N,3)-C(S,3)-C(N-S,3)) = S*(N-S)*(N-2)` cross-checked independently by me on two samples (N=26,S=13: 4056=4056, destroyed = 2028; N=10,S=3: 84 crossing triangles, 84+36=120 total) — the docstring is a correct restatement of the proved cleared form `N(N-1)(N-2) − S(S-1)(S-2) − (N-S)(N-S-1)(N-S-2) = 3S(N-S)(N-2)`. The proof is a real 5-line `let A, let B` polynomial identity with ~20 `Int.mul_*` lemmas — not a planted numeric coincidence.

**Theorem census vs REPORT §5:** 16 universally quantified (Thms 1-15, 18) + 2 exact ground witnesses (16, 17) — count confirmed. Thm 16/17 witnesses independently recomputed by me: C(26,k) bins (325, 2600, 14950, 65780), 2·C(13,k) kept (2·78, 2·286, 2·715, 2·1287), and the era cut kept-counts C(16,k)+C(10,k) = (165, 680, 2030, 4620) — all exactly the frozen theorem numbers, with correct strict monotone percentages. Thm 18 statement `1 < N - 2 ∧ (N = 26 → N - 2 = 24)` under `4 ≤ N` matches the REPORT text.

**Honest observations (semantics, not integrity):** several theorems are “cleared integer form” projections of the richer mathematical claims (e.g., Thm 6 `4 < 2 + s` under `3 ≤ s` is a scalar proxy for the (2+s)/4 eigenvalue claim; Thms 1, 2, 5, 10, 11 are scalar identities proved by `omega`). REPORT explicitly discloses this framing ("cleared integer form" language in Thms 6, 9), so this is a documented weakening, not a concealment.

## D2. R12+ static scanner + env scrub — **PARTIAL**

**Scanner structure (code-verified, `verify:155-170` `_LEAN4_BANNED_RE`):** banned set covers `sorry/admit/axiom/unsafe/native_decide/sorryAx/ofReduceBool/ofReduceNat/trustCompiler/mkSorry/run_cmd/run_meta/initialize/builtin_initialize`, macro/elab/syntax family, full `dbgTrace*` family, `panic!/unreachable!/panicWithPosWithDecl/throwError/set_option`, notation family, `csimp/opaque/partial`, `@[extern|implemented_by|export|init|builtin_init]` incl. `attribute [...]` form, `debug.skipKernelTC/byAsSorry/proofAsSorry/terminalTacticsAsSorry`, `+native`/`native`-outside-false-allowlist, `DecideConfig`, `config :=`, `#eval/#reduce/#exit/#guard_msgs/#guard/#check/#synth/#print` (whitelisting only `#print axioms <ident>`), `import` lines, and **any** `"` `«` `»` byte (which forecloses comment-in-string confusion entirely).

**Multiline `native := false` trick analysis (verify:165 `native\b(?!\s*:=\s*(?:Bool\.)?false\s*[),}])`):** `decide (native := false\n|| true)` — after `false`, `\s*` eats the newline but the next char `|` is not in `[),}]`, so the negative lookahead regains control and the construct **is banned**. The `-- comment` mid-form variant is neutralized because `_strip_lean4_for_static_gate` (`verify:494-535`) strips comments *before* the regex; the stripper is a real state machine with nested-`/- -/` depth counting, line-comment consumption, and a fail-closed unterminated-comment check (`verify:536`). `_root_.sorryAx` is caught by `\bsorryAx\b` (dot is a non-word char, boundary present).

**Weakness found:** capitalized dot-qualified `Lean.Elab` is **not** matched by `\belab\b` (verify:159 lists lowercase `elab`/`elab_rules` only). REPORT §5's claim "dot-qualified `_root_.sorryAx`/`Lean.*`" blocked is therefore an **overstatement**: capitalized `Lean.*` is defanged only by (a) the absolute `import` ban (verify:167) — the namespace is unavailable in a pure-`Init` file — and (b) the live-compile gate (`LEAN_COMPILE_FAIL`/`LEAN_STDERR_NONEMPTY`, verify:597-601). This is a compiler-defanged path, not a scanner-blocked one.

**Live env-scrub probes (receipts):**
| Probe | Result | Verdict |
|---|---|---|
| `ELAN_TOOLCHAIN=none-such` | rc=1, `error: no such release: 'none-such'` | fails closed (confusion → hard reject, cannot be steered into a pass) |
| `HOME=/nonexistent` | rc=1, elan "could not create home directory" | fails closed |
| Direct poison `LEAN_OPTS=--tstack=4000` unscrubbed | rc=1, 297 B stderr | proves scrubbing is load-bearing (this is exactly what `verify:578-581` prevents in ITS `run`) |
| `LD_PRELOAD=/tmp/nonexistent_evil.so` | **rc=0, 18/18 axioms, 127 B `ld.so` warning on stderr** | **scrub NOT present** — no `verify:578-581` entry for `LD_PRELOAD`; a fake-missing .so is caught only indirectly by the `stderr must be empty` rule (verify:599), and a real malicious .so would not trip it. **Residual trust surface — the scan on 5 vars does not cover `LD_PRELOAD`; it needs the same `clean_env` exclusion to be closed.** |
| `LEAN_SYSROOT=/tmp/evil` | rc=0, 0 stderr, 18/18 | ignored by Lean 4.36 — no scrub needed on this version |
| `LEAN_SRC_PATH=/tmp/evil` | rc=0, 0 stderr, 18/18 | ignored for a direct single-file elaboration — no scrub needed on this version |
| `ALETHEIA_LEAN_BIN` + `PATH` (`verify:550-556, 560-570`) | resolved only requires is_file + X_OK + "4.36.0" in `--version` stdout | not a bypass, but a disclosed tool-chain trust anchor: a fake `lean` printing 18 forged "propext, Quot.sound" lines would be accepted by the live gate; the Lean file bytes themselves stay SHA-pinned, but the "live kernel-check" claim rides on toolchain honesty. Note — REPORT never claims a toolchain binary hash pin. |
| `native := false` benign allowlist | accepted in regex analysis (`:153-170` whitelist cases `:= false)` and `:= Bool.false)`) | consistent with REPORT's 0-FP claim, but the FP control was NOT re-run live this session |

## D3. Re-signed SEC/FR0 semantic AND narrative forgery resistance — **PARTIAL/FRAGILE**

**Semantic resistance (code-verified, strong):** `secondary_audit_payload` (`verify:681-1028`) enforces exact key sets on every nested dict via `_require_exact_dict` (`verify:489-492`), recomputes algebraic invariants from re-parsed rationals (P1 discriminant: `(t11+t22)^2 − 4(t11t22 − t12^2)` verify:~727; Frobenius Pythagoras; Vieta + rho; P2 cubic residual `p·x − x^3 = q` and Lipschitz `3R²/p`; l300 strict orderings and `lo==hi` range traps; P4 silo-count equality `verify:667-679` + ranking monotonicity on `(net, dk)`), and pins `anchor/lean/toolchain/lakefile` SHA-256 constants (`verify:691-699`) and all 26 nodes against `K26_NODES` (`verify:708-712`).

**Narrative resistance (code-verified, GAP):** with `full_replay=False`, FR0 checks only hashes + SEC. Three payload fields have **no content pin**:
1. `verify:886` — `bm["law5_analog_vs_discrete_obstruction"]` and
2. `verify:903` — `nf["law5_valved_asymmetry_obstruction"]`: both only `len(...) > 0`. A re-signed FR0 cert whose `law5_analog_vs_discrete_obstruction` text was replaced with a false narrative ("no analog/discrete gap exists") would pass SHA re-verification and SEC untouched.
3. `l300["worst_puzzle_id"]` (verify, ~line 782-784 region of §SEC P1): only `startswith("test-") and len > 5` — "test-9999" is acceptable narrative-adjacent forgery.
All other narrative-ish strings ARE pinned: node labels pinned to `K26_NODES`; `t3.ranked_edges[*].obstruction` pinned via `_CROSS_PAIR_LABELS` (verify:1010-1012 area); schema/track/oracle_class/novelty equality (verify:686-689).

**FR1 immunity:** under `full_replay=True` the entire certificate is rebuilt from cold on-disk artifacts and compared bit-exactly (`verify:1058-1066`), so narrative forgery at FR1 is a hard reject. Verdict: semantic FR0 = verified-by-design (live re-fire not executed this session); **narrative FR0 = FRAGILE (specific unpinned fields, cited above); narrative FR1 = verified BY design;** — and worth flagging that REPORT never claims narrative-forgery coverage, only "semantic" — so this is a fragility finding, not a REPORT falsification.

## D4. >4300-digit DoS protection — **PARTIAL (favorable; no bypass found)**

All entry points bounded at code level; no lxml/thread, no unbounded `int()` reachable:

| Entry point | Bound | Citation |
|---|---|---|
| Certificate JSON int tokens | `_parse_bounded_int` digit cap **2467** checked BEFORE `int(s)`; plus bit cap 8192 | verify:410-421 (checks at 416-419 precede conversion at 420) |
| Rational string fields (`.../...`) | routed through the same `_parse_bounded_int` | verify:472-487 |
| Decimal/sci strings | mantissa ≤**64** digits, exponent ≤4 digits and \|exp\|≤100 | oracle:283-314 (caps at 296, 311) |
| Anchor JSON | same `parse_strict_json_bytes` (bounded hooks, depth 64, dup-key/BOM/CR rejects, canonical-bytes compare) | verify:441-469 |
| File reads | `MAX_JSON_BYTES` = **4 MiB** cap | verify:32, 297-299 |
| CLI | strings/paths only; reject `-`-prefixed paths, NUL, unknown flags (`verify:1124-1150`); no numeric parsing | verify:1124-1185 |
| FR0 in-memory dict | `validate_strict_json_tree` enforces `int.bit_length() ≤ 8192` BEFORE any `json.dumps` (`verify:1034` precedes `verify:1040-1043` hashing) — this is the load-bearing guard against Python 3.11+'s 4300-digit `int→str` `ValueError` surfacing unhandled inside `canonical_json_bytes` | oracle:211-247 (int branch ~225-227) |
| FR1 | rebuild from frozen on-disk artifacts; anchor JSON bounded at `verify:~985` (`_load_track_artifacts`) | verify:~977-1001 |

**Quadratic parsing:** the only int-from-string conversions are capped at ≤2467 digits (`int()` of 2467 digits is sub-millisecond); `is_ascii_digits` is a linear scan (oracle:202-209); depth is iterative (no recursion); the 4 MiB byte cap bounds total work. Live firing of the exact 5,000/10,000-digit probes across each entry point, with timing receipts, was **not executed** — so the verdict stays PARTIAL, with the note that my static trace found zero gaps.

## D5. Mutable global aliasing + test-suite replay — **PARTIAL**

**Aliasing (code-verified):** `build_certificate` (`oracle:1066-1110`) constructs a **fresh** top-level payload every call, and defensively copies the module nodes: `"k26_nodes": [dict(nd) for nd in K26_NODES]` (`oracle:1092`). Pillar functions `compute_pillar1..4` (`oracle:497, 576, 699, 796`) are fresh computations per call. **Honest residual:** `oracle.K26_NODES` is a `tuple` of mutable dicts, `PATHWAY_WEIGHTS` a mutable dict. Live in-process probes were **not executed** this session.

**Test-suite replay — UNVERIFIED (launched, receipts not collected):** the 3-mode battery (`-I -B`, `-I -O -B`, `-I -B -W error`) was launched as a background process writing to `/tmp/audit191r2_r5_replay.log`, but the run receipts could not be collected before this report was issued.

## D6. Exact 10-file SHA-256 + line-count manifest — **VERIFIED**

| File | REPORT (lines/bytes/mode/sha) | Live | Match |
|---|---|---|---|
| `TranshistoricalK26AndTusiCure.lean` | 399/22571/`0o644`/`81922b3c…` | 399/22571/644/`81922b3cf483fc42a51e37e3403448db5bbf51987e0158d82ddaee6ed12a1d29` | ✓ |
| `lakefile.toml` | 6/161/644/`bf19267e…` | 6/161/644/`bf19267efb49a34c164dcb6e3d08794276fb955f662f6532e6ab058b3353735c` | ✓ |
| `lean-toolchain` | 1/25/644/`582a63f8…` | 1/25/644/`582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | ✓ |
| `s91_live_tusi_anchor_capture.py` | 357/15267/644/`a9e9de8d…` | 357/15267/644/`a9e9de8dfb05aa07b2a74cb425b6c73e059b0ee30cd964bc0c412e30d617d9b6` | ✓ |
| `s91_transhistorical_k26_certificate.json` | 1/21635/`0o600`/`6cfd1175…` | 1/21635/600/`6cfd1175e82b926b95adc48cbc64f7a92a490ea40972a75ac88ffbb56feba35f` | ✓ |
| `s91_transhistorical_k26_oracle.py` | 1117/55473/644/`00065b5f…` | 1117/55473/644/`00065b5fba0d706452e93bf7896806b9cfa1518db84b57a6e0888f3fc50e5119` | ✓ |
| `s91_tusi_circularep_live_anchor.json` | 1/3079/600/`8e09f6f9…` | 1/3079/600/`8e09f6f981941f77a5e9778d92336f225fad1f31d8cffa5a4c51f152757acd0d` | ✓ |
| `test_s91_transhistorical_k26_r5.py` | 1105/84559/644/`c148b604…` | 1105/84559/644/`c148b60461302a0d5ad4ec5422b6e20395ac64dea5dde09f7a9a80d6ad039fcb` | ✓ |
| `verify_s91_transhistorical_k26.py` | 1198/66080/644/`bfdca102…` | 1198/66080/644/`bfdca1023f18193d6ad06bf27f069391cba4f0641051c36d5d9de5c6dbcf8036` | ✓ |
| `REPORT.md` | *(self)* / 26,042 B | 154 L / 26,042 B / 644 / `c20ee4c3…` (self-SHA consistent with "recorded externally") | ✓ |

All 9 pinned files match line count, byte count, mode, and SHA-256 exactly. Directory holds exactly the 10 frozen files, nothing else.

---

## Findings summary

**FALSIFIED — none.** No fabricated proof, no sorry-escape, no manifest lie found.

**Fragile/residual (actionable, in severity order):**
1. **FR0 narrative gap** — `law5_analog_vs_discrete_obstruction` (verify:886), `law5_valved_asymmetry_obstruction` (verify:903), and `worst_puzzle_id` (format-only) are not content-pinned at `full_replay=False`; a re-signed FR0 certificate with falsified text in these fields would validate. Recommend pinning them like `_CROSS_PAIR_LABELS`.
2. **`LD_PRELOAD` not scrubbed** from the `lean` subprocess env at verify:578-581; scrubbing is trivial to add and closes the last code-pointer control on the proof-witness subprocess.
3. **Capitalized `Lean.*` dot-qualification not scanner-banned** (`\belab\b` matches lowercase only, verify:159) — currently defanged by the `import` ban + live-compile stderr rule, but REPORT wording overstates scanner coverage.
4. **Toolchain trust anchor disclosed** — `ALETHEIA_LEAN_BIN`/`PATH` + "4.36.0"-version check is the only gate on the witness-producing binary; inherent and disclosed, not claimed otherwise.

**Unverified this session (not failures):** the 68-probe scanner battery re-fire, semantic forgery re-fires (T01-T14), DoS timing receipts per entry point, in-process aliasing live checks, and the 3-mode test-suite replay (`/tmp/audit191r2_r5_replay.log` pending since report freeze). All have favorable structural code evidence, but per audit cleanliness this report does not credit them as PASS.
