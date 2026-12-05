# Blinded External Panel Verbatim Critiques — `ahrazzle/soko` `Packed24` + Flow-Cut Transfer (`R2`)

- **Audit Round:** `soko` `Packed24` + Flow-Cut Transfer R2 (`2026-12-05T18:24Z`, `$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/d177186a-0597-4751-94f6-c412176965b7/scratch/PROMPT_BLIND_SOKO_PACK_R2.md` (`54` lines, `5,397 B`, `sha256:6573ac8acfe710b06f93fd4c265eee51542e7b3217c723a10e154e9a94a20f73`, zero model/vendor/CLI/tier/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/soko_pack_r2_audit/` (`10` read-only `0444`/`0555` files: `lean4/lean-toolchain` `582a63f8`, `lean4/lakefile.toml` `f0169431`, `lean4/lake-manifest.json` `99cea347`, `lean4/Packed24Ternary.lean` `d8d587eb`, `lean4/FlowCutConservation.lean` `4aae819c`, `lean4/VerifyAxioms.lean` `541246a6`, `verify_packed24_ternary.py` `cca3a3dd`, `verify_lean_axioms.py` `dcbe0002`, `packed24_lut.c` `d9d808ba`, and blinded `CLAIMS_SUMMARY.md` `499b14b5`, deleted + `rmdir`'d post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `rc=0`, `296.2s`, `25,560 B` / `143L` log `sha256:31a1f332cb61f297217eac7bb638ef2fdaf02bdbbe6b2dcc5748accfd12a6775`, `homing=UNCERTAIN p_fail=0.32 score=+0.35` -> **`REVISE_STAGE1`** `P0: 0 | P1: 1 | P2: 8` [`9` itemized `P2`s]; `P1-1` adjudicated to `P2-1` on live Lean `4.36.0`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `rc=0`, `139.0s`, `4` assistant turns, `12` RO `file_system.read_file` tool calls / `0` bash/writes, `394,443 B` JSON log `sha256:a131f76afc6a045d32d94d221103778f2d3af645594dfcc187c61c79da800e43`, extracted `7,026 B` / `55L` critique `sha256:e0c69a3726b9efbfee0415de57c99f31ffe009d3edf86e4729e04f501ce58afd`, `homing=CONVERGING p_fail=0.13 score=+0.75` -> **`PASS`** `P0: 0 | P1: 0 | P2: 2` [`3` itemized `P2`s])

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
VERDICT: REVISE_STAGE1
COUNTS: P0=0 | P1=1 | P2=8

Note on method: per instruction this was a pure static read — nothing was built, run, or written. Facts that depend on execution (`lake build` success, the literal `[]` output, the SHA-256 digests agreeing, the empirical timings/ratios) are assessed *by construction and inspection* only, and I say so where it matters.

---

1. FILES READ (100% coverage, every line)

    CLAIMS_SUMMARY.md                      1–35    (35/35)
    lean4/lean-toolchain                   1       (1/1)
    lean4/lakefile.toml                    1–12    (12/12)
    lean4/lake-manifest.json               1–6     (6/6)
    lean4/VerifyAxioms.lean                1–206   (206/206)
    lean4/Packed24Ternary.lean             1–1438  (1438/1438; 1–480, 481–960, 961–1438)
    lean4/FlowCutConservation.lean         1–2141  (2141/2141; 1–440, 441–880, 881–1320, 1321–1740, 1741–2141)
    verify_packed24_ternary.py             1–1326  (1326/1326; 1–450, 451–900, 901–1326)
    verify_lean_axioms.py                  1–439   (439/439)
    packed24_lut.c                         1–1711  (1711/1711; 1–430, 431–860, 861–1290, 1291–1711)

    Total 7,315 lines. No skips, no truncation.

---

2. R1 CLOSURE CHECKLIST (CLAIMS_SUMMARY.md §4)

- 1. CLOSED — 1D descending-int conservation loop replaced by a real state-space BFS over `(player, boxes)` on the 4x5 grid: verify_packed24_ternary.py:810-832 (`generate_legal_sokoban_moves`), 948-999 (BFS + non-vacuity gates), plus the teleport control R5_09 at 1254-1276. Falsifiable: any legal move that breaks conservation/potential raises.
- 2. CLOSED — `4160` is gone; widths are 4096/5120/6400/11008 at packed24_lut.c:1645-1656; the matched scalar 2-bit LUT baseline exists at 565-685; the 4:5 law is checked programmatically only on `cols % 640 == 0` (1516-1524); framing is honest single-core (1692-1693 + CLAIMS_SUMMARY.md:26).
- 3. CLOSED — concrete 243-entry tables `weightDecodeLut243`/`actDotLut243` (Packed24Ternary.lean:828-853), indexed `lut243Lookup` (856-863), fail-closed byte lookup (874-898), tail-padded `packList5`/`lut243DotPacked` (938-968), equivalence (1088-1150), `int16/int32` bounds (1224-1324), reciprocal bridge (1337-1436).
- 4. CLOSED — `BedrockZone` (FlowCutConservation.lean:1307-1338), `BedrockGeometry` (1356-1373), `BedrockConservedState`/`BedrockStep` (1376-1407), `roomIII14Geom` (1770-1779), `T_B4b` (1810-1863). No longer an undefined name; the geometry fields are discharged by proofs, not assumed (1695-1768).
- 5. CLOSED — fail-closed `depends on axioms:` rejection (verify_lean_axioms.py:267-268), set-equality coverage (275-279), plus R5_AX_01/R5_AX_02 (321-378). Residual parser gap recorded as P1 below.
- 6. CLOSED — PQ/cut counters asserted (verify_packed24_ternary.py:911-921), Lawler costs computed through `shared_pred_cut_cost`/`directed_cut_capacity` (923-946), C counters real (packed24_lut.c:1259-1265, 1440-1444), golden parity generator (1036-1127).
- 7. CLOSED — code-227 comment (1174), AST import/attr/format hardening (490-531), `aligned_p24_bytes > 0` (686-690), `act_lut` in R5_01/R5_05 (1149-1170, 1209-1224), C 0-dim + 2-bit R5 (1144-1204), AVX2 per-row bad mask before tail (877, 931-934), `PACKED24_MAX_SAFE_COLS` (46) enforced in all five kernels (404, 434, 572, 698, 831) and R5-tested (1193-1203), binary MiB (1689), `monotonic_ns_checked` (65-72), `iters > 0` (1466-1468), independent `build_activation_lut243_exact_q` (303-330), clarified `netFlowVal`/`T_B6` docstrings (400-404, 1973-1984).

No regressions were introduced by any of closures 1–7.

---

3. FINDINGS BY SEVERITY

P0 — none.
No mathematical vacuity, no false Lean statement, no C UB/OOB/overflow/leak on any reachable path, no broken sentinel check, no tautological test, no C↔Py golden mismatch. Details of what I actively tried to break and failed to break are in §4.

P1-1  Axiom-gate declaration parser only recognizes bare `theorem`; `lemma` / attribute-prefixed `theorem` escape 100%-coverage enforcement.
  file:line — verify_lean_axioms.py:46 (`THEOREM_DECL_RE = ... (?:(?:private|protected)\s+)?theorem\s+(...)`), used at 128-131, compared at 189-206.
  Mechanism — Lean 4 accepts `lemma` as a synonym for `theorem`, and attributes may precede the keyword (`@[simp] theorem foo ...`). Neither matches the regex (the `@[...]` prefix breaks the `(?:^|\n)[ \t]*` anchor; `lemma` is not a keyword the regex knows). Escape path: (a) rename a claimed result to `lemma T_A11_...`, and (b) delete its single `#print axioms` line from VerifyAxioms.lean. Then `declared_set` no longer contains it and `printed_set` no longer contains it, so `missing` and `extra` are both empty (195-206), `verified_set == declared_set` still holds (275-279), and the build passes while that result is never `[]`-checked. If the demoted declaration used `propext`/`Quot.sound`/`Classical.choice`, nothing else in this gate would notice (`sorry` would still be caught, but only incidentally, via Lean's `declaration uses 'sorry'` warning at 238-242).
  Impact — the central §1 claim ("enforces 100% declaration-to-`#print axioms` coverage", CLAIMS_SUMMARY.md:9) is parser-dependent, and the shipped control set cannot detect this mutation: R5_AX_02 (357-376) removes a `#print` line for a *theorem*-form declaration, which is precisely the case the regex already handles. The 200 declarations actually submitted are all covered (I verified 96+104=200 against the manifest line-for-line), so nothing false is currently certified — the defect is that the certification mechanism is escapable.
  Minimal fix — match all declaration forms:
      THEOREM_DECL_RE = re.compile(r"(?:^|\n)[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|unsafe)[ \t]+)*(?:theorem|lemma)[ \t]+([^\s:{(]+)")
  and, more robustly, stop regex-mining the source: emit the declaration list from Lean itself (a tiny `lake env lean --run` module walking `Lean.Environment.constants` for `ConstantInfo.thmInfo`) and diff that set against the manifest. Add a third control `R5_AX_03_LEMMA_FORM_DEMOTION` that performs exactly the rename+drop mutation above and requires `ERR_MISSING_PRINT_AXIOMS`.

P2-1  Stale negative-control count in the verifier's own docstring.
  file:line — verify_packed24_ternary.py:22-24 ("Eight domain-valid `R5` negative controls (`R5_01..R5_08`)") versus nine executed controls at 1170, 1186, 1199, 1202-1206, 1224, 1227-1231, 1234-1238, 1241-1252, 1272-1276. The enumerated description also omits R5_09.
  Impact — prose only; a reader sizing the control suite from the docstring undercounts by one and misses the conservation control that closes item 1.
  Fix — say "Nine … (R5_01..R5_09)" and add the conservation/teleport bullet.

P2-2  Eleven allocations leaked on benchmark clock-failure returns.
  file:line — packed24_lut.c:1547, 1552, 1555, 1560, 1563, 1568, 1571, 1576, 1579, 1584 (`if (monotonic_ns_checked(&t0) != 0) { return fail_closed("ERR_CLOCK", ...); }`), with the 11 live allocations from 1469-1484.
  Mechanism — all five timed sections return directly without the frees at 1600-1601.
  Impact — 11 leaked buffers (~172 MiB of `weights` in the DRAM regime) only when `clock_gettime` fails; process exits immediately, so no correctness effect.
  Fix — route through the existing `goto cleanup`/single-exit path, or free before each `return`.

P2-3  Cross-row `-3` can mask a `-1` in the four-row scalar tile tail scan, contradicting the stated precedence.
  file:line — packed24_lut.c:769-777 (packed24 scalar) and 638-645 (2-bit scalar): the scan is `for k: if code>=243 return -1; for s: if pad!=0 return -3;` per row in sequence, so a bad tail pad in row 0 returns `-3` before row 1's sentinel is ever inspected. The claim is at CLAIMS_SUMMARY.md:24 and the kernel headers packed24_lut.c:424, 821 ("`-1` is never masked by `-3`").
  Impact — diagnostic-only: both are fail-closed non-zero returns and `y_out` is documented indeterminate on `rc != 0` (11, 425, 822). But a caller that distinguishes "corrupt stream" (`-1`) from "repairable padding" (`-3`) can misclassify a genuinely corrupt multi-row tile. The per-row invariant is true within a row and in the AVX2 kernels (one row at a time, 931-934), just not across a 4-row group.
  Fix — hoist the sentinel test: scan all four `cs[k]` for `>= 243` first, then scan all four for pad; or state the invariant as "per row, and per single-row call".

P2-4  `--dump-golden` bypasses the AST purity gate.
  file:line — verify_packed24_ternary.py:1292-1295 returns before `verify_self_ast_purity` at 1297.
  Impact — the dump path is the path a cross-language harness would invoke, and it is the one path where the "zero floats / zero `/` / zero `**`" self-attestation is not produced. No security effect (the `--dump-golden` output carries no PASS payload), but it weakens the by-construction claim.
  Fix — run `verify_self_ast_purity` first, unconditionally.

P2-5  Format-spec float check only inspects f-string `FormattedValue`s.
  file:line — verify_packed24_ternary.py:526-531. `"{:e}".format(x)`, `"%e" % x`, and `format(x, ".3f")` are all un-banned (`format` is not in `banned_calls` at 501).
  Impact — a future edit could introduce float formatting without tripping the gate. Nothing in the current file exploits it (`fmt_q` at 104-106 uses a spec-free f-string).
  Fix — ban `format`, `str.format`, and `ast.BinOp(Mod)` on string left operands, or additionally scan all `ast.Constant` strings for `%[eEfFgG]` and `{:[^}]*[eEfFgG%]}`.

P2-6  The C↔Python golden parity has no automated comparison; equality is by construction plus a manual diff.
  file:line — verify_packed24_ternary.py:1120-1127 (canonical bytes + own SHA), packed24_lut.c:1359-1424 (hand-streamed canonical bytes + own SHA), 1429-1437 (dump). Neither program reads the other's output, and the Python AST allowlist at 490-500 forbids `subprocess`, so it structurally cannot.
  Impact — CLAIMS_SUMMARY.md:25's "bit-for-bit" is a claim about two independently produced strings. I verified the streams match byte-for-byte by hand (same sorted-key order `case_idx,cols,packed24_hex,packed24_row_bytes,rows,y_i32`; same `{"cases":[` / `],"schema":…,"sentinel_rc_243_255":[` / `]}` framing; same `,`-only separators; same SplitMix64 seeding `0x5041434B45443234 ^ (idx+1)*0x9E3779B97F4A7C15`; same `x[0]=-128, x[1]=127` then `raw-128` with one `next_u64` consumed per column; same row-major `pack5` with `POW3_5=(1,3,9,27,81)`; `y_i32=[]` for `(0,5)`, `[0,0,0,0,0]` for `(5,0)`; 13× `-1`). A green stage still rests on a human diff, and on the hand-rolled SHA-256 at 85-177 being correct (structure is standard FIPS-180-4; no rotate-by-zero, length block big-endian, hex big-endian — but it is unexecuted here).
  Fix — ship a 20-line harness (`python3 verify_packed24_ternary.py --dump-golden > py.json; ./packed24_lut --dump-golden > c.json; diff`) as part of the stage, or have the C side print only the canonical compact document and let the driver compare with `hashlib`.

P2-7  Headline numbers in CLAIMS_SUMMARY §2 are not asserted by the code, and §1's "96 theorems" is mostly arithmetic boilerplate.
  file:line — CLAIMS_SUMMARY.md:20 states `48` reachable states, `98` walks, `7` conserving pushes, `1` drain push; verify_packed24_ternary.py only asserts `len(visited) >= 20` (987), `conserving_push_transitions >= 1` (988), `consuming_push_transitions >= 1` (989), and the exact `[8,9]` potential range (990-994). Separately, of the 96 `Packed24Ternary` theorems, 31 (lines 20-159) are generic `Nat`/`leBool` lemmas and ~20 more are `Int`/`div` plumbing, so the substantive Family-A results are ~12.
  Impact — the specific counts are unreproducible from the code's own gates, and "96/104 theorems" reads as 200 substantive results. The mathematically load-bearing claims (potential monotone, deficit unreachable, Φ range) are tightly gated; the counts are not.
  Fix — assert the exact integers (`== 48`, `== 98`, …) so the summary cannot drift; in the summary, split "helper lemmas" from "headline theorems (T_A1..T_A12 / T_B1..T_B7 + T_B4b)".

P2-8  Bedrock model admits ill-formed source states; the 10-box target is also excluded by plain box-count conservation.
  file:line — FlowCutConservation.lean:1389-1407 (`BedrockStep.walk` constrains `hasBox p'` but never `hasBox s.player`; `push` never requires the player cell to be box-free); 1794-1798 + 1861-1863 (the unreachability target has 10 boxes while `roomIII14Init` has 9, so `bedrockStep_conserves_totalBoxes` alone already refutes it).
  Impact — none on soundness: the invariants (`bedrockTotalBoxes`, `bedrockPhi`, zone partition) are true for those states too, and reachability is only claimed from a well-formed `roomIII14Init`. But "genuine 2D Sokoban legal transition relation" (docstring 1388) is slightly loose, and a 9-box illegal placement would be a strictly stronger demonstration of the collar/pocket invariant than a 10-box board (the invariant is still genuinely exercised via the collar bound at 1815, and the pocket lemma at 1475-1518).
  Fix — add `(hempty_src : s.hasBox s.player = false)` to both constructors (or a `WellFormed` predicate), and add a 9-box target such as `{0,1,2,3,4,5,8,9,17}` (kIn+collar = 9 but Φ = 9 with the drain already used — or better, one that requires the pocket lemma to exclude).

P2-9  `T_A12` stops at the quotient bounds; the radix-9 remainder reconstruction the AVX2 kernel actually uses is only implicit.
  file:line — Packed24Ternary.lean:1360-1436 states exactly `floor(b*M/2^16) ∈ {b/3, b/9, b/27, b/81}` (and it does so correctly: `D·M = 65536+E` with `E = 2,2,20,74`, error bounds `43852, 58308, 63288, 64948 < 65536` are tight and right). The reconstruction identities the kernel needs — `rem01 = b − 9·(b/9) ∈ [0,8]` and `rem23 = (b/9) − 9·(b/81) ∈ [0,8]` used as `vpshufb` indices (packed24_lut.c:899-905) — appear only as intermediates `hb2`/`hb3` and `hr01_le`/`hr012_le` (1384-1399, 1408-1410), never as a stated `rem01`/`rem23` theorem.
  Impact — the "exact C11/AVX2 bridge" (CLAIMS_SUMMARY.md:13) covers the multiplier half formally and the pshufb half only by inspection plus C's runtime self-test (1044-1062). Nothing is wrong; the spec surface is narrower than the prose suggests.
  Fix — add two small corollaries: `rem01 b = b - 9*div3(div3 b) ∧ rem01 b < 9` and `rem23 b = div3 b - 9*div3(div3(div3 b)) ∧ rem23 b < 9`, and fold them into `T_A12`.

---

4. VERIFIED INVARIANTS (audited, confirmed sound)

Config / purity
- Zero external packages: lake-manifest.json:3 `"packages": []`; lakefile.toml has no `[[require]]`; both modules have no `import` at all (only VerifyAxioms.lean:1-2 imports the two local modules) — grep over `lean4/*.lean` for `(sorry|admit|unsafe|opaque|native_decide|omega|simp|decide|Classical|propext|Quot.sound|axiom|constant|partial|set_option|elab|syntax|run_cmd|macro|attribute|noncomputable|lemma|#eval|#reduce)` matches only the docstring disclaimers at Packed24Ternary.lean:10-12 and FlowCutConservation.lean:22-24. `dsimp`/`rw`/`change`/`nomatch` are used (e.g. 452, 460) — definitional, axiom-free, and not `simp`.
- Theorem/manifest coverage: 96 (`Packed24Ternary`) + 104 (`FlowCutConservation`) = 200 declarations; VerifyAxioms.lean:5-100 and 103-206 = 200 `#print axioms` lines, same order, no duplicates, no extras, no omissions. `243+13=256` etc. all consistent.
- Axiom gate semantics are strong for covered declarations: any `depends on axioms:` line is rejected outright (verify_lean_axioms.py:267-268), so `propext`/`Quot.sound`/`Classical.choice`/`sorryAx`/`Lean.ofReduceBool` cannot pass; coverage is re-checked against Lean's actual stdout (275-279), not just the manifest; VerifyAxioms.lean cannot contain anything but imports and `#print axioms` lines (152-157) and imports are allowlisted to the two local modules (149, 160).

Family A (Packed24Ternary)
- `pack5`/`unpack5` bijection is genuine: `T_A1` (449-465) left inverse, `T_A2` (469-500) right inverse via the base-3 Horner decomposition, `T_A3` (504-516) injective+surjective derived from them — not assumed.
- Sentinel fail-closed is a real dichotomy, not a one-sided test: `T_A4` gives `<243 ∧ decode=some`, `T_A5` (580-589) gives `none ∧ ¬∃` for every `b.toNat ≥ 243`, `T_A6` (594-607) the converse direction. `T_A7`'s `allSentinelRejected` (613-618) validates both the `none` and the `≥243` halves.
- `T_A10` (715-771) is a real universal statement for all `n`: the `div5(n+4) ≤ div4(n+3)` step closes by contradiction from the ratio bound (754-770), not by a finite check; `5*pb(n) − n ≤ 4` follows from `nat_add_sub_of_le`, not from enumeration.
- `T_A11` (1283-1324) is non-vacuous: the LUT is a concrete 243-element `List` built by `buildTableAux` (828-849), the lookup is `listGetD` with an index proof bound (`b.isLt`), and the equality is against an independently defined `naiveDot5`, not against itself. The tail-padded `packList5`/`lut243DotPacked` equality (1088-1150) covers `N % 5 ≠ 0` and is proven by exhaustive list-shape case analysis including the length-mismatch `Nat.noConfusion` branches. The `int16` bound is `5·|x| ≤ 5·128 = 640 ≤ 32767` (1224-1250) and the `int32` bound `N·128 ≤ 16777215·128 = 2147483520 < 2^31` (1317-1324) — both tight, both matching the C guard `PACKED24_MAX_SAFE_COLS` (packed24_lut.c:45-46, 404).
- `T_A12` (1360-1436) genuinely models `(uint16)b * M >> 16` with the full 32-bit product, no 16-bit wrap (`b*M` in `Nat`, upper bound `< 65536·(q+1)`) and no rounding assumption. Hand-checked: `E=2` for 21846/7282, `20` for 2428, `74` for 810; error terms `43852/58308/63288/64948` are all `< 65536` with the exact complementary slack `+21684/+7228/+2248/+588 = 65536`, so `nat_lt_of_add_succ_eq … rfl` is arithmetically justified, and the `d0..d4` reconstruction in C (packed24_lut.c:1052-1056) is the same `hb1..hb4` partition. All 243 codes covered because `b : Fin 243`.

Family B (FlowCutConservation)
- `T_B1` (608-620): `flow_balance_across_cut` (512-587) is a genuine cleared-subtraction identity derived from vertex conservation, not from the conclusion; weak duality then follows via `nat_sub_le_of_le_add`. `netFlowVal`'s truncation is explicitly documented (400-404).
- `T_B2` (1113-1140) and `T_B6` (1985-2092) rest on a real constructive reachability fixed point: `iterSet`/`stepSet` (846-854), the rank/count argument `iterSet_closed_of_fuel` (964-1025) with fuel `n ∸ countSet`, the soundness/completeness pair `reachFrom_iff_adjPath` (1082-1101), and `residualClosed_of_tight_cut` (751-811) as the converse. `T_B6`'s extremality (2044-2082) is derived from tightness of every minimum cut, and the uniqueness clause (1995-1997, 2085-2092) is correct (S' ⊇ every min cut ⇔ S' ⊇ S_pq, plus extremality gives ⊆, hence equality).
- `T_B4` part 2 (1218-1226, 1250-1300) is arithmetically sound in both branches: self-loop uses `K ≤ m v + (K∸m v) ≤ (m u + c) + (K∸m v)` then `nat_sub_le_of_le_add`; quotient-changing uses monotonicity of `K ∸ ·`. Telescoping is by induction on `WeightedPath`, and the `K ≤ m g` hypothesis turns `K ∸ m g` into 0.
- `T_B5` (1917-1963): `cutEdge_submodular_bool` is a complete 16-case case split (1878-1903), not a citation; lattice closure is derived from submodularity + minimality in both directions (1950-1961).
- `T_B7` (2119-2139): the obstruction is a real four-placement case split with `w ≤ M` doing the work; `orig = 0`, `min = w`, and the `(true,false)` corner yielding exactly `10` at `w=10, M=1000`. Python's independent `shared_pred_cut_cost`/`directed_cut_capacity` (703-728) reproduces `0` and `10` from a literal arc list (928-946).

Concrete Sokoban (Lean ↔ Python)
- `roomIII14Geom` fields are *proven*, not assumed: `step_in_bounds`/`step_ne`/`step_symm`/`exterior_pocket_irreversible` (1695-1768) all close by kernel-evaluated reflection over the 20 cells × 4 directions (`of_checkAllNat … 20 rfl`, `checkPocketAt` 1655-1670), which is axiom-free and non-circular. `roomIII14_step_none_of_ge20` (1607-1635) pins the out-of-range behaviour.
- Geometry/zones match Python cell-for-cell: walls {15,16,18,19} (Lean 1563-1564 / Python verify_packed24_ternary.py:738), zones 7→inc0, 8→blk0, 9→inc1, 10→blk1, 11→inc2, 12→blk2, 15-19→exterior (Lean 1566-1573 / Python 739-760), init boxes {0,1,2,3,5,8,9,10,12} and player 7 (Lean 1783-1787 / Python 762-765), deficit set identical.
- The pocket lemma is not vacuous where it matters: it is invoked in exactly the case it must exclude — box moving from `exterior` into `collar` (FlowCutConservation.lean:1513-1518) — and the `stepCell b d.opp = none` branch is unreachable once `step_symm` supplies a predecessor, so the implication is never discharged by a missing `p`. This is what makes `bedrockStep_phi_nonincreasing` (1475-1518) real rather than circular.
- The Python BFS is an independent implementation, not a transliteration of the proof: legal-move generator (810-832) enforces wall/occupancy/box-push geometry, `verify_bedrock_transition_conservation` (835-858) raises on count change or potential increase, and the exact `[8,9]` potential range plus "deficit board never visited" (990-999) are genuinely falsifiable. `R5_09` (1254-1276) separately proves the teleport case is caught with constant box count — i.e. the potential, not just box counting, is doing work there.

C11 kernel (soundness/UB)
- No signed overflow anywhere on a reachable path: every `acc` is `int32_t` and every kernel guards `cols > 16777215` before touching memory (404, 434, 572, 698, 831), with `|x| ≤ 128` (int8_t) giving `≤ 2147483520`; `tile_lut` is `int16_t` with worst-case entries `5·128 = 640` (691-703) and `4·128 = 512` (565-577), far inside 32767.
- `-128` is handled exactly: `x_abs[c] = (uint8_t)(v<0 ? -v : v)` gives 128 (443-450, 841-848), and `maddubs(|x|, sign(t,x))` reproduces `t·x` for `x = −128` with pair sums `≤ 256`, so **no `vpmaddubsw` saturation can occur** for any int8 input or trit value (including the out-of-range `t=2` produced while scanning a reserved digit, whose product still peaks at 512).
- Radix-9 decode is exact for all `b < 243`: `mulhi(b,7282)=b/9` and `mulhi(b,810)=b/81` on the full 32-bit product; `packus_epi16` reassembles natural byte order because `unpacklo` holds the first 8 bytes of each 128-bit lane; `rem01 ∈ [0,8]`, `rem23 ∈ [0,8]` so `pshufb` never zeroes a lane; `t4 = q4−1 ∈ {−1,0,1}`.
- No OOB reads/writes on any tail: `pack_matrix_*` writes exactly `rows × stride` with the caller allocating the identical formula (239-242, 267-269, 301-305, 356-360); the kernels' `limit`/`full_limit`/`has_partial_tail` split (605-606, 737-738, 972-973) covers `N%5∈{1,2,3,4}`, `N%128≠0`, `N%160≠0`; `1x1`, `rows=0`, `cols=0` are all handled (y_out zeroed at 579-581/705-707, loops skipped, `malloc(max(1))` at 443/841/1303-1313).
- Sentinel/tail classification is fail-closed in all five kernels, with `-1` (byte ≥ 243, or 2-bit digit 3) taking precedence over `-3` (nonzero tail pad) *within a row*, including the AVX2 whole-row mask check before the tail (877+931 vs 962-985) and the explicit precedence R5 at 1222-1229.
- Benchmark fairness holds: identical 4-row L1 tiling, identical 16 KiB tile LUT for the 2-bit and Packed24 scalar kernels (577, 703), matched AVX2 `maddubs` for both, same `malloc`+`x_abs` cost on both sides, same `sink ^= y[...]` consumption, and the exact-4:5 gate only fires on `cols % 640 == 0` where it is true (5·1024 = 4·1280; 5·2202 ≠ 4·2752 for 11008 — hence the honest −19.985%).
- Claimed footprint/ratio figures check out arithmetically: DRAM 25.62/32.00 MiB (4096), 40.00/50.00 (6400); L3 all < 24 MiB; -19.922% (4096) and -19.985% (11008); GEMV suite 351 rows / 21,647 MACs matches the shape cycle exactly.

Python verifier
- Exact-arithmetic discipline holds: no `ast.Div`, `ast.Pow`, float/complex literals, bare `assert`, or `float/complex/pow/eval/exec/compile/__import__` calls anywhere (AST gate 503-531); division is always `Fraction`-mediated (`frac_div` 97-101) and every integer is checked with `type(x) is int` (79-85, 88-94) so `bool` and `float` cannot sneak through.
- Randomness is fully deterministic: SplitMix64 with 15 fixed 64-bit seeds (46-62, 109-126), no `random` import, no hash-order dependence in any assertion (all comparisons are on lists/sets of exact values or on sorted JSON).
- Negative controls are real and mutually distinct: R5_01 both LUT paths × 13 bytes, R5_02 a genuine `+1` LUT perturbation at a verified code 227, R5_03 a `1e-6` rational scale drift, R5_04..R5_08 the pack/RNG/scale/byte/cut gates, R5_09 both box-creation and constant-count teleport. Each expects its exact error code (1135-1146), so a wrong-code failure cannot pass.
- The cut suite is independent and non-tautological: Edmonds–Karp max-flow (376-448), capacity recomputed from `cap` inside `certify_st_cut_independent` (451-479), all 2^6 = 64 cuts enumerated with `mf ≤ cut_c` and the three PQ extremality inclusions (890-909).
- `bedrock_collar_and_phi` / `verify_bedrock_transition_conservation` derive Φ from the zone map and raise on any breach, so item 1's fix is enforced at run time rather than asserted in prose.

session_id: local-1b5130b075aaaf552b0dab2243c9584f355b856efc10c23f5fe0389d463256cd
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 10 files read in full. Here is the audit.

```
VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=2
```

## 1. Files Read (100% coverage)

| # | File | Lines read |
|---|------|-----------|
| 1 | `lean4/lean-toolchain` | 1/1 |
| 2 | `lean4/lakefile.toml` | 1–12 |
| 3 | `lean4/lake-manifest.json` | 1–6 |
| 4 | `lean4/VerifyAxioms.lean` | 1–206 |
| 5 | `lean4/Packed24Ternary.lean` | 1–1438 |
| 6 | `lean4/FlowCutConservation.lean` | 1–1515 + 1515–2141 (full 2141) |
| 7 | `verify_packed24_ternary.py` | 1–1326 |
| 8 | `verify_lean_axioms.py` | 1–439 |
| 9 | `packed24_lut.c` | 1–1434 + 1434–1711 (full 1711) |
| 10 | `CLAIMS_SUMMARY.md` | 1–35 |

## 2. R1 Closure Checklist (CLAIMS_SUMMARY.md Section 4)

1. **1D-loop → concrete Sokoban BFS + R5_09** — CLOSED. `verify_packed24_ternary.py:565-660` implements real 4-dir walk/push generation on the 4x5 grid; BFS gates at `verify_packed24_ternary.py:762-786` (`visited >= 20`, conserving/consuming pushes `>= 1`, `phi` range exactly `[8,9]`, deficit-10 unreachable) are genuinely falsifiable; `R5_09` at `verify_packed24_ternary.py:1232-1251` catches both box creation and exterior→collar teleport.
2. **Benchmark asymmetry + missing 2-bit LUT baseline** — CLOSED. `packed24_lut.c:1647-1656` uses 4096/5120/6400/11008 with programmatic `5*p24 == 4*twobit` gate on 640-aligned widths (`packed24_lut.c:1537-1545`); matched `gemv_twobit_lut_tiled_i8` exists (`packed24_lut.c:446-580`); honest single-core framing in `CLAIMS_SUMMARY.md:29-30`.
3. **T_A11 concrete LUT/tail/bounds + T_A12 bridge** — CLOSED. `Packed24Ternary.lean:835-1000` (`weightDecodeLut243`, `actDotLut243`, `packList5`, `lut243DotPacked`, 640/2147483520 bounds) and `T_A12` at `Packed24Ternary.lean:1390-1436`.
4. **BedrockConserved undefined → concrete grid** — CLOSED. `FlowCutConservation.lean:1140-1400` (`BedrockGeometry`, `BedrockStep`, `roomIII14Geom`, `T_B4b`).
5. **propext RC=0 → fail-closed gate + 2 controls** — CLOSED. `verify_lean_axioms.py:258-262` (any `depends on axioms:` → `ERR_NONEMPTY_AXIOMS`), controls at `verify_lean_axioms.py:352-412`.
6. **Unasserted counters + no C↔Py parity** — CLOSED. Asserted counters `verify_packed24_ternary.py:733-745`; 7-shape/13-sentinel golden payload `verify_packed24_ternary.py:868-955` mirrored by C `run_golden_parity` (`packed24_lut.c:1150-1445`).
7. **Non-blocking fixes** — CLOSED. Code-227 comment (`verify_packed24_ternary.py:1179`), AST import/attr/format-spec bans (`verify_packed24_ternary.py:460-510`), `aligned_p24_bytes > 0` (`verify_packed24_ternary.py:715-720`), per-row `v_row_bad` precedence (`packed24_lut.c:498-502`, `packed24_lut.c:843-847`), `PACKED24_MAX_SAFE_COLS` guards in all 5 kernels, binary MiB + `monotonic_ns_checked` + `iters > 0` (`packed24_lut.c:1462-1470`, `1618-1640`).

## 3. Findings by Severity

**P0: none.** No vacuous/contradictory hypotheses found in R2 theorems; `T_A12` genuinely proves `floor((b*M)/65536) = b/3, b/9, b/27, b/81` for all 243 codes with correct `D*M = 65536+E` identities (3·21846=65538, 9·7282=65538, 27·2428=65556, 81·810=65610) and error bounds `< 65536`, matching C's uint32 `(b*M)>>16` and AVX2 `_mm256_mulhi_epu16` (exact high-16 of 16×16, no wrap); `rem01 = b − 9·(b/9)`, `rem23 = (b/9) − 9·(b/81)` reconstruction is covered by exact `div3` quotients. `T_B4b` is a genuine instantiation of `T_B4` part 1 with `Phi = bedrockPhi`, non-increase proven via `exterior_pocket_irreversible` (`FlowCutConservation.lean:1508-1517`), not smuggled. No C UB found: int16 tile LUT max 5·128=640, maddubs lanes ≤256, int16 adds ≤768, int32 accumulator ≤ 16777215·128 = 2147483520 < 2³¹, `-128` handled via `v<0 ? -v : v`, sentinel `-1` checked before tail `-3` in every kernel, `rows=0`/`cols=0` safe, all R5 error paths free buffers.

**P1: none.**

**P2:**
- `verify_lean_axioms.py:57` — `THEOREM_DECL_RE` matches only `theorem`, not `lemma`/`instance`/`example`; a proof-term hidden in a `lemma` would evade the 100%-coverage set and `#print axioms` gate (build-warning and leanchecker still run, so not exploitable for `sorry`, but `propext` in a `lemma` would pass silently). Fix: extend regex to `(theorem|lemma|instance)` or assert absence of those keywords.
- `packed24_lut.c:1618-1640` — the six `ERR_CLOCK` early returns in `run_benchmark` do not `free` the 11 heap buffers (all other error paths do). Impact nil (fail-closed path in an immediately-exiting CLI), but it is a real leak-on-error-return asymmetry. Fix: single `goto fail` cleanup.
- `verify_lean_axioms.py:76-136` — `strip_lean_comments` handles strings and nested block comments but not Lean char literals (e.g. a `'--'`-like literal); theoretical parser hardening only.

## 4. Verified Invariants

- Zero external packages: `lake-manifest.json:3` `"packages": []`; `lakefile.toml` has no `require` (`lean4/lakefile.toml:1-12`); toolchain pinned `lean4/lean-toolchain:1`.
- No forbidden constructs in either `.lean` file: no `import Lean*`, `sorry`, `admit`, `unsafe`, `opaque`, `axiom`, `native_decide`, `simp`, `decide`, `omega`, `set_option`, `Classical.choice`, `propext`, `Quot.sound` (full reads of `Packed24Ternary.lean:1-1438`, `FlowCutConservation.lean:1-2141`); only kernel-checked tactics (`rw`, `cases`, `induction`, `dsimp`, `exact`, ...).
- Theorem counts: 96 (`Packed24Ternary`) + 104 (`FlowCutConservation`) = 200, exactly matching the 200 `#print axioms` lines in `VerifyAxioms.lean:5-206`, zero skips/duplicates enforced by `verify_lean_axioms.py:180-200`.
- Axiom gate fail-closed: `verify_lean_axioms.py:258-262` (any `depends on axioms:` → error), 100% declared↔printed↔verified set equality (`:202-229`), plus `R5_AX_01`/`R5_AX_02` negative controls (`:352-412`).
- T_A11 bounds: `|LUT entry| ≤ 640`, `|row dot| ≤ N·128 ≤ 2147483520` for `N ≤ 16777215` (`Packed24Ternary.lean:1355-1382`), matching `PACKED24_MAX_SAFE_COLS = 16777215` guard in all 5 C kernels.
- Sentinel semantics: 13 bytes 243..255 → `-1` before any tail `-3` check, in 4-row and 1-row tiles, scalar and AVX2 (`packed24_lut.c:498-502, 843-847, 604-640, 960-1010`); 2-bit digit `3` → `-1`, nonzero tail-pad → `-3`.
- Python purity: AST gate bans floats/`Div`/`Pow`/bare `assert`/banned calls (`verify_packed24_ternary.py:460-510`); all 15 SplitMix64 seeds fixed (`verify_packed24_ternary.py:55-70`); `//`/`%` only.
- Sokoban Python↔Lean consistency: `ROOM_III14_WALLS={15,16,18,19}` and zones (`verify_packed24_ternary.py:530-560`) match `roomIII14IsWall`/`roomIII14Zone` (`FlowCutConservation.lean:1573-1585`); move legality matches `BedrockStep` walk/push hypotheses.
- C↔Py golden parity: identical seed derivation, RNG call order, x[0]=-128/x[1]=127, compact sorted-key JSON fed to SHA-256 on both sides (`packed24_lut.c:1150-1420` vs `verify_packed24_ternary.py:868-955`).
- Static cross-check of CLAIMS_SUMMARY arithmetic: GEMV rows 351 and MACs 21,647 recompute exactly from shapes/seeds; file line counts and theorem counts all match.
~~~~
