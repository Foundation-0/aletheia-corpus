# AUDIT-190R2-GLM53 — Cross-family adversarial verification of `track-s90-heritage-exact-operators-lean4/`

Method note: all PoCs ran in `/tmp/audit_s90` (since deleted; repo read-only, no file created/edited under `[REDACTED_SECRET:unix_home_path]/Projects/expedition`). Live Lean 4.36.0 (commit 611c117) used for kernel checks. Six audits steps executed in full: complete read of `HeritageExactOperators.lean` (749 lines), `verify_s90_heritage_operators.py` (1102), `test_s90_heritage_operators_r5.py` (1067), `REPORT.md` (242), plus oracle spot reads; live compile; scanner escape matrix; fake-binary env attack; three re-signed forging probes; statement brute-force; R5 suite run.

---

## 1. Lean theorem-by-theorem soundness / triviality / REPORT overclaims

**Live kernel control (independent rerun):** `lean --stdin < HeritageExactOperators.lean` → rc=0, **0 bytes stderr**, 20 axiom lines: `18 × [propext, Quot.sound]`, `2 × []` (`kashi_cancellation_bit_loss_wall` L253, `thabit_n3_primality_obstruction` L685) — exactly matching REPORT §8's axiom footprint. No `sorryAx`, no `Classical.choice`, no `Lean.ofReduceBool`. Statement brute-force over all 19 universal theorems: **zero counterexamples**. The proofs are kernel-sound; the issue is what they actually assert vs. what REPORT says they certify.

| Thm (Lean line) | Sound? | Content class | REPORT §8 row overclaims? |
|---|---|---|---|
| 1 `tusi_planar_curl_annihilation` L45 | Yes | **Trivial** `a+a=2a ∧ x+(−x)=0` | Yes — "curl vanishes" is just two ring identities; no geometry/trig formalized |
| 2 `tusi_matrix_curl_annihilation` L55 | Yes | **Tautological**; conjuncts 2–3 `(−b+b=0) ∧ (b+−b=0)` are literally the same fact; no matrices | Yes — "kills off-diag curl" |
| 3 `tusi_spherical_hippopede_obstruction` L63 | Yes | Genuine cleared positivity (pos·pos·pos²·pos) | No |
| 4 `tusi_spherical_rotation_norm_preserved` L76 | Yes | Genuine nontrivial integer identity; core Theorem | No |
| 5 `kashi_cubic_banach_contraction` L137 | Yes | Genuine | No |
| 6 `kashi_sin1_contraction_factor_625` L181 | Yes | Genuine; clears exactly to `y²+xy+x²≤3M²`; consistent with L=1/625 scaling | No |
| 7 `kashi_rationalized_chord_identity` L237 | Yes | Genuine (near-trivial difference-of-squares) | No |
| 8 `kashi_cancellation_bit_loss_wall` L253 | Yes | **Tautological**: conjunct 1 is hypothesis `hwall` verbatim; conjuncts 2–3 are `53<54`, `64≤64` by `decide`; the 2k+2 mantissa-loss analysis itself is **not** in Lean | Yes — presents a float64/S47 "wall" theorem that is contentless arithmetic |
| 9 `khayyam_klein_acute_angle_defect` L265 | Yes | Genuine | No |
| 10 `khayyam_cubic_discriminant_cusp` L284 | Yes | Genuine; both identities brute-verified | No |
| 11 `khayyam_cubic_no_rational_root_obstruction` L346 | Yes | Genuine mod-2 obstruction (odd in all 3 coprime residues, verified over ranges) | No (cubic ⇒ irreducible step fair) |
| 12 `s33_leonardo_cubic_no_rational_root` L368 | Yes | Genuine mod-2/8 obstruction (odd / ≡4 mod 8, verified ±8) | No |
| 13 `haytham_reflection_hyperbola_quartic_exact` L412 | Yes | Genuine polynomial identity; verified numerically + kernel | No |
| 14 `haytham_ferrari_resolvent_irred_mod3` L492 | Yes | Genuine (residues 1,1,1 mod 3, verified ±30) | Partial — Lean proves only "no root mod 3"; the resolvent↔quartic linkage, Galois containment, and constructibility are **commentary only** |
| 15 `farisi_rainbow_caustic_order_strict` L556 | Yes | First two conjuncts genuine; third is the trivial `315=315` carrying the 35/216 semantic; `np=4, nq=3` instantiation **not pinned** in Lean | Partial — "35/216" row lives in oracle only |
| 16 `biruni_geodesy_dip_pole_amplification` L585 | Yes | Genuine; I verified algebraically the Lean form is **exactly** equivalent to `amp = rel_err·t₂/(t₂−t₁) > 2` | No |
| 17 `thabit_amicable_universal_identity` L636 | Yes | Genuine polynomial identity (holds ∀ Int k) — but **no σ appears**; the prime-dependent `σ(A)=σ(B)=A+B` is not proven | **Yes** — REPORT row states "sigma(A) = sigma(B) = A+B" |
| 18 `thabit_n3_primality_obstruction` L685 | Yes | Ground `decide` arithmetic: 287=7·41; 5040−4320=720; three `A+B` identities — σ-multiplicativity and "amicable" status not proven (5040 given as `15·8·42`, never shown to be σ(2296)) | Yes — "n=2,4,7 amicable pairs" certified only as sum identities |
| 19 `khazini_hydrostatic_alloy_inverse_exact` L697 | Yes | First two conjuncts are trivial linear rearrangements; third is trivial positivity `(s1−s2)·dU>0` | Yes — "density-gap amplification"/condition-number blow-up is oracle-only |
| 20 `nafis_septal_wall_rerouting_firewall` L717 | Yes | **Tautological**: conjunct 1 is `0+x=x`; conjunct 2 is positivity of a product | Yes — "100% pulmonary transit / firewall" carries no conductance semantics |

Bottom line §1: **8 of 20 REPORT rows overstate what Lean proves** (Thms 1, 2, 8, 17, 18, 19, 20 clearly; 14, 15 partially). The engine "elavation to kernel proofs" (REPORT §1.1) is fair only for the cleared-integer cores (Thms 3–7, 9–13, 16); the headline historical/optical/hydrodynamic semantics live in the Python oracle, not in Lean.

## 2. R11 escape matrix (static gate `verify_*.py` L40-62, `static_gate_lean4_source` L371-380)

| R11 escape (mandated list) | Result |
|---|---|
| `dbg_trace` | caught |
| `dbgTrace`, `dbgTraceVal`, `dbgTraceValId`, `dbgTraceIfShared`, `dbgSleep`, `dbgStackTrace` | **BYPASS ×6** — regex bans only lowercase `dbg_trace` |
| `@[export]` | caught (`export`) |
| `@[init]`, `@[builtin_init]` | **BYPASS ×2** — only `initialize`/`builtin_initialize` banned |
| `warn.sorry` | caught (bare `sorry` token) |
| `debug.terminalTacticsAsSorry` | caught |
| `decide +revert +native`, `-revert +native`, `+native` across newlines | caught |
| multiline decide: `config :=\n{native := true}` and `{native\n:= true}` | caught |
| `config := { native }`, `native := (false:Bool)`, `native := false ‖ true`, `{native := false, quote := false}` (conservative FP) | caught |
| `#guard_msgs` (incl. `# guard_msgs`) | caught |
| `opaque`, `partial`, `_root_.sorryAx`, `Lean.ofReduceBool`, `#exit`, `mkSorry`, `«…»`, `sorry`-in-comment correctly stripped | caught |
| extra: `unsafeCast` token | BYPASS as a token — exploitability nil (kernel rejects; needs `unsafe`/`implemented_by`/`@[extern]`, all caught) |

The six `dbg*` bypasses and `@[init]`/`@[builtin_init]` were **compile-verified as real Lean 4.36.0 constructs** (esc.lean PoC compiled rc=0). Critically, none of them is a kernel-soundness escape (they cannot fabricate a proof); the genuine soundness vectors (`sorry/sorryAx/native_decide/ofReduceBool/skipKernelTC/implemented_by/extern`) are all caught, and the pinned source SHA + live axiom-allowlist gate back-stops them. But REPORT L221's "**rejects all trust-escape vectors with 0 bypasses**" is **false** against the mandated R11 menu: ≥9 uncovered tokens spanning ≥4 uncovered classes. R5 test vectors (L859-917) cover `dbg_trace` inside a sorry-string but **not** the camelCase family, `@[init]`, `@[builtin_init]`, or `prelude`.

**LEAN_PATH / LEAN_OPTS scrubbing: FAIL.** `verify_lean4_file_live` (L402-465) calls `subprocess.run` at L411/L416 **without `env=`** — it inherits the caller's full environment; no `LEAN_PATH`/`LEAN_OPTS` whitelist or scrub anywhere. Worse, `resolve_lean_binary` (L383-392) honors `ALETHEIA_LEAN_BIN` with only a file+executable check, and `shutil.which("lean")` honors `PATH`. **Concrete PoC:** a 3-line shell script as `ALETHEIA_LEAN_BIN` that prints a fabricated 4.36.0 version line plus the 20 expected `[propext, Quot.sound]` lines made `verify_lean4_file_live` return `theorems_verified = 20` with **zero compilation** — the entire live-kernel gate is environment-trusting. Real-lean runs also proceeded with a hostile `LEAN_PATH` injected. The toolchain/axiom claims therefore hold only in an environment-free trust model, not in the threat model the R-series claims to address.

## 3. Re-signed SEC/FR0 semantic-forgery probes

Three forgeries, each re-signed with correct `payload_sha256`/`certificate_sha256`:

| Forgery | `secondary_audit_payload` alone | Production path (all CLI modes = full replay) |
|---|---|---|
| E1 matrix `b_q` → `"5"` (L498: parsed then **discarded**) | **ACCEPTED** | rejected `FULL_REPLAY_MISMATCH` (rc=2) |
| E2 `domain_bound_q` → `2/5`, L → `16/25`, iterations self-consistently recomputed (L538: any bound with L<1 accepted) | **ACCEPTED** | rejected `FULL_REPLAY_MISMATCH` |
| E5 khazini `recovered_w1_q` → `4`, w2 rebalanced (L809: only `u == w1/s1 + w2/s2` checked; **recovery formula never re-derived**) | **ACCEPTED** | rejected `FULL_REPLAY_MISMATCH` (+ CLI `--check` rc=2) |
| E3 `s33_all_even_q_residues_equal_4_mod8` (L660): flag-only, residues never recomputed in the audit | (flag-trust gap; payload carries no residues to forge) | residues independently verified ≡4 mod 8 in oracle vectors |

**No remaining end-to-end re-signed bypass.** The real gate is the deterministic in-process oracle rebuild; `secondary_audit_payload` is invoked only inside `verify_certificate_dict` and every CLI path forces `full_replay=True`. But the audit is weaker than its "fail-closed semantic auditor enforced under BOTH FR1 and FR0" billing (L832-833): four soft spots (L498, L538, L660, L809-816) rely entirely on replay for their semantics.

## 4. REPORT integrity

- Certificate/cert/payload/lean/lakefile/toolchain SHA-256 claims all **match disk** (incl. envelope 74cc1d6c…, payload 535502…).
- **§10 inventory is STALE for the two Python files**: REPORT claims `test…r5.py` 959 B-lines/64,843 B/`db647063…` — actual **1067 / 74,312 / `66451871…`**; `verify….py` claimed 964/47,866/`1beece…` — actual **1102 / 54,425 / `6184f08c…`**. Both files were modified (Nov 25 00:21) after REPORT.md (Nov 24 21:58), so every §9 receipt (213/213 mutation, 232/232 DFS-AST, 82/82 ZBF) is attested against ancestor bytes, not the current ones.
- Mitigating live evidence: I ran the **current** R5 suite (15/15 OK, 25 s, live Lean), the default `--check` CLI (rc=0, `OK 74cc1d6c…`), and an independent kernel compile — current artifacts do function as claimed.
- All sampled REPORT numeric tables (sin3 bracket, iteration widths/shrink factors, L=1/625, biruni 5.97%/1288000/616517/2.0892, khazini 39243/1750, hippopede 288/3125, resolvent residues [1,1,1]/[2,1,4,2,1], astroid −289/512 & 25/16) **match the certificate exactly**.
- Minor: Lean file header (L5-6) says "20 universal theorems" — it is 19 ∀ + 1 ground (REPORT §8 itself states this correctly).

## 5. Final verdict

| Axis | Verdict |
|---|---|
| Lean proofs: kernel soundness, axiom footprint, statement truth | **VERIFIED** (live 4.36.0 compile, 0 stderr, footprint exact, brute-force clean) |
| REPORT §8 theorem descriptions | **PARTIAL** — 8/20 rows overclaim (cleared-integer cores of Thms 1, 2, 8, 17, 18, 19, 20; 14, 15 partially) |
| R11 static scanner | **PARTIAL/FRAGILE** — mandate-list bypasses live (6×`dbg*` camelCase, `@[init]`, `@[builtin_init]`, `prelude`, `Native.decide`); all kernel-level escapes caught; "0 bypasses" claim false |
| LEAN_PATH/LEAN_OPTS scrub | **FAILED** — no env sanitization; `ALETHEIA_LEAN_BIN` fake-binary PoC fully defeats the live gate; `LEAN_PATH`/`PATH` trusted |
| SEC/FR0 re-signed forgery | **VERIFIED at CLI level** (full replay rejects; no end-to-end bypass); secondary audit alone has 4 identified soft spots (L498, L538, L660, L809) |
| REPORT §10 inventory | **PARTIAL** — stale SHA/size claims for both Python files; §9 receipts not re-attestable against current bytes |

**Overall: PARTIAL/FRAGILE.** The mathematical core is genuinely machine-verified (I reproduced it live, independently); the oracle/certificate verification pipeline holds under re-signed forgery. But the track's hardening narrative overclaims in three concrete places — the R11 "zero-bypass" static gate (9+ uncovered tokens, 4 of them compile-confirmed), the environment-trusting live-kernel invocation (fake-binary bypass demonstrated end-to-end), and a REPORT frozen against superseded verifier/test bytes whose Thm-17/18/19/20 rows attribute σ-, amicability-, and firewall-semantics to Lean that the file does not contain.
