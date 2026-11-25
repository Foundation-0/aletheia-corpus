# AUDIT-192R2-GLM — Final Report on `track-s92-raw-arabic-scientific-mesh/`

Repo untouched (read-only throughout); all live probes ran in `/tmp` and were cleaned up.

## 1. Theorem audit (`RawArabicHigherOrderMesh.lean`, 21 declarations, 18 gated)

**Soundness: clean.** Independent `lean --stdin` run on Lean 4.36.0 (commit `611c117`): rc=0, empty stderr, axioms ⊆ `{propext, Quot.sound}` (all 18 gated theorems checked live; the 3 ungated helpers feed gated theorems, so any hidden `sorryAx` in them would propagate into a gated axiom set and fail the gate). No `sorry`, `axiom`, `import`, `Classical.choice`, quotes, or guillemets. SHA-256 of the file matches the pin (`2953405d…95fc23`).

**Triviality/tautology findings (adversarial):**

| Finding | Location | Severity |
|---|---|---|
| `rasm_lift_reversal_criterion`: second conjunct is literally the hypothesis `hrev` (`obs_m * null_r < obs_r * null_m`) — `refine ⟨?_, hrev⟩` | `RawArabicHigherOrderMesh.lean:290,297` | Tautological conjunct; real content is only `null_r < null_m` |
| "Schur" theorems 13–15 are pure ℕ multiplication/associativity facts; no graph, Laplacian, or Schur complement appears anywhere in Lean | lines 198–261 | Name overclaim |
| REPORT §2.3 asserts "C_eff(rG) = r C_eff(G), Lean Theorems 13–14"; that identity is **not formalized in Lean at all** | `REPORT.md` vs Lean | Badge-overclaim |
| REPORT §2.2 says empirical rasm lift reversal is "confirming Lean Theorem 18" — but Theorem 18 *takes the reversal as a premise*; it cannot confirm the empirical finding | lines 290–304 | Narrative overclaim |
| `k12_simplicial_face_counts` pads with `12 - 1 = 11` | line 43–49, final conjunct | Cosmetic |

Genuine content exists: T1 (parity), T4–T7, T9 (exponent strictness chain) are correct if elementary; the four `decide` witnesses (T2, T3, T14, T15) verified consistent with every REPORT table value to the last digit (88.1677/98.6000/99.9187 and 96.0288/99.8423/99.9979 — recomputed exactly from the threshold inequalities).

## 2. Static scanner vs the full R11 escape list

Scanner: lines 1079–1133; token block list 77–137. Results (PoC = real-file base + probe line, all run live):

| R11 escape | Verdict |
|---|---|
| `dbg_trace` | blocked (line 115) |
| `dbgTrace`, `dbgTraceVal`, `dbgTraceIfShared`, `dbgSleep`, `dbgStackTrace` | **NOT blocked — scanner passes** (only snake_case is in the block list). Live-verified all five elaborate in the bare Init env of 4.36.0. Gap is hardening-only: they are ordinary kernel-checked identity-like functions with no proof-forging path, and the live axiom gate plus SHA pin close the artifact itself. |
| `@[export]` | blocked via `export` token (line 89) |
| `@[init]`, `@[builtin_init]` | **tokens `init`/`builtin`/`builtin_init` pass the scan** (only `initialize`/`builtin_initialize` are listed, lines 118/121 vicinity). Mitigated and practically dead: init-family attributes only apply to `IO _` commands and `IO` is banned (line 126). |
| `set_option warn.sorry false` | blocked via `set_option` (line 97) + `sorry` (line 79) |
| `debug.terminalTacticsAsSorry` | blocked via `terminalTacticsAsSorry` (line 121) |
| `decide` + `revert` + `native` | blocked via `revert` (line 93), `native`/`native_decide` (lines 91/94) |
| multiline `decide (config := { native := false … })` | blocked twice: `_LEAN_DECIDE_OPT_RE` line 75 spans newlines (`\s*`) — verified against two multiline layouts — plus `config`(92)/`native`(91) tokens |
| `config := { native }` | blocked (token bans) |
| `#guard_msgs` | blocked via hash-command regex (line 74) — live-verified in code |
| `opaque` (82), `partial` (85), `_root_.sorryAx` (line 133) | blocked — each live-verified |

**Live-gate fragilities found (beyond the given list):** `verify_lean_proof` (lines 1158–1191) inherits the ambient environment — `LEAN_PATH`/`LEAN_OPTS` are not scrubbed (a hostile env can shadow the prelude), the `lean` binary is found via PATH and its version is never checked against the 4.36.0 pin, and the R11-token audit applies to the scan only, not the appended `#print axioms` stdin. Low severity under a trusted-host model; worth fixing.

## 3. `secondary_audit_payload` re-signed semantic-forgery audit (SEC/FR0)

**No reachable bypass found.** The two hash layers are plain SHA-256 (trivially re-signable by design), but every entry point in `main()` (lines 1255–1302) forces `full_replay=True`: anchor file is SHA-pinned (`s92_raw_arabic_mesh_oracle.py:57`), the payload is rebuilt from the anchor and compared by `payload_sha256` — so a forged-but-self-consistent payload dies at `REPLAY_PAYLOAD_SHA_MISMATCH`. Live-confirmed: `--check` passes, and `--standalone | cmp` is byte-identical to the on-disk certificate. The payload semantic layer independently recomputes ladders (exact fractions, lines 472–504), Holm adjustments (506–533), 4-layer absolute/lift reversal chains, and Schur collapse identities (weighted-mean closure, `1 − ratio` recomputations), all in exact ℚ. Residual roots of trust are the unsigned Python oracle/verifier pair and the host toolchain — pinned nowhere, but that is inherent, not a forgery class. Minor: `anchor_pin.anchor_internal_sha256` is format-only checked inside `secondary_audit_payload`, but replay-equality covers it; and REPORT's "18 formal theorems" silently excludes the 3 ungated helpers (`nat_pow_pos`, `nat_pow_strict_lt`, `nat_pow_le_of_le`) — an accounting footnote, not a defect.

## 4. Verdict

**PARTIAL / FRAGILE.**

- The core is sound: 21/21 theorems kernel-checked under live Lean 4.36.0, zero escapes exercised, certificate replay digit-exact, all headline numbers reproduced from the Lean thresholds.
- But the artifact does not meet its own strict bar on three counts: (a) the scanner misses 5 of the listed R11 escapes (`dbgTrace*` family tokens, lines 77–137 have only `dbg_trace`) plus the `@[init]`/`@[builtin_init]` attribute words; (b) the "Schur conductance" theorems 13–15 are arithmetic trivialities whose names and REPORT mapping claim graph-theoretic content (`C_eff(rG) = rC_eff(G)`) that Lean never proves; (c) `rasm_lift_reversal_criterion` contains a literal tautological conjunct (line 297) and is cited as "confirming" an empirical fact it assumes as a premise.

None of these are exploitable soundness holes for the delivered artifact (SHA pin + live axiom gate + replay still hold), but the scanner's R11 coverage claim and the Lean-companion narrative are overstated — hence PARTIAL, not VERIFIED, and FRAGILE rather than broken.
