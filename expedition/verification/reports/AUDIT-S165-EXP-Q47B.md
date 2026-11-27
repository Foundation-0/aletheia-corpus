# External, Hardened, & Deterministic Audit — `Track S165` (`EXP-Q47b`, `#4282`)

- **Target Track:** `track-s165-hadwiger-john-siliquant/` (`12` delivered files; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)
- **Snapshot Integrity:** `11/11` manifest SHAs verified verbatim against `REPORT.md:167-177` + `REPORT.md` (`d4f9600335fb4dee8e974b08f2e3780d69aba2f2725256f9fe07d1fb517e08b9`); certificate `75ba1fddaf728187521cea46b34470e2b438f1854bdd29c8c5d99cdb01d51431` (`payload_sha256 = e63d64bec2982b0b33486e70bdacc41bb8243d52608c45eed8c5221e5142b60d`). All `52/52` empirical table rows in `REPORT.md` §§4.1–4.2 reconcile with `0` mismatches against `s165_empirical_results.json` and `s165_empirical_receipt.json`. Staged read-only (`chmod -R a-w`) in `/dev/shm/cr_s165` for disjoint external audit.
- **Disjoint External Audit (`claude` `2.1.332` strict read-only `--tools Read,Glob,Grep` on `/dev/shm/cr_s165`):** `VERDICT: NEEDS-FIX | HIGH: 1 | MED: 7 | LOW: 8`
- **Combined External + Live Verdict (`#4100`):** **`NEEDS-FIX`** (`HIGH 2 · MED 7 · LOW 7`; `3× -I`, RO/RW `--live-lean` `Lean 4.36.0`, `aletheia audit-check`, verifier Zone-B checks, and all `52` table rows check out cleanly, while **`HIGH-1..2`**, **`MED-1..7`**, and live Lean/CLI/token probes were directly verified against the delivered code and preregistration).

---

## 1. Blocking Findings (`HIGH 2 · MED 7`)

1. **`[HIGH-1]` Kill-Gate 1 Drops Passing `b1b_vs_a2_ppl_gate_pass: true` Condition & Contradicts Its Own Certificate (`s165_john_siliquant_oracle.py:482-487, 519, 528`, `verify_s165_john_siliquant.py:652-657, 689, 698`, `s165_john_siliquant_certificate.json`, `REPORT.md:16, 31`):**
   - `PREREG_W22_HADWIGER_SILIQUANT_JOHN.json:30` states: `"FALSIFY John/Lowner advantage if affine-whitened A_16 (with +0 B folded diagonal scale) fails to beat orthogonal-only BlockH4 + SharedNorm by >= 2% weighted MSE or >= 0.01 held-out PPL at 3.0 bpw across held-out layers"`.
   - Both oracle (`:485`) and verifier (`:655`) compute `b1b_ppl_pass` (`a2["wikitext2_ppl_micro"] - b1b["wikitext2_ppl_micro"] >= 10000`), which evaluates **`True`** on `Qwen/Qwen2.5-1.5B` (`14.429903 - 14.379538 = +0.050365 >= 0.01`, confirmed directly in `s165_empirical_results.json` and recorded as `"b1b_vs_a2_ppl_gate_pass": true` in `s165_john_siliquant_certificate.json`).
   - Immediately afterward, `oracle:486` (`if b1c_hmse_pass or b1c_ppl_pass or b1b_hmse_pass:`) and `verify:656` (`if b1c_hmse_ok or b1c_ppl_ok or b1b_hmse_ok:`) **silently drop `b1b_ppl_pass`**, hardcode `require_ok(kg1_any_pass is False)`, and emit `"kg1_john_b1_verdict": "FALSIFIED"`. Moreover, `B1b` beats `A3` WikiPPL by `+0.343176` (`0.5B`) / `+0.160955` (`1.5B`) and `B1d` beats its E8 control `A1` by `+0.382345` (`0.5B`) / `+0.156906` (`1.5B`). If `B1c vs A3` is the apples-to-apples primary prong or multi-model / multi-prong logic governs falsification, the code predicate, certificate schema/verdict, and `REPORT.md` must match transparently instead of computing a `true` gate boolean, ignoring it, and hardcoding `FALSIFIED`.

2. **`[HIGH-2]` Live-Reproduced Zone-B `--write` Symlink-Directory & Hardlink `O_TRUNC` Overwrites (`s165_john_siliquant_oracle.py:602-608, 619-622`):**
   - `write_cert_file` uses raw `os.open(str(path), os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o644)` and a single `os.write(fd, raw)`, without walking parent segments with `O_NOFOLLOW`, checking `lstat` (`S_ISREG`, `st_nlink == 1`), FIFO blocking guards, full-write looping, temp file `O_EXCL`, or `fsync` + `os.replace`.
   - **Live Repro:**
     - `python3 -I -B s165_john_siliquant_oracle.py --write <symlink_dir>/victim.json` follows `<symlink_dir>` and **overwrites `victim.json` (`'KEEP_INTACT'`) with `RC=0`**.
     - `python3 -I -B s165_john_siliquant_oracle.py --write <hardlink>` truncates and **overwrites the linked target `victim.json` in place with `RC=0`**.

3. **`[MED-1]` Lean Theorem 9 Mathematical Bug (`hadwiger_d4_zonotope_and_star_helly_obstruction`, `JohnQuantOperators.lean:374-382`, `REPORT.md:59`, `oracle:298`, `verify:453`):**
   - Claimed: `V_2(Z(O_4)) = 12 + 8*sqrt(3) > 24 = V_2(Q_4) (iff 48 > 25)`.
   - Correct clearing: $12 + 8\sqrt{3} > 24 \iff 8\sqrt{3} > 12 \iff 2\sqrt{3} > 3 \iff 4 \cdot 3 > 9 \iff 48 > 36$. Lean's witness `(5 * 5 < 4 * 4 * 3)` only shows $\sqrt{3} > 5/4 = 1.25$ ($12 + 8 \cdot 1.25 = 22 \not> 24$), so `"iff 48 > 25"` in Lean/REPORT and `[48, 25]` in oracle/verifier/cert are mathematically incorrect.

4. **`[MED-2]` Additional Overstated / Tautological Lean Theorems (`JohnQuantOperators.lean:285-288, 581-626, 819-862`, `REPORT.md:15, 28, 37, 51, 67, 71-73, 152`):**
   - Theorem 1 (`:285-288`): `(d + 1) * (d * p) < (d + 2) * (d * p)` contains no $I_d$ or recurrence.
   - Theorem 17 (`:581-626`): proves only the Lagrange/Cauchy-Schwarz identity over `List (Int × Int)`, not quantizer-error optimality or uniqueness of $c_j^* = h_j^{1/4} / \mathrm{RMS}(W_{:,j})^{1/2}$ cited in `REPORT.md:28, 152` (and its own docstring cites $S_j^{-1/2}$).
   - Theorem 21 (`:819-834`): "tail-vs-bulk MSE tradeoff" reduces to `g_rms < g_max -> g_rms * g_rms < g_max * g_max`.
   - Theorems 22 (`:842-848`) and 23 (`:852-862`): literally return their hypotheses `hcross` and `hbudget` (`exact hcross`, `exact hbudget`).

5. **`[MED-3]` Kill-Gate 2 Predicate Drops Stated PPL-Degradation Clause (`s165_john_siliquant_oracle.py:489-492`, `verify_s165_john_siliquant.py:659-662`, `PREREG:31`, `REPORT.md:17`):**
   - Both prereg (`PREREG:31`) and `REPORT.md:17` gate KG2 on degrading L2 PPL relative to MSE-optimal `QuadLPT` without $\ge 15\%$ `p999` reduction, whereas the oracle/verifier predicates omit PPL entirely. On `s165_empirical_results.json`, `B2a` did not degrade WikiPPL vs `A4` at `1.5B 3.0 bpw` (`14.530994` vs `14.534114`, `+0.00312`) or `0.5B 4.5 bpw` (`18.2898` vs `18.4390`).

6. **`[MED-4]` `B3` Metadata Bit-Budget Omission & Circular `CS-08` Check (`s165_john_siliquant_bench.py:1103-1108`, `REPORT.md:18, 40, 153`, `oracle:469`, `verify:639`):**
   - `B3b` (`bench:1105-1107`) computes `(frac_hi * 576 + (1 - frac_hi) * 373) / 128`, charging **`0` bits** for the per-group selector map identifying which `1/19` blocks use `4.5 bpw` vs `3.0 bpw` (`+1 bit/group` puts `B3b` at `3.0053 bpw > 3.000`, despite `"zero-CSR-index"` at `REPORT.md:153`; only entropy coding reaches `< 3.000`). Similarly `B3a`/`B3c` (`:1104`) charge flat `32` bits/entry with zero row-offset accounting, and oracle/verify only check self-reported `effective_bpw_micro <= bpw_target_milli * 1000`.

7. **`[MED-5]` `B3a`/`B3c` CSR Sparse Outliers Retain Dense Lattice Quantization Noise (`s165_john_siliquant_bench.py:991, 1011-1012, 1050-1051`):**
   - Zeroing outlier slots in `wf_dense` before orthogonal Hadamard rotation and lattice rounding does not make `wq[cap_mask] == 0`. Line `:1051` executes `wq = wq + sparse_rec` instead of `torch.where(cap_mask, sparse_rec, wq)`, leaving dense quantization noise on the top `0.25%` outlier weights contrary to `"exact FP16+16b CSR"` (`:991`).

8. **`[MED-6]` Python Stdlib Corpus Truncates Inside `fractions.py` Only (`4,096` Tokens) + Tiny Unreplicated Gaps (`s165_john_siliquant_bench.py:33-35, 54-61, 88-105`, `REPORT.md:18, 40, 153`):**
   - **Live-confirmed (`Qwen2.5` tokenizer):** `fractions.py` alone is **`9,457` tokens**, exceeding `n_eval_chunks * seq_len = 4,096`. Thus `_tokenize_chunks` silently scores ONLY the first `4,096` tokens of `fractions.py` and never evaluates `difflib.py`, `decimal.py`, `statistics.py`, `argparse.py`, or `json/decoder.py`. With `4,088` scored tokens and zero CIs/seeds, `0.003–0.015` PPL differences (`B3b` vs `B3a` `0.0154`, `A4` vs `B2a` `0.0031`) remain statistically thin.

9. **`[MED-7]` Broken Provenance Link Between `s165_empirical_results.json` & `s165_empirical_receipt.json` (`oracle:542-558`, `verify:714-717`):**
   - Neither oracle nor verifier reads or hashes `s165_empirical_results.json` on disk (they only compare `receipt["empirical_results_sha256"]` to a constant string), no bundle script builds `s165_empirical_receipt.json`, and `PREREG_W22_HADWIGER_SILIQUANT_JOHN.json` is external to the bundle. (Direct inspection confirms the `52` receipt rows and `0/24` / `0/28` layer win counts match `s165_empirical_results.json`.)

---

## 2. Non-Blocking Observations (`LOW 7`)

- **`[LOW-1]` CLI Path / Parsing / Uncaught `UnicodeDecodeError` Edge Cases (`verify_s165_john_siliquant.py:310-312, 771-786, 796-810`):** `--check ..` is allowed; `argparse` errors (`--json=1`) emit multi-line usage text instead of single-line JSON and abbreviated flags (`--wr`, `--js`, `--live`) are accepted; live Lean `subprocess.run(..., text=True)` raises uncaught `UnicodeDecodeError` (`RC=1`, live-confirmed `RUNNER_UNICODE_ERR: UnicodeDecodeError`) on non-UTF-8 tool output; read walk fails closed if any host ancestor dir above workspace is a symlink.
- **`[LOW-2]` Lean Static Scanner & Axiom Split Enforcement Gaps (`verify_s165_john_siliquant.py:86-97, 369-376`, `test_s165:62-75`):** Scanner omits `variable`+`include` (**live-confirmed:** `variable (hFalse : False)\ninclude hFalse` passes `verify_lean_bundle(..., check_pins=False)`), `run_cmd`/`run_elab`/`run_meta`, and `instance`/`@[default_instance]`; `check_axiom_output`'s `zero_axiom`/`propext_only` return dict is discarded (`10/24` vs `14/24` split unverified; test mock fakes `1/23`). (Note `s!"..."` `/-` smuggling IS caught because `strip_lean_comments` does not skip `/-` inside `"..."`.)
- **`[LOW-3]` Uncertified `4.5 bpw` & `E_8` Theta Bounds (`bench:39-52`, `REPORT.md:81`):** Only `3.0 bpw` `A_16` bounds (`547, 577, 651`) are computed in oracle/verifier; `4.5 bpw` `A_16` (`5213, 4629, 4385`) and `E_8` (`420, 3380`) are asserted constants.
- **`[LOW-4]` Bench Latent Bugs (`s165_john_siliquant_bench.py:157-183, 300-323`):** `out_m` fallback rescales inputs by `s_lo` inside `scaled_f` while returning unadjusted `scales_best = hi` (`:323`) instead of `hi / s_lo`, with no fallback count recorded; `_a16_closest` flips only coordinate `syn` on odd parity without checking alternative LSB tie flips (`docstring` says "exact nearest"), and checks syndrome on decoder bit-tracking `out_b` rather than reconstructed coordinates.
- **`[LOW-5]` Control Asymmetries (`s165_john_siliquant_bench.py:473-476, 551-561, 966-967`):** `A` arms apply non-foldable `o_proj` `hess_s73` column scales while declaring `extra_runtime_bytes: 0`; `B1b`/`B1c` apply GQA head-pooling and `[0.125, 8.0]` geometric clamping (though uncapped `B1e` also loses `hMSE` to `A2`).
- **`[LOW-6]` `REPORT.md` Numeric & Wording Slips (`REPORT.md:30, 32, 80`):** `:80` cites `"2 MiB after cleanup"` vs `gpu_post.memory_used_mib = 213` in `s165_empirical_results.json`; `:30` states `B1a` `p999` drops `20.45% / 32.62%` vs actual `20.47% / 32.63%` (`20.4658% / 32.6273%`); `:32` calls the BF16 fold exact (`KL 0.0012`, `98.43%/98.04%` top-1); `:30` states `"monotonically"`; §1 promotes `B3b` despite worse WikiPPL than `A2`.
- **`[LOW-7]` Decorative Certificate Constants & Theorem Claims (`JohnQuantOperators.lean:6, 356-372, 678-680`, `oracle:345-346`, `verify:503-504`):** Lean header states `"zero axiom"` while 14 theorems use `propext`; Thms 7 & 8 check row counts & Gram signs (`"contact"` unverified geometrically); Thm 18 docstring claims uniqueness without proving it; Pillar 2/3 oracle/verifier check identical toy numbers rather than independent inputs.

---

## 3. Verified Deterministic, Live Lean 4.36.0, & Probe Matrix

| Check | Result | Details |
|---|---|---|
| Artifact SHAs (`12` files) & residue | **`PASS`** | `11/11` SHAs match `REPORT.md:167-177` + `REPORT.md` (`d4f96003...`); `0` `.lake/`, `0` `__pycache__/`, `0` symlinks |
| `REPORT.md` Tables 4.1–4.2 (`52` arms) | **`PASS`** | Programmatic check across all `52` rows (`bpw`, `hMSE`, `dB`, `p999`, `wp999`, `WikiPPL`/`KL`, `PyPPL`/`KL`): **`0` mismatches** |
| `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | `oracle --json` & `verify --check --json`: bit-identical `75ba1fdd...` (`×6`); `test_s165_john_siliquant_r5.py` `7/7 OK ×3` (`0` skips) |
| `RO` (`chmod -R a-w`) & `RW` `--live-lean` (`Lean 4.36.0`) | **`PASS`** | Both `RC=0` bit-identical `75ba1fdd...` with `0` `.lake/` residue (`24/24` live theorems) |
| `aletheia audit-check` (with `--scripts`) | **`PASS`** | `12` files, `3/3` R4 scripts bit-identical (`08e400f1...`), `1` Lean file clean, `0` leaks/findings/notices |
| AST & Live Security / Logic Probes | **`NEEDS-FIX`** | Verifier: `BOOL_SPOOF -> RC=2 CERT_TYPE`, `SYM_PARENT -> RC=2 PARENT_OPEN`, `NO_NL -> RC=2 BAD_FINAL_LF`, `BAD_UTF8_LEAN -> RC=2 BAD_UTF8`, `s!"..."` caught; **Oracle `--write <link_dir>/victim.json` & `<hardlink>` overwrite `victim.json` (`RC=0`, `HIGH-2`)**; `variable+include` bypasses Lean scan (`LOW-2`); `fractions.py` = `9,457` tokens (`MED-6`) |
| Dual `aletheia mutate` | *Deferred to R2* | Not re-run in Round-1 because `HIGH-1..2` + `MED-1..7` already block sign-off (pending Round-2 fixes; `@s165-hadwiger-siliquant` reported `193/193`) |
