# Track S21f (`AUDIT-121F` R3): Zero-Unpack `WHT_8` Shell-Radius Frobenius & `WHT_8`-Bypassed Bareiss PSD Stage-2 Certifier

- **Oracle Class:** `exact` (pure Python stdlib $\mathbb{Z}/\mathbb{Q}$; `0` AST floats, `0` `float()` calls, `0` bare `assert`s, `0` `.isdigit()`/`.isnumeric()`/`.isdecimal()`, `0` mathematical RNG; full R2/R3-grade Zone-B atomic `dir_fd` I/O hardening)
- **Novelty Class:** `N1` in certificate metadata (`AUDIT-121F` external rating: `N2` — cross-org exact algebraic & cryptographic bridge uniting `Moissanite-Labs/siliquant`'s `Block-H2 == WHT_8` isometry + `E_8^4` shell-convolution coding with `Moissanite-Labs/warp-drive#40/#41` `WD40-05`/`WD41-06` and `siliconcordat/warp#13` Stage-2 byte-derived norm certification; certificate metadata kept unchanged across R1 $\to$ R2 $\to$ R3 to preserve bit-identical seal)
- **Sealed Certificate (Bit-Identical Across R1 $\to$ R2 $\to$ R3, mode `0o600`):** `wht8_frobenius_bridge_certificate.json` (`sha256: d30b2e5ce907d2cd80ae364e98af65d05627078741b56e3aed2dab9e9aca74c5`, `payload_sha256: 280c038cd55c5db44dc798aa803a702fb7f7ec0f2d442c900e20bfde1ee81a1c`, `certificate_sha256: 4baf940e96e0fcc983bec5df0bfb117b4cc54884f4fcb2881e52717fb5efed82`)

---

## 1. Cross-Org Problem Statement (Law-5 De-Metaphorized)

Three active engineering frontiers across `Moissanite-Labs` and `siliconcordat` share a single exact algebraic invariant:

1. **`Moissanite-Labs/warp-drive#40/#41` (`WD40-05` / `WD41-06`):** `weft_sha256` is an unkeyed integrity checksum over self-declared integer norms; relabeling an inflated adapter (`||BA||_F^2 = 6 > 5`) from `radix_scale_exp2 = 32` to `48` divides the declared norm by $2^{16}$ (`6 -> 3/32768`) and passes Stage-2 verification.
2. **`siliconcordat/warp#13` (`PR #18`):** Closed self-declared norms for GGUF v3 `F16`/`F32` LoRA adapters by deriving exact integer Gram matrices $G_B = B^\top B$, $G_A = A A^\top$, exact $\|BA\|_F^2 = \operatorname{Tr}(G_B G_A)$, exact unit-scaling (`alpha == rank`), and exact fraction-free Bareiss PSD spectral verification $\tau G_A - G_A G_B G_A \succeq 0$ directly from raw adapter bytes.
3. **`Moissanite-Labs/siliquant` (`AUDIT-119BR` `Block-H2 == WHT_8` & `AUDIT-112R` `E_8^4` shell-convolution codec):** Packed `E_8^Had` blocks store an exact scale $s_b = \sigma_b \cdot 2^{-q_s}$ and a shell-ordered enumerative index $k_b$, reconstructing $w_b = s_b U_8^\top v_b$ with $U_8 = H_8 / \sqrt{8}$ and $v_b \in E_8$.

**Track S21f proves and implements a two-tier pure-$\mathbb{Z}/\mathbb{Q}$ Stage-2 certifier (`SQE8HAD1`) that certifies exact Frobenius and spectral bounds directly from packed `E_8^Had` bitstreams with ZERO `WHT_8` butterflies, ZERO floating-point operations, and (in Tier 1) ZERO coordinate unranking.**

---

## 2. Exact Theorems & Verified Rational Witnesses

### Theorem 1 — Exact `WHT_8` (`Block-H2`) Isometry & Shell-Radius Invariance
- Verified entrywise in $\mathbb{Z}$ across all $64$ entries: $H_8 = H_8^\top$ and $H_8^\top H_8 = 8 I_8$.
- Verified across all $8$ basis vectors and all $240$ $E_8$ roots: the 3-stage 24-op integer butterfly `apply_h8_butterfly(z)` equals $H_8 z$ and satisfies $\|H_8^\top z\|_2^2 = 8 \|z\|_2^2$ identically.
- Therefore, for every $v_b \in E_8$ on shell $m_b$ ($\|v_b\|_2^2 = 2 m_b$):
  $$\|w_b\|_2^2 = s_b^2 \|U_8^\top v_b\|_2^2 = s_b^2 \|v_b\|_2^2 = 2 s_b^2 m_b, \qquad \langle U_8^\top u, U_8^\top v \rangle = \langle u, v \rangle \in \mathbb{Z}.$$

### Theorem 2 — Exact Eisenstein Shell Tables & Zero-Unpack Complexity (`E_8` & `E_8^4`)
- Exact shell-ordered DP over doubled coordinates $z = 2v \in 2E_8$ matches the Eisenstein $E_4$ theta series $r_{E_8}(m) = 240 \sigma_3(m)$ identically for $m = 0..8$:
  `[1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400]`.
- Exact convolution $r_{E_8^2}(m)$ matches the modular-form identity $E_4(q)^2 = E_8(q) = 1 + 480 \sum_{m \ge 1} \sigma_7(m) q^m$ identically for $m = 1..12$.
- For `siliquant` `AUDIT-112R` 32-weight `E_8^4` super-blocks, ONE $O(\log M_4)$ binary search on the cumulative table $T_{E_8^4}$ reads the exact total squared norm $2m_g = 2(m_1+m_2+m_3+m_4)$ of all 32 weights at once without unranking any coordinate or executing `WHT_8`:

| Packed `E_8^4` Format (`32` weights/block + `8`-bit per-superblock scale) | Exact Max Shell $M_4$ | Exact Codebook Size $T_{E_8^4}[M_4]$ | Binary-Search Cmp | Zero-Unpack Ops | Full Unpack + `WHT_8` + Frob Ops | Exact Op Ratio |
|---|---:|---:|---:|---:|---:|---:|
| `88`-bit index (`(88+8)/32 = 3.000` bpw) | `48` | `263,197,133,594,409,826,368,003,841` | `<= 6` | `9` | `191` | **`191/9` (`21.22x`)** |
| `136`-bit index (`(136+8)/32 = 4.500` bpw) | `391` | `85,889,107,931,845,736,051,215,402,649,708,868,585,601` | `<= 9` | `12` | `191` | **`191/12` (`15.92x`)** |

### Theorems 3 & 4 — Two-Tier Zero-Unpack & `WHT_8`-Bypassed Stage-2 Verification Parity
1. **Tier 1 (`TIER1_ZERO_UNPACK_EXACT_RANK1` / `TIER1_ZERO_UNPACK_FAST_ACCEPT`):** Zero coordinate unranks (`coordinates_unranked = 0`), zero `WHT_8` butterflies (`wht8_butterflies_run = 0`). Computes exact column/row squared norms $\|b_k\|_2^2$, $\|a_k\|_2^2$ and exact rational Cauchy-Schwarz upper bound
   $$U_{\text{zero-unpack}}(B, A) = \min\!\left(\|B\|_F^2 \|A\|_F^2,\; r \sum_{k=1}^r \|b_k\|_2^2 \|a_k\|_2^2\right).$$
   Exact (sound and complete) for all rank-1 adapters and all dense matrices; sound fast-accept for rank $r \ge 2$ whenever $U_{\text{zero-unpack}} \le \min(\tau_{\text{frob}}, \tau_{\text{spec}})$ (note $\tau_{\text{spec}} \le \tau_{\text{frob}}$ is enforced up front).
2. **Tier 2 (`TIER2_WHT8_BYPASSED_GRAM_BAREISS`):** When $r \ge 2$ and $U_{\text{zero-unpack}}$ exceeds the tight spectral/Frobenius threshold, unranks doubled $E_8$ coordinates directly in the pre-`WHT_8` domain (`wht8_butterflies_run = 0`, because $\langle U_8^\top u, U_8^\top v \rangle = \langle u, v \rangle$), computes exact integer $\tilde{G}_B, \tilde{G}_A$, checks exact $\|BA\|_F^2 = \operatorname{Tr}(G_B G_A)$, and decides $\sigma_{\max}(BA)^2 \le \tau$ via exact fraction-free symmetric Bareiss integer PSD elimination on $(S_{\text{spec}} 2^{4 q_s}) \tilde{G}_A - 2^E (\tilde{G}_A \tilde{G}_B \tilde{G}_A) \succeq 0$.
3. **Brute-Force Full-`WHT_8` Parity Witnesses:**
   - Honest single-$E_8$ rank-1 adapter: Tier 1 (`0` unranks, `0` `WHT_8`) gives exact `3/2`, matching full-unpack + `WHT_8` dense reference `3/2` bit-for-bit.
   - `E_8^4` 32-weight super-block adapter: Tier 1 (`2` shell lookups, `0` unranks, `0` `WHT_8`) gives exact `3`, matching full binary-tree unrank + `WHT_8` dense reference `3` bit-for-bit.
   - Rank-2 non-orthogonal adapter ($G_B = \begin{pmatrix}2&1\\1&2\end{pmatrix}$, $G_A = \frac{1}{2}I_2$, exact squared singular values `3/2` and `1/2`, $\|BA\|_F^2 = 2$, $U_{\text{zero-unpack}} = 4$): Tier 2 (`0` `WHT_8` butterflies) matches full-unpack + `WHT_8` dense reference `2` bit-for-bit, verifies exact Gram-diagonal identity against Tier 1, admits at exact $\tau = 3/2$, and fast-accepts via Tier 1 (`0` unranks) when declared bound is `4`.

### Theorem 5 — Five Live-Proved Cross-Org Attack Vectors (`6` Test Variants)

| Attack Vector | Forged / Relabelled Claim | Exact True Value | Fail-Closed Rejection Code |
|---|---|---|---|
| `WD40-05` `radix_scale_exp2` relabel (`32 -> 48`) | `3/32768 <= 5` | `6 > 5` | **`FROBENIUS_EXCEEDS_CERTIFIED`** |
| `warp#13` `b-times-8` (`64x` scale forgery, stale SHA) | `3/2` | `96` | **`ADAPTER_SHA_MISMATCH`** |
| `warp#13` `b-times-8` (`64x` scale forgery, re-signed SHA) | `3/2` | `96` | **`FROBENIUS_EXCEEDS_CERTIFIED`** |
| `warp#13` `alpha-32` metadata inflation (`alpha/r = 8`) | `alpha = 32, r = 4` | `64x` update energy | **`NON_UNIT_ALPHA_SCALE`** |
| Shell-index bump (`m = 1 -> m = 3`, re-signed SHA) | `3/2` | `5/2` | **`FROBENIUS_EXCEEDS_CERTIFIED`** |
| Rank-2 1-ULP Bareiss spectral understatement | `6442450943/4294967296` | `3/2` | **`SPECTRAL_EXCEEDS_CERTIFIED`** |

---

## 3. Law-4 Scope Limits, Runtime vs. Analytical Caps, & Zone-B Trust Boundaries

1. **Exact Packed Semantics vs. Post-`WHT_8` `float16` Rounding:** The zero-unpack identity $\|s_b U_8^\top v_b\|_2^2 = 2 s_b^2 m_b$ holds identically for the exact mathematical semantics of the packed `SQE8HAD1` bitstream ($w_b = s_b U_8^\top v_b$ with exact dyadic scale $s_b = \sigma_b 2^{-q_s}$). If a downstream runtime additionally casts `R * t` to `float16` *before* `WHT_8` (as caught on `VH8Z32:16` in `siliquant#41` `SQ41-01`) or rounds $U_8^\top v_b$ to `float16` *after* `WHT_8`, finite-precision rounding perturbs norms at the $\pm \frac{1}{2}\text{ulp}_{16}$ scale; Stage-2 packed adapters avoid that drift by defining exact packed semantics directly on `SQE8HAD1` records.
2. **`SQE8HAD1` Runtime Caps vs. Analytical `E_8^4` Table Scope (`AUDIT-121F` Polish Notes `D`/`E`):** The standalone `SQE8HAD1` bitstream reference container enforces conservative bounded-memory runtime caps (`MAX_CERT_SHELL = 32`, `index_bytes <= 16` = 128-bit unsigned index per block, `MAX_JSON_BYTES = 2_000_000` bytes, `MAX_INT_BITS = 2048`), whereas Theorem 2's analytical `E_8^4` shell-convolution witness tables cover the full `siliquant` `AUDIT-112R` `88`-bit index (`(88+8)/32 = 3.000` bpw with an `8`-bit per-superblock scale, `M_4 = 48`, 11-byte index) and `136`-bit index (`(136+8)/32 = 4.500` bpw with an `8`-bit per-superblock scale, `M_4 = 391`, 17-byte index) formats. Wiring the `136`-bit `E_8^4` codebook into a production `siliquant` loader requires **both** raising the packed-index byte cap from `16` to `>= 17` bytes **and** raising `MAX_CERT_SHELL` from `32` to `391` (along with the single-$E_8$ shell-table cap if Tier-2 coordinate unranking is required up to $M_4 = 391$) and precomputing the `M_4 = 391` cumulative shell table. Likewise, `verify_packed_e8had_stage2` certifies exact byte-derived Frobenius and Bareiss PSD spectral bounds against the caller-supplied `(declared_frob_scaled, declared_spec_scaled, radix_scale_exp2)` policy arguments; downstream callers enforce organization-level ceiling policies directly via those arguments.
3. **Stand-Alone & Training-Subspace Scope:** `SQE8HAD1` is a self-contained Stage-2 reference container demonstrating exact byte-derived Frobenius & Bareiss PSD verification; wiring it into `warp-drive` or `siliquant` production loaders requires a separate integration PR. Like `siliconcordat/warp#13`, enforcing unit $\alpha/r = 1$ prevents metadata amplification of `leakage_energy_scaled` and `max_safety_dot_sq_scaled`, while verifying those subspace projections themselves still requires the training covariance / safety subspace matrices (not present in the adapter bitstream alone).
4. **Honest `--check` Deterministic-Replay Scope:** `wht8_frobenius_bridge_audit.py --check` performs full pure-$\mathbb{Z}/\mathbb{Q}$ deterministic replay (`generate_certificate()`) plus schema-safe structural validation (`_validate_payload_structure`) and secondary algebraic cross-checking (`secondary_audit_payload`) across all 5 theorems and 5 attack closures (enforced under both `full_replay=True` and `full_replay=False`). Because `wht8_frobenius_bridge_audit.py` imports `generate_certificate` and strict JSON/int parsers from `wht8_frobenius_bridge_oracle.py`, `--check` provides deterministic replay and secondary algebraic cross-checking rather than a zero-shared-code independent proof (zero-shared-code verification was performed externally in `AUDIT-121F`).
5. **Honest Same-UID POSIX Filesystem Boundary (`write_regular_file_bytes`):** Atomic `dir_fd` traversal (`openat` with `O_RDONLY|O_DIRECTORY|O_NOFOLLOW`), `0o600` exclusive temp creation (`O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW|O_NONBLOCK`) with `threading.Lock()` + monotonic sequence + `secrets.token_hex(8)` + bounded `32`-attempt `EEXIST` retry, `os.fsync(tmp_fd)`, pre-replace `os.fstat(tmp_fd).st_nlink == 1`, target `st_nlink <= 1` check, `os.replace(..., src_dir_fd=dfd, dst_dir_fd=dfd)`, and directory `os.fsync(dfd)` close symlink traversal/following, hardlink clobbering, torn writes, and intra-process races. Under the standard POSIX security model, a concurrent *same-UID* process with write permission on the parent directory retains kernel authority to rename or hardlink paths between `lstat`/`fstat` and `os.replace`; isolating against malicious same-UID writers requires OS-level directory permissions or separate UIDs.

---

## 4. R2 Zone-B Hardening & `AUDIT-121F` Defect Closures (`S21F-BUG-01..03`)

All three dual-continent findings from `AUDIT-121F` are closed in R2 with zero changes to the sealed certificate bytes (`d30b2e5ce907d2cd80ae364e98af65d05627078741b56e3aed2dab9e9aca74c5`):

| Finding ID | Severity | Root Cause (R1) | R2 Closure & Verification |
|---|---|---|---|
| **`S21F-BUG-01`** | MED | `audit.py` checked `path.stat().st_size > MAX_JSON_BYTES` then called `path.read_bytes()`, bypassed by `st_size == 0` pseudofiles such as `/proc/kallsyms`. | Replaced with `read_regular_bytes_capped(path, max_bytes=MAX_JSON_BYTES)` (`max_bytes <= HARD_MAX_BYTES_CAP = 64 MiB`): atomic `dir_fd` `O_RDONLY\|O_NOFOLLOW\|O_NONBLOCK` + `os.fstat(fd)` `S_ISREG` + `65,536`-byte streaming `os.read` failing closed with `FILE_TOO_LARGE` once cumulative bytes exceed `max_bytes`. Tested live on `/proc/kallsyms`. |
| **`S21F-BUG-02`** | MED | Unreadable `chmod 000` certificate raised raw `PermissionError` traceback in `--check`. | Wrapped open/stat/read/write `OSError` cleanly into `Wht8BridgeError` (`FILE_READ_ERROR` / `FILE_WRITE_ERROR` / `FILE_IO_ERROR`). Tested live on `chmod 000` certs via both API and CLI (`rc=1`, `FAIL FILE_READ_ERROR`). |
| **`S21F-BUG-03`** | LOW-MED | `pack_e8had_adapter` (`oracle.py`) called `len(b_scales[0])`/`len(a_scales[0])` before validating row list types, raising raw `TypeError` on `b_scales=[1]`, `a_scales=[1]`, or `b_scales=[None]`. | Added explicit `type(b_scales[0]) is not list or type(a_scales[0]) is not list` guard before `len(...)`, failing closed with `Wht8BridgeError("INVALID_ROW")`. Covered by dedicated unit tests. |

Additional R2-grade Zone-B hardening deployed across `oracle.py` and `audit.py`:
- Iterative cycle detection (`JSON_CYCLE`) and `MAX_INT_BITS = 2048` (`<= 617` decimal digits, immune to Python's 4,300-digit `int -> str` crash on `10**4300`) inside `validate_json_value` and `canonical_json_bytes`.
- Atomic `dir_fd` `$PWD` symlink check (`_check_pwd_no_symlinks`), deleted-CWD `CWD_UNAVAILABLE` handling, and lone UTF-16 surrogate rejection across CLI args, `$PWD`, paths, and JSON text.
- Strict zero-abbreviation CLI parser (`--standalone`, `--check`, `--write`, `--check=`, `--write=`, `--json`) rejecting duplicates, conflicting modes, missing/flag-like paths, and unknown flags.
- `_validate_payload_structure` (strict top-level/theorem keys + iterative bool-vs-int separation) and schema-safe, strict-nested-key, pinned-`adapter_sha256` `secondary_audit_payload` (strict `require_int`, exact nested key sets across every `theorem1..theorem5` sub-dict, pinned `constant_time_hex64_equal` bindings on `rank1_honest_tier1`, `rank2_fast_accept_tier1`, `rank2_tight_tier2`, and `e8_4_superblock_tier1`, plus exact algebraic/witness checks across Theorems 1–5) enforced inside `verify_certificate_dict` under BOTH `full_replay=True` and `full_replay=False` (closing `S21F-R2-DS-01` & `S21F-R2-DS-04` / `AUDIT-121FR2` Note 2).
- Low-level public helpers (`shell_from_index`, `validate_doubled_e8`, `rank_e8`, `unrank_e8`, `rank_e8_4`, `unrank_e8_4`) validate input table schemas, non-empty cumulative sequences, and `max_shell` bounds with `Wht8BridgeError` (zero raw `IndexError`/`KeyError`/`TypeError`), and `oracle.py` configures `argparse.ArgumentParser(..., allow_abbrev=False)` (`AUDIT-121FR2` Note 3).

---

## 5. Reproducibility, R3 Verification Gates, & Frozen File Manifest

### Verification Commands
- Standalone exact certificate: `python3 -I -B wht8_frobenius_bridge_oracle.py --standalone --json`
- Fail-closed certificate auditor: `python3 -I -B wht8_frobenius_bridge_audit.py --check wht8_frobenius_bridge_certificate.json`
- Atomic `0o600` certificate writer: `python3 -I -B wht8_frobenius_bridge_audit.py --write wht8_frobenius_bridge_certificate.json`
- R5 adversarial, concurrency, kernel-race & mutation-killing test suite: `python3 -I -B -W error test_wht8_frobenius_bridge_r5.py`

### Post-Edit R3 Gate Receipts
- **5-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, and `PYTHONHASHSEED=42 -B` without `-I`):** `--standalone --json` matches sealed disk certificate `d30b2e5ce907d2cd80ae364e98af65d05627078741b56e3aed2dab9e9aca74c5` bit-identically across all `5/5` modes; `--check` passes with `valid=true` & `secondary_audit_passed=true` across `5/5` modes; `test_wht8_frobenius_bridge_r5.py` passes `5/5 OK` across `5/5` modes.
- **Live `aletheia v2.0.0 mutate --max-mutants 0 --work-root . --add-cwd`:** `64/64` (`wht8_frobenius_bridge_audit.py`) + `103/103` (`wht8_frobenius_bridge_oracle.py`) = **`167/167` (`100.0%`, `survived=0`, `truncated=False`)**.
- **Exhaustive `SWAP + SUBCOND_DEL` AST `BoolOp` Mutation Gate:** `12/12` (`audit.py`, `4` nodes) + `87/87` (`oracle.py`, `27` nodes) = **`99/99` (`100.0%`, `survived=0`)**.
- **Live `Track S19c` Zone-B Fuzzer:** **`23/23` CLI + `18/18` (`full_replay=True`) + `18/18` (`full_replay=False`) = `59/59` (`100.0%`, `bypasses=0`, `crashes=0`)**.
- **Live Kernel Races & Concurrency (`TestZ98KernelRacesAndConcurrencyStress`):** deleted CWD (`CWD_UNAVAILABLE`), `>= 500` live `renameat2(RENAME_EXCHANGE)` swaps across `550` R/W cycles, `420` concurrent hardlink races (`victim` immutable), `16T × 40` distinct (`640`), `16T × 40` same-target (`640`), `80T` barrier burst, `0o600` mode check, `EEXIST` retry/exhaustion (`TEMP_RETRY_EXHAUSTED`), and pre-replace `tmp_fd.st_nlink != 1` (`HARDLINK_FORBIDDEN`) — `0` errors, `0` leaks, `0` clobbers, `0` stray `.tmp` files.
- **`aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan --scripts wht8_frobenius_bridge_audit.py test_wht8_frobenius_bridge_r5.py`:** **`PASS`** (`5` files, `2/2` R4, `0` findings; `0` AST floats/`float()`/bare `assert`s/`.isdigit()` across all 3 `.py` files; `0` CRLF; `0` leaks; `0` `.pyc`).

### Frozen Non-Report File Manifest (`wc -lc` & SHA-256)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `wht8_frobenius_bridge_oracle.py` | `1363` | `56692` | `eefab8eccc1c67f5840c00440db6d0fe8a748d4affcb1922e3654734a89c90ce` |
| `wht8_frobenius_bridge_audit.py` | `853` | `32825` | `df7622df3b6ec9ea16f4994841acc7ba7f497cc28839ee3141b3f6e3b82e79d6` |
| `test_wht8_frobenius_bridge_r5.py` | `1101` | `61202` | `e3ed588c30c8daedc6c3ea49f0c94b4f185c8fcf0bfb53f7434b07183f233963` |
| `wht8_frobenius_bridge_certificate.json` (`0o600`) | `1` | `3654` | `d30b2e5ce907d2cd80ae364e98af65d05627078741b56e3aed2dab9e9aca74c5` |
