# Harden `verify.py` against silent `NaN`/`Inf` suppression, overflow/count edge cases, and Zone-B certificate I/O

Follow-up hardening PR on top of `main` (`753f61f`, post-PR `#6`) leaving `results/certificate.json` (`3054d00ec6f69e2d...`) and `tests/test_verify_O_safety.py` (`3f497216bd78ecf2...`) completely untouched.

## Summary of Changes (`2` files, `+972/-56`)

1. **Eliminated silent `NaN`/`Inf` suppression and overflow/count gaps in `verify.py`:**
   - Replaced all `36` builtin `max`/`min` call sites (`0` remaining) with finite-checked helpers (`require_finite`, `require_positive_int`, `finite_min`, `finite_max`, `finite_clamp`, `finite_max_seq`) rejecting `bool`, `int`/`float` subclasses, `NaN`, `±Inf`, non-positive counts, and IEEE-754 float64 `OverflowError` (including `10**400` and `10**4300`).
   - Closed silent `NaN` masking in `evaluate_aci318_ch17_anchor_group` (`V_pry = nan` previously collapsed via `max(0.0, nan) -> 0.0`) and `solve_rc_cfrp_beam` (`fc_MPa = nan` previously clamped `beta1 -> 0.85`).
   - Enforced positive domain, integer count, and finite-output / overflow checks across all public solvers (`aci440_ebr_debonding_strain`, `solve_unstrengthened_cracked_eps_bi`, `solve_cracked_serviceability`, `solve_rc_cfrp_beam`, `solve_chord_shear_flow_fd`, `evaluate_aci318_ch17_anchor_group`, `size_dual_cartridge_epoxy`, `shear_stitch_contribution_kN`, `cole_bondline_eis`).
2. **Atomic `dir_fd` Zone-B certificate verification & write (`verify_canonical_cert_bytes`, `write_canonical_cert_bytes`):**
   - Replaced `json.loads(...) == cert_dict` with `dir_fd`-pinned non-symlink regular-file streaming reads (`O_RDONLY | O_NOFOLLOW | O_NONBLOCK`, `65,536`-byte chunks, `max_bytes <= 64 MiB`), CR/CRLF refusal, and constant-time `hmac.compare_digest` comparison against canonical certificate bytes.
   - Hardened `--write` with atomic `0o600` temp creation (`threading.Lock()` + monotonic counter + `secrets.token_hex(8)` + bounded `EEXIST` retry, `O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_NONBLOCK`), `os.fsync(tmp_fd)`, pre-replace `fstat(tmp_fd).st_nlink == 1`, target `st_nlink <= 1` hardlink refusal, `os.replace(..., src_dir_fd=dfd, dst_dir_fd=dfd)`, and directory `os.fsync(dfd)`.
   - Validated logical `PWD` ancestors via `dir_fd` traversal (zero `os.path.islink`), exact `Path` type, NUL-byte/lone-surrogate refusal, and deleted-CWD fail-closed handling.
   - *POSIX threat boundary:* User-space atomic `dir_fd` + `0o600` + `st_nlink` checks defend against symlinks, FIFOs, hardlinks, and concurrent races; defending against a hostile process running under the exact same UID with write permission to the target directory requires kernel UID/directory-permission isolation outside Python.
3. **Zero-bare-assert R5 regression suite (`tests/test_nan_and_zone_b_hardening.py`):**
   - Tests all solver `NaN`/`Inf`/`10**4300`/positive-domain/exact-message guards, Zone-B certificate tamper & I/O vectors, `0o600` mode, `EEXIST` retries, hardlink/temp-hardlink refusal, and `16T` concurrent distinct/same-target atomic writes.

## Verification

- **5-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B`)** with `sympy 1.14.0`: `verify.py` (`12/12 controls: OK`) ×5, `tests/test_verify_O_safety.py` (`8/8 OK`) ×5, `tests/test_nan_and_zone_b_hardening.py` (`5/5 OK`) ×5.
- **Diff-Line Mutation & AST `BoolOp`:** `52/52` (`100.0%`, `0` survivors, `truncated=False`) live diff-line mutants killed (`--guards require`), and `34/34` (`100.0%`, `8` BoolOp nodes, exhaustive `SWAP + SUBCOND_DEL`) diff-line `BoolOp` mutants killed.
- **Live Concurrency & Kernel Races:** `80T` burst (`0` errors, `0o600`, `0` temp leftovers), `renameat2(RENAME_EXCHANGE)` (`5,517` swaps, `0` leaks, `0` clobbers), hardlink race (`1,187` flips, `0` temp leftovers).
- **Merge & Hygiene:** Clean `git merge-tree --write-tree` (`RC=0`) against `main` (`753f61f`) and open PR `#5` (`689351f`); `0` bare `assert`s, `0` builtin `max`/`min`, `0` `.pyc` files.
