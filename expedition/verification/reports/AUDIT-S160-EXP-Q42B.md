# External, Hardened, & Deterministic Audit — `Track S160` (`EXP-Q42b` Prior-Tilt Obstruction)

- **Target Track:** `track-s160-wave21-exact-operators/q42b_prior_tilt`
- **Artifacts Audited:** `10` deliverables (`REPORT_S160_Q42B.md`, `verify_s160_q42b_prior_tilt.py`, `test_s160_q42b_r5.py`, `s160_q42b_prior_tilt_certificate.json`, `lean/PriorTilt.lean`, `lean/PriorTilt/Basic.lean`, `lean/AxiomAudit.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`; `0` `.lake`, `0` `__pycache__`)
- **Snapshot Integrity:** `10/10` clean files matched between live track directory and read-only `/dev/shm` staging.
- **Disjoint External Provenance:**
  - Initial pass: Hermes `hermes v0.23.4` (`4,788 B`, `RC=0`, `Verdict: PASS`, `HIGH 0 · MED 1 · LOW 6`).
  - Post-hardening verification: Mistral Vibe `mistral-large-4-0` (`vibe 3.1.4`, disjoint from Hermes, strict read-only `--enabled-tools read_file`, all `10` files read in full, `5,435 B`, `RC=0`).
- **Final Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 2` informational/scope only)

---

## 1. Findings Closed Between External Passes (`Hermes -> Hardened -> Mistral Vibe`)

1. **Misleading static `"live_lean": false` in certificate / verifier (`MED-1` CLOSED):** Removed the static `"live_lean"` key from `verify_lean_package()`'s `info` dict and regenerated `s160_q42b_prior_tilt_certificate.json` (`payload_sha256 = 8631c9dfe63b50eec230e749a634d9a779d55b2340de24799e6efeadfc1a3584`), eliminating the mismatch where `--live-lean --check --json` executed live Lean yet emitted `"live_lean": false`. Now both offline `--check --json` and `--live-lean --check --json` exit `RC=0` with bit-identical canonical JSON (`SHA-256 = 4c06a6dda40908d4f8bc2b744492723c560f50f9dd4c7d4a3429d84cc9dab050`).
2. **Symlink-ancestor `..` collapse & `dir_fd` opening (`verify_s160_q42b_prior_tilt.py:154-205`):** Added `_unnormalized_parts`, unnormalized segment walk in `check_no_symlink_ancestors` (blocking `a/link/../file` escapes as `SYMLINK_ANCESTOR`), and `_open_parent_nofollow` opening every ancestor segment via `dir_fd` (`O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_NONBLOCK`) prior to `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` + `1 MiB` streaming read.
3. **Non-JSON `ValueError` handling (`verify_s160_q42b_prior_tilt.py:296-299`):** Preserved `except PriorTiltVerifyError: raise` ahead of `except (json.JSONDecodeError, ValueError): raise PriorTiltVerifyError("BAD_JSON", "malformed json")`.
4. **`REPORT_S160_Q42B.md:13,19,23-25` precision:** Updated `"6 package files (... 3 Lean source modules totaling 101 LoC)"`, exact separation of `AxiomAudit.lean` vs static Python axiom/escape enforcement, `"RC=2 single-line JSON verifier errors"`, and regenerated certificate/gate hashes and `113/113` mutant counts.
5. **Post-hardening external check (`mistral-large-4-0`, `5,435 B`):** Re-verified all rational/Lean identities across the `9` theorems (`AxiomAudit.lean` `1:1` match, `101` LoC), independently recomputed `payload_sha256 = 8631c9df...a3584` from scratch, confirmed `_unnormalized_parts` / `_open_parent_nofollow` / `PriorTiltVerifyError` ordering / `--live-lean` parity / pure-Q AST (`0 BoolOp`, `0 Assert`, `0` float literals) -> **`Verdict: PASS`** (`HIGH 0 · MED 0 · LOW 2` informational/read-only scope notes).

---

## 2. Deterministic, Lean 4, & Mutation Verification

| Check | Result | Details |
|---|---|---|
| `aletheia audit-check` (post-edit) | **`PASS`** | `--lean-audit --allow-project-import PriorTilt --strict-ancestors --safety-scan --strict-unseeded`: `10` files, `2/2` R4, `3` Lean, `0` findings |
| `3x -I` `--check --json` | **`PASS`** | `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical (`SHA-256 = 4c06a6dda40908d4f8bc2b744492723c560f50f9dd4c7d4a3429d84cc9dab050`) |
| `--live-lean --check --json` (`Lean 4.36.0`) | **`RC=0`** | Pure-`Init` build + `AxiomAudit` clean; emits bit-identical `SHA-256 = 4c06a6dda40908d4f8bc2b744492723c560f50f9dd4c7d4a3429d84cc9dab050` (`lean/.lake` removed after build check) |
| `3x -I -B` `test_s160_q42b_r5.py` | **`10/10 OK ×3`** | `0.893s`, `0.571s`, `0.468s` (`0` skips; covers `a/link/../file`, `_open_parent_nofollow("/tmp")`, missing subdir, & `json.loads` `ValueError`) |
| `aletheia mutate` (default guards) | **`113/113 (100.0%)`** | `0` survived (`verify_s160_q42b_prior_tilt.py`) |
| `aletheia mutate` (`--guards require_ok`) | **`113/113 (100.0%)`** | `0` survived (`verify_s160_q42b_prior_tilt.py`) |
| Whole-file `ast.BoolOp` flip count | **`0 / 0`** | `0` `BoolOp` nodes in verifier source |
