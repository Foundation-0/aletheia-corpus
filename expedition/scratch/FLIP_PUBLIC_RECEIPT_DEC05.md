# Public Visibility Flip Receipt (`2026-12-05`)

## Summary

| Repository | Outcome | Live Visibility | Live Default Branch & HEAD | Notes |
| --- | --- | --- | --- | --- |
| `Foundation-0/aletheia-frontier-specs` | **PUBLISHED (`apros` + Hygiene PASS)** | `public` (`isPrivate: false`) | `main @ ba65f0db3ba1d138273609b4e536c9bf2467c90b` | `README.md`, repo description, and Issue `#1` sanitized in Raz's voice (`apros`); `0` leaks, `38/38 []` Lean `4.36.0`, `3x -I` exact-Q bit-exact. |
| `Moissanite-Labs/sili-vertical` | **STOPPED / HELD PRIVATE (`0` mutations)** | `private` (`isPrivate: true`) | `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96` (`feat/track2b-v5-adapters @ b2fbfe398534555c36fdc271ea66c707aaddba2d` active & untouched) | Stopped per hygiene gate: active `feat/track2b-v5-adapters` branch + `main` git history contain internal expedition/board/audit IDs (`#6463`, `#6468`, `#6469`, `EXP-CAUSAL-ENDOCRINE-FV-WSC`, `track2b`, `EXPEDITION_WEIGHTS_FORBIDDEN`, `R1/R2/R3`, `P0..P2`). |

`WORK_CLONE_GONE=1` (all temporary `/tmp/flip_pub_*` clones and staging files removed).

---

## 1. `Foundation-0/aletheia-frontier-specs` — Public Release Receipt

- **Live URL:** `https://github.com/Foundation-0/aletheia-frontier-specs`
- **Live Visibility:** `isPrivate: false` (`public`)
- **Live `HEAD` (`main`):** `ba65f0db3ba1d138273609b4e536c9bf2467c90b` (`docs: refine README framing and verification guide for public release`, over verified code/proofs at `d0c4fb217ea68598c464f6079d3de76248403af8`, initial commit `812ab85c3b11517555225f6391f697217a2f4493`)
- **Live Description:** `Pure-Init Lean 4.36.0 (38/38 literal [] axioms) specs, exact-Q verifier, and explicit failure walls for dual-center causal gating, quorum quenching, Tensor-Tile ICs, h>=4 photonics, and 127-bit DetReduce.`
- **Code Scanning Default Setup:** `not-configured` (no duplicate CodeQL SARIF conflict)
- **Full-History & Tree Hygiene:**
  - `git log --all -p` (`812ab85c`, `d0c4fb21`, `ba65f0db`): `0` secrets/tokens, `0` user home-directory paths or local IPs, `0` weight blobs/ELF/`__pycache__`, `0` `Track*`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#45xx`/`#6xxx`.
  - `aletheia audit-check /tmp/flip_pub_afs --safety-scan --include-host-hygiene` (pre-push after `README.md` edit, with build cache removed): `PASS` (`15/15` files, `0` CRLF, `0` pycache, `0` leaks, `0` path/safety findings, `0` bare asserts).
  - Relative Markdown links (`README.md` + `specs/01..04`): `0` broken links.
- **Deterministic Verification on Verified Code/Proofs (`d0c4fb21`, unchanged by `ba65f0db` `README.md`-only commit):**
  - `cd lean && lake build`: `Build completed successfully (13 jobs)`, `0` warnings, `RC=0`.
  - `lake env lean VerifyAxioms.lean`: `38/38` literal `does not depend on any axioms` (`CausalEndocrineGate` `17`, `QuorumQuenchingSafety` `8`, `MultiChannelQSIContraction` `13`).
  - `lake env leanchecker --fresh`: `4/4` modules exited `0` (`CausalEndocrineGate`, `QuorumQuenchingSafety`, `MultiChannelQSIContraction`, `VerifyAxioms`).
  - `scripts/verify_specs_exact_q.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): `3/3` bit-exact `stdout sha256:bf37ce4ce3b753da384aa4c057ad16ff80df9cda0aeafc9ad2cc573f9a2955a2`, `payload_sha256:758584cc3031b737428a64adfb53b115f0cba672734d8a6b0261d961d1fb7e53`, `21/21` negative controls across `17` distinct error codes.
- **Sanitized Issue `#1` (`https://github.com/Foundation-0/aletheia-frontier-specs/issues/1`):**
  - Title updated to `Verification Baseline & Open Hardening Notes (Lean 4.36.0, 38/38 [] Axioms)`.
  - Body and comment `7434218311` (`IC_kwDOWHnq7c8AAAABux0rRw`) rewritten in clean `apros` prose removing `[PRE-AUDIT / TEAM-OPEN]`, `[BLINDED PASS]`, `R1`/`R2`, `P0`/`P1`/`P2`, `Reviewer A/B`, and `isPrivate: true`.

---

## 2. `Moissanite-Labs/sili-vertical` — Stop & Blocker Report (`isPrivate: true`)

- **Live URL:** `https://github.com/Moissanite-Labs/sili-vertical`
- **Live State (Unmodified):** `isPrivate: true`
  - `main`: `d092a47bb4f4dd3ab76f980815afc452d8e2fa96` (`4` commits: `e8ffa1be`, `534f36e5`, `4dd53f6a`, `d092a47b`)
  - `feat/track2b-v5-adapters`: `b2fbfe398534555c36fdc271ea66c707aaddba2d` (`3` extra commits: `a1b6bcbc`, `9772c266`, `b2fbfe39`)
- **Secret / Host-Path / Binary Baseline:** `aletheia audit-check --safety-scan --include-host-hygiene` passed on both `origin/main` (`23/23` files) and `origin/feat/track2b-v5-adapters` (`24/24` files) with `0` secrets (`chabi`, `LLM|`, `hf_*` tokens, `ghp_*`), `0` user home-directory host paths, `0` ELF binaries, `0` weight blobs, and `0` `__pycache__`.
- **Exact Hygiene Blockers (Preventing Public Flip Without Exposure):**
  1. **Active remote branch `feat/track2b-v5-adapters` contains internal IDs and cannot be deleted or modified right now:**
     - Branch name itself (`track2b`), commit `9772c2666c159eb4686de00bfd1ab675a07bede6` message (`track2b v5 hotfix r2: close 5/5 P0 + 8/8 P1 + 7/7 P2 R1 audit findings` + `aletheia audit-check` in body), and commit `b2fbfe398534555c36fdc271ea66c707aaddba2d` message (`v5 packer & kernels: close R2 audit P0/P1/P2 findings`).
     - `src/sili_vertical/v5_hf_packer.py` (`a1b6bcbc`, `9772c266`, `b2fbfe39`): `"EXPEDITION_WEIGHTS_FORBIDDEN"` (`lines 2892, 3996` at `b2fbfe39`), `_RX_INTERNAL_ID` / `_RX_LEAK_PATH_OR_SECRET` regex fragments (`lines 616-632`), and `P0-1..P2-6` audit comments.
     - `lean/CausalEndocrineGate.lean:6` (`EXP-CAUSAL-ENDOCRINE-FV-WSC`), plus `P0-*`/`P1-*`/`P2-*`/`R2-*` audit tags in `csrc/quant_kernels.c`, `csrc/quant_kernels.cu`, `csrc/test_sili_vertical.c`, and `tests/test_sili_vertical.py`.
  2. **Immutable `main` git history leaks raw internal swarm board numbers and expedition/audit IDs (`4` commits):**
     - `e8ffa1bec7022c2799613815ac173992955a539b` (`main~3`): `src/sili_vertical/center2_runtime.py:11,15,496,499,512` (`W3 from #6463`, `per #6468 kill`) and `tests/test_sili_vertical.py:14,393,398` (`#6468`, `#6469`).
     - All `4` commits on `main` (`e8ffa1be`, `534f36e5`, `4dd53f6a`, `d092a47b`): `lean/CausalEndocrineGate.lean:6` (`EXP-CAUSAL-ENDOCRINE-FV-WSC`).
     - `4dd53f6ac413b2880140d39513e580219767e35a` and `d092a47bb4f4dd3ab76f980815afc452d8e2fa96`: `R1`/`R2`/`R3` and `P1-*`/`P2-*`/`R2-P*-*` audit finding IDs in commit messages, `README.md:3,10`, `csrc/test_sili_vertical.c:371-372,432`, and `tests/test_sili_vertical.py`.
  3. **GitHub Issue `#1` (`Moissanite-Labs/sili-vertical#1`, untouched while stopped):**
     - Title/body contain `[PRE-AUDIT / TEAM-OPEN]`; comment `IC_kwDOWHniy88AAAABuyedcQ` contains `[BLINDED PASS] — Final R3 Delta`, `Reviewer A (qwen4-max)`, `Reviewer B (mistral-large-4-0)`, `R1`/`R2`/`R3`, `P0`/`P1`/`P2`.

### Required Steps Before Future Public Flip of `sili-vertical`
1. Complete and merge (or remove) `feat/track2b-v5-adapters` so no `track2b` branch remains on the public remote.
2. Strip `EXP-CAUSAL-ENDOCRINE-FV-WSC`, `#6463`/`#6468`/`#6469`, `EXPEDITION_WEIGHTS_FORBIDDEN`, `PRE-AUDIT / TEAM-OPEN`, and `R1/R2/R3`/`P0..P2` tags across `HEAD`, apply the `apros` pass to `README.md`, and rewrite/squash git history cleanly (`git filter-repo` or fresh orphan squash on `main`) so `git log --all` contains zero internal IDs.
3. Sanitize Issue `#1` (`Moissanite-Labs/sili-vertical#1`) in `apros` prose before flipping `isPrivate` to `false`.
