## Summary

Strictly additive packaging of the verified Wave 2 Round-10 standalone suite (`AUDIT-084R`–`AUDIT-088R`), its zero-dependency standalone verifier, and the portable `AUDIT-020`/`AUDIT-020R` BW16/Leech24 verification checks against `main @ f71f3464`.

Zero modifications to `README.md`, `verification/AUDIT_LOG.md`, `peer-web/`, `LICENSE`, `.github/`, or any existing file in `main` (and zero stale v1 plugin files).

### Added Files (`24` files, `+13,004 / -0`)

1. **`symbiosis/round10/arm1..arm5` (`21` files):** Complete standalone pure-$\mathbb{Z}/\mathbb{Q}$ certifiers, R5 adversarial test suites, zero-float JSON certificates, and reports:
   - `arm1-own-terms-first/` (`AUDIT-084R`): Own-Terms-First protocol & mechanism oracle
   - `arm2-unification-and-novelty/` (`AUDIT-085R`): Unification & novelty bridge (Theorems A & B)
   - `arm3-gates-r6r7-cli/` (`AUDIT-086R`): `R6`/`R7`, Two-Direction `R3`, Gate-8 $\operatorname{col}(\Phi)$ latch
   - `arm4-prereg-raw-data/` (`AUDIT-087R`): Preregistration & raw-data guard certifier
   - `arm5-transformational-steelman/` (`AUDIT-088R`): Formal statement & certifier for Law 2b (`T1..T7`, `G1..G4`)
2. **`verification/checks/verify_round10_standalone.py` (`1` file):** Zero-dependency Python 3 stdlib verifier running all 5 standalone certifiers (`-I -B -W error`) and all 5 R5 test suites (`-I -O -B -W error`) directly from repo-relative paths, enforcing duplicate-key/non-finite/zero-float JSON parsing and bit-identical SHA-256 parity.
3. **`verification/checks/check_013_bw16_leech24.py` & `verification/checks/check_014_bw16_leech24_reaudit.py` (`2` files):** Portable `EXPEDITION_ROOT`-based `AUDIT-020` / `AUDIT-020R` independent adversarial verification scripts matching `check_012`'s existing convention on `main`.

### Verification (`6ded1860`)

- **4-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42`):**
  - `python3 <flags> verification/checks/verify_round10_standalone.py --json`: **`5/5` arms `PASS`**, bit-identical stdout SHA-256 `0567dddc10e7a86692c398bdc4c62653f3a526ef4a59efc2f441a39658402fcb` ×4 (`de380f4b...`, `86dc7577...`, `e56cac16...`, `a8331c8f...`, `54d07116...`).
  - `python3 <flags> verification/checks/verify_round10_standalone.py`: bit-identical stdout SHA-256 `b803a0c2482a99aa0a5eae410f749c3e7c46232ed51f1fbeb0917d80f2808233` ×4.
- **Hygiene & Safety (`100% PASS`):**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` **`PASS`** across all `24/24` files (`0` CRLF, `0` `__pycache__`, `0` personal-path leaks, `0` bare `assert`s, `0` unseeded RNG, `0` JSON errors, `0` ancestor permission or safety findings).
  - `0` IEEE-754 floats across all `5/5` JSON certificates; `0` bare `assert`s across all `14/14` `.py` files.
- **Merge-Tree Cleanliness:** `git merge-tree --write-tree RC=0` against `origin/main` and open PRs `#4`, `#6`, `#8`, `#11`, `#12`, `#13`, `#15` (`0` file overlap with `#14`, whose sole conflict on `.github/workflows/verify.yml` is pre-existing against `main`).
