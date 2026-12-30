# Task: Apply Audit Hardening (F1–F11) and Ship $K_G(3)$ / 2-Qubit Werner Visibility World Record to `Foundation-0/math0`

You are a meticulous mathematical-software & PR shipping engineer running **CPU-only** (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch the GPU, do NOT run Lean.

## Objective
Package and open a clean, branch-protected PR to **`Foundation-0/math0`** placing our double-audited exact-integer two-qubit Werner visibility / order-3 real Grothendieck constant certificate study at:
- Target path: `studies/grothendieck-kg3-werner-threshold/`
- Branch name: `feat/grothendieck-kg3-werner-threshold`
- Primary source directory (READ-ONLY — do NOT modify files here!):
  `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus23_kg3_werner_threshold/`
- Independent verifier & audit findings source (READ-ONLY — do NOT modify files here!):
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kg3_werner_blinded_r1/`
- Stage clone directory (NEVER `/tmp`!): `$HOME/.cache/pr_stage/math0_kg3_werner_ship/` (delete `rm -rf` after fresh-clone verification!)
- Fresh-clone verify directory: `$HOME/.cache/pr_stage/math0_kg3_werner_fresh_verify/` (delete `rm -rf` after verification!)
- Final receipt file to write: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KG3_WERNER_MATH0_SHIP_RECEIPT.md`

## Scientific Headline (Both Verifiers Shipped Against the Same Certificate!)
Against the exact same 46-curve certificate `kg3_certificate.json.gz` (decompressed JSON SHA-256 `5bb4953771dc78a25ec65f3c08b9105ae5bf18a5f32f70bba23de59a5b78adb2`, gzip SHA-256 `b46cc5d6cd04cd8381a0341d2d460b37d1b886c0ab012c2487499a5e0eccd356`):
1. **Primary exact-integer verifier (`verify_kg3_werner.py`):** certifies
   - $v_c \ge \frac{13839711}{20000000} = 0.69198555$ (internal safe downward display `0.691985551485010`)
   - $K_G(3) \le \frac{20000000}{13839711} < 1.4451168815$
2. **Independent zero-shared-code exact-integer verifier (`independent_kg3_recheck.py`):** independently recomputes all 951,160,000 node products from raw curve coefficients with tighter exact-integer accounting and certifies the **even stronger bound** on the exact same certificate:
   - $v_c \ge \frac{2469087479915483320995285507601187996730806765625}{3568119415371223530125725194745157784574804592128} > 0.69198566317002088$
   - $K_G(3) \le \frac{3568119415371223530125725194745157784574804592128}{2469087479915483320995285507601187996730806765625} < 1.4451166451$
   - Margin over best found prior art (N. Abdul-Hadi Dec 2026: $v_c > 0.69198527604950$, $K_G(3) < 1.445117453523$): **`+3.8712e-7`** on $v_c$ (`+2.7395e-7` from the primary claim) and **`-8.0846e-7`** on $K_G(3)$ (`-5.721e-7` from the primary claim), narrowing the open two-qubit Werner visibility window to `[0.6919856631, 0.691999)` (`K_G(3) in (1.44508879, 1.4451166451)`).
   - Keep priority claims honestly qualified: best found in date-limited search as of 30 December 2026, preprints noted as not peer-reviewed.

## Mandatory Hardening & Audit Fixes (F1–F11 from `BLINDED_AUDIT_VERDICT.md`)
Read `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kg3_werner_blinded_r1/BLINDED_AUDIT_VERDICT.md` carefully (ALL sections!) and apply ALL 11 findings cleanly in the staged study directory:

1. **F1 (MAJOR — omitted numerical proof details in `REPORT.md`):**
   Add the complete derivations from the audit's "Source audit and omitted arithmetic details" section into `REPORT.md`: signed inter-lane carries, derivative normalization, speed mass vs rounded mass, recurrence slot capacity, and the 90-bit conversion envelope.
2. **F2 (MAJOR for general reuse — input domain checks in `verify_kg3_werner.py`):**
   Harden `verify_kg3_werner.py` (without changing any mathematical bound or adding bare `assert`s!) to:
   - Parse JSON with strict integer-only unique-key validation (reject booleans, floats, duplicate keys, non-integral numbers before computation).
   - Explicitly validate `level in (0, 1, 2)` (reject negative Python indices like `-3`!), exact list lengths, positive denominators, frequency bounds, grid sizes, and parameter envelope bounds (and print both the gzip SHA-256 and decompressed JSON SHA-256!).
3. **F3 (MINOR — upper bounds printed downward):**
   In `verify_kg3_werner.py` and `REPORT.md`, add a directed-ceiling decimal helper `dec_up` for ALL displayed upper bounds (tail sum, common error, aliasing cost) so printed decimals never round an upper bound downward (safe displays: `0.000000106186947`, `0.000000013219353`, `0.000000000240014636`, plus exact fractions!). Keep `dec_down` for lower bounds.
4. **F4 (MINOR — trig error bound):**
   Update the cosine table error comment and bound in `verify_kg3_werner.py` and `REPORT.md` from strict `< 2^-64` to rigorous `<= 2^-63` (and verify the downstream guards still pass cleanly with `2^-63`!).
5. **F5 (MINOR — implicit endpoint condition):**
   In `verify_kg3_werner.py` and `REPORT.md`, explicitly enforce the endpoint-separation check (minimum separation `> 3.6219e-10`) / safe bound in `deposit`, and state the exact rounded-bin cuts in `REPORT.md`.
6. **F6 (MINOR — sign convention on boundary):**
   State the antipodally odd tie-breaking rule on the zero-measure boundary curve and the induced boundary orientation in Lemma 4 of `REPORT.md`.
7. **F7 (MINOR — analytic proof details in Lemma 5):**
   Include the exact Riesz interval, centered cosine comparison, separate cross-product supremum, explicit definition of $G^{(l)}$ as a Fourier coefficient, and Taylor order $Q$ meaning $Q$ terms in `REPORT.md`.
8. **F8 (MINOR — portability & purity):**
   In `verify_kg3_werner.py` (and `independent_kg3_recheck.py`), check `sys.byteorder == "little"` and fixed integer struct/memoryview sizes at startup (failing cleanly with `ValueError` / `SystemExit`, ZERO bare `assert`s!). Distinguish `Path` `/` joins from numerical divisions in `audit_kg3_mutations.py`.
9. **F9 (MINOR — packaging & cross-references):**
   Fix the docstring report name and lemma cross-reference comments (e.g. L7 vs aliasing) in `verify_kg3_werner.py`; label gzip vs decompressed JSON SHA-256 separately; ship complete `SHA256SUMS` covering every file in the study directory (excluding `SHA256SUMS` itself).
10. **F10 (MINOR — parity & mutation scope):**
    Update `REPORT.md` with complete `3x R4` parity results (removing any "pending third run" text) and honestly separate the `audit_kg3_mutations.py` negative controls (distinguishing subsampled/cached controls from end-to-end reruns, recording the verifier SHA-256 with any cache).
11. **F11 (MINOR — prior art citations):**
    In `PRIOR_ART_KG3.md` and `REPORT.md`: cite the pinned band manuscript for the paired $K_G(3)$ decimal, cite Eq. (5) of Hexagon 2612.08251 for the visibility interval, cite Porto et al. directly for the strict `< 1.44705` version, and correct author order to `Márton, Bene, Diviánszky, Vértesi` for `arXiv:2611.22893` (keeping search date and preprint qualification).

## Adapting `independent_kg3_recheck.py` for Public Self-Contained Use
- Copy `independent_kg3_recheck.py` from `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kg3_werner_blinded_r1/independent_kg3_recheck.py` into `studies/grothendieck-kg3-werner-threshold/`.
- Replace the hardcoded `FILE = Path.home()/'.cache/aletheia-snaps/...'` with `Path(__file__).resolve().parent / "kg3_certificate.json.gz"` (or optional `--cert` CLI arg).
- Ensure ALL temporary intermediate cache files (`grid.bin`, `acc_*.bin`, etc.) are written inside a `tempfile.TemporaryDirectory()` (or optional `--work-dir` dir) and cleaned up on exit so running `python3 -I -B independent_kg3_recheck.py` leaves the repository directory 100% clean (`git status` clean)!
- Check `independent_kg3_recheck.py` has ZERO bare `assert`s (AST check), ZERO `/home/` paths, ZERO audit/internal identifiers, and checks `sys.byteorder == "little"` cleanly!

## Resource Discipline (CRITICAL — Host Sharing!)
- **NEVER run two multi-process verifiers simultaneously!** Run `verify_kg3_werner.py` and `independent_kg3_recheck.py` strictly **ONE AT A TIME** (sequentially, each uses 4 worker processes).
- **Exact Verification Runs Required:**
  1. In staged repo:
     - Run `verify_kg3_werner.py` `3x R4` sequentially (`-I -B`, `-I -O -B`, `-I -B -W error`) -> all 3 MUST exit `0`, empty stderr, byte-identical stdout! Save stdout to `verify_stdout.txt`.
     - Run `audit_kg3_mutations.py` (`python3 -I -B -W error`) -> `0` survivors! Save stdout to `audit_stdout.txt`.
     - Run `independent_kg3_recheck.py` `3x R4` (you may run `all` once to generate stdout + verify full end-to-end from scratch, and run `-I -O -B` and `-I -B -W error` on the full `all` mode OR verify `3x R4` end-to-end if time allows; at minimum run full `all` end-to-end under `-I -B -W error` AND `-I -O -B`, confirming byte-identical stdout saved to `independent_stdout.txt`!).
  2. Regenerate `SHA256SUMS` covering EVERY file in `studies/grothendieck-kg3-werner-threshold/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
  3. **Zero-Leak & `apros 0/0` Gate:**
     - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
     - Run `verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, `PRIOR_ART_KG3.md`, staged PR body, and re-fetched live PR body -> **0/0 findings on every single text!**
     - Zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`OPUS-23`, `OPUS-23B`, `ASTRA-25`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `AUDIT-*`), zero model/vendor/CLI names (`opus`, `claude`, `astra`, `codex`, `vibe`, `mistral`, `gemini`, `neon`), zero `/home/` paths (`rg -a '/home/|shahid|OPUS|ASTRA|claude|codex|vibe|mistral|gemini|LPI-|SOP-|aletheia-snaps|/tmp/'` = `0` hits! Note: also replace any mention of `/tmp/kg3_src/` in `PRIOR_ART_KG3.md` with clean generic phrasing!).
     - AST check: `0` bare `assert` statements across all `.py` files!
     - PR body MUST end with: `Posted via an automated research workflow on behalf of ahrazzle.`
     - Commit message MUST have zero vendor or co-author trailers.
  4. **Push, Open PR, Re-Fetch Live Body, & Fresh-Clone Verify:**
     - Push single clean commit on `feat/grothendieck-kg3-werner-threshold` to `Foundation-0/math0`, open PR via `gh pr create`.
     - Re-fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body` and pass `verify_apros_gate.py --dupes --strict` (`0/0`).
     - Fresh-clone pushed branch into `$HOME/.cache/pr_stage/math0_kg3_werner_fresh_verify/`:
       - `sha256sum -c SHA256SUMS` (`RC=0`, all files OK)
       - `git grep '/home/' -- studies/grothendieck-kg3-werner-threshold/` (`0` hits)
       - Run `python3 -I -B -W error verify_kg3_werner.py` -> byte-identical to `verify_stdout.txt`!
       - Run `python3 -I -B -W error independent_kg3_recheck.py` (full `all` from scratch!) -> byte-identical to `independent_stdout.txt`, repo stays `git status` clean!
     - Delete BOTH `$HOME/.cache/pr_stage/math0_kg3_werner_ship/` and `$HOME/.cache/pr_stage/math0_kg3_werner_fresh_verify/`!

## Final Receipt (`KG3_WERNER_MATH0_SHIP_RECEIPT.md`)
Record: live PR URL, commit SHA, file count, `SHA256SUMS` result (staged + fresh clone), summary of all `F1`–`F11` fixes applied, `3x R4` SHA-256s for `verify_kg3_werner.py` & `independent_kg3_recheck.py` (staged + fresh clone), exact certified fractions and decimals from BOTH verifiers, mutation audit result, `apros 0/0` confirmation on all 5 texts, `0` `/home/` & internal-ID leak confirmation, and confirmation both stage dirs were deleted.
