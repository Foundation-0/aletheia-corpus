# Polish `Foundation-0/incentre-lattices#135` (`colouring.md:105`) + Joint-Credit Math-Only PR to `1337isnot1337/solved-conjectures` (Erdős #160)

You are an autonomous mathematician & engineer working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.

## Part 1 — Apply Minor Wording Fix on `Foundation-0/incentre-lattices#135`
An independent mathematical referee audited `Foundation-0/incentre-lattices#135` (branch `feat/erdos-107-160-convex-lattice-chromatic`, dir `erdos_107_160/`) and returned `PASS_WITH_MINOR_FIX` with ZERO mathematical gaps and ONE minor wording defect in `erdos_107_160/colouring.md:105`:
> `colouring.md:105` says "each logarithm floor is O(1+log q)". That is true of the *value* (at most ~log₂q ≈ n/λ), whereas the *bit cost* to encode each floor is O(log log q) = O(log n) bits (needed for the claimed O(n log n) bits per block and the 13/14 exponent).

1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_blinded_audit_erdos160_verdict.md` in full.
2. Clone `Foundation-0/incentre-lattices` branch `feat/erdos-107-160-convex-lattice-chromatic` into `/tmp/incentre_135_fix`.
3. Fix the wording at `erdos_107_160/colouring.md:105` (distinguishing value $O(1+\log q)$ vs bit length $O(\log(2+\log q)) = O(\log n)$ explicitly and cleanly).
4. Replay `erdos_107_160/verify.py` under `3x` R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) to confirm byte-identical pass, commit as `Ahraz Arifuddin <shahid@askaconsult.com>`, push to `feat/erdos-107-160-convex-lattice-chromatic`, and verify `incentre-lattices#135` stays `MERGEABLE` with `0` overlaps.

## Part 2 — Joint-Credit Math-Only PR to `1337isnot1337/solved-conjectures` (Erdős #160)
PI explicitly pre-approved pushing verified math-only improvements back to `1337isnot1337/solved-conjectures` with joint credit (STRICTLY MATH ONLY — zero process/meta commentary!).
1. Inspect live `1337isnot1337/solved-conjectures` via `gh api`:
   - Check `README.md`, `CONTRIBUTING.md`, `LICENSE`, directory layout for `#160` (`results/`), Davis's symmetric-pair construction and its exact baseline exponent (`997/1000`? Verify exact live value!), AND all open PRs touching `#160` to confirm our $\log h(N) = O((\log N)^{13/14}\log\log N)$ + $h(98) \le 8$ + $h(N) \le 3 (N/4)^{\log_{21727}(102)}$ strictly improves live `main` and all open PRs!
   - Check `CONTRIBUTING.md` for any human-confirmation / AI-policy requirement: if it requires human contributor review before opening a PR (like `teorth`), push the clean branch to `ahrazzle/solved-conjectures` and stop with `STATUS=PENDING_HUMAN_REVIEW_CONFIRMATION`; otherwise open the clean jointly-credited PR directly!
2. Follow `1337isnot1337/solved-conjectures`'s exact repo conventions (`apros` voice, Ahraz Arifuddin <shahid@askaconsult.com>, generous joint credit to Davis / `1337isnot1337`, **strictly math only — ZERO process/workflow/internal IDs/AI vendor names/host paths**). Include the clean polished `colouring.md`, `finite.md`, `progressions.py`, `verify.py` (only the `#160` files, NOT `#107`!).
3. Replay verification `3x` R4 parity, confirm `0` floats, `0` bare asserts, `PYCACHE=0`, `HYGIENE=PASS`, and clean up ALL `/tmp/*` clones via `shutil.rmtree` (`CLEANUP_OK=YES`).

## Receipt (`<=20L`)
Write exact 1-per-line receipt to BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos160_fix_and_1337_pr_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos160_fix_and_1337_pr_ext_receipt.txt`
Include: `INCENTRE_PR135_SHA`, `COLOURING_MD_FIX=DONE`, `LIVE_1337_BASELINE_EXPONENT`, `PR_1337_STATUS`, `PR_1337_URL`, `FORK_BRANCH`, `R4_PARITY=3/3`, `HYGIENE=PASS`, `PYCACHE=0`, `CLEANUP_OK=YES`.
