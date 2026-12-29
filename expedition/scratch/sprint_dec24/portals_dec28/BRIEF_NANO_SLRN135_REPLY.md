# Task: Post verified public-links reply to jschmied on jschmied/slrn#135

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Context
- On `jschmied/slrn#135`, `jschmied` replied (`issuecomment-8160153780`) to our earlier technical note (`issuecomment-8159347372`), asking:
  "Could you publish the results? A link to the toolkit, the Lean module and the derivations (the principal-angle leakage bound and the 4/3 L1 counterexample) would let us cite them and check them against our own setup."
- The exact audited toolkit, derivations, and Lean module are ALREADY publicly live at:
  - PR: `https://github.com/Moissanite-Labs/weft-loom/pull/80`
  - Branch: `feat/programmable-cartridges-trace-hkv`
  - Commit: `2367b53130c16421eb3d41f9d6b4cd240d68fbbc`
  - Directory: `experiments/programmable-cartridges-trace-hkv/`

## Steps (execute sequentially, fail closed on any mismatch)
1. **Verify live GitHub state (NO guessing):**
   - Check `gh pr view 80 -R Moissanite-Labs/weft-loom --json state,headRefName,headRefOid,url` to confirm exact PR state and head commit SHA (use the live verified commit SHA for all pinned blob/tree URLs!).
   - Fetch the live GitHub file contents at that verified commit SHA for `experiments/programmable-cartridges-trace-hkv/MATHEMATICS.md`, `Local43.lean`, `certificates.py`, `README.md`, and `check.sh` via `gh api` (base64-decode in Python or save to scratch).
   - Verify on the LIVE GitHub `MATHEMATICS.md` the exact section headings and line ranges for:
     (a) Orthogonal readouts / principal-angle & full-column leakage bound (`||A^T B||_2 / (sigma_min(A) sigma_min(B))`),
     (b) Exact depth test / arbitrary-depth `4/3` L1 counterexample (`2(e^2 - 1)/(e^2 + 1) > 4/3`),
     (c) Executed depth & cache size + Formal boundary (what Lean proves vs what exact rational Python witnesses check).
   - Verify on the LIVE GitHub `Local43.lean` the exact theorem names (`pythagoras`, `leastDistortion`, `noninterference`, `contraction`, `leakage`, `composeIdem`, `maskIdem`, `disjointUnion`, `spectral`, `kvRankBound`, `gateMonotone`, `gateRatio`) and `lean-toolchain` version.
   - Verify via `gh api repos/jschmied/slrn/issues/135/comments --jq '.[-3:] | map({id, user: .user.login, created_at})'` that NO reply has already been posted after `8160153780`. If a reply from `ahrazzle` already exists after `8160153780`, STOP without double-posting and write the receipt noting it.

2. **Draft the reply following `apros` (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Save draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/third_party_staged/slrn135_reply_links.md`.
   - Requirements for the reply:
     - Address `@jschmied` directly and concisely (plain, honest technical prose in Raz's voice; British spelling if used; ZERO em dashes `—`; ZERO filler/hype; ZERO internal IDs or local host paths).
     - State clearly that the toolkit, derivations, and Lean module are already public on `Moissanite-Labs/weft-loom` (give clickable PR `#80` link and commit-pinned tree link at the verified SHA, noting whether PR `#80` is open/merged and that CI checks pass).
     - Provide clean commit-pinned links with verified line/section anchors to:
       1. `README.md` (overview, synthetic error bounds, and reproducibility summary),
       2. `MATHEMATICS.md` (explicitly pointing to the `#orthogonal-readouts` principal-angle / full-column range-projector leakage derivation and `#exact-depth-test` for the arbitrary-depth `4/3` L1 counterexample, plus `#formal-boundary`),
       3. `Local43.lean` (listing the key proved lemmas: `noninterference`, `contraction`, `leakage`, `composeIdem`, `spectral`, `kvRankBound`, `gateMonotone`, `gateRatio`, and noting honestly that it builds with core Lean `Init` only while the exact rational `4/3` softmax witness and finite tests live in `certificates.py`),
       4. `certificates.py` and `check.sh` (plus `SHA256SUMS` — one-command local verification covering Lean, Python rational certificates, C++ replay `replay.cpp` / `local43.hpp`, and synthetic tests).
     - Keep scope statements honest (conditional guarantees for known decompositions / recorded tensors; exact rational witnesses in `certificates.py` vs algebraic projection/leakage/spectral lemmas in `Local43.lean`).
     - End with the single mandatory footer line:
       `> Automated posting by agentic team with human oversight.`

3. **Gate-check BEFORE posting (fail closed):**
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/third_party_staged/slrn135_reply_links.md`
   - MUST pass with `0` failures and `0` warnings. Fix and re-run if any violation appears.
   - Verify zero `/home/`, zero `LPI-`, `SOP-`, `AUDIT-`, `Track S`, `EXP-Q`, `KG-`, `CS-` strings in the draft.
   - Verify HTTP 200 (via `curl -fsI` or `gh api`) for every GitHub URL referenced in the draft!

4. **Post and read-back verify:**
   - Post via:
     `gh issue comment 135 -R jschmied/slrn --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/third_party_staged/slrn135_reply_links.md`
   - Capture the returned comment URL and ID.
   - Fetch the posted comment body back via `gh api repos/jschmied/slrn/issues/comments/<ID> --jq .body`, write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/third_party_staged/slrn135_reply_links_live.md`, and re-run `verify_apros_gate.py --dupes --strict` on the live read-back file (`0` failures, `0` warnings).

5. **Write compact receipt (`<= 30` lines):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/NANO_SLRN135_REPLY_RECEIPT.md` containing:
     - Live comment URL & ID
     - Verified `weft-loom#80` state & pinned commit SHA
     - Exact verified GitHub URLs posted
     - `verify_apros_gate.py --dupes --strict` result (draft & live read-back)
     - HTTP/API URL check summary
     - SHA-256 of the posted body.
