# Upgrade `Foundation-0/math0` Blog Post 05 (`05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`) with Bronze Dial, Build Order, Why-Peels & Other-Artifact Tomography
ALETHEIA-SCOPE: ui

## Domain Boundary & Mandatory Gates
- **Pure mathematics, discrete scheduling, formal verification, combinatorics, coding theory, artifact forensics, and interactive HTML/SVG/JS figures ONLY.** ZERO ML/AI/neural/inference/LLM jargon anywhere!
- **MANDATORY `apros` Voice & Prose Gate:** BEFORE writing any prose, read:
  - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
  - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
  Follow Raz's exact composed research prose voice: British spelling, direct causal reasoning, honest uncertainty, crisp structure, ZERO em-dashes (`—`), ZERO stock intros, ZERO hype, ZERO internal IDs (`LPI-*`, `Track *`, `SOP-*`, `KG-*`, `CS-*`, `EXP-*`, `AUDIT-*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names!
  Validate the finished markdown file AND PR description draft with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <file>`
  Must exit `0` with `0` errors and `0` warnings!
- **DO NOT run GPU commands, DO NOT run `lake build`, DO NOT run `git push` or `gh`.** Commit cleanly on a local branch and leave `PR_BODY_DRAFT.md` + `BLOG_V3_FINDINGS.md` for our publisher!

## Workspace Setup
Create a fresh clean git worktree from `Foundation-0/math0` `origin/main` at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_v3`
on branch `content/blog-eim1-bronze-dial-and-other-artifacts` (from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`: `git fetch origin main` first or check if `origin/main` already includes `f194310` — verify `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` has the 25 interactive figures from `7c81241`).

## Primary Source Artifacts on Disk (Read Verbatim — Zero Invention!)
1. Bronze Dial R1+R2 + Opus 5.6 Build Order Steps 0–7 + Pure-Systems Multipliers:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/FINDINGS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/PURE_SYSTEMS_COMPUTE_MULTIPLIERS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/opus56_impl_consult/BRONZE_DIAL_IMPL_BLUEPRINT.md`
2. Bronze Dial T4 Recursive Why-Peel Bedrocks (`8/8` verified, `3x` R4):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/OPUS56_WHYPEEL_BEDROCK.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/WHYPEEL_FINDINGS.md`
3. Deep Pattern Tomography of ALL Other EIM-1 Artifacts (`26/26` checks, `3x` R4) + T4 Why-Peel & `159/159` Exact $\ell_\infty$ Text-Dial Crack:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/other_artifacts_deep/FINDINGS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/other_artifacts_deep/OTHER_ARTIFACTS_DEEP_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/OTHER_ARTIFACTS_WHYPEEL.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/OTHER_WHYPEEL_FINDINGS.md`

## Content & Interactive Visuals Requirements
Extend `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (preserving ALL existing verified sections & 25 figures intact!) with clean, tightly argued new sections AND **inline interactive HTML/SVG/JS figures placed directly beside each concept in the body text** (NEVER stacked at the top, matching the modular `site/js/heroes/*.js` + `site/js/heroes.js` pattern of commit `7c81241`!):
1. **The Bronze Dial as a Timed Buffer Machine & Zero-Hardware Issue-Time Linearization:**
   - Exact `159` dial schedules, `2.83x` speedup (`65 -> 23` cycles at `N=16, B=4, L=4, 1R+1W`) obtained by sorting retimed start times into an ordinary in-order program (`6,048/6,048` machines), Knaster-Tarski linear-extension domination, and why per-transfer completion counters are mandatory (`23` cycles / `2.83x` vs `41` cycles / `1.59x` under full fences).
   - Universal `O(1)` closed-form optimal separate-port schedule proved in Lean 4 (`Init`-only, zero `sorry`) for every `(N, B, P, a, b)`; Little's Law tropical slope flip `B = P(a+b)` and latency batch cap `P*L`; exact phase boundary `N > B and 2B <= B_c` (`199/810` counterexamples where reordering beats doubling); conservation ceiling `min(ports, slots/(a+b))`.
   - **Interactive inline figure(s):** Interactive Bronze Dial Retiming & Linearizer (toggle naive `65` vs full-fence `41` vs per-transfer linearized `23`, tweak `(N, B, P, a, b)` to see the `B = P(a+b)` knee and `O(1)` schedule live!).
2. **Half-Duplex Turnaround, Irregular Streams & Loop-Closed Descriptors:**
   - Settling all `2,016/2,016` shared-port machines (beating `126/167` earlier plans, worst `24 -> 18` cycles, up to `1.37x` speed / `1.5x` ceiling) and the **half-duplex buffer law**: `ceil(P(a+b)/2)` buffers (+1 in a 2-adic exception, exact `72/72`), nearly half the `P(a+b)` separate-port requirement!
   - Why local `margin >= 0` prefetch fails (`542/5,000` random streams stall via Lindley port-carry avalanche; `537/542` cured by one-time lead-in), why the exact $O(N)$ forward/backward plan catches 100%, `5.7x` slot pooling on bursty streams, `22`-descriptor loop closure for `2,097,152` transfers, and the `8:5` Sturmian credit arbiter (`12/13` service error; `<1` across `780` ratios).
   - **Interactive inline figure(s):** Half-Duplex vs Separate-Port Buffer & Turnaround Explorer + Lindley Carry Avalanche / Margin-vs-Forward-Plan Simulator!
3. **Quotient-Fiber Collapses, `GF(2)` Bank-Stride Traps & Register Entropy:**
   - Why `#I - #O` clashes `9` times while pair `(#I, #O)` is lossless (`0` clashes); Prouhet-Thue-Morse `(-1)^(k+1)*(k+1)!*2^C(k+1,2)` and the 13-transfer box+extremum collision `1131124 == 1211314` literally embedding PTE `{-3, 1, 2}` vs `{-2, -1, 3}`!
   - `GF(2)` XOR rank-nullity collapse at `2^g +/- 1` (strides `{31, 33, 62, 66}` costing `15.33-15.36` stalls/access, twin-trap theorem `2,144/2,144`), pigeonhole impossibility of eliminating every trap with one swizzle, and conflict-free odd padding (`0.00` stalls in `(Z/2^g Z)*`).
   - Ghouila-Houri `C_4`/`C_6` TU vs `C_3`/`C_5` (`|det|=2`) and length-3 4-ring (`|det(J_4 - I_4)|=3`), plus the `129`-row register entropy ladder (`2580 -> 1031 -> 1019 -> 968 -> 918 -> 742 B`; `930 B` framed zlib).
   - **Interactive inline figure(s):** `GF(2)` XOR Bank-Stride Trap vs Odd-Padding Simulator + `1131124 / 1211314` Quotient-Fiber / PTE Collision Explorer!
4. **Beyond the Dial: Full Tomography of the Remaining EIM-1 Artifacts (and Honest Nulls):**
   - Full determinism of all `920` play/rhythm pages and `761/761` text pictures from the page key (`0` mismatches); `3,158`-node hash-consed DFS post-order scene DAG (`79.81x` sharing); `"At zero, at eight"` marking the `1^8` full-turn rhythm (`5` pages).
   - **Draw-order watermark (`8/8` `(AB, story.AB)` pairs):** identical picture and stroke set, `2 x (4 <-> 4) = 16`-stroke disjoint-lane swaps — the exact visual quotient-fiber dual of `(#I, #O)` order sensitivity!
   - **Cracking the $\ell_\infty$ text dial (`159/159` exact, `194,775/194,775` characters, `0` errors):** `N=64` radial $\ell_2 \to \ell_\infty$ map `r = 12 + round(y*s)`, `c = 24 + round(2*x*s)` and why adding `24` before rounding broke `23/108` rhythms via **IEEE-754 binary64 `4x` ULP tie collapse**!
   - **20-disc halo quarter-squares:** `alpha = floor(j/2) + 1` summing to `floor((m+1)^2/4)` (`110/255`), vs Porter-Duff `over = 0.3543`.
   - **Daughter sampler `2^32` single-cycle LCG:** continued fraction of `0x6D2B79F5 / 2^32` convergent `29/68` (`q_7 = 537 > 255`) proving the exact `7,576,300` minimum `256`-draw overlap gap; `10/10` asset-hash match; board post-count sum exact in `57/59` half-hours (`42` extra in first two).
   - **Image 01 `35`-bit garment colour code** (`128^5 = 2^35`, `min dRGB = sqrt(393) = 19.82`, correcting earlier null call) and **Image 13 `C_3` 3-cycle rotation** (correcting earlier reversal call).
   - **Honest Nulls & Falsifications:** 4/5 statistical tests fail Holm (`0.076, 0.107, 0.88, 0.96`), exploratory/confounded dress-vocab test falsified on vocab-128, Image 10 83-byte shading null, no hidden cross-artifact bridge.
   - **Interactive inline figure(s):** $\ell_2 \to \ell_\infty$ Text-Dial & Binary64 ULP Tie-Collapse Visualizer + Quarter-Square Halo / Draw-Order Watermark Toggle + Continued-Fraction `2^32` LCG Gap Viewer!

## Verification & Deliverables
1. Update `content/blog/INDEX.md` (figure count/summary), `site/js/heroes.js`, `site/js/heroes/*.js`, `scripts/test_heroes.js`, and `scripts/test_build_blog.py`.
2. Run ALL verification gates and capture exact outputs:
   - `node scripts/test_heroes.js` (PASS, every new figure recomputed!)
   - `python3 -I -B scripts/test_build_blog.py` (PASS!)
   - Blog build command (if present in `scripts/`, verify clean build with 0 broken links/anchors/JSON!)
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (`0` errors, `0` warnings!)
   - Check `0` internal IDs, `0` `/home/` paths, `0` ML/AI terms, `0` em-dashes in the diff!
3. Commit cleanly on local branch `content/blog-eim1-bronze-dial-and-other-artifacts` (NO `git push`!).
4. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_v3/PR_BODY_DRAFT.md` (`apros --dupes` `0/0` verified!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_v3/BLOG_V3_FINDINGS.md` (`<=40L`: commit SHA, total figure count, every new figure name & test check, `test_heroes.js` + `test_build_blog.py` + `verify_apros_gate.py` exact outputs, and `SHA256SUMS` of changed files).
