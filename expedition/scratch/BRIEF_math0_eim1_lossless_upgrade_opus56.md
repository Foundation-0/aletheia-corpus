# Upgrade `Foundation-0/math0` EIM-1 Blog Post to Lossless Mathematical Completeness (`LPI-344` + `LPI-346`)

**Role:** Pure-math exposition, interactive math visualization & `apros` prose craft (`claude-opus-5-6`, pure math/UI only — zero ML/RL).
**Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt`

## Step 0 — Read Mandatory `apros` Skill & Primary `T^0` Sources First
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/` if cited) carefully before writing a single word of prose!
2. Read the exact `T^0` sources to fold in losslessly:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_RETRO_GAP_AUDIT.md` (all 78 audited items; 39 were completely missing, 19 partial!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md` (all 9 solved open questions `Q1–Q9` + 30 brand-new Stage 1B mathematical results + exact inline visual placement table `placements.txt`!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/verify_eim1_astra_stage1b.out` & `retro_checks.out` (all verified exact numbers/rationals)
   - Current blog post: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (and check how the blog renders inline interactive visuals in `content/blog/` & build script!).

## Step 1 — Clean Branch Off Latest `origin/main`
- Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt`:
  - `git fetch origin main`
  - Create a fresh branch `content/blog-eim1-lossless-math-upgrade` from `origin/main` (do NOT modify `main` directly; leave clean working tree if anything wasn't committed).

## Step 2 — Upgrade `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (Lossless + Inline Interactive Visuals + `apros`)
- Preserve what is already strong in the post while restoring ALL 39 missing + 19 partial Stage 1A items AND weaving in ALL 9 solved open questions (`Q1–Q9`) + major Stage 1B breakthroughs so a reader truly sees the mathematical brilliance and solved problems contained in EIM-1 & the Daughter Poetry Sampler:
  - Exact queue side-information $R_B = \log_2 \lambda_B$ ($R_2 = \log_2(3+2\sqrt{2}) \approx 2.5431$, Perron-Frobenius companion = elimination, Pell units, magnitudes-only $2\log_2\varphi$, joint dots+magnitudes $= 0$ bits!).
  - Exact Lambert-$W$ optimal block size + unequal-cost uniform capacity gap $D_2(u\|p^*)/\bar{c}$ variance integral + exact one-block induction construction.
  - Exact `26/27` threshold proof for durations `{1,2,3}` ($\gamma_3 \in (0.96159173517946807642, 0.96159173517946807643) < 26/27$; $k=4$ first exception `(30, 31)` at 61,568 years / 34,991 letters), Pisano return-grid spacing $1/g_n$ with $g_n = \gcd(U_n, U_{n-1}-1)$ ($g_{24}=144$), and Russell/Hooke `55.0881 us` clock-letter precision.
  - Max-plus wait composition $\max(a, x+b)$, rooted policy count $N = \det L$ (Matrix-Tree), $2^f$ shared-beat causal orders for $f$ unpinned components, least signed lift $p_v = (h - d_v)_+$.
  - Sharp wave scheduling competitive ratios $2 - 1/\min(W, m)$, global ratio $11/4$ vs uncapped $25/9$, exact Gini bound $1 + (g/(2W+2-g))^2$ with sharp witness `41/25` ($N=328, \mathrm{OPT}=200, g=8.0$), and exact $10^6 J$ floors at $m=4,8,16,32$.
  - *Singing Lear* $[64, 27, 8]$ parity cube ($C_4^{\otimes 3}$, rank 37, exact weight enumerator $A_0=1, A_8=216, A_{12}=1728,\dots$, dual $A^\perp_4=48,\dots$, $|\mathrm{Aut}(C)|=82{,}944 = |S_4 \wr S_3|$, 64 single-flip tags carrying 6 bits while catching any 2nd flip!).
  - *Vow* base-7 / alphabet-28 minimality ($7^{10} < 28^6 \le 7^{11}$), zero leakage for first 6 digits, exact detection optimum $12641/14336$.
  - *Marionettes* free vs frozen strings + cost-table identifiability (counts `20, 10, 4`, ranks `3, 4, 5`, strongest signature $(4,1,z,1,z,5)$ for $z=1..4$ separated by C3 start $8+z$).
  - *Dials* (`1092` ternary words, `159` census `b2=34, b4=108`), *Darwin* diagonals & exact row null $1/1727094849536$, and *Daughter Poetry Sampler* exact theme/hypergeometric/partition structure (`1689` vs $2^{20}$, `TV=0.1415`, `ranks=96,128`, `min_scale=57714`, bias partition $\in (384.000002, 384.000004)$).
- **Inline interactive visuals:** Keep/enhance inline interactive diagrams placed RIGHT BESIDE the exact mathematical concepts they illustrate (never bunched at the top; verify any JS/HTML builds cleanly with the repo's static site generator / check script!).
- **Strict `apros` + External Hygiene (`SOP-24` / `SOP-11b`):**
  - Natural Raz voice (dense conceptual links, clean explanations without jargon overload, honest uncertainty, British spelling where appropriate, zero em dashes, zero stock AI intros).
  - ZERO internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`, `Stage 1A/1B`), ZERO model/vendor/CLI names (`Astra`, `Sonnet`, `Opus`, `Claude`, `Codex`, `Gemini`, `SubQ`), ZERO `/home/<user>` paths, ZERO secrets.
  - Include the mandatory closing line if appropriate for external PR/blog or check existing `01-`..`04-` blog posts to match site conventions (and always put `> Automated posting by agentic team with human oversight.` in the PR body!).

## Step 3 — Mandatory Dual Gate Verification (MUST PASS BOTH!)
1. **Lossless Conservation Gate (`LPI-346`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py harvest` on the EIM-1 `T^0` sources (`[REDACTED_SECRET:unix_home_path]/Projects/math0-sparse-event-coding-bounds/` `.lean` files + `retro_checks.py` + `DAUGHTER_SITE_FORENSICS.md`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_T0_CLAIMS_LEDGER.jsonl`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py check` against the upgraded `05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (providing an explicit accounting JSON ONLY for any low-level Lean helper lemmas genuinely deferred/linked to the repo). MUST exit `0` with **`SILENTLY_DROPPED == 0`**!
2. **`apros` Gate (`SOP-24`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` -> MUST exit `0` (0 fail, 0 warn)!
3. **Site Build / Check:**
   - Run the `math0` repo's build/test command (if any, e.g., `npm run build` / python site generator) to confirm clean rendering with zero broken LaTeX/HTML/JS.
4. **Commit locally (DO NOT push or open PR yet — wait for coordinator to run standalone `git push` + `gh pr create` per SOP-20!):**
   - Commit on branch `content/blog-eim1-lossless-math-upgrade`, write a ready-to-post `apros`-verified PR body to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/MATH0_EIM1_BLOG_PR_BODY.md` (checked with `verify_apros_gate.py --dupes`!), and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/BLOG_UPGRADE_RECEIPT.md` (`<=30` lines) with commit SHA, `lossless_coverage_gate.py` counts (`harvested`, `shipped`, `deferred`, `SILENTLY_DROPPED=0`), `verify_apros_gate.py` result, and build status!
