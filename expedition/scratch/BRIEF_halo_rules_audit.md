# Brief: `halo-rules-audit` (Exact Rule Audit of HALO Participant Guide + `SiliTrain` × `whitecircle/halo` Fusion Map + Discord Questions)

## Mission
Answer two critical strategic questions for the PI directly from primary sources (ZERO guessing — quote exact wording from the Participant Guide & `whitecircle/halo@competition` docs!) AND map our existing **`SiliTrain`** + SiliStack weave onto `whitecircle/halo` (`v1.3.0`) cleanly:

1. **Q1 (`opt-*` → `ft-*` Reuse & AWS Top-5 Retrain Contract):**
   - Can a `ft-*` (post-training) submission run on our **customized `whitecircle/halo` fork from Track 1 (`opt-*`)**?
   - When the judges **retrain top-5 `ft-*` entries on AWS**, do they run stock upstream `whitecircle/halo@competition` or the team's submitted `halo` fork/scripts/patches? Are custom Triton/PyTorch optimizations or modified `halo` loops permitted in `ft-*` submissions?
2. **Q2 (Scope of "Post-Training" — Weight-Space Programming & Non-Standard Techniques):**
   - How strictly or liberally does the Participant Guide define **"post-training"** (`ft-*`)?
   - Specifically: are **weight-space programming (WSP)**, direct spectral/whitened weight updates (`W_white` / `GL(d)` / `SlicedLoRA`), task-vector / Cayley-simplex weight-space edits, non-standard RLVR / Lean-kernel reward loops, or hybrid SFT + weight-space surgery allowed under `ft-*` (and compatible with 3-seed AWS retrain)?
   - What exact eligibility rules govern entering **both** `opt-*` (`wc-opti`) and `ft-*` (`wc-spec`) + Partner Tracks + AWS Best Overall?
3. **Q3 (Exact Discord Questions to Ask):**
   - For anything genuinely ambiguous or silent in the Participant Guide & `whitecircle/halo` repo, draft **2–4 razor-sharp, polite, copy-paste-ready Discord questions** for the White Circle organizers so we get official rulings before investing compute!
4. **Q4 (`SiliTrain` × `whitecircle/halo` Fusion Map for `wc-opti`):**
   - Locate our existing **`SiliTrain`** codebase/repos locally (check `$HOME/Projects/`, `$HOME/Projects/expedition/`, and public GitHub orgs `Moissanite-Labs` / `Foundation-0` / `siliconcordat`)!
   - Identify the exact highest-leverage `SiliTrain` + SiliStack components (beyond what's already in `wc-opti` v1) that fuse cleanly into `whitecircle/halo@competition` (`v1.3.0`) under the exact `opt` rubric (`35%` E2E geomean, `20%` Uniqueness, `15%` single-step, `15%` LoC/modularity, `15%` writeup, `<30m` rerun)!

## Primary Sources to Check (CPU-Only, Zero Bypass, Zero Secrets)
- `$HOME/Projects/expedition/scratch/PORTAL_374_WHITECIRCLE_HALO.md`
- Re-fetch/verify exact clauses from `https://whitecircle.notion.site/Halo-Competition-Participant-Guide-426c3dbe979081339184c8e3efef870d` (public read-only API/fetch, zero bypass!) if any clause wasn't quoted verbatim in `PORTAL_374`.
- Inspect `whitecircle/halo@competition` competition rules/submission scripts (check `$HOME/Projects/wc-opti/docs/BASELINE_AUDIT.md`, `$HOME/Projects/wc-spec/docs/HALO_FT_AUDIT.md`, or read-only clone if needed).
- Locate local `SiliTrain` code/specs (`find`/`ls` under `$HOME/Projects` + `gh repo list`).

## Outputs & Handoff (`SOP-17`)
1. Write crisp structured brief to `$HOME/Projects/expedition/scratch/HALO_RULES_AND_SILITRAIN_MAP.md` (zero host home path leaks, zero secrets/credit codes; pass `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check ... --safety-scan --include-host-hygiene`).
2. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + crisp Q1/Q2 verdicts + exact Discord questions + `SiliTrain` fusion hits + report path + SHA-256) and `swarm_wait` in the same turn.
