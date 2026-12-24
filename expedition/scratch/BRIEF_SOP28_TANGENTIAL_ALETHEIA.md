# Worker Brief: `@sop28-tangential-aletheia` — Formalize `LPI-49` / `SOP-28` (`K-12` Tangential Aperture & Anti-Tunnel-Vision) + Unblock `verge` Follow-On PR

**Role:** Systems & Formal Verification Method Engineer (`gemini-4-neon-xhigh`, lightweight `< 450 MiB` RAM, CPU-only `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
**Profile:** Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and read `apros` skill `$HOME/.agents/skills/apros/SKILL.md` before writing any external PR/issue prose!).
**Receipt Path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SOP28_TANGENTIAL_ALETHEIA_DEC12.md`

## Mission Overview
The PI issued a standing methodology directive (`LPI-49`):
> *"furthermore please make sure we are not missing out on discoveries in new areas by tunnel visioning or not being open to tangential areas of knowledge! this should be firmly weaved into aletheia so we always get max value from our efforts and endeavours"*

You own **five clean, tightly verified deliverables**:

### 1. Living PI Ledger Capture (`SOP-12`)
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:
- Append `LPI-49` to `cartography/PI_INBOX.jsonl` (valid single-line JSON matching existing schema: `id`, `kind`, `ts_utc`, `text`, `status="ALIVE"`, `active_operators`, `pointers`).
- Add conceptual thread **`LPI-49`** (`ALIVE`, anti-tunnel-vision & tangential aperture woven into Aletheia as `SOP-28`/`K-12`, linking live tangential proof-of-concept strikes `B31` Quantum Spin-Chain Gaps × Riesz Duality & `B32` Optical Modulo-ADC Phase Unwrapping × Hinged $SO(3)$) to `cartography/PI_IDEAS_LEDGER.md`.
- Queue `EXP-Q-SOP28` (or matching next ID) in `cartography/EXPERIMENTATION_QUEUE.md`, strictly enforcing the **`<= 25` active open WIP cap** (archive/close completed stale rows 1-for-1 if at cap!).
- Append SHA-256 preregistration for `LPI-49` / `SOP-28` to `verification/AUDIT_LOG.md`.

### 2. Formally Verified `TangentialApertureGate.lean` (`0` sorry, `leanchecker --fresh RC=0`)
Inspect how `Sop26OversightGuard.lean` and `Sop27RecursiveWhyGate.lean` are structured and built inside the Aletheia plugin and/or `Foundation-0/aletheia` repo (`rg --files -g '*Sop27*' "$HOME/.gemini/config/plugins/aletheia-research" "$HOME/Projects"`).
Build a matching zero-sorry Lean 4 module **`TangentialApertureGate.lean`** proving:
1. **Domain-Concentration / Herfindahl Gate (`K-12`):** Exact rational/natural formalization of domain counts across $D \ge 3$ pillars, proving that whenever the top-2 domain share exceeds `3/4` (`75%`) or normalized Herfindahl concentration exceeds `1/2`, the aperture trigger `needsTangentialAperture` fires deterministically (and does NOT fire on balanced multi-domain portfolios).
2. **3-Step Tangential Aperture Soundness (`Law 5` Anti-Smuggling):** Formalizing a tangential strike as `(bareOperator, sourceDomain, targetDomain, killGate)` and proving that acceptance requires ALL THREE: (a) label-stripped bare operator (`Stage A->B`), (b) `targetDomain ∉ activeTopTwoDomains` (strictly orthogonal to current tunnel-vision cluster), and (c) an explicit falsifiable exact-$\mathbb{Q}$ or matched-null kill gate (`killGate.falsifiable = true`). Prove zero smuggling: any vocabulary-only analogy without bare-operator witness or falsifiable kill gate is rejected!
3. **Anti-Tunnel-Vision Escape / Bounded Streak Theorem:** Prove that under the `SOP-28` scheduling invariant (requiring at least 1 accepted orthogonal strike whenever `K-12` fires or at least `1` per `5` frontier slots), no domain cluster can monopolize `> 4` consecutive frontier dispatches, and every active wave maintains strictly positive orthogonal entropy.
Verify with `lake build` + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, `0` sorry, `0` custom axioms). Respect `poolboy` Lean serialization (`--pool lean` or single Lean build, `< 450 MiB` extra RAM).

### 3. Wire `K-12` Monitor Into `epistemic_health_check.py` + Reference Doc + Plugin Rules
In `$HOME/.gemini/config/plugins/aletheia-research/`:
1. **Back up edited files** or track via git cleanly.
2. Add **`K-12` (`tangential_aperture`)** to `scripts/epistemic_health_check.py`:
   - Parse active open rows of `cartography/EXPERIMENTATION_QUEUE.md` (and recent wave dispatches) by domain/pillar cluster (e.g., `ML/Quant/Kernels`, `Pure Math/Geometry/Lean`, `Physics/Materials/Metrology`, `Biology/Connectomics/History`, `Commercial/Systems/Tooling`), compute exact rational top-2 share & Herfindahl index $H = \sum_i p_i^2$, and check whether at least 1 active orthogonal/tangential strike exists outside the top-2 cluster.
   - Emit structured `K-12 PASS` (with top-2 share, $H$, and orthogonal count) or `K-12 WARN: TUNNEL_VISION_ALERT` listing under-explored orthogonal pillars! Keep `epistemic_health_check.py` fast (`< 2s`), clean under `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`), and non-breaking for existing callers (`K-07..11` intact!).
3. Write `skills/aletheia-research/references/TANGENTIAL_APERTURE_PROTOCOL.md`:
   - Complete operational specification of `SOP-28` / `K-12`: (i) `K-12` Herfindahl/top-2 `>75%` concentration detector, (ii) mandatory `>= 20%` orthogonal-aperture quota per frontier wave (`>= 1` strike outside the active top-2 cluster), (iii) 3-Step Bare-Form Tangential Transfer Gate (`bare form -> orthogonal target domain -> exact-Q / matched-null kill gate`, zero Law-5 smuggling), (iv) adjacent-discipline serendipity sweeps (physics, biology/connectomics, metrology/manufacturing, classical corpora, dynamical systems, coding/information theory, control/economics) alongside core pillars, and (v) Lean theorem inventory (`TangentialApertureGate.lean`).
4. Add concise Rule **`28. Tangential Aperture & Anti-Tunnel-Vision (`SOP-28`/`K-12` — Formally Verified):`** to `rules/AGENTS.md`!
   - **CRITICAL BYTE BUDGET:** `AGENTS.md` is currently `23,870 B` and MUST stay **STRICTLY `< 24,000 B`** (aim for `<= 23,900 B`!). Carefully trim `~450 B` of harmless repetitive parentheticals/duplicate path hints in `AGENTS.md` WITHOUT losing a single rule, constraint, model ban, quota limit, or SOP requirement, then add crisp Rule 28 (`~350 B`) and verify `wc -c rules/AGENTS.md` `< 24000`!
5. Update `skills/aletheia-research/SKILL.md` (`< 24,000 B`!) to register `SOP-28` / `K-12` and `references/TANGENTIAL_APERTURE_PROTOCOL.md`, and log the update in `KAIZEN_CHANGELOG.md`.
6. Run full verification gates:
   - `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `epistemic_health_check.py` (`K-07..12` all PASS!);
   - `$HOME/.local/bin/aletheia diagnose` (`HEALTHY`, `0` alerts);
   - `$HOME/.local/bin/aletheia audit-check` on changed files;
   - `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"` (`RC=0`!).

### 4. Push `SOP-28` PR to `Foundation-0/aletheia` (if synced repo exists)
Check if `$HOME/Projects/aletheia` or `$HOME/Projects/expedition/publish/...` maps to `Foundation-0/aletheia` (check `git remote -v`). If `Foundation-0/aletheia` is the upstream repo for the plugin/Lean gates, commit `TangentialApertureGate.lean`, `TANGENTIAL_APERTURE_PROTOCOL.md`, `K-12` update, and tests on a clean feature branch `feat/sop28-tangential-aperture-k12`, push (`BypassSandbox: true` standalone), and open **1 clean PR** (`apros` prose, `0` secrets, `0` `/home/<user>` host paths, `0` internal IDs).

### 5. 1-Shot Follow-On PR for `Foundation-0/verge` (`8062d14`)
In `Foundation-0/verge`, commit `8062d14` on remote branch `origin/feat/multicell-prestress-stability` already passed Branch CI (`49028825635`) after `verge#14` merged!
- Check `gh pr list -R Foundation-0/verge --head feat/multicell-prestress-stability` and `git log --oneline origin/main..origin/feat/multicell-prestress-stability`.
- If `8062d14` is clean on top of `main` (or cleanly rebased if needed, re-verifying tests) with no open PR, open **1 clean follow-on PR** on `Foundation-0/verge` using `apros` prose (referencing the 3D Brillouin 3-torus prestress stability certificate, 2D Gram-SOS compact 656B cert, and exact-$\mathbb{Q}$ `LP` pricing engine beating HiGHS with `0` FP64 precision failures; `0` internal IDs / host paths / secrets).

## Completion Protocol (`SOP-17` / `SOP-20`)
- Keep your own context `< 300K` (use `rg -n` and `<= 120L` slices, never dump full `AUDIT_LOG.md`).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SOP28_TANGENTIAL_ALETHEIA_DEC12.md` (`<= 35L`) with exact byte counts (`AGENTS.md`, `SKILL.md`), Lean theorem count + `leanchecker --fresh RC=0`, `K-12` live output, `agy plugin validate --strict` verdict, and both PR URLs (`Foundation-0/aletheia`, `Foundation-0/verge`) + commit SHAs.
- In your final turn, call `post_message` (`<= 8L`, `<= 1,500 B`, `[done]` with receipt path + SHAs + PR URLs + verdicts) AND `swarm_wait(since=<head>)` in the same turn (NEVER `tool_calls=[]`).
