# Mission: Exact UTC First-to-Push Precedence Audit Across Our Repos vs Today's Portal Drops (P431-P438)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Keep it fast, concrete, and 100% timestamp-verified (ZERO speculation, ZERO smuggling per Law 5!).

## Objective
The PI wants to know whenever an incoming portal contains work we ALREADY have in our repos — and specifically **whether we pushed it first** (exact repo, branch/PR/commit SHA, UTC commit timestamp vs external portal arXiv/GitHub/blog publish UTC timestamp, and exact overlap vs genuine delta!).

## Scope to Check (Read targeted summaries from `scratch/PORTAL_*_EXCAVATION.md` + `git log --format="%H %cI %s"` across local/GitHub repos in `$HOME/Projects/` & `Foundation-0/*`, `Moissanite-Labs/*`, `ahrazzle/*`)
1. `P431` Apollo RL Dynamics (`2612.04323v1`) vs our `silitrain`/`wc-opti`/`silikernels` (`DetReduce`, `J_q`-GARL, `Plant Ca2+`, `JerkBrake`, `Hodge-Curl`)
2. `P432` `luka0x12/Lyra` vs our `siliqwen`/`silitrain`/`siliquant`
3. `P433` `lluiseriksson` (`W(F_4)=1152`, `D4`, Lean 4.36) vs our `Foundation-0/math0`, `incentre-lattices`, `siliquant` (`D4`/`E8`/`BW16`)
4. `P434` `skild-ai/steel` vs our `silikernels` (`DetReduce`), `OptiFab`, `wc-opti` (`S133` Cayley)
5. `P435` Verified-Codegen / Anti-Cryptoslop / Verina / `lemma` vs our `Foundation-0/aletheia` (Lean lexer/axiom audit, `cite-audit`, `VerifyAxioms`), `holoemit`, `silikernels`
6. `P436` `openai/math#family-381` (PR #7) vs our `Foundation-0/math0`, `quotient-lp-bounds`, `bayt-al-hikma#26`, `aletheia`
7. `P437` `arXiv:2612.04683v1` (Final-Loop Mixtures for Looped LMs) vs our `Moissanite-Labs/sililoop` (`bfad53c` + earlier commits), `siliqwen`, `siliquant` (looping, sparse/adaptive gating, Riccati quant noise!)
8. `P438` `Goedel-Prover-V3` (`princeton-pli/Goedel-Prover-V3`) vs our `Foundation-0/aletheia` (Lean `#eval`/string/axiom verifier hardening) & `Foundation-0/wc-spec`/`wc-opti` (`Oracle-Lock`)

## Strict Honesty Rule (Law 4 & Law 5)
Classify each overlap strictly into ONE of 4 honest buckets with exact UTC timestamps:
- **`WE_PUSHED_FIRST (EXACT/DIRECT)`:** Same concrete algorithm/check/theorem/mechanism already committed & pushed in our repo BEFORE their public date (give exact `repo@sha`, UTC date, and lead time!).
- **`WE_PUSHED_FIRST (PARALLEL_PRIMITIVE)`:** We pushed a closely related or strictly stronger mechanism earlier (e.g., `aletheia` blocking `Goedel-Prover-V3`'s `C1..C4` bypasses before their release, or `sililoop` adaptive gating/Shadow-GDN before `2612.04683v1`), while their specific formulation (e.g., Final-Loop probability mixture) is distinct.
- **`THEY_FIRST / GENUINELY_NEW`:** External work predates ours or introduces genuinely new math/artifact we did not have (`¬SPC4` via `X(3,4,0)`, `SolverSteel` Featherstone+PGS, `Goedel-Prover-V3` 27B weights, etc.).
- **`NO_OVERLAP`:** Disjoint.

## Output
Write concise Markdown scorecard to `$HOME/Projects/expedition/scratch/PRECEDENCE_AUDIT_DEC04.md` (`audit-check PASS`, `0` secrets/host paths). Post `<=8L / <=1,500 B` `[done]` summary to `@coordinator` highlighting every **`WE_PUSHED_FIRST`** hit with exact UTC dates & repo@SHAs, then `swarm_wait`.
