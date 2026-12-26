ALETHEIA-SCOPE: systems

You are executing a clean fast-forward sync of open PR `Foundation-0/ground0#57` so ZERO verified breakthroughs from our Dec 15–16 wave slip through the gaps between `Foundation-0/math0` / `Foundation-0/f0` and `Foundation-0/ground0`!

STRICT GUARDRAILS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` before updating any READMEs, dossiers, PR comments, or tracker notes. Author+committer must be `Ahraz Arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers, ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `Track S*`, `KG-*`, `CS-*`, `K-15`, `AUDIT-*`, `D2-*`, `Q1..Q6`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor names, ZERO bare `assert`s.
2. Work in a fresh HTTPS clone under `$HOME/.cache/aletheia-work/ground0_57_ff_sync` (checkout the exact branch of `Foundation-0/ground0#57`!), and delete the clone directory cleanly after pushing & fresh-clone verifying (`CLEANUP_OK`). Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` (`0` `__pycache__`). `LAKE_BUILDS=0`.
3. NEVER rewrite/force-push history on `Foundation-0/ground0#57` — add clean fast-forward commit(s) on top of `d9ea71bb` (or the current branch HEAD of `#57`).

STEP 1 — INSPECT `ground0#57` AND TARGET UPSTREAM PR HEADS
- Clone `Foundation-0/ground0` into `$HOME/.cache/aletheia-work/ground0_57_ff_sync` and checkout the branch for PR `#57`.
- Inspect `verify_ground0.py`, `site/build.py`, dossier schemas, `SHA256SUMS`, and existing Dec 15–16 entries in `#57` so every new/updated dossier matches `ground0`'s exact conventions 100%!
- Fetch the exact verified source files / certificates / commit SHAs from our open PRs (via shallow `git fetch` of the PR branches in temporary subdirs under `$HOME/.cache/aletheia-work/ground0_57_ff_sync/_src/` — delete `_src/` before committing!):
  1. **Sync review-fixed updates** from `Foundation-0/math0` PRs `#135`, `#137`, `#139`, `#140` (bringing `#57`'s copies byte-identical with the latest review-fixed PR commits!).
  2. **Add brand-new Dec 16 verified theorem families** (exact verifiers, deterministic certs, `apros` dossiers, cross-linked to their source PRs & credited as joint work where applicable!):
     - `Foundation-0/math0#141` (`668cfbf1`): Freer–Glazer `NewTest` threshold / `vc-simpler` distance-3 diameter-2 owner collapse / Vaught dim-10 $H_1=\mathbb{Z}/7$ torsion boundary.
     - `Foundation-0/math0#143` (`89f06bea`): Joint `1337isnot1337` Wave 2 — selector cycle exact joint 2-WL `1+ceil(log_2 G)` & 4-WL `<= ceil(log_2 G)`, marble walk stretched tail `d + Nb log(mu/rho) < 1` & switch `81/4000`, PR `#2490` `>=121` negative six-sets & sharp `1579/925` rescue.
     - `Foundation-0/math0#145` (`d136c9a8`): Depth-1 + Depth-2 resolved frontiers — all $N \ge 3$ unit point charges $m \ge N-2$ for $\alpha \ge 7/4$ & $0 < \alpha < \alpha_N$ (`N=8->6, 9->7` at $\alpha=1,2$), exact $D^*_{\mathrm{int}}(9) = D^*_{\mathrm{int}}(10) = 558$ & $d \ge 11 \implies D \ge 2195$, Černý $n=8$ max $34$ over `25,966,080` tree-maps, Trifference $F \le 190/81 + 3(5/6)^n$ & sharp $2+o(1)$ partition+projection & $T(5..7)=10,13,16$, mod-$p$ order $\ge 3$ supercongruence lift criterion, universal $(D,k,H)$ sign-orbit formula.
     - `Foundation-0/math0#146` (`8b03e899`): Joint `1337isnot1337` Portfolio Unlocks — all-gap $\mu$ & $(m-1)\lfloor m/2 \rfloor$ exceptions, $\mu(1,3,4,H) = 2t/(7t+1)$ for all nonempty $H \subseteq \{7t-2,7t,7t+2\}$, `33/107 <= mu(1,50,57,58) <= 287/920`, reflected norm variance $\ge 7V/20$ & `3/28 < 1/8` witness, sharp two-row labelled minors $\lfloor (c+2)^2/4 \rfloor$ & unequal grids $k+3$ on $3 \times 2^{2k+1}$.
     - `Foundation-0/f0#95` (`1aaa69a0`): Exact IEEE-754 binary64 storage wall $\kappa^* \in (2^{53}, 2^{54}]$, angle wall $\phi^* = 2^{-53.5507}$, optimal sound abstention rule $R^*$, and retained-factor vs Gram boundary (`6,271` exact checks) — include if `ground0`'s scope covers exact numerical-algebra boundary theorems (check `ground0` README/existing dossiers; if yes, add cleanly; if strictly pure-math only, cross-link cleanly in index/note).
  - Remember: ZERO process/methodology mentions of `1337isnot1337` anywhere in `ground0` — pure mathematics & explicit joint-work credit only!

STEP 2 — FULL RE-VERIFICATION, SITE REBUILD & AUDIT
- Remove `_src/` temp directory completely.
- Update `SHA256SUMS` and run `sha256sum -c SHA256SUMS` PASS.
- Run ALL verifiers in the new/updated packages under 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) — verify byte-identical PASS!
- Run `python3 -I -B verify_ground0.py` (must PASS with `0` findings!).
- Rebuild the site via `python3 -I -B site/build.py` (or `ground0`'s exact build command) and confirm every dossier renders cleanly with zero broken links or warnings!
- Run `$HOME/.local/bin/aletheia audit-check` and `--safety-scan --safety-max-file-bytes 33554432` on the repo (`0` findings, `0` pycache, `0` bare asserts, `0` host paths, `0` internal IDs).

STEP 3 — FAST-FORWARD PUSH, COMMENT, AUDIT LOG & RECEIPT
- Commit as `Ahraz Arifuddin <shahid@askaconsult.com>` (`0` trailers) and fast-forward push to `Foundation-0/ground0#57`'s branch.
- Update the PR description or post a crisp `apros` fast-forward summary comment on `Foundation-0/ground0#57`, plus a concise update on `Foundation-0/ground0#13` (Breakthrough Tracker).
- Append a concise verification entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete `$HOME/.cache/aletheia-work/ground0_57_ff_sync` cleanly (`CLEANUP_OK`).
- Write a concise `<= 22`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0_57_ff_sync_receipt.txt` reporting:
  - `PR_URL=https://github.com/Foundation-0/ground0/pull/57`, `COMMIT_SHA`, `COMMENT_URL`, `TRACKER_URL`
  - `SYNCED_UPSTREAM_PRS` (`math0#135,#137,#139,#140,#141,#143,#145,#146` + `f0#95` status)
  - `DOSSIER_COUNT`, `VERIFIERS_3X_I`, `VERIFY_GROUND0`, `SITE_BUILD`, `SHA256SUMS`, `AUDIT_CHECK`, `SAFETY_SCAN`
  - `BARE_ASSERTS=0 PATH_LEAKS=0 INTERNAL_IDS=0 PROCESS_COMMENTARY=0 LAKE_BUILDS=0 CLEANUP_OK`
