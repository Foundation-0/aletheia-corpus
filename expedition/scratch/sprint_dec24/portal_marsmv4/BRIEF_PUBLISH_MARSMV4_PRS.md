# Publish Verified `evaccorp/MarsMV4` PRs (PI-Approved, Reuse Staged Verified Evidence)

**Clarification (PI Authorized):** Standard GitHub forking of the public `evaccorp/MarsMV4` repository to `ahrazzle/MarsMV4` is authorized (MITNC-1.0 non-commercial research PRs with upstream `LICENSE` preserved untouched). The zero-redistribution rule means our PR commits must add zero new weights or datasets — do NOT block on upstream's own committed files inside the GitHub fork.

**Strict Rules:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO GPU, ZERO `lake build`, ZERO Claude (`H4=0`).

## Steps
1. Reuse the already-verified patches, blinded audit `PASS` verdicts, `3x` R4 CPU replay results, and `apros --dupes 0/0` PR bodies in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_marsmv4/evidence/pr_publication/` and `evidence/patches/`.
2. Check `gh pr list --repo evaccorp/MarsMV4 --state all` and `master` SHA (`420e29b58196f2a6270bd178c97a2411ea9bc08f`).
3. Fork `evaccorp/MarsMV4` to `ahrazzle/MarsMV4` (`gh repo fork evaccorp/MarsMV4 --clone=false` if not already forked).
4. In an isolated temp clone `/tmp/marsmv4_pub`, apply each clean source-only patch on its own branch from `master`, verify `git diff --stat` touches ONLY the intended source files (0 weights/datasets added, 0 host paths, 0 internal IDs), push to `ahrazzle/MarsMV4`, and open each PR against `evaccorp/MarsMV4:master` using the verified staged PR titles & bodies (ending with `> Automated posting by agentic team with human oversight.`).
5. Fetch each live PR body (`gh pr view N --repo evaccorp/MarsMV4 --json body --jq .body`) and run `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py --dupes` -> require `0/0` PASS on every opened PR! Remove `/tmp/marsmv4_pub` when done.
6. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with all live `evaccorp/MarsMV4` PR URLs and head SHAs, and write a `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_marsmv4/MARSMV4_LIVE_PRS_RECEIPT.md`.
