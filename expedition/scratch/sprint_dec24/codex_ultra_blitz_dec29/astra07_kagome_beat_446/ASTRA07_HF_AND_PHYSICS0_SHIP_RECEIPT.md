# ASTRA-7: HF Dataset + physics0 PR Ship Receipt

Date: 2026-12-30 (UTC). CPU-only, CUDA_VISIBLE_DEVICES="", zero GPU, zero Lean builds.

## Hugging Face Dataset

- URL: https://huggingface.co/datasets/ahrazzle/kagome-heisenberg-16site-exact-cert
- Commit SHA: `81cc1f7c480a894d238827a1ddf86fd9a06822e9`
- Total files: 61 (40 `certificate/*.bin` + `certificate/meta.json` + `README.md` + `SHA256SUMS` + 18 aux files)
- `R4.txt` present in hf-releases staging: yes

## Foundation-0/physics0 PR

- PR: https://github.com/Foundation-0/physics0/pull/34 (state: OPEN)
- Branch: `feat/kagome-16site-exact-bound`
- Commit SHA: `c03ad439bdb2107243cebbc64fd8827d61bbd02f`
- Tracked files in study: 22, total size 1.4 MB (under 3 MB limit)
- `.bin` files tracked in git: 0 (empty)
- `sha256sum -c SHA256SUMS`: RC=0, all 21 entries OK
- Forbidden-pattern grep (ASTRA|OPUS|VIBE|SOP-|LPI-|CS-|/home/|shahid): 0 matches

## Byte-Identity vs 3x R4

- `certificate/meta.json` SHA-256 `e9cbe02e...` identical across hf-releases, astra07, and pr_stage study
- `verify_kagome_exact.py` SHA-256 `8a14ff4a...` identical between hf-releases and pr_stage study
  (astra07 original carries an "ASTRA-7" docstring line; cleaned copies removed it)
- 3x R4 stdout SHA-256 `892a0ff3704b34bfc0bc127c0005dbc20bf532a3b2f3677c21991674f317e96b`
  confirmed identical in both R4.txt records (hf-releases and astra07)
- Certified 16-site bound: e0 >= -445942291/1000000000 = -0.445942291

## verify_handoff.py (12-site star SOS handoff)

- Certified bound: SOS e0 >= -1161131/2500000 = -0.4644524
- 3x runs (`-I -B`, `-I -O -B`, `-I -B -W error`): all RC=0, byte-identical stdout
- 3x stdout SHA-256: `f3f57569fedce103e79b496937e0e8d369baaadafc93380b4b148ea872cfc58f`

## apros Gate (--dupes --strict)

| Artifact | Result |
| --- | --- |
| HF dataset README.md | 0/0 |
| physics0 study README.md | 0/0 |
| Staged PR body | 0/0 |
| Live PR body (fetched via gh) | 0/0 |

## Fresh-Clone Integrity (origin/feat/kagome-16site-exact-bound)

- `sha256sum -c SHA256SUMS`: RC=0, all OK
- `verify_handoff.py` 3x: byte-identical, SHA-256 `f3f57569...` (matches pre-push)
- `bash -n fetch_and_verify.sh`: syntax OK
- Live HF `certificate/meta.json` download SHA-256 `e9cbe02e...` matches `CERTIFICATE_SHA256SUMS`

## Cleanup

- `$HOME/.cache/pr_stage/physics0_kagome_16site`: deleted
- `$HOME/.cache/pr_stage/physics0_kagome_16site_verify`: deleted
- `$HOME/.cache/pr_stage/physics0_kagome_pr_body.md`: deleted
- No `tmp*` or `prctx*` directories remain in hf-releases or pr_stage
