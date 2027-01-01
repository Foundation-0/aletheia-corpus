# PR K math0 Receipt

## Pull request

- URL: https://github.com/Foundation-0/math0/pull/629
- Repo: Foundation-0/math0
- Base: main (origin/main at 89833275)
- Head branch: feat/alphatensor-witt1-mod4-census
- Commit SHA: 7e728cdf6972e9f5e1a63746cf42ff964d372d27
- Title: Add study: AlphaTensor mod-4 Witt-1 lifting census, flip-graph non-invariance, and Strassen-squared integer ghost resurrection
- Study path: studies/alphatensor-witt1-mod4-census/

## Files committed (13)

- README.md (copied from README_PR_K.md, unaltered)
- AlphaTensorWittLiftingEngine.lean (unaltered)
- verify_alphatensor_witt_lifting.py (unaltered)
- independent_oracle_alphatensor_witt.py (unaltered)
- SHA256SUMS.txt (freshly generated in worktree)
- certs/ (8 files, unaltered): alphatensor_20_f2_schemes.json, astra_alpha4_full_4.cert, astra_alpha4_sign_4.cert, canonical_strassen_laderman.json, farkas_coboundary_certs.json, flip_445_r63_integer_escape.json, flip_555_r95_f2_drop.json, strassen2_ghost_resurrection.json

## sha256sum -c SHA256SUMS.txt

12/12 OK, exit code 0, zero __pycache__ / .pyc artefacts.

```
069e1b688d304f8f6a7e02d0ce1e0f5c62102db66c5c6c81359ba19507c5d709  README.md
5bb5e6fe8d5f546af1eab387b5112b72ed51554b3072e68030be79ffc4ea2215  AlphaTensorWittLiftingEngine.lean
63d7e67c1ec5cfc423cfa6f2a5d2a81f4f1dac677802b9cb6ccc6b684d9a574b  verify_alphatensor_witt_lifting.py
14d8249445a0912019206c8093d8ecbcf1adc385fc5394a5cc2f8de2b2742bef  independent_oracle_alphatensor_witt.py
6b7070b2d7879196852afecdbd43b677f02f14b3b31b36e8b750a0540da9c82e  certs/alphatensor_20_f2_schemes.json
a3fbe5ab4d8a0fcbd0a0b0e204fe8d2c8b392c33bd1c83bc527e2aeffd7aa24c  certs/astra_alpha4_full_4.cert
c56790d10f10419282ab9c2b0ed03317ed770a7185820cb10a10823910c6ad81  certs/astra_alpha4_sign_4.cert
04a7cdc7a2db408365e1bca0603cfb6fcfba294d7fc6c40e0816b682889a597c  certs/canonical_strassen_laderman.json
1a59d180c9b6acb25e71d2cadd7f4540255c3e0c7a3666bacc05aad6f8d815ba  certs/farkas_coboundary_certs.json
3c06d7d33ab0705e31774f246afd6c2866751691fb6187b11b9f2f1590dac024  certs/flip_445_r63_integer_escape.json
9c660b95de9a27f8034fff2c0a6a7cd3326f3ff82c22b7ea5f7f259851e7d152  certs/flip_555_r95_f2_drop.json
66a7e439c633ce20cf7f8aa4af160fceb592381c1e96df4efc60d1201b37dc43  certs/strassen2_ghost_resurrection.json
```

## R4 3-mode verification (dual independent verifiers)

Each script run under three interpreter modes: `-I -B`, `-I -O -B`, `-I -B -W error`.
All modes returned rc=0 with byte-identical stdout (verified via `cmp` on captured files).

| Verifier | stdout bytes | stdout SHA-256 (byte-exact, identical across all 3 modes) | rc |
|---|---:|---|---|
| verify_alphatensor_witt_lifting.py | 815 | 15dda7ed439323ec41cc1f6319f3bde9537c2e99d75ca2cb4862689da8cca284 | 0 (all 3 modes) |
| independent_oracle_alphatensor_witt.py | 486 | a0fe6bcdd92280361df7aa6b79bf28571dd2c5fd55aede6dbaa04a2d97d20051 | 0 (all 3 modes) |

PYTHONDONTWRITEBYTECODE=1 set throughout; zero __pycache__ produced.

## apros gate results (verify_apros_gate.py --dupes --strict)

| File | Result |
|---|---|
| README.md (local, in worktree) | PASS, 0 failure(s), 0 warning(s) |
| /tmp/pr_k_body.md (local PR body) | PASS, 0 failure(s), 0 warning(s) |
| /tmp/pr_k_live_body.md (live read-back via gh pr view) | PASS, 0 failure(s), 0 warning(s) |

Forbidden-string grep (`/home/|LPI-|SOP-|EXP-|PR K|PR-K|grok|astra|mistral|gemini|claude|codex|openai|vibe|carbon|neon`): 0 hits on README.md, local PR body, and live PR body.

Dash/curly-quote sweep (U+2014, U+2013, U+2018, U+2019, U+201C, U+201D): 0 hits on all three files.

Automated-posting blockquote appears exactly once, as the last line of the PR body.

## Notes

- README.md required no edits: it passed the gate 0/0 on arrival and contained no forbidden strings and no reference to README_PR_K.md.
- The live read-back body differs from the local file only by a single trailing newline appended by gh; content is otherwise byte-identical and the live gate passes 0/0.
- Worktree /tmp/wt_pr_k_math0 removed with --force after push; branch feat/alphatensor-witt1-mod4-census remains on origin.
