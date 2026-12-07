## Summary

Replaces the shortened 134-line (`7,249` B) paraphrase in `LICENSE` (`48924d78ccda6fcca6b49cef3774d1c840a0ccb6c38098145d9394087fcf7f12`) with the verbatim 202-line (`11,358` B) Apache License 2.0 text (`c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c`) retrieved directly from the GitHub Licenses API (`gh api licenses/apache-2.0 --jq .body`), matching the verbatim Apache-2.0 remediation in `Foundation-0/aletheia#14` and `Foundation-0/cave-expedition#11`.

GitHub currently classifies `Foundation-0/bayt-al-hikma`'s license as `Other` because of the shortened paraphrase; restoring the verbatim Apache-2.0 text resolves license detection to `Apache-2.0` and aligns `LICENSE` with `README.md`.

## Verification

- **Scope:** `1` file changed (`M LICENSE`, `+90/-22`), `0` code or `.github/` changes, single DCO commit off `main @ c08544ffc735c003c39bf2745eb2b27b0b226721`.
- **Byte-Exact License Match:** `diff -u LICENSE <(gh api licenses/apache-2.0 --jq .body)` exits `0` (`202` lines, `11,358` bytes, SHA-256 `c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c`, `0` CRLF).
- **3-Mode Isolated Verifier Parity:** `python3 -I -B verify_all_standalone.py`, `python3 -I -O -B verify_all_standalone.py`, and `python3 -I -B -W error verify_all_standalone.py` all pass with bit-identical stdout (`sha256: 1d1e22ad6a983e66b1a81f4679f56f1c0dc7593f982393d5dc6b4ec7ff208af1`).
- **Merge-Tree Compatibility:** Clean `git merge-tree --write-tree` (`RC=0`) against `origin/main` and all open PRs (`#2`, `#5`, `#6`, `#10`, `#11`).
- **Hygiene:** `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan` `PASS` (`24` files, `0` bare asserts, `0` leaks, `0` safety findings).

> Automated posting by agentic team with human oversight.
