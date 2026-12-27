# Wave-7 Ship Receipt

Date: 2026-12-26. Gate: `python3 -I -B ~/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` (the `~/.agents/skills/apros/scripts/` path in the task does not exist; the real script is under `~/Projects/expedition/scripts/`). All 5 threads had NO prior reply citing the new commits, so all 5 drafts were posted. No git repos modified, nothing pushed.

| Thread | Commit SHA | Live comment URL | Live read-back gate |
|---|---|---|---|
| Foundation-0/silic0n PR #12 | `e817fc673f887d444f74643caaf2023623184889` | https://github.com/Foundation-0/silic0n/pull/12#issuecomment-8105814393 | PASS 0/0 |
| Moissanite-Labs/kernels PR #56 | `b3c6128438a33919645e8a2af5d1e7753154c7fa` | https://github.com/Moissanite-Labs/kernels/pull/56#issuecomment-8105814809 | PASS 0/0 |
| Moissanite-Labs/weft-loom PR #57 | `c8387cb9dc5deb7526b52a2dab86a7280fc78f16` | https://github.com/Moissanite-Labs/weft-loom/pull/57#issuecomment-8105815256 | PASS 0/0 |
| Moissanite-Labs/kernels PR #58 | `80aeb18c0f89991b0ce77df75ad9c818b5669cec` | https://github.com/Moissanite-Labs/kernels/pull/58#issuecomment-8105815625 | PASS 0/0 |
| Moissanite-Labs/kernels issue #52 (Wave-8 directives) | cites `b3c61284…`, `c8387cb9…`, `e817fc67…`, `d9a421b6058` | https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8105816020 | PASS 0/0 |

Notes:
- Pre-post gate on all 5 drafts: PASS, 0 failures, 0 warnings (matches the `.gate` files).
- Live bodies read back via `gh api repos/<repo>/issues/comments/<id> --jq .body`; content identical to drafts (only a jq trailing newline differs).
- Automated footer: every thread body already carries "Automated posting by agentic team with human oversight" (once-per-thread rule), so no footer was added to any comment; live read-back footer count = 0 on all 5, no duplicate introduced.
- Read-back copies saved as `live12.md`, `live56.md`, `live57.md`, `live58.md`, `live52.md` with URLs in `live*.url`.
