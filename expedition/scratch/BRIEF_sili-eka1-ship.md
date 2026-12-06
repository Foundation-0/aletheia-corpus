# Brief: sili-eka1-ship

Role: Public release shipper merging & pushing blinded-PASS (`CLEAR_FOR_PUBLIC_PUSH 0|0|7` per `AUDIT_SILI_EKA1_R3_DEC05.md`) `feat/eka1-a3-mla @ f21959a2385b426ea9b0494322a3df548f5eb599` to LIVE PUBLIC `Moissanite-Labs/sili-vertical` (`main`).

## Mandatory Profiles & Context
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` and `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24` for commit/Issue `#1` update).
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_EKA1_R3_DEC05.md` (`sha256:7b945b7c...`, `0|0|7 CLEAR_FOR_PUBLIC_PUSH`).
- Remember standalone `git -C ... push` and `gh ...` commands (`BypassSandbox` hygiene: zero `&&`/`;`/`||`/`$(...)` chained on push/gh!).

## Tasks
1. Locate the local `Moissanite-Labs/sili-vertical` checkout (`main @ 6cc10d20`, `feat/eka1-a3-mla @ f21959a2`), verify `dirty=0`, `ELF=0`, `DOT_LAKE=0`, `PYCACHE=0`, `WEIGHTS=0`, `isPrivate: false`, and `26/26 audit-check PASS`.
2. Merge `feat/eka1-a3-mla` cleanly into `main` (fast-forward or clean merge commit with `apros` message, `0` internal IDs/host paths!). Verify `main` matches `f21959a2` tree bit-for-bit, run quick `python3 -I -B` sanity pass on `test_eka1_adapter` + `test_sili_vertical`.
3. Push `main` to `origin` (`Moissanite-Labs/sili-vertical`).
4. Post a concise, authentic **`apros`** update comment on `Moissanite-Labs/sili-vertical` Issue `#1` summarizing the new `soketlabs/EKA-1` MLA/MoE adapter, `18/18 []` Pure-`Init` Lean `4.36.0` proofs, `26/26` `sm_86` SASS register/spill checks, and exact-Q/C11 test suite (`0` internal IDs/host paths!).
5. Verify unauthenticated `HTTP 200` on `https://github.com/Moissanite-Labs/sili-vertical`, remote `main` SHA == local `main` SHA, `code-scanning: not-configured`, and Issue `#1` comment URL!
6. Save receipt to `$HOME/Projects/expedition/scratch/SILI_VERTICAL_EKA1_PUBLIC_LIVE_RECEIPT.md`.

## Constraints
- Zero internal IDs (`Track *`/`EXP-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), `WEIGHTS=0`/`ELF=0`/`DOT_LAKE=0`/`PYCACHE=0`.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with live repo URL, `main` SHA, Issue `#1` comment URL, `HTTP 200`, receipt path + SHA-256) + `swarm_wait`.
