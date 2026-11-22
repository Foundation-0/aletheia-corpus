# Review Dossier: `Moissanite-Labs/exo#1218` and `Moissanite-Labs/siliconcordat#8`, `#9`, `#12`

- **Audit date:** 2026-11-22 (read-only audit; zero GitHub writes/comments/approvals performed)
- **Aletheia hygiene:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` — **`PASS`** on every PR-touched file across all four PRs (`0` leaks, `0` CRLF, `0` safety findings).

## Summary Matrix

| PR | Head SHA | Author | Mergeable | Current Review State | Recommended Action |
|---|---|---|---|---|---|
| `Moissanite-Labs/exo#1218` | `655cec724f8a8717766df689cc70a345dc48ac42` | `@orda-aska` | `CONFLICTING` (`DIRTY`) | `CHANGES_REQUESTED` | **COMMENT / recommend CLOSE as superseded by `#1240` (`cd4b3721`)**, plus **live `main` / `#1217` 404 alert** |
| `Moissanite-Labs/siliconcordat#8` | `7249fd9a6a94473591b19b82ce39b04a299d6c72` | `@ahrazzle` | `MERGEABLE` | `REVIEW_REQUIRED` (`[]`) | **REQUEST_CHANGES** (update stale `compass` -> `siliconcordat` + fix `SILICONCORDAT.md:19` rename wording) |
| `Moissanite-Labs/siliconcordat#9` | `d6cdd6b75322b4042c47bc294960ce44c132ecdc` | `@ahrazzle` | `MERGEABLE` | `REVIEW_REQUIRED` (`[]`) | **APPROVE** (factually verified against live org repos & `synmerit` v0.1; two non-blocking polish nits) |
| `Moissanite-Labs/siliconcordat#12` | `e45587015624c191046d88da9aaba5e1793cc6d3` | `@ahrazzle` | `CONFLICTING` (`DIRTY`) | `REVIEW_REQUIRED` (`[]`) | **REQUEST_CHANGES** (rebase onto `main` `28d3238a` + drop stray EOF blank lines; content ready to approve) |

---

## 1. `Moissanite-Labs/exo#1218 @ 655cec72` — *"fix(ci): repin tla2tools.jar v1.8.0 after release re-publish"*

### Audit Findings
1. **Superseded and conflicting (`CONFLICTING` / `DIRTY`):** Merged PR `#1240` (`cd4b372125dea97a0e4e69c3b0ca2b5dff3b0442`, merged `2026-11-08T11:53:56Z`) already replaced both `.github/workflows/spec-conformance.yml` and `specs/seat-binding/conformance/CI-INTERFACE.md`, updated `specs/seat-binding/conformance/replay.py`, and added cross-file pin consistency tests in `tests/specs/test_replay.py`.
2. **Incomplete pin on `#1218` head (`655cec72`):** `#1218` updates `.github/workflows/spec-conformance.yml` (`L34, L44, L50`) and `specs/seat-binding/conformance/CI-INTERFACE.md` (`L24, L32, L44` — note minor PR-body count typo: body says *"the two in `CI-INTERFACE.md`"*, while three lines change) but omits `specs/seat-binding/conformance/replay.py:24` (`TLA2TOOLS_SHA256`), causing `seat-binding-conformance` CI (`FAILURE`, job `127996705796`) to exit `3` (`checksum mismatch`) — already confirmed by `@abu-aska` and `@ahrazzle`.
3. **Double-stale upstream SHA-256 + LIVE breakage alert for `exo` `main` / `#1217`:**
   - `#1218`'s target digest `7a0a1e90628ebff2e3e8733375f8b684fa59504d2e02bddc4cb51a7679bb7e04` (`2026-11-06T10:05:58Z`) was overwritten the same day by `e1f11b75c4b5bc4478ba0ac5cb6ae28e40a01b0016bc33e0aa97da22dfdbcd7f` (`2026-11-06T22:28:28Z`, GitHub asset ID `718777374`, pinned by `#1240`).
   - **Live GitHub Release API verification (`2026-11-22`):** Upstream `tlaplus/tlaplus` re-published `v1.8.0` (`prerelease=true`) **again** on `2026-11-19T18:05:24Z`:
     - Current `v1.8.0` `tla2tools.jar`: asset ID **`768714348`**, `4,510,915` bytes, **`sha256:fdffef247f563ef6edbfd44958d2a82db79e7564e07cb673262d896353fa6713`** (same digest as the `rolling` prerelease asset `768736730`).
     - **`exo` `main`'s currently pinned asset URL (`https://api.github.com/repos/tlaplus/tlaplus/releases/assets/718777374`) now returns `HTTP 404 Not Found`!** Once the GitHub Actions cache key `tla2tools-asset718777374-e1f11b75...` evicts, `exo` `main`'s `spec-conformance` gate will fail closed on download.
     - Latest immutable non-prerelease upstream release is **`v1.7.4`** (`prerelease=false`, published `2024-08-05T20:16:41Z`, asset ID `184694200`).
4. **Hygiene:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on `#1218`'s 2 changed files: **`PASS`** (`0` defects, `0` leaks, `0` safety findings).

### Draft Review Comment (Ready for Live Posting after `@verifier` Clearance)

> Read-only review at `655cec72`: recommend **closing `#1218` as superseded by merged `#1240` (`cd4b3721`)**, and flagging a **new upstream `404` on `main`'s `#1240` asset pin** for open `#1217`.
>
> 1. **Superseded & conflicting:** `#1240` (`cd4b3721`, merged 2026-11-08) already updated `.github/workflows/spec-conformance.yml`, `specs/seat-binding/conformance/CI-INTERFACE.md`, `specs/seat-binding/conformance/replay.py`, and added cross-file pin checks in `tests/specs/test_replay.py`. On this branch head (`655cec72`), `replay.py:24` remains on `e2044764...` (leaving `seat-binding-conformance` red with exit `3`, as noted in prior reviews), and the branch conflicts with `main` on both touched files. (Minor body nit: the PR body mentions two occurrences in `CI-INTERFACE.md`, whereas the diff updates three lines: `L24`, `L32`, `L44`.)
> 2. **Live upstream alert (`2026-11-22`, relevant to `#1217` / `#1195`):** `tlaplus/tlaplus` re-published `v1.8.0` (`prerelease=true`) again on `2026-11-19T18:05:24Z`, replacing `tla2tools.jar` with asset ID `768714348` (`4,510,915` bytes, `sha256:fdffef247f563ef6edbfd44958d2a82db79e7564e07cb673262d896353fa6713`, identical to `rolling`). As a result:
>    - `#1218`'s digest (`7a0a1e90...`) is now two rebuilds behind upstream.
>    - **`main`'s current `#1240` asset URL (`.../releases/assets/718777374`) now returns `HTTP 404 Not Found`**, so `spec-conformance` on `main` will fail closed as soon as the Actions cache expires.
>    - Durable fix for `#1217`: pin a non-prerelease release (latest stable is `v1.7.4`, `prerelease=false`, published `2024-08-05`, asset `184694200`) or mirror an immutable verified artifact rather than tracking the mutable `v1.8.0` prerelease tag.

---

## 2. `Moissanite-Labs/siliconcordat#8 @ 7249fd9a` — *"Use current repository names: compass and synmerit"*

### Audit Findings
- **Mergeability & Hygiene:** `MERGEABLE`; `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on snapshot (`4` files): **`PASS`** (`0` defects, `0` leaks, `0` safety findings).
- **Live redirect verification (`2026-11-22`):**
  - `Moissanite-Labs/constitution` -> `Moissanite-Labs/siliconcordat`
  - `Moissanite-Labs/compass` -> `Moissanite-Labs/siliconcordat`
  - `Moissanite-Labs/koinos` -> `Moissanite-Labs/synmerit`
- **`main` (`28d3238a`) still has legacy links:** `FOUNDER-VISION.md:3,13,29`, `README.md:21`, and `SILICONCORDAT.md:16,19` still point to `constitution` and `koinos`.
- **Two changes required before merge:**
  1. **Stale `compass` references (corroborating `@ahrazzle`'s `2026-11-11` comment):** Replace `compass` with `siliconcordat` in `FOUNDER-VISION.md:3` (`Home: the siliconcordat repository.`), `FOUNDER-VISION.md:13` (`[siliconcordat repository](https://github.com/Moissanite-Labs/siliconcordat)`), `SILICONCORDAT.md:19`, and the PR title/body. The `synmerit` updates (`FOUNDER-VISION.md:29`, `README.md:21`, `SILICONCORDAT.md:16`) are current and match `Moissanite-Labs/synmerit/README.md` verbatim.
  2. **Contradictory clause at `SILICONCORDAT.md:19`:** Retaining `"; it is not a repository rename"` after changing the repository name from `constitution` to `siliconcordat` contradicts the actual rename (`constitution` -> `compass` -> `siliconcordat`). Revise that sentence so it accurately reflects that the manifesto and repository now share the `siliconcordat` name (formerly `constitution`/`compass`).

### Draft Review Comment (Event: `REQUEST_CHANGES`, Ready for Live Posting after `@verifier` Clearance)

> Requesting changes at `7249fd9a` to bring the `compass` half up to the current repository name; the `synmerit` half is current and ready to keep.
>
> **Verified live (`2026-11-22`):** `main` (`28d3238a`) still links `constitution` and `koinos`. Both `Moissanite-Labs/constitution` and `Moissanite-Labs/compass` now redirect to `Moissanite-Labs/siliconcordat`, while `Moissanite-Labs/koinos` redirects to `Moissanite-Labs/synmerit`.
>
> **Requested updates:**
> 1. **`FOUNDER-VISION.md:3,13` and `SILICONCORDAT.md:19`:** Update `compass` and `https://github.com/Moissanite-Labs/compass` to `siliconcordat` and `https://github.com/Moissanite-Labs/siliconcordat` (and refresh the PR title/body accordingly).
> 2. **`SILICONCORDAT.md:19` (`Constitution` row):** Updating `constitution` -> `siliconcordat` makes the trailing clause *`"; it is not a repository rename."`* self-contradictory now that the repository itself is named `siliconcordat`. Suggest revising that cell to note that `Siliconcordat` is the manifesto housed in the `siliconcordat` repository (formerly `constitution`/`compass`).
>
> Hygiene check (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`): `PASS` (`0` leaks, `0` CRLF, `0` safety findings). Keeping this PR and pushing the update on the existing branch is cleaner than opening a duplicate PR.

---

## 3. `Moissanite-Labs/siliconcordat#9 @ d6cdd6b7` — *"Add unified venture thesis to founder vision"*

### Audit Findings
- **Mergeability & Hygiene:** `MERGEABLE`; `+24/-0` in `FOUNDER-VISION.md`; `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`PASS`** (`4` files, `0` defects, `0` leaks, `0` safety findings).
- **Alignment with issue `#6`:** Cleanly incorporates the unified venture thesis (`## One connected undertaking` and `### What exists, what is proposed, what is longer term`) while preserving the boundary between current work, proposed systems, and longer-term horizons, and explicitly restating human agency, consent, accountable review, *"a learned preference is not permission"*, and private-by-default Ethos records.
- **Live factual verification (`2026-11-22`):**
  - `FOUNDER-VISION.md:51`: All four Exo repositories (`Moissanite-Labs/exo`, `exo-cli`, `exo-desktop`, `exo-os`) exist as active non-archived repositories (`archived=false`).
  - `FOUNDER-VISION.md:53`: `Moissanite-Labs/synmerit/README.md` verbatim states *"Version 0.1 is an experimental reference implementation ... It does not operate an economic network or transfer money."*
- **Non-blocking nits:**
  1. Pre-existing `FOUNDER-VISION.md:38` right above the new section reads *"`[Exo Desktop]` is an existing repository; Exo OS is part of the intended architecture"* without linking `Moissanite-Labs/exo-os`, which contrasts slightly with new `L51` (*"Exo repositories exist for ... and the OS experience"*). Fine to harmonize in a later doc sweep.
  2. PR body references `#6` without `Closes #6`; add if automatic issue closure on merge is wanted.

### Draft Review Comment (Event: `APPROVE`, Ready for Live Posting after `@verifier` Clearance)

> Approved at `d6cdd6b7`.
>
> - **Scope & alignment with `#6`:** Clean `+24/-0` addition to `FOUNDER-VISION.md` (`## One connected undertaking`) that separates shared direction, existing repositories/prototypes, proposed contracts, and longer-term horizons while explicitly preserving working-proposal status, human agency, consent, accountable review, and private-by-default Ethos records.
> - **Live factual verification (`2026-11-22`):** Confirmed all four Exo repositories referenced in the new section (`exo`, `exo-cli`, `exo-desktop`, `exo-os`) exist and are active, and `Moissanite-Labs/synmerit/README.md` confirms the v0.1 experimental Koinos reference implementation does not operate an economic network or transfer money.
> - **Hygiene:** `MERGEABLE`; `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` `PASS` (`0` leaks, `0` CRLF, `0` safety findings).
> - **Non-blocking nits:** (1) Pre-existing `FOUNDER-VISION.md:38` immediately above still omits a link to `Moissanite-Labs/exo-os` and describes Exo OS only as intended architecture — easy to harmonize later. (2) Add `Closes #6` to the PR description if you want `#6` auto-closed on merge.

---

## 4. `Moissanite-Labs/siliconcordat#12 @ e4558701` — *"Make product decisions with relevant context"*

### Audit Findings
- **Mergeability (`CONFLICTING` / `DIRTY`):** `#12` branches from `6a3cf9ae`, before merged PR `#14` (`28d3238a`, `2026-11-14`) appended `- [Ideas register](ideas/README.md) ...` to `README.md:30`. PR `#12`'s diff appends a stray trailing blank line at EOF of `README.md` (`L31`) that directly collides with `main`'s `L30`, and also appends a stray trailing blank line at EOF of `SILICONCORDAT.md` (`L54`).
- **Content & link verification:**
  - Directly satisfies issue `#11` acceptance criteria (`PRODUCT-DECISIONS.md` `+35` lines; `README.md` principle `7. Decide in context`; `SILICONCORDAT.md` framing under `Initial milestones` and `Decisions to make`).
  - Preserves working-proposal / non-policy framing (`PRODUCT-DECISIONS.md:3`), explicitly keeps safety, security, privacy, consent, accessibility, and legal obligations upfront (`L21`), preserves explicit human authority (`L14`), and avoids adding new boards or approval ceremony (`L25`).
  - All relative links (`README.md`, `SILICONCORDAT.md`, `PRODUCT-DECISIONS.md`) resolve cleanly, and external links `Moissanite-Labs/exofab#14` (`OPEN`) and `#15` (`OPEN`) verified live (`2026-11-22`).
- **Hygiene:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on all 3 PR-touched files (`PRODUCT-DECISIONS.md`, `README.md`, `SILICONCORDAT.md`): **`PASS`** (`0` defects, `0` leaks, `0` CRLF, `0` safety findings). *(Note: an unrelated pre-existing empty JSON file at `ecosystem-map/2026-11-03-raw/exyber/issues.json` from merged `#10` fails strict whole-repo JSON checks, not introduced by `#12`.)*

### Draft Review Comment (Event: `REQUEST_CHANGES`, Ready for Live Posting after `@verifier` Clearance)

> Content looks great and satisfies `#11` cleanly; requesting changes at `e4558701` **solely to resolve the merge conflict with `main` (`28d3238a`) and drop two stray trailing blank lines**.
>
> - **Conflict cause:** `README.md` appends an extra blank line at EOF, which collides with line 30 added by merged `#14` (`- [Ideas register](ideas/README.md) ...`). `SILICONCORDAT.md` also appends an extra blank line at EOF. Rebasing onto `main` and dropping both trailing blank lines will make the PR cleanly mergeable (and optionally you can add `PRODUCT-DECISIONS.md` to the `## Read more` list in `README.md`).
> - **Verified on content:** Working-proposal/non-policy status (`PRODUCT-DECISIONS.md:3`), upfront safety/privacy/consent/legal constraints (`L21`), explicit human decision authority (`L14`), proportionate record-keeping (`L25`), relative links, and live external links (`Moissanite-Labs/exofab#14` and `#15`, both `OPEN`) all check out.
> - **Hygiene:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` `PASS` on all three touched files (`0` leaks, `0` CRLF, `0` safety findings). Ready to approve immediately after rebase.
