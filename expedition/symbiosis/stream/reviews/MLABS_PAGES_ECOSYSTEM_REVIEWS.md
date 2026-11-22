# Independent Clean-Room Reviews: `Moissanite-Labs` Open Pages & Ecosystem PRs (`weft-eido#23`, `exofab#20`, `synbios#63`, `.github#5`)

- **Visibility Check (Public Hygiene Gate):** All `4/4` repositories verified **`isPrivate=False` (`PUBLIC`)** via GitHub API (`Moissanite-Labs/weft-eido`, `Moissanite-Labs/exofab`, `Moissanite-Labs/synbios`, `Moissanite-Labs/.github`). All review bodies cite public repository artifacts only.

## Disposition Summary

| PR | Head SHA (`base -> live main`) | Visibility & Mergeability | `GHA_DIFF` | Recommended Event | Key Verdict |
|---|---|---|---|---|---|
| `Moissanite-Labs/weft-eido#23` | `6ef728fc` (`be276652 -> be276652`) | `PUBLIC`, `MERGEABLE` (`MERGE_TREE_RC=0`) | `+1/-0` (`pages.yml`) | `COMMENT` | Clean 1-line CNAME workflow fix (`audit-check PASS`, SHA-pinned actions), blocked solely by failing **`dco`** check (missing `Signed-off-by:` trailers on all 3 commits). |
| `Moissanite-Labs/exofab#20` | `8adbd749` (`75bfc673 -> 1e103c73`) | `PUBLIC`, `MERGEABLE` (`MERGE_TREE_RC=0`) | `+50/-0` (`pages.yml`) | `APPROVE` | Clean `8`-file static Crystal Lattice demo: `8/8` `audit-check PASS`, SHA-pinned least-privilege workflow, `node scripts/check-demo.cjs` & inline JS `node --check` PASS, zero remote CDNs, all `6` `innerHTML` uses audited (user note escaped), CI `check` green. |
| `Moissanite-Labs/synbios#63` | `d1c90803` (`1646026a -> 85583494`) | `PUBLIC`, **`CONFLICTING`** (`MERGE_TREE_RC=1`) | `0` | `REQUEST_CHANGES` | Strong rebuild (`26/26` mission tests across 3 modes, `101` discover OK, zero external CDNs/`innerHTML`), but conflicts with `main @ 85583494` in `web/index.html` & `web/src/main.tsx` and reintroduces `8` visible web em dashes removed by `#65`/`#66`. |
| `Moissanite-Labs/.github#5` | `1b0ad0fd` (`6eb52ad1 -> 23b1282b`) | `PUBLIC`, **`CONFLICTING`** (`MERGE_TREE_RC=1`) | `0` | `REQUEST_CHANGES` | Clean at `2026-11-04` snapshot (`4/4` `audit-check PASS`, `check_site.py` 3-mode `-I` PASS), but **`4/4` files conflict** with `main @ 23b1282b` and are largely superseded by merged PRs `#6`, `#10`, and `#11`. |

---

## PR 1 — `Moissanite-Labs/weft-eido#23` (`6ef728fc5b14964168035a556855b92600d253b6`)

**Recommended GitHub Review Event:** `COMMENT`

### Ready-to-Post Review Body

Clean, minimal workflow change: `.github/workflows/pages.yml:28` adds `echo "eido.askaconsult.com" > _site/CNAME` so future Pages deploys preserve the primary custom domain.

#### Verification
- Merge tree is clean against `main @ be276652` (`GHA` diff is strictly `+1/-0`), all `4/4` workflow actions (`actions/checkout`, `actions/configure-pages`, `actions/upload-pages-artifact`, `actions/deploy-pages`) are pinned by full 40-character commit SHA, static hygiene/safety scan passes with zero findings, and `test`, `Analyze (actions)`, `Analyze (javascript-typescript)`, and `CodeQL` are green.
- The PR description transparently records the remaining Cloudflare token-scope blocker for the three alt-domain redirects (`eido.w3ft.org`, `eido.siliconcordat.com`, `eido.siliconcordat.org`).

#### Blocking Item Before Merge
- The **`dco` status check is `FAILURE`** because none of the three commits (`7979626b`, `cd08117f`, `6ef728fc`) includes a `Signed-off-by:` trailer. Squashing/re-signing with `git commit -s` will turn DCO green and clear this for approval and merge.

---

## PR 2 — `Moissanite-Labs/exofab#20` (`8adbd749693f227fcbe65d5a660d5fae1d428edc`)

**Recommended GitHub Review Event:** `APPROVE`

### Ready-to-Post Review Body

Verified locally at `8adbd749693f227fcbe65d5a660d5fae1d428edc` (`8` files, `+899/-0`, clean merge tree against `main @ 1e103c73`):

- **Static checks & syntax:** `node --check scripts/check-demo.cjs`, `node --check scripts/test-demo.cjs`, `node --check` on the extracted `18,424`-character (`18,476`-byte) inline `<script>` in `site/index.html`, and `node scripts/check-demo.cjs` (`Demo syntax, unique IDs, anchors, local-only assets, no networking/storage, synthetic labels: passed`) all pass cleanly. All `8/8` files pass static hygiene and safety scanning with zero findings.
- **Zero external CDNs & XSS audit:** `site/index.html` makes zero remote font/CDN requests (only the SVG namespace URI and GitHub repo/PR provenance links). Audited all `6` `innerHTML` assignments (`site/index.html:568, 610, 665, 676, 693, 701`): five render fixed template/node markup and `L701` (the sole user-input path, `#why`) explicitly HTML-escapes `[<&>]`, matching the `<img src=x onerror=alert(1)>` Playwright assertion in `scripts/test-demo.cjs:16,24`.
- **Workflow security (`.github/workflows/pages.yml`):** Top-level `permissions: { contents: read }`, `pages: write` / `id-token: write` scoped strictly to the `deploy` job (`if: github.ref == 'refs/heads/main' && github.event_name != 'pull_request'`), `persist-credentials: false`, all `4/4` actions pinned by full commit SHA, and isolated integrity-locked `scripts/demo-tests/package-lock.json` (`playwright 1.62.1`) installed with `--ignore-scripts`. CI `check` job is green (`deploy` skipped on PR). *(Playwright browser suite was not re-run locally; verified via the passing CI `check` run and local static checks.)*
- **Honest scope framing:** `site/README.md` clearly distinguishes this synthetic static demo and its unsigned JSON log from the loopback hub and credits design provenance from `#17`.

Ready to merge!

---

## PR 3 — `Moissanite-Labs/synbios#63` (`d1c90803f2ff1967f041db059653c259c628456d`)

**Recommended GitHub Review Event:** `REQUEST_CHANGES`

### Ready-to-Post Review Body

Strong mission-control rebuild with clean test coverage at `d1c90803f2ff1967f041db059653c259c628456d`:

- **Verified offline:** `tests/test_mission.py`, `tests/test_mission_cli.py`, and `tests/test_mission_server.py` pass **`26/26 OK`** across `python3 -B`, `python3 -O -B`, and `python3 -B -W error`; full `unittest discover -s tests` passes **`101 OK (skipped=7)`** under `-O -B`. Zero `.github/` changes, zero external CDN dependencies, zero `innerHTML` / `dangerouslySetInnerHTML` in `web/src/mission/`, and zero bare `assert`s or leaks across all `27` files. *(Note: `docs/mission-control.md:28` contains a standard tilde-prefixed macOS Application Support directory example in the state-directory table—purely benign documentation.)*

Two rebase/consistency blockers against current `main @ 85583494` need resolution before merge:

1. **Merge conflicts on `2` files (`git merge-tree` exit 1 vs. `main @ 85583494`):**
   - `web/index.html` and `web/src/main.tsx` conflict with commits landed after base `1646026a` (`113a864` Open Graph metadata & preview card, PR `#65` `d842bd4` removing em dashes from visible copy, and PR `#66` `8558349` removing em dashes from GitHub Pages visible copy).
2. **Em-dash copy alignment with merged `#65`/`#66`:**
   - When rebasing onto `main @ 85583494`, please preserve `main`'s Open Graph tags in `web/index.html` and replace the `8` visible web em dashes (`—`) currently in `web/index.html` (`3`), `web/src/mission/MissionControl.tsx` (`3`), `web/src/mission/CrystalLattice.tsx` (`1`), and `web/src/LegacyForge.tsx:572` (`1`) — plus `2` in changed docs (`README.md:96`, `docs/design/crystal-lattice.md:3`) — so visible copy stays aligned with `#65`/`#66`.

---

## PR 4 — `Moissanite-Labs/.github#5` (`1b0ad0fdc98dbf79821ab35aff4ecf9cf4614df2`)

**Recommended GitHub Review Event:** `REQUEST_CHANGES`

### Ready-to-Post Review Body

At its `2026-11-04` snapshot (`1b0ad0fd`), the static site is well-formed: all `4/4` files pass hygiene/safety scanning, `python3 scripts/check_site.py` passes across `-I -B`, `-I -O -B`, and `-I -B -W error` (`1 HTML pages; local links, anchors, CSS assets, and SVGs resolve`), and `0` of `19` local/anchor refs (out of `50` total `href`/`src` refs, `31` external) in `docs/index.html` are broken.

However, this PR is now superseded and cannot merge cleanly as-is:

1. **All `4/4` files conflict with `main @ 23b1282b` (`git merge-tree` exit 1):** `README.md`, `docs/index.html`, `docs/styles.css`, and `profile/README.md` all conflict with five commits landed on `main` since base `6eb52ad1` — including PR `#6` (`a42df12`: ecosystem map, Weft, Siliconcordat, champagne accent), `a840ba5` (Siliconcordat public repo link), PR `#10` (`db0f6d3`: `razi-cells` research pages), `b5bd80b` (Open Graph preview card), and PR `#11` (`23b1282`: linking Weft and its repositories).
2. **Stale ecosystem snapshot & staging URL:** As `@razi-exo` noted on `2026-11-09`, `#5` predates Weft, `razi-cells`, and the public Siliconcordat links now live on `main`; additionally, `README.md:41` links to personal staging URL `https://ahraz-staging.vercel.app/work`.

**Recommendation:** Either close `#5` as superseded by `#6`, `#10`, and `#11`, or rebase onto `main @ 23b1282b` keeping only any maturity-label / Compass nuances not already live on `main` (and dropping the `ahraz-staging.vercel.app` link).
