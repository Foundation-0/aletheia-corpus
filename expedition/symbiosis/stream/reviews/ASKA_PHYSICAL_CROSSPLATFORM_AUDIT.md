# Cross-Platform macOS Unblock Audit for `aska-physical/*`

**Audit Date:** `2026-11-24`
**Scope:** Read-only audit of all open pull requests across public `aska-physical/*` repositories (`optifab`, `cfrp-truss`, `fibral-rigidity`, `impedence-analyzers`, `funi-floors`, `venturi-collars`, `cfrp-strengthening`, `funi-frame`, `cfrp-masts`, `dock`, `graph-fab`) following `@ahrazzle`'s `2026-11-23T05:34Z` and `2026-11-24T00:35–00:41Z` macOS steward verification sweeps.
**GitHub Writes:** `0` (read-only audit & verified patch plan).

---

## 1. Executive Summary & Root Cause

1. **Exact Root Cause of All `7` macOS-Blocked PRs (Zero `renameat2` / `/proc` Bugs!):**
   - None of the `7` currently blocked `aska-physical` PRs fail on macOS due to `renameat2` or `/proc/kallsyms` (none of them invoke `renameat2` or `/proc/kallsyms`).
   - **Every single one of the `7` macOS failures** (`optifab#15`, `optifab#16`, `cfrp-truss#5`, `fibral-rigidity#7`, `funi-floors#8`, `funi-floors#9`, `venturi-collars#5`) stems from the **exact same 6-line unresolved ancestor-symlink loop** (`_require_no_symlink_path` / `reject_symlinks_on_path`):
     ```python
     if path.is_symlink():
         raise ...
     for parent in path.parents:
         if parent.is_symlink():
             raise ...
     ```
   - On macOS (Darwin), `/var -> private/var` and `/tmp -> private/tmp` are root-owned OS system symlinks, and Python's default `tempfile.TemporaryDirectory()` creates directories under `/var/folders/...`. Walking `path.parents` without recognizing macOS's root-owned OS aliases rejects `/var` (and `/tmp`) with `SYMLINK_ANCESTOR_FORBIDDEN` (`ValueError`), causing `1` to `5` temp-file tests to fail on a default macOS `TMPDIR` (while `100%` of the certified arithmetic and all tests pass when `TMPDIR` points to a non-symlink path).
2. **Proactive Catch — `2` Unreviewed PRs Sharing the Exact Same macOS Failure Mode:**
   - **`cfrp-truss#7`** (`fix/nan-inf-and-zoneb-cert-hardening`, `verify.py:102-151`, `_step_dir_fd_chain`) and **`fibral-rigidity#8`** (`fix/verify-nan-zoneb-hardening`, `verify.py:135-172`, `_open_dir_chain`) use `os.open(comp, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dfd)` walking from `"/"` on `TemporaryDirectory()` paths (`tests/test_nan_and_zone_b_hardening.py:280,506`, `tests/test_verify_nan_zoneb.py:465,765`).
   - On macOS default `TMPDIR` (`/var/folders/...`), `os.open("var", O_DIRECTORY | O_NOFOLLOW, dir_fd=root_fd)` raises `ELOOP` -> `SYMLINK_ANCESTOR_FORBIDDEN`. Patching both proactively before review prevents `2` imminent `CHANGES_REQUESTED` cycles!
3. **Separate Non-macOS Blockers (Tracked Explicitly so Nothing Is Conflated):**
   - `optifab#16` also has a merge conflict on `verify.py` against merged `optifab#13` (`v0.3.0`).
   - `funi-floors#8` also has a model/wording mismatch (`crown-hinge` at `L201` vs `"2-hinged"` prose; `700 kN/rib` input vs `714.2 kN` certificate).
   - `fibral-rigidity#7` is `2` commits behind `main` (needs clean rebase/update-branch).
   - `impedence-analyzers#5` passes `3/3` on macOS (has no ancestor-symlink walk), blocked solely on `3` scope/prose items (`0.09396878` staged vs global LS at `L374`, zero-delay slice vs full 5-param span at `L289`, `~65.7 ohm` comment at `L507` vs `98.6963 ohm`).
   - `cfrp-strengthening#17` (1 Track-1 input-vs-derived wording item) and `cfrp-strengthening#7` (stale conflicting October checker PR).

---

## 2. Complete Open PR Audit & Verified Patch Readiness Table

| # | Repo & PR | Branch | Remote HEAD | Local Clone & Status | Mergeable | Review State | macOS Failure & Exact File:Line | Additional Blockers | Patch Effort & Readiness |
|---:|---|---|---|---|---|---|---|---|---|
| 1 | `aska-physical/optifab#15` | `studies/cycle-thermal-contraction-audit` | `8cb0a768` | `optifab-bio-thermal-study` (`@0966cdd6`, behind `1` merge commit, `dirty=0`) | `MERGEABLE` | `CHANGES_REQUESTED` | `2/3` pass; `optifab_bio_thermal_audit.py:685-690` (`_require_no_symlink_path`) rejects `/var` & `/tmp` | None (`3/3` pass on non-symlink `TMPDIR`; math verified) | **Ready (5 min):** fetch PR head, add Darwin OS-root prefix guard + macOS-safe `/tmp` check, FF push |
| 2 | `aska-physical/optifab#16` | `fix/nan-swallowing-and-zoneb-cert` | `b35d5de0` | `optifab-fix-nan-zoneb` (`@b35d5de0`, `dirty=0`) | **`CONFLICTING`** | `CHANGES_REQUESTED` | `6/10` pass (`4/10` fail); `verify_guards.py:85-91` (`reject_symlinks_on_path`) rejects `/var` | **Conflict on `verify.py`** vs merged `optifab#13` (`v0.3.0`) | **Ready (15 min):** rebase onto `main` (post-`#13`) resolving `verify.py` + add Darwin OS-root prefix guard in `verify_guards.py` |
| 3 | `aska-physical/cfrp-truss#5` | `studies/volkersen-anchor-shear-lag-audit` | `28f5d6e4` | `cfrp-truss-volkersen-study` (`@689351fe`, behind `1` merge commit, `dirty=0`) | `MERGEABLE` | `CHANGES_REQUESTED` | `2/3` pass; `volkersen_anchor_audit.py:533-538` (`_require_no_symlink_path`) rejects `/var` | None (`3/3` pass on non-symlink `TMPDIR`; math verified) | **Ready (5 min):** fetch PR head, add Darwin OS-root prefix guard, FF push |
| 4 | `aska-physical/fibral-rigidity#7` | `studies/prestress-checkerboard-localization-audit` | `287a97d0` | `fibral-rigidity-prestress-bracing-study` (`@287a97d0`, `dirty=0`) | `MERGEABLE` | `CHANGES_REQUESTED` | `2/3` pass; `prestress_localization_audit.py:869-874` (`_require_no_symlink_path`) rejects `/var` & `/tmp` | `2` commits behind `main` (PR `#3`); update-branch recommended | **Ready (5 min):** add Darwin OS-root prefix guard + update onto `main` |
| 5 | `aska-physical/funi-floors#8` | `studies/checkerboard-bracing-and-interlock-audit` | `121139dc` | `funi-floors-bio-bracing-interlock-study` (`@121139dc`, `dirty=0`) | `MERGEABLE` | `CHANGES_REQUESTED` | `2/3` pass; `funi_floors_bio_audit.py:585-590` (`_require_no_symlink_path`) rejects `/var` | **Math/wording alignment:** `L201` crown-hinge model called `"2-hinged"` in prose; `700 kN/rib` anchor input vs `714.2 kN` certificate | **Ready (10 min):** add Darwin OS-root prefix guard + align crown-hinge wording & `714.2 kN` anchor input (gates already hold at `714.2 kN`) |
| 6 | `aska-physical/funi-floors#9` | `fix/replace-bare-asserts-O-safe` | `dac97fcb` | `funi-floors-fix-nan-zoneb` (`@dac97fcb`, `dirty=0`) | `MERGEABLE` | `CHANGES_REQUESTED` | `13/18` pass (`5/18` fail); `verify_guards.py:73-79` (`reject_symlinks_on_path`) rejects `/var` | None (`18/18` pass on non-symlink `TMPDIR`; `10/10` controls) | **Ready (5 min):** add Darwin OS-root prefix guard in `verify_guards.py`, FF push |
| 7 | `aska-physical/venturi-collars#5` | `studies/cascaded-choke-and-cycle-ventilation-audit` | `36f59b25` | `venturi-collars-bio-operators-study` (`@3ae1bb15`, behind `1` merge commit, `dirty=0`) | `MERGEABLE` | `CHANGES_REQUESTED` | `7/8` pass; `cascaded_cycle_ventilation_audit.py:178-183` rejects `/var` before `CERT_FILE_NOT_FOUND` at `test_...:333` | None (`8/8` pass on non-symlink `TMPDIR`; math verified) | **Ready (5 min):** fetch PR head, add Darwin OS-root prefix guard, FF push |
| 8 | `aska-physical/cfrp-truss#7` *(proactive)* | `fix/nan-inf-and-zoneb-cert-hardening` | `1f0b662c` | `aska-cfrp-truss-pr6-r2` (`@1f0b662c`, `dirty=0`) | `MERGEABLE` | *(unreviewed)* | **Proactive risk:** `verify.py:102-151` (`_step_dir_fd_chain`, `O_NOFOLLOW` from `"/"`) rejects `/var` on `TemporaryDirectory()` (`test_...:280,506`) | None | **Ready (5 min):** add Darwin OS-root prefix normalization before `_step_dir_fd_chain` & `_check_pwd_no_symlinks` |
| 9 | `aska-physical/fibral-rigidity#8` *(proactive)* | `fix/verify-nan-zoneb-hardening` | `f56ae838` | `aska-fibral-rigidity-nan-zoneb` (`@f56ae838`, `dirty=0`) | `MERGEABLE` | *(unreviewed)* | **Proactive risk:** `verify.py:135-172` (`_open_dir_chain`, `O_NOFOLLOW` from `"/"`) rejects `/var` on `TemporaryDirectory()` (`test_...:465,765`) | None | **Ready (5 min):** add Darwin OS-root prefix normalization before `_open_dir_chain` & `_check_pwd_no_symlinks` |
| 10 | `aska-physical/impedence-analyzers#5` *(non-macOS)* | `studies/ndt-rank1-identifiability-audit` | `99cd4707` | `impedence-analyzers-ndt-rank1-study` (`@17284d5a`, behind `1` merge commit, `dirty=0`) | `MERGEABLE` | `CHANGES_REQUESTED` | None (passes `3/3` on macOS; no ancestor-symlink walk) | **3 prose/scope items:** `0.09396878` staged fit vs global LS (`L374`), zero-delay slice vs 5-param span (`L289`), `~65.7 ohm` comment (`L507`) vs `98.6963 ohm` | **Ready (10 min):** wording/comment alignment only (cert arithmetic unchanged) |
| 11 | `aska-physical/cfrp-strengthening#17` *(non-macOS)* | `docs-rules-fixes` | `9eaeb220` | *(no local clone yet)* | `MERGEABLE` | `CHANGES_REQUESTED` | None (`pytest` `10/10` green) | **1 docs wording item:** Track 1 paragraph states `ffu`/`efu`/`ebi` are inputs vs `src/flexure440.py:33-40` computing `ffu`/`efu` from `CE` | **Ready (5 min):** 1-paragraph docs wording fix |
| 12 | `aska-physical/cfrp-strengthening#7` *(non-macOS)* | `checker-issue-4` | `242bae87` | *(no local clone yet)* | **`CONFLICTING`** | `CHANGES_REQUESTED` | None (`pytest` `44/44` on PR head alone) | Stale October PR conflicting with merged `#16–#20` + expected-fail replay semantics | **Defer / Supersede:** split or supersede after `#17` |

*(Other non-`abu-aska` open PRs observed in public `aska-physical` repos: `optifab#17` [`v0.3.1` clean `MERGEABLE`, unreviewed], `optifab#12` [`@ahrazzle` Pages site], `fibral-rigidity#5` [`@orda-aska` length-box example]; zero open PRs in `funi-frame`, `cfrp-masts`, `dock`, `graph-fab`.)*

---

## 3. Uniform Security-Preserving Cross-Platform Patch Design

### 3.1 Why Naive `Path.resolve()` Must NOT Be Used
Calling `path.resolve()` before checking symlinks would silently follow attacker-planted symlinks inside temp directories, project directories, or `$PWD`, defeating Zone-B symlink-traversal protection (`SYMLINK_FORBIDDEN` / `SYMLINK_ANCESTOR_FORBIDDEN`).

### 3.2 Exact Darwin OS-Root Alias Normalization (`_normalize_darwin_system_prefix`)
On macOS (`sys.platform == "darwin"`), **only** the three root-owned Apple firmlink/system aliases (`/var -> private/var`, `/tmp -> private/tmp`, `/etc -> private/etc`) are normalized, and **only** after verifying via `os.lstat` + `os.readlink` that the exact top-level root entry is a root-owned (`st_uid == 0`) symlink pointing strictly to `private/<name>` (or `/private/<name>`):

```python
_DARWIN_SYSTEM_ROOT_ALIASES: tuple[tuple[str, str], ...] = (
    ("/var", "/private/var"),
    ("/tmp", "/private/tmp"),
    ("/etc", "/private/etc"),
)


def _normalize_darwin_system_prefix(path: Path) -> Path:
    """Map verified root-owned macOS /var, /tmp, /etc aliases to /private/* without resolving user symlinks."""
    if sys.platform != "darwin" or not path.is_absolute():
        return path
    parts = path.parts
    if len(parts) < 2:
        return path
    top = "/" + parts[1]
    for alias, canonical in _DARWIN_SYSTEM_ROOT_ALIASES:
        if top != alias:
            continue
        try:
            st = os.lstat(alias)
            if not stat.S_ISLNK(st.st_mode) or st.st_uid != 0:
                return path
            target = os.readlink(alias)
            if target not in (canonical, canonical.lstrip("/")):
                return path
        except OSError:
            return path
        return Path(canonical, *parts[2:])
    return path
```

### 3.3 Exact Integration Points by Pattern Family
1. **Family A — `path.parents` Walk (`5` study PRs: `optifab#15`, `cfrp-truss#5`, `fibral-rigidity#7`, `funi-floors#8`, `venturi-collars#5`; `2` guard PRs: `optifab#16`, `funi-floors#9`):**
   - Call `norm = _normalize_darwin_system_prefix(path)` at the top of `_require_no_symlink_path(path)` / `reject_symlinks_on_path(path)`, then run the exact existing `if norm.is_symlink(): ...` and `for parent in norm.parents: if parent.is_symlink(): ...` checks on `norm`!
   - Also normalize `path` (or pass `norm`) into any subsequent `open` / `os.replace` only if desired — note `Path("/var/folders/...")` and `Path("/private/var/folders/...")` name the exact same directory inode on Darwin while **every planted symlink underneath `/var/folders/...`, `/tmp/...`, or any relative/user path still fails closed with `SYMLINK_ANCESTOR_FORBIDDEN` / `SYMLINK_FORBIDDEN`!**
   - Preserves `100%` bit-identical certificates on all `5` study PRs (`0` arithmetic/certificate changes!).
   - Add a deterministic unit test (running on both Linux and macOS using monkeypatched `sys.platform` / `os.lstat` / `os.readlink`, plus live macOS `TemporaryDirectory()` pass) verifying: (a) macOS `/var/folders/...` and `/tmp/...` regular targets pass, (b) planted symlink `/var/folders/.../evil_link/cert.json` still fails closed with `SYMLINK_ANCESTOR_FORBIDDEN`, (c) Linux `/var` symlinked by non-root or non-Darwin is NEVER bypassed!
2. **Family B — Atomic `dir_fd` `O_DIRECTORY | O_NOFOLLOW` Walk (`2` proactive PRs: `cfrp-truss#7`, `fibral-rigidity#8`):**
   - Call `norm = _normalize_darwin_system_prefix(target)` in `_open_parent_dir_fd` / `_open_dir_chain` (and on `Path(pwd)` in `_check_pwd_no_symlinks`) BEFORE splitting `parts = norm.parts[1:]` and stepping `os.open(comp, O_RDONLY | O_DIRECTORY | O_NOFOLLOW, dir_fd=dfd)`.
   - Keeps full atomic `dir_fd` `O_NOFOLLOW` protection against every race and planted symlink on both Linux and macOS!
3. **Cross-Platform Test Hygiene Checklist (All `9` PRs):**
   - Never require custom `TMPDIR`: all tests must pass under default `tempfile.TemporaryDirectory()` on both Linux and macOS.
   - Guard any future Linux-only `libc.renameat2` or `/proc/kallsyms` probes with `if sys.platform == "linux":`.
   - Never write to `Path("/dev/null")` in tests (use `os.mkfifo` scratch FIFO inside `TemporaryDirectory` + read-only `/dev/null` check).

---

## 4. Recommended Execution Wave Order (Zero-Conflict)

1. **Batch 1 — Immediate `5`-Minute FF Unblocks (`5` `MERGEABLE` PRs, zero arithmetic changes):**
   - `aska-physical/optifab#15`, `aska-physical/cfrp-truss#5`, `aska-physical/fibral-rigidity#7` (+ update onto `main`), `aska-physical/funi-floors#9`, `aska-physical/venturi-collars#5`.
2. **Batch 2 — Proactive macOS Hardening Before Review (`2` `MERGEABLE` PRs):**
   - `aska-physical/cfrp-truss#7`, `aska-physical/fibral-rigidity#8`.
3. **Batch 3 — macOS + Rebase/Wording Fixes (`3` PRs):**
   - `aska-physical/funi-floors#8` (Darwin prefix + crown-hinge / `714.2 kN` wording), `aska-physical/optifab#16` (rebase onto post-`#13` `main` + Darwin prefix), `aska-physical/impedence-analyzers#5` (`3` prose/scope clarifications) + `aska-physical/cfrp-strengthening#17` (`1` Track-1 docs paragraph).
