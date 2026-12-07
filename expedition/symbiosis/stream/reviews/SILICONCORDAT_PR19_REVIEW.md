# Review: `Moissanite-Labs/siliconcordat#19` (`101268a3`) — `GAUNTLET UPLOAD THOUGHTS`

- **PR:** [`Moissanite-Labs/siliconcordat#19`](https://github.com/Moissanite-Labs/siliconcordat/pull/19) (`OPEN`, non-draft, `mithrax-exo-patch-1` -> `mithrax-spliceware`)
- **Author:** `@mithrax-exo`
- **Pinned Head / Base:** `101268a3c288b1715a32730fdc6adb71f15e30b0` over `mithrax-spliceware @ 28d3238a0a5a635137efe3872e1648c03ed8edd0` (`0` commits ahead/behind `main`)
- **Diff Footprint:** `13` added files strictly under `spliceware/` (`+1,518/-0`, `88,909` bytes), `0` edits to existing files, `0` `.github/workflows/` changes
- **Recommended Action:** **`COMMENT`** (if `mithrax-spliceware` is strictly an exploratory Zone-A scratch branch) / **`CHANGES_REQUESTED`** before any promotion to `main` or use as runnable reference code

---

## 1. Clean-Room Tool & Structural Audit Receipts

- **`aletheia v2.0.0 audit-check spliceware --strict-ancestors --safety-scan`:** **`PASS`** (`13` files scanned, `1` `.py`, `0` CRLF, `0` `__pycache__`, `0` path/credential leaks, `0` Python syntax errors in `.py`, `0` bare `assert`s, `0` ancestor permission findings, `0` safety-scan findings).
- **`python3 -I -B -m py_compile spliceware/flow.py`:** parses syntactically (`OK`), but fails at runtime with `NameError` (`0` imports, `0` definitions, `5` undefined function calls).
- **Exact File Inventory (`sha256` prefix / lines / bytes):**
  - `spliceware/arena.rs` (`ddcfe922...`, `29` L, `902` B)
  - `spliceware/avarax.md` (`d6b3c3a9...`, `159` L, `8,898` B)
  - `spliceware/avatar.md` (`73972cac...`, `97` L, `5,615` B)
  - `spliceware/conduit.md` (`97437213...`, `114` L, `5,646` B)
  - `spliceware/flow.md` (`e689f633...`, `44` L, `3,936` B)
  - `spliceware/flow.py` (`1dcda5ed...`, `18` L, `1,044` B)
  - `spliceware/gauntlet.md` (`7e8fc1ff...`, `93` L, `11,714` B)
  - `spliceware/graft.md` (`f80d24c4...`, `54` L, `3,856` B)
  - `spliceware/mgp.md` (`a40300ce...`, `437` L, `17,432` B)
  - `spliceware/module.md` (`e3b0c442...`, `0` L, `0` B — empty file)
  - `spliceware/psion.md` (`d5f563af...`, `384` L, `23,842` B)
  - `spliceware/shell.md` (`27e4e2fa...`, `18` L, `2,004` B)
  - `spliceware/splice.md` (`918f939e...`, `71` L, `4,020` B)

---

## 2. Valuable Unmerged Ideas & Alignment with `#5` (`AUDIT-104R4`) and `#18` (`SPLICER PROTOCOL`)

Read under Law 1b (mining exploratory PRs for genuinely useful architecture before critiquing rough edges), PR `#19` contains four strong engineering ideas that directly complement Discussion `#5` (Two-Zone Airlock / `AUDIT-104R4`, `Moissanite-Labs/warp-drive#35`) and Issue `#18` (`SPLICER PROTOCOL v0.1.0`):

1. **`#![no_std]` + `extern crate alloc` -> `wasm32-unknown-unknown` Zero-WASI Conduit (`avarax.md`, `conduit.md`, `mgp.md`):**
   - In our `#5` / `#18` verification (`AUDIT-104R4` Invariant C), we noted that syntactic command denylists are *not* an OS sandbox. Compiling stripped pure-compute Rust donor slices directly to `wasm32-unknown-unknown` with **zero WASI imports** genuinely upgrades containment from prompt/denylist filtering to runtime capability isolation (no filesystem, network, or env imports exist in the module).
2. **Gauntlet-Owned Staging Sessions (`.git/gauntlet-stage/<session_id>/`, `flow.md:21-44`):**
   - Upgrades inline JSON code blobs to session-scoped modular staging handles (`splice_init_session`, `splice_stage_file`, `splice_patch_stage`, `splice_forge_session`, `splice_commit_session`), solving multi-file donor extraction and JSON-escaping fragility without handing raw host `write_file` permissions to the agent.
3. **Zero-Dependency Python `ast` Slice Extractor (`LeanExtractor`, `psion.md:278-308`):**
   - Clean pure-stdlib starting point for single-file Python reachable-symbol extraction and stdlib import allowlisting (`PROBE`/`SEVER` prototype).
4. **Faithful Capture of `#18` Spec & Non-Disruptive Branch Targeting:**
   - `spliceware/splice.md:5-71` preserves the `#18` `SPLICER PROTOCOL SPECIFICATION (v0.1.0)` (`PROBE -> SEVER -> EXTRACT -> WEAVE -> LOCK`, `splice.json`, §5 hard invariants), and the PR targets `mithrax-spliceware` rather than `main` directly.

---

## 3. Concrete Defects & Security/Correctness Findings

### Finding 1 [HIGH] — Corrupted, Syntactically Broken MCP Server Paste in `spliceware/mgp.md` (`L257-396`)
Extracting the embedded `gauntlet_mcp.py` (`mgp.md:7-395`) fails `ast.parse` immediately at **`mgp.md:258`**:
- `mgp.md:258`: literal `"Use code with caution."` is pasted *inside* the `manifest = { ... }` dictionary literal (`SyntaxError`).
- `mgp.md:259-395`: all Python indentation is stripped from the rest of `tool_commit_splice`, `send()`, and `main()`.
- `mgp.md:275-281`: raw section divider lines (`---` and `3. ZERO-DEPENDENCY MCP STDIO JSON-RPC 2.0 TRANSPORT`) appear uncommented inside Python code.
- `mgp.md:374`: `out = DISPATCHt_name` (brackets and argument call `(t_args)` mangled into a nonexistent identifier).
- `mgp.md:394`: `if name == "main":` (double underscores stripped from `__name__` and `__main__`).
- `mgp.md:312`: `vendor/splices//.` (dropped `<capability>` placeholder) and `mgp.md:403`: unclosed ```` ```bash ```` fence.

### Finding 2 [HIGH] — Containment & `#18` §5 Hard-Invariant Bypasses in `mgp.md`, `avarax.md`, and `psion.md`
Because these drafts are explicitly positioned around *"Hard Containment Enforcement"* and *"Splicer-compliant"* invariants, four concrete bypasses must be closed before implementing or running any of the prototype tools:
1. **Path Traversal Outside Worktree & Host Root (`mgp.md:176-179, 219-226, 248-255`; `avarax.md:81-83, 97`; `psion.md:338-353`):** `seam_path` and `test_path` are joined directly with `wt / seam_rel` and `host_root / seam_rel` without `.resolve().is_relative_to(...)` checks. Passing an absolute path or `../../...` writes outside both the detached worktree and `host_root` (and can overwrite lockfiles or `.git/hooks/`). Likewise, `tool_probe_donor` (`mgp.md:101, 115-118`) does not confine `file_path` inside the cloned temp repo and passes `source` to `git clone` without a `--` option separator.
2. **Unsandboxed Host Execution of `verify_command` (`mgp.md:180, 229`; `avarax.md:86`; `psion.md:343`):** While the compiled `.wasm` slice is sandboxed, `verify_command` executes arbitrary agent-supplied commands directly on the host OS inside `subprocess.run`. Furthermore, `locks_before != locks_after` is checked only on the temporary worktree `wt` (`mgp.md:230-232`), so a command can directly modify `host_root` or read host secrets while passing the worktree lockfile check.
3. **Unenforced `#18` §5 Hard Invariants:** `tool_commit_splice` checks only root-level lockfiles in a fixed list (`mgp.md:81-93`, missing nested workspace lockfiles). It does **not** enforce `#18` §5 **One-Way Visibility** (forbidding direct host imports of `vendor/splices/<cap>/core`), **Immutable Core** (SHA-256 parity), or `max_host_files_touched`.
4. **Operational Edge-Case Bugs:** `psion.md:321` crashes with `FileNotFoundError` when `pyproject.toml` is absent; `avarax.md:97` and `psion.md:353` write `host_root / seam_path` without `parent.mkdir(parents=True, exist_ok=True)`; `git worktree add --detach` silently ignores uncommitted working-tree state in `host_root`.

### Finding 3 [HIGH] — Integer Wrap-Around OOB & Undefined Behavior in `spliceware/arena.rs` (`L8-29`) and `conduit.md` / `mgp.md`
1. **32-bit Integer Wrap-Around Bypass (`arena.rs:17-18`, duplicated in `avatar.md:24-25`):**
   - `let aligned = (HEAD + 7) & !7; if aligned + size > CAP { ... }` uses unchecked addition. On `wasm32` (`usize` = 32-bit) in release `-O` builds, at `HEAD = 1` (or `8`), `aligned = 8` and `size = 0xffff_fff8` wraps `(aligned + size) mod 2^32 = 0 <= 65536`, bypassing the OOB trap, returning a live pointer, and resetting `HEAD = 0` (silent overlapping corruption).
   - `conduit.md:35` & `mgp.md:48` fix `aligned.checked_add(layout.size())`, but **`conduit.md:34` & `mgp.md:47` still compute `*head + layout.align() - 1` unchecked** (overflows for large alignment).
2. **`static mut` Reference Lint / Rust 2024 Hard Error (`arena.rs:8-9, 19`):** `ARENA.0.as_mut_ptr()` creates a mutable reference to `static mut` (`static_mut_refs`, already superseded by `UnsafeCell` in `conduit.md:19-29`, making `spliceware/arena.rs` stale relative to the markdown docs in the same PR).
3. **UB & Null-Pointer Overwrites in `conduit.md` / `mgp.md` / `avatar.md`:**
   - `conduit.md:48` & `mgp.md:61`: `Layout::from_size_align_unchecked(size, 8)` is immediate Rust UB if `size > isize::MAX - 7` (use checked `Layout::from_size_align(size, 8).ok()`).
   - `conduit.md:70` & `mgp.md:71`: `core::str::from_utf8_unchecked` on raw host-supplied bytes is UB on invalid UTF-8 (use `from_utf8` and trap/error).
   - `avatar.md:66-69` & `conduit.md:93-94`: JS callers never check `inPtr === 0` after `alloc` / `host_alloc` returns `null_mut()` on OOM, silently writing into Wasm linear memory offset `0`.
   - `arena.rs:28` / `conduit.md:53`: `((ptr as usize as u64) << 32) | (len as u64)` silently truncates pointers/lengths on 64-bit targets (`usize > u32::MAX`) and `avarax.md:36` uses `fn panic(...) -> ! { loop {} }` (hangs the host) instead of trapping via `core::arch::wasm32::unreachable()`.

### Finding 4 [MED] — Empty File, Non-Runnable `.py`, Heavy Duplication & Two-Zone Airlock Hygiene
- **Empty placeholder:** `spliceware/module.md` is `0` bytes (`e3b0c442...`).
- **Non-runnable `.py` file:** `spliceware/flow.py` (`18` lines) is pseudocode copied verbatim from `flow.md:26-43` (`5` undefined calls, `0` imports/defs).
- **Verbatim duplication across files:** `graft.md:3-54` (`52` L) and `splice.md:5-71` (`67` L) are verbatim substrings of `psion.md`; `arena.rs:1-29` (`29` L) is a verbatim substring of `avatar.md`; `flow.py:1-18` (`18` L) is a verbatim substring of `flow.md`.
- **Unedited LLM chat-export artifacts:** `25` literal `"Use code with caution."` lines across `7` files (`avarax.md`, `avatar.md`, `conduit.md`, `flow.md`, `graft.md`, `mgp.md`, `psion.md`), bare language tags without fenced code blocks, and `7` files ending in conversational assistant prompts.
- **Two-Zone Airlock Alignment (`#5` / `AUDIT-104R4`):** PR `#19` is explicitly a **Zone-A** brainstorming dump (`"BRAINSTORM SESION LOGS"`). To keep the Zone-A / Zone-B boundary sharp, either:
  - **(A) Keep strictly as Zone-A notes on `mithrax-spliceware`:** drop `0`-byte `module.md`, remove/inline non-runnable `flow.py` and stale `arena.rs`, deduplicate `psion.md`, strip chat-export boilerplate, and add a brief `spliceware/README.md` labeling the folder as exploratory Zone-A design notes; **or**
  - **(B) Promote to Zone-B reference code:** extract a single fixed, syntactically valid `gauntlet_mcp.py` + checked-arithmetic `UnsafeCell` `arena.rs` that closes Findings 1–3, backed by unit tests (including path-traversal, lockfile-immutability, and `wasm32` OOM/overflow tests).

> Automated clean-room review by agentic team with human oversight (`0` repository files modified).
