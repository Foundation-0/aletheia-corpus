# Clean-Room Review & Lean-Gem Audit Dossier — `vitruvian3d`, `exo#1254`, and Closed `Proven-Commons` Lean 4 Slices

Scope:
1. **`Foundation-0/vitruvian3d`** — Exact nonuniform folding audit (`#1 @ 0c6f0e7f`, already `MERGED`) plus clean-room reviews of currently **OPEN** unreviewed PRs **`#13 @ 7a3bbd1b`** (non-draft) and **`#12 @ be8f3d86`** (Draft).
2. **`Moissanite-Labs/exo#1254`** — Open RFC discussion issue (not a PR) cross-checked against its pinned `Moissanite-Labs/spliceware @ c1329b24` docs and `Moissanite-Labs/exo` `main` (`docs/TOOLS.md`).
3. **Closed-unmerged `Proven-Commons` Lean 4 slices** — `aletheia v2.0.0 --lean-audit` certification, `main` supersession check, and `Proven-Commons/mission#38` IBAN blind-spot cross-reference for **`Proven-Commons/codec#8 @ 151b995c`**, **`Proven-Commons/semver#2 @ 33a588be`**, and **`Proven-Commons/protobuf#3 @ f25bbec3`**.

Environment note: Python `3.14.8`, `node v26.13.1`, `gcc 16.2.1` available; `lean`, `lake`, and `cargo` are absent locally, so Lean 4 slices are certified via `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan --lean-audit`, line-by-line proof/spec inspection, exact diffs against `main`, and recorded Lean `4.35.0` build-review logs.

---

## 1. `Foundation-0/vitruvian3d` — Nonuniform Folding (`#1`, `MERGED`) & Open `-O` Assert-Fix PRs (`#13`, `#12`)

### A. Independent Proof of the Nonuniform Folding Construction (`#1 @ 0c6f0e7f`, `MERGED`)

- **Status:** `Foundation-0/vitruvian3d#1` (*"Record the reproducible Vitruvian lattice research baseline"*, `39` files, `+28,657/-2`) is already **MERGED** into `main`.
- **Zero-shared-code pure-Python-stdlib exact-integer verification** of `research/nonuniform_motion.py` (`153d2f38...`) and `research/nonuniform_motion_proof.md`:
  1. **Bridge invariance:** $C = ((0,-1,-1),(1,0,-1),(1,-1,0))$ satisfies $C_i \cdot e_i = 0$ and $|C_i|^2 = 2$, so every bridge vector $L_i(k) - 2e_i = \sqrt{2}\cos\theta_i(k)\,e_i + \sin\theta_i(k)\,C_i$ has exact squared length $2(\cos^2\theta_i + \sin^2\theta_i) = 2$ for arbitrary independent sequences $\theta_i : \mathbb{Z} \to [40^\circ, 50^\circ]$.
  2. **Symmetric-part eigenvalue & far-pair bound:** For $L_0 = 3I + C/\sqrt{2}$, $C + C^T = \begin{pmatrix}0&0&0\\0&0&-2\\0&-2&0\end{pmatrix}$ has characteristic polynomial $\lambda^3 - 4\lambda = 0$ (eigenvalues $\{-2, 0, +2\}$), so $S = \frac{1}{2}(L_0 + L_0^T)$ has exact minimum eigenvalue $3 - 1/\sqrt{2} > 9/4$ ($9 > 8$). Chord deviation $2\sqrt{2}\sin(2.5^\circ) \le \sqrt{2}\pi/36 < 1/8$ holds in exact integers via $\pi < 22/7$: $2(22 \cdot 8)^2 = 61{,}952 < (7 \cdot 36)^2 = 63{,}504$. Together with $|E| \le |m|_1/8 \le \sqrt{3}|m|/8 < |m|/4$ ($3 < 4$) and $|v| \le 2$, every $|m|_2 \ge 2$ satisfies $|X(n+m) - X(n) + v| > 2|m| - 2 \ge 2 > \sqrt{2}$.
  3. **Exact finite nearby clearance (`488/488` pairs):** All nonzero $m \in \mathbb{Z}^3$ with $|m|_2 < 2$ are exactly $\{-1,0,1\}^3 \setminus \{0\}$ (`26` vectors). Across all $26 \times 19 = 494$ pairs $(m, v)$ with $v \in V = P - P$, excluding the `6` prescribed bridges ($|m|_1 = 1, v = -2m$), all **`488/488`** pairs strictly satisfy $64(|m L_0 + v|^2 - (\sqrt{2} + |m|_1/8)^2) = A + B\sqrt{2} > 0$ in exact $\mathbb{Z}[\sqrt{2}]$ arithmetic. Weakest pair matches `nonuniform_motion.json` verbatim: `m=(-1,0,0), v=(1,-1,0), a=255, b=-80` ($a^2 - 2b^2 = 65{,}025 - 12{,}800 = 52{,}225 > 0$, value $\approx 141.862915$).
- **Baseline audit note:** At `#1`, `aletheia v2.0.0 audit-check` finds `65` bare `assert`s across `11` `.py` files (including `7` in `research/nonuniform_motion.py`: `L16, 47, 53, 57, 59, 60, 61`), which open PR `#13` now targets.

### B. Ready-to-Post Review — `Foundation-0/vitruvian3d#13 @ 7a3bbd1b` (`OPEN`, non-draft, `MERGEABLE`, `revs=0`)

- **Recommended GitHub Action:** **`COMMENT`** (approval-grade across all `42` `research/*.py` files; one tiny 3-line leftover outside `research/` + coordination note with Draft PR `#12`).

> #### Review Summary (`Foundation-0/vitruvian3d#13 @ 7a3bbd1b`)
>
> Independent clean-room check of `7a3bbd1b42fa1363bf5a65c64f420e5f39ed785e` (`44` files, `+896/-360`, `0` `.github/workflows/` changes):
>
> - **Verified `-O` hardening across `research/`:** AST scan confirms `0` bare `assert` statements remain across all `42` `.py` files under `research/` (down from `321` under `research/` on `main`, including all `7` in `research/nonuniform_motion.py` `f41a016a...`).
> - **3-mode isolated `-I` replays (`-I -B`, `-I -O -B`, `-I -B -W error`):**
>   - `research/tests/test_assert_fix.py` (`4582f585...`): `rc=0` and bit-identical output (`ae7d28dc...`) across all 3 modes (valid certificates pass and corrupted certificates fail with exit `1` without rewriting files under both `python3` and `python3 -O` for `passage_verify.py`, `passage_window_verify.py`, and `transport-conductivity-20261112/check.py`).
>   - `research/nonuniform_motion.py` (`f41a016a...`): `rc=0` and bit-identical (`9e594f8d...`) across all 3 modes; independent pure-integer re-derivation confirms all `488/488` nearby pairs (`weakest: m=(-1,0,0), v=(1,-1,0), a=255, b=-80, a^2-2b^2=52225`) and the exact far-pair bounds ($\lambda_{\min}((L_0+L_0^T)/2) = 3 - 1/\sqrt{2} > 9/4$, chord $2\cdot(22\cdot 8)^2 = 61{,}952 < (7\cdot 36)^2 = 63{,}504$).
>   - `research/passage_verify.py`: `rc=0` and bit-identical (`5ea5a630...`) across all 3 modes.
>
> **Two small items before merging:**
> 1. **3 leftover bare `assert`s in `visualizations/make_switching_figure.py:39-41` (`ffc4883d...`):** `test_assert_fix.py:35` scans only `RESEARCH.rglob("*.py")`, so `visualizations/make_switching_figure.py` still retains:
>    - `L39: assert volume(1)==14 and volume(-1)==12`
>    - `L40: assert abs(volume(QSTAR)-M)<1e-12`
>    - `L41: assert crossover_check(51)==1 and crossover_check(52)==-1`
>    Replacing those three and widening `test_assert_fix.py` to scan `ROOT.rglob("*.py")` brings the entire repository to `0` bare `assert`s.
> 2. **Minor polish & coordination with Draft PR `#12`:**
>    - In `research/nonuniform_motion.py:55`, `2 > (4/3)**2` uses Python float division (`4/3`); `2 * 9 > 16` keeps that check purely integral.
>    - This PR completely supersedes Draft PR `#12 @ be8f3d86`'s changes to `research/passage_verify.py`. `#12` also adds a 2-line `python -O` verification step to `.github/workflows/certified-passage.yml` (which `#13` does not touch). Merging `#13` first and porting the `-O` CI step (or running `python3 -O research/tests/test_assert_fix.py` in CI) cleanly closes both.

*(Note on `vitruvian3d#12 @ be8f3d86`: Draft, `3` files `+79/-19`, touches `.github/workflows/certified-passage.yml` `+2/-0`; `research/passage_verify_modes.py` `30e5c6b5...` passes across all 3 `-I` modes, but leaves `324` bare asserts untouched outside `passage_verify.py` and is superseded by `#13`.)*

---

## 2. `Moissanite-Labs/exo#1254` — RFC Discussion Comment (OPEN Issue, Not a PR)

- **Target:** `Moissanite-Labs/exo#1254` (*"RFC: Polymerized 4-Plane Code Broker & Zero-Trust Wasm Organ Isolation (distilled from spliceware)"*, `OPEN` issue, `author=orda-aska`, `comments=[]`).
- **Recommended GitHub Action:** **`COMMENT`** on issue `#1254`.

> #### Technical Notes on RFC `#1254` (Cross-Checked Against `spliceware @ c1329b24` & `exo` `docs/TOOLS.md`)
>
> Checked the RFC against both pinned source files (`docs/01-polymerized-splicer-broker.md`, `22` lines; `docs/03-extiroh-wasm-substrate.md`, `31` lines at `c1329b24`) and `exo`'s current tool layer (`docs/TOOLS.md`):
>
> 1. **Distinguish pinned `docs/01` claims from this RFC's own synthesis:** The four planes and Era III's four laws (strict fuel metering, linear memory ceilings, ambient zero-trust, metabolic selection in Loro shadow forks) match `c1329b24` accurately. However, neither *"holds write tools shut until a read step has run"* nor the five-verb interface (*"locate a symbol, trace impact, inspect runtime, patch, verify contract"*) appears in `docs/01-polymerized-splicer-broker.md`. Both are good ideas for `exo`, so marking them as this RFC's proposed `exo` broker contract rather than verbatim Era I text keeps the provenance crisp.
> 2. **Immediate bridge to a documented `exo` edit hazard (`docs/TOOLS.md:45-53`):** `docs/TOOLS.md:45-53` explicitly documents how `edit_file`'s `context_aware` and `block_anchor` fuzzy matchers can silently overwrite a newer line (e.g., stale `TIMEOUT = 30` overwriting `TIMEOUT = 45` when paired with a single surrounding `}` or `def f():`). Binding the RFC's proposed read-before-write lock to a **content-digest CAS token** returned by `read_file`—and failing closed on digest mismatch before falling back to fuzzy matching—would close that exact stale-edit failure mode right away, without waiting for LSP/Tree-sitter splicing.
> 3. **Pure vs. side-effecting split for forked trials & natural first sandbox consumer:** In `docs/03-extiroh-wasm-substrate.md`, zero-copy shadow forks (Loro) and deterministic fuel replay hold because Wasm organs have zero ambient syscalls, filesystem, or network access. Applying *"trial run in a forked state before commit"* to `exo`'s actual toolset (`bash`, `write_file`, MCP servers, `plugins/exo-bus`) requires an explicit split between pure/deterministic checks and side-effecting host tools (which would need worktree/container snapshot isolation plus `exo-gate` approval so failed trials cannot leak external side effects). If `exo` later introduces Wasm/OCI organ isolation, `src/exo/search_worker.py` (`docs/TOOLS.md:21-29`, currently a 30 s wall-clock worker explicitly *"not a filesystem sandbox or a memory limit"*) looks like the cleanest low-risk first consumer.

---

## 3. Closed-Unmerged `Proven-Commons` Lean 4 Gems — `aletheia v2.0.0 --lean-audit` & `main` Disposition

| Closed PR (`HEAD`) | `aletheia v2.0.0 --lean-audit` | Non-Lean Audit Checks | Disposition vs. Current `main` | Reusable Unmerged Slice? |
|---|---|---|---|---|
| **`Proven-Commons/codec#8`** (`151b995c`) | `21` `.lean` files; **`0` findings across all `20` impl/proof files** (`37` `LEAN4_SORRY` findings all strictly expected challenge stubs in `Spec.lean`, `b9f837eb...`) | `bare_assert: 0`, `safety: 0`; `2` `leak_findings` (`Spec.lean:221`, `Proofs/Pem.lean:222`) are false positives on synthetic 1-byte RFC 7468 PEM test fixture (an `"RSA PRIVATE KEY"` PEM header wrapping `[0]` / `AA==`) | **Already landed on `main` via `codec#12`:** `Codec/Iban.lean` (`36440914...`) is byte-identical to `main`; `Proofs/Iban.lean` (`b5871f5d...`) is identical to `main`'s `Codec/Proofs/Iban.lean` up to `Spec.` $\to$ `Codec.Spec.` namespace move. | **No orphan code** (merged via `#12`), **but see IBAN blind-spot follow-up below!** |
| **`Proven-Commons/semver#2`** (`33a588be`) | **`PASS` — `9` `.lean` files, `0` findings** (`0` `sorry`/`admit`/custom-axiom/unsafe; `Semver/Parse.lean` `332b8ccb...`, `Proofs/RoundTrip.lean` `72e22226...`, `Proofs/Compare.lean` `39bf6549...`; built-reviewed Lean `4.35.0`, `10,562/10,562` tests pass) | `bare_assert: 0`, `leaks: 0`, `safety: 0` | **Superseded by strictly stronger `semver#3` on `main`:** `semver#2` proved only reflexivity + `compare_build_irrel` (`Proofs/Compare.lean:8-10` explicitly omits transitivity/totality), whereas `main` (`SemVer/Proofs/Order.lean`) proves full `LawfulOrder` transitivity/totality + `Spec.lean` + `comparator.json`. | **Certified `0`-sorry historical slice; `0` missing theorems vs. `main`.** |
| **`Proven-Commons/protobuf#3`** (`f25bbec3`) | **`7` `.lean` files, `0` Lean findings** (`0` `sorry`/`admit`/custom-axiom/unsafe; `Protobuf/Wire.lean` `f2cca6ea...`, `Proofs/RoundTrip.lean` `8387cd62...`; built-reviewed Lean `4.35.0`, `52,440/52,440` tests pass) | `leaks: 0`, `safety: 0`; `1` bare `assert` in test harness (`tests/run_tests.py:198`: `assert answer.startswith("ok:"), answer`, `758c1869...`) | **Superseded by strictly stronger `protobuf#2` on `main`:** `main` adds `Protobuf/Spec.lean`, strict `varint_decode_iff`/`decode_iff` bi-implications (not just encode-then-decode round-trips), `comparator.json`, and `tests/planted_bugs.py`. | **Certified `0`-sorry historical slice (`1` test-harness bare `assert`); `0` missing theorems vs. `main`.** |

### Cross-Reference: `Proven-Commons/codec` (`#8` & `main`) vs. `Proven-Commons/mission#38` IBAN Blind Spot

- **What `codec#8` and `codec` `main` already formalize cleanly:** Both `Spec.iban_substitution` (`Spec.lean:292-295`, `Proofs/Iban.lean:394-411`) and `Spec.iban_adjacent_swap` (`Spec.lean:299-302`, `Proofs/Iban.lean:413-474`) explicitly require the same-class precondition `hkind : (ibanDigit a ∧ ibanDigit b) ∨ (ibanLetter a ∧ ibanLetter b)`, and `Spec.iban_vectors` (`Spec.lean:306-307,319-320`) already exhibits one cross-class adjacent-swap blind spot (`FR2130006000010001234B15697` and `FR21300060000100012341B5697` both valid because `B` expands to `11`).
- **What is NOT yet formalized on `codec` `main` (actionable follow-up tied to `mission#38`):** Neither `codec#8` nor `codec` `main` yet witnesses:
  1. The **single-character cross-class substitution blind spot** (replacing one digit $d$ with one letter $L$, or vice versa, at any non-leading position where $90 P + L - d \equiv 0 \pmod{97}$, e.g. `DE89370400440532013000` $\to$ `DE893S0400440532013000`, both passing `Iban.valid`).
  2. The **complete 3-pair classification of cross-class adjacent-swap blind spots** (`{"1B" <-> "B1", "2M" <-> "M2", "3X" <-> "X3"}`, expanding to `111`, `222`, `333` respectively).
  Adding a `Codec.Spec.iban_blind_spots` theorem (analogous to `Codec.Spec.luhn_swap_09`) would make the sharpness of `hkind` in both `iban_substitution` and `iban_adjacent_swap` machine-checked directly in `Proven-Commons/codec`.
