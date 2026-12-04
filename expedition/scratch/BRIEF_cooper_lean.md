# Mission: Build `EXP-COOPER-CONJ112-LEAN` — Pure-`Init` Lean `4.36.0` Sturm-Bound Certificate for Cooper `2302.00757` Conjecture 11.2

Load engineer profile from `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (if present; bounded read).
You are building a standalone, formally machine-checked, **SOP-23 upstream-PR-ready** Pure-`Init` Lean `4.36.0` certificate inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/cooper_conj112_lean/`

## Background (Read bounded slices <=120L first)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_PORTALS_REPOS.md` (section on `kolinhuang0427/open-math-results` -> `targets/cooper-2302.00757-conj11.2`).
- Fetch read-only details of `kolinhuang0427/open-math-results` `targets/cooper-2302.00757-conj11.2` (plus its Lean 4.36.0 template/style in one of its 63 existing Lean targets!) using standalone read-only `gh api` calls (NEVER chain `gh` with `&&`/`;`/`||`/`$(...)`, NEVER push/comment/fork).
- Cross-check any relevant modular-form / `q`-series / Ramanujan artifacts in local `Foundation-0/ramanujan` if present (`ls` check only, read-only).

## Exact Scientific & Formal Objective (Laws 2–5)
1. **Verify the Exact Statement & Proof Structure of Cooper `2302.00757` Conjecture 11.2:**
   - Inspect the exact `q`-series / modular-form identity and `Gamma_0(33)` / `Gamma_0(55)` Sturm bounds (`120` / `396` or exact bounds in `cooper-2302.00757-conj11.2`).
   - Check honestly for ANY edge case, missing hypothesis, index offset, weight/level mismatch, or Sturm-bound off-by-one bug!
2. **Build a Pure-`Init` Lean `4.36.0` Exact Certificate (`lean/` — ZERO `Classical.choice`, ZERO `sorry`, ZERO `native_decide`, ZERO `grind`, `leanchecker --fresh RC=0`):**
   - Prove the exact Sturm-bound index calculation (`[SL_2(Z) : Gamma_0(N)] = N * prod_{p|N} (1 + 1/p)` -> exact integer formula for `N=33` and `N=55`, and the exact Sturm bound `floor(k * mu / 12)`) in Pure-`Init` Lean `4.36.0`.
   - Prove the **exact truncated `q`-series coefficient equality up to and strictly exceeding the Sturm bound** (exact integer polynomial/formal power series arithmetic in Lean `4.36.0`, using fast exact kernel-checked `Int`/array/list/Karatsuba or structured coefficient multiplication that builds cleanly within reasonable RAM/time WITHOUT `native_decide` and WITHOUT `Classical.choice`!).
   - State the **explicit scoped bridge lemma** (`Law 4` honest scope!): distinguish clearly between (a) what is 100% kernel-proved in Pure-`Init` Lean `4.36.0` (exact `q`-series identity through the Sturm bound + exact Dedekind `psi(N)` index & Sturm bound formula + exact cusp/weight arithmetic) and (b) the classical Sturm theorem modularity hypothesis (`M_k(Gamma_0(N))` membership), unless Mathlib-free modularity is also explicitly proved — NEVER smuggle an axiom as a theorem!
   - Include `VerifyAxioms.lean` with `#print axioms` + `FullEnvAudit`, `lake build`, and `lake env leanchecker --fresh`.
3. **Independent Zero-Shared-Code Exact Python Oracle (`verify_cooper_conj112.py`) + Mutation + R5 Controls:**
   - Pure stdlib exact `int`/`Fraction` `q`-series oracle computing coefficients independently up to `2x` the Sturm bound (`0` floats, `0` bare `assert`s, strict AST hygiene).
   - Verify exact match with Lean certificate + live `lake build` + `leanchecker --fresh` + R5 negative controls (tampered `q`-series term at index `<= B_Sturm`, tampered level `N=35`, tampered axiom output -> all rejected!).
   - Must pass `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), `aletheia mutate --guards` (`100%` kill rate!), and `aletheia audit-check` (`0` leaks/warnings).
4. **Upstream PR Readiness Package (`UPSTREAM_PR_DRAFT.md`):**
   - Draft a crisp, humble, `0`-internal-ID, license-compliant upstream contribution summary matching `kolinhuang0427/open-math-results`'s exact conventions (ready to submit AFTER blinded multi-architecture external audit passes per SOP-11 & SOP-23!).
5. **Receipts:** Write `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` inside `studies/cooper_conj112_lean/`.

## Hard Rules
- **STRICTLY LOCAL** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/cooper_conj112_lean/` (no GitHub pushes/PRs yet — blinded external audit comes first!).
- **Zero GPU / zero cloud / pure CPU + Lean 4.36.0.**
- **Run `aletheia` via `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia`** (no `-I` on `audit-check`/`mutate`; `-B` so `pycache=0`).
- Keep context `<250K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, study path, exact Sturm bounds verified, Lean theorem count + `FullEnvAudit` + `leanchecker RC`, mutate kill rate, `3x -I` + `audit-check` status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.
