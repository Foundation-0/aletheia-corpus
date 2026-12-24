# Blinded Independent Sharpness Audit — `Foundation-0/math0` (`palomar/graph-rayleigh` / `packages/graph-rayleigh-lean`)

- **Date (UTC):** `2026-12-15`
- **Mission:** `EXP-PALOMAR-SUB4-GRAPH-RAYLEIGH-1` (`PQ-04`)
- **Reviewer:** External EU RO audit via `vibe` (`mistral-large-4-0`, `--read-only`, `--thinking low`, `0` model/vendor/tier/CLI names in prompt)
- **Target Snapshot:** Read-only snapshot of `Foundation-0/math0` branch `palomar/graph-rayleigh` (`packages/graph-rayleigh-lean/`, 17 Lean `v4.36.0` `module` files, 22 exported theorems, `Challenge.lean` 287 lines / 16,193 bytes, literal `[]` axioms across all 22 exported theorems and all 591 non-`injEq` internal declarations)
- **Elapsed:** `58.3s` (`rc=0`)
- **Verdict:** **`PASS_WITH_MINOR_NOTES`** (`BLOCKERS: None`)

## Reviewer Report (Verbatim)

### VERDICT: `PASS_WITH_MINOR_NOTES`

### BLOCKERS: None

### MINOR_NOTES
- `formalization.yaml` (status/review notes) and `README.md` hardcoded prose counts ("591 non-injEq declarations", "seven `*.injEq` helpers"). `scripts/check.sh` itself computes these dynamically, so nothing enforced is fragile, but the prose numbers could drift from future edits. *(Addressed pre-push: removed hardcoded prose counts from `formalization.yaml` and `README.md`.)*
- `.github/workflows/palomar-preflight.yml` contained `request_id: preflight004`. *(Addressed pre-push: normalised to neutral `request_id: preflight001`.)*
- Theorem 22 is stated over the mixed network `mix 1 2 g h` via `ThreeVertices`; clarified parenthetically in `README.md` that `mix 1 2 g h` shares identical positive-weight edge support with `g` and `h` together (`1 > 0`, `2 > 0`).

### CHECKLIST
1. **Vacuity/hidden hypotheses — PASS.** All 22 theorems in `Challenge.lean` have exact stated binders with zero implicit or smuggled hypotheses; Theorem 21 exhibits `Realized 1 2 10 6 4 9` (`L = 72 = F·X`, `U - F·Y = 56 - 54 = 2 > 0`), making Theorem 18's `↔` and Theorem 22's negated conclusion non-vacuous.
2. **Sharpness (Theorems 15, 16, 18, 19, 20, 21, 22) — PASS.** Theorems 15/16 construct both endpoints and all rational convex mixtures at common `P, S > 0` on the four-vertex divider-and-spur; Theorem 18 is an exact biconditional for all `m, n > 0`; Theorem 22's proof in `Threshold.lean` case-splits on membership of `v₀, v₁, v₂` in `s`, covering all pin counts 0–3 (`≥ 2` pinned ⇒ one-interior contradiction via defect `2·S² > 0`; `≤ 1` pinned ⇒ constant competitor forces `B ≤ 0` contradicting `B = 6S > 0`), handling repeated labels and duplicate `s` entries cleanly.
3. **Statement-to-prose fidelity — PASS.** `README.md` and `formalization.yaml` match `Challenge.lean` on all 22 theorems, size (`287` lines / `16,193` bytes), floating components, disconnected base (`energy G p = 0`), gauge choice `p 3 = 0`, single-contrast scope, and the `comparator.json` `propext` compatibility note.
4. **Prior art / overclaiming — PASS.** Zero priority claims; accurate classical citations (Doyle–Snell `arXiv:math/0001057`, Milton–Golden `Thermal Conductivity 18` 1985, Prasolov–Skopenkov `arXiv:1002.1356` *JCT A* 118 (2011) 920–937); zero private host paths; sole human authorship with honest automation disclosure.
5. **Script & workflows — PASS.** `scripts/check.sh` verifies `lake build`, source hygiene, `<= 300 L / <= 32 KiB` review surface, `Defs.lean` byte-identity, 22-theorem alignment across all 4 files, kernel `Expr` + `levelParams` + dependency parity, literal `[]` axiom audit on all 22 exported theorems and all non-`injEq` declarations across all 14 internal modules, `leanchecker --fresh Solution`, and 3-mode `verify.py` byte parity. Both GitHub Actions workflows have valid branch triggers, pinned Palomar SHA, and valid `options` JSON.
