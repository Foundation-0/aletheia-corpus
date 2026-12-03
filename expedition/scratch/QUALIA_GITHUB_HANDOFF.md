# Qualia Public GitHub Assignment Handoffs (CPU-Only, `0` GPU Credits)

All three assignments below target **verified public repositories (`isPrivate == false`)** and are self-contained, immediately runnable by Qualia agents via clean pull requests before the weekly quota reset (`17:00 UTC`).

---

## Pre-Flight Guardrails (Before Pasting into Qualia Cloud)

- Open **[Qualia Cloud](https://app.quadrillion.ai)** (close the local desktop app if you want to free ~2.76 GiB RAM).
- **Privacy:** OFF (`Help improve our AI models` unchecked).
- **Models:** Explicitly pin **OpenAI** or **Google Gemini** for both Agent Model and Sub-agent Model (do **not** use `Auto` or Claude).
- **Compute:** Set **GPU spending** to **`Always ask`** (`0` GPU credits; CPU-only).
- **Mode:** Select **Script** mode and enable **`∞ Independent`** (or start each prompt with `/goal`).

---

## Verified Public Target Repositories

| # | Repository | Visibility | Role / Selection Note | Created Issue |
|---|---|---|---|---|
| 1 | [`Foundation-0/bayt-al-hikma`](https://github.com/Foundation-0/bayt-al-hikma) | `isPrivate == false` | Public `Foundation-0` repo with `leanprover/lean4:v4.36.0` Pure-`Init` Lake projects (`Foundation-0/ground0` is a JSON/Python provenance index with no Lean files; `Foundation-0/incentre-lattices` has no `lean-toolchain` or `lakefile.toml`) | [#25](https://github.com/Foundation-0/bayt-al-hikma/issues/25) |
| 2 | [`Moissanite-Labs/transverse-interp`](https://github.com/Moissanite-Labs/transverse-interp) | `isPrivate == false` | Public repo containing Pure-`Init` Lean `4.36.0` libraries, `whitened-platos-key/`, `simplex-polymer/`, and all 9 sealed arm verdicts (`#2` untouched) | [#3](https://github.com/Moissanite-Labs/transverse-interp/issues/3) |
| 3 | [`Moissanite-Labs/transverse-interp`](https://github.com/Moissanite-Labs/transverse-interp) | `isPrivate == false` | Same public repo — deterministic paper figure & LaTeX `booktabs` summary-table generator across all 9 arms (`#2` untouched) | [#4](https://github.com/Moissanite-Labs/transverse-interp/issues/4) |

---

## Created Assignment Issues & Copy-Paste 1-Line Handoff Prompts

### 1. Pure-`Init` Lean `4.36.0` 15-Theorem Expansion Pack (`Foundation-0/bayt-al-hikma#25`)
- **Issue URL:** https://github.com/Foundation-0/bayt-al-hikma/issues/25
- **Title:** `Pure-Init Lean 4.36.0 Theorem Expansion Pack: 15 Zero-Mathlib Algebraic, Combinatorial & Exact-Rational Proofs`
- **Target Path in PR:** `pure-init-expansion-pack/` (leaves all existing SHA-256-pinned files untouched)
- **Copy-Paste 1-Line Qualia Handoff:**

```text
/goal Work strictly on CPU (0 GPU credits) in public repo https://github.com/Foundation-0/bayt-al-hikma — read Issue #25 (https://github.com/Foundation-0/bayt-al-hikma/issues/25) and implement the full 15-theorem Pure-Init Lean 4.36.0 expansion pack under pure-init-expansion-pack/ without modifying any existing sealed files, verify cold lake build + leanchecker --fresh + AxiomAudit.lean + existing repo tests pass, and open a clean PR referencing Closes #25.
```

---

### 2. Pure-`Init` Lean `4.36.0` Whitening Gauge & Block-Hadamard Contraction (`Moissanite-Labs/transverse-interp#3`)
- **Issue URL:** https://github.com/Moissanite-Labs/transverse-interp/issues/3
- **Title:** `Pure-Init Lean 4.36.0 Formalization of Whitening Gauge-Invariance & Block-Hadamard Contraction Bounds`
- **Target Path in PR:** `whitening-hadamard-lean/` (leaves sealed `theory-lean/`, `gl-gauge-theory/`, `polymer-lean/`, and empirical verdict JSONs untouched)
- **Copy-Paste 1-Line Qualia Handoff:**

```text
/goal Work strictly on CPU (0 GPU credits) in public repo https://github.com/Moissanite-Labs/transverse-interp — read Issue #3 (https://github.com/Moissanite-Labs/transverse-interp/issues/3) and implement the Pure-Init Lean 4.36.0 formalization under whitening-hadamard-lean/ (without touching sealed theory-lean/, gl-gauge-theory/, polymer-lean/, or any sealed verdict JSONs), verify lake build + leanchecker --fresh + VerifyAxioms.lean + make test-hygiene + verify_whitening_hadamard.py --standalone --check --test pass, and open a clean PR referencing Closes #3.
```

---

### 3. Deterministic Paper Figure & LaTeX Summary-Table Generator (`Moissanite-Labs/transverse-interp#4`)
- **Issue URL:** https://github.com/Moissanite-Labs/transverse-interp/issues/4
- **Title:** `Deterministic Paper Figure & LaTeX Summary-Table Generator Across All 9 Empirical & Formal Arms`
- **Target Path in PR:** `scripts/generate_paper_assets.py`, `tests/test_generate_paper_assets.py`, and `paper_assets/` (reads only the 9 committed sealed verdict JSON files)
- **Copy-Paste 1-Line Qualia Handoff:**

```text
/goal Work strictly on CPU (0 GPU credits) in public repo https://github.com/Moissanite-Labs/transverse-interp — read Issue #4 (https://github.com/Moissanite-Labs/transverse-interp/issues/4) and implement scripts/generate_paper_assets.py + tests reading only the 9 committed sealed verdict JSON files to generate bit-identical LaTeX booktabs tables and vector SVG/PDF figures under paper_assets/, verify 3x isolated Python parity (-I -B, -I -O -B, -I -B -W error) + zero bare asserts + make test-hygiene pass, and open a clean PR referencing Closes #4.
```
