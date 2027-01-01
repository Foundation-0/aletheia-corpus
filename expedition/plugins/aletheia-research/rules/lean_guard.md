---
trigger: glob
globs: "**/*.lean"
description: Pure-Init Lean 4.37.1 proof invariants, uncached fixed-point axiom closure, zero sorry/axioms, leanchecker --fresh RC=0, and poolboy serialization
---

# Lean 4 Verification Guard (`*.lean`)

When creating or editing any `.lean` file:

1. **Pure-`Init` Lean `4.37.1` Discipline:**
   - Prefer zero-dependency `Init`-only modules (`packages = []` in `lakefile.toml`) whenever the theorem does not strictly require Mathlib.
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations (only literal `[]` or standard `[propext, Classical.choice, Quot.sound]` when classical choice is explicitly disclosed).
   - Zero `@[implemented_by]`, `@[extern]`, `@[init]`/`@[builtin_init]`, `unsafe`, `dbg_trace`, or `panic!` shortcuts in proof modules.
2. **Uncached Transitive Fixed-Point Axiom Verification (Critical — Lean `4.37.1` `CollectAxioms` Bug):**
   - **DO NOT rely on `#print axioms <thm>` / `Lean.collectAxioms` alone across `.olean` module boundaries!** In Lean `4.37.1` (`Lean/Util/CollectAxioms.lean`), premature `seen.insert c #[]` caching during shared-state `.olean` `exportedAxiomsExt` serialization causes `#print axioms` to silently report `does not depend on any axioms` on downstream theorems and constructors that transitively depend on custom axioms, `sorryAx`, or `Classical.choice` via cyclic/mutual inductives; `CollectAxioms` also omits `recInfo.rules` and `inductInfo.all`.
   - **DO NOT treat `leanchecker --fresh` as an axiom allowlist!** `leanchecker --fresh` replays kernel type-correctness only and exits `RC=0` on well-typed custom `axiom` declarations and `sorryAx`.
   - Always verify compiled `.olean` modules with an **uncached monotonic fixed-point walker** (`aletheia claims-lock verify --axioms`, `aletheia audit-check --lean-uncached-axioms`, `aletheia-mcp` `lean_verify`, or `mcp_server/uncached_axiom_audit.lean` loaded with `loadExts := false` so zero untrusted `@[init]` code runs).
3. **Poolboy Serialization (`K-06`) & Memory Cap:**
   - Always gate `lake build`, `lean -M 2048 -j 1`, and `leanchecker --fresh` through `host_resource_guard.py --pool lean --wait-seconds 15 --exec -- ...` (max `2` concurrent Lean builds host-wide) or call the `lean_verify` tool on `aletheia-mcp`.
   - **NEVER** pass `leanchecker --help` or `leanchecker -h` (Lean `4.37.1` 17.7 GiB OOM bug), and **NEVER** set `ulimit -v` on Lean (use `lean -M 2048 -j 1` instead).
4. **Fresh Kernel Check Before Claiming `[done]`:**
   - Run `$HOME/.local/bin/leanchecker --fresh` (`RC=0`) on the compiled `.olean` environment alongside the uncached fixed-point axiom audit and record exact theorem counts, axiom breakdowns, and SHA-256 receipts.
