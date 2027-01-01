# Jan 1 Shipped PRs — Uncached Transitive Fixed-Point Axiom Audit (`9/9` PRs)

**Date:** `2027-01-01`
**Auditor:** `uncached_axiom_audit.lean` (`f27af105e49742308c904cf5941b442833a3cf41228ecb2ffa041e3dc2e1c937`, Lean `4.37.1` toolchain `import Lean` only; zero Mathlib)
**Execution Discipline:** Isolated temporary `.olean` compilation (`mktemp -d /tmp/lean_9pr_audit.XXXXXX`, cleaned on exit) under `host_resource_guard.py --pool lean` (`lean -M 2048 -j 1`, `timeout 60`). Every publish checkout verified `git status -s` clean (`REPO_DIRTY=0`).
**Modes Run:**
- **Safe default (`loadExts := false`):** zero untrusted `@[init]` execution, exact + hardened kernel-package uncached monotonic fixed-point closure.
- **Differential (`--compare-lean-cache --fail-on-cache-bug`, `loadExts := true`):** compares uncached fixed-point closure against Lean `4.37.1`'s `Lean.collectAxioms` (`exportedAxiomsExt` / `#print axioms`).

---

## Executive Verdict

- **Soundness (`9/9` PASS):** **ALL `9/9` shipped Jan 1 PRs (`878` non-internal module declarations, `285` public theorems across `weft-loom#105`, `math0#663..#668`, `kernels#130`, `bayt-al-hikma#44`) have `policy_violations = 0` and `kernel_closure_extras = 0`!** Zero custom axioms, zero `sorryAx`, zero `native_decide`/`bv_decide` native axioms, and zero hidden kernel-closure escapes anywhere in the entire Jan 1 wave.
- **Live Wild Hit of Lean `4.37.1`'s `CollectAxioms` Bug on `Foundation-0/math0#666` (`QgkGdnSkiCore.lean`):**
  - On `math0#666` (`88db2880b1c1`), **`7 / 257`** real production declarations (`SFSteps`, `SFStep.congL`, `SFStep.congR`, `SFStep.stepFAtom`, `SFStep.stepS`, `SFSteps.refl`, `SFSteps.below.refl`) had **`[propext, Classical.choice]` silently dropped to `[]` by Lean `4.37.1`'s `#print axioms` / `Lean.collectAxioms`**, while our uncached fixed-point walker recovered the exact `[propext, Classical.choice]` dependency on all 7!
  - Because `propext` and `Classical.choice` are standard Lean axioms, `math0#666` remains **`100%` sound (`policy_violations = 0`, `SAFE_RC = 0`)** — yet this live wild hit proves the Lean `4.37.1` premature-cache bug already fires on ordinary pure-`Init` inductive reduction relations in our own production PRs.

---

## Complete `9/9` Receipt Table

| # | Live PR | Local Publish Commit | Module (`.lean` SHA12) | Public Thms (Total `theorem` Lines) | Declarations Audited | Exact / Hardened Graph Nodes (Passes) | Safe RC (`loadExts=false`) | Diff RC (`--fail-on-cache-bug`) | Policy Violations | Cache Under-Reports (`CollectAxioms` Bug) | Kernel Closure Extras | Axiom Breakdown (`OK` Declarations) | Repo Dirty |
| :-: | :--- | :--- | :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :--- | :-: |
| 1 | `Moissanite-Labs/weft-loom#105` | `c49c5bb3c740` | `RedaptGdnInvariants` (`aee87a0c8139`) | `31` (`31`) | `150` | `3049 / 3164` (`16 / 16`) | `0` | `0` | `0` | `0` | `0` | `126 []`, `4 [propext]`, `20 [std-3]` | `0` |
| 2 | `Foundation-0/math0#663` | `7d23129b4990` | `AlmanKreissCore` (`808010843602`) | `41` (`44`) | `105` | `3771 / 3896` (`16 / 16`) | `0` | `0` | `0` | `0` | `0` | `72 []`, `3 [propext]`, `4 [propext, choice]`, `26 [std-3]` | `0` |
| 3 | `Foundation-0/math0#664` | `50f46f4344bf` | `RuddEdgesCore` (`92572df0d63f`) | `27` (`27`) | `29` | `3479 / 3596` (`16 / 16`) | `0` | `0` | `0` | `0` | `0` | `5 []`, `2 [propext]`, `22 [std-3]` | `0` |
| 4 | `Foundation-0/math0#665` | `f883d69c7994` | `Chromatic7FiniteCore` (`98d0281556ff`) | `46` (`46`) | `89` | `2609 / 2709` (`13 / 13`) | `0` | `0` | `0` | `0` | `0` | `52 []`, `3 [propext]`, `3 [propext, choice]`, `31 [std-3]` | `0` |
| 5 | `Moissanite-Labs/kernels#130` | `c269de9bffb8` | `PcDagPhaseE8Core` (`763b6433205f`) | `18` (`24`) | `34` | `1960 / 2044` (`16 / 16`) | `0` | `0` | `0` | `0` | `0` | `11 []`, `6 [propext]`, `3 [propext, choice]`, `1 [propext, Quot.sound]`, `13 [std-3]` | `0` |
| 6 | `Foundation-0/math0#666` | `88db2880b1c1` | `QgkGdnSkiCore` (`5fa9d584f8d3`) | `35` (`35`) | `257` | `3732 / 3833` (`16 / 16`) | **`0`** | **`1` (7 wild cache hits!)** | **`0`** | **`7`** | `0` | `164 []`, `19 [propext]`, `44+7 [propext, choice]`, `23 [std-3]` | `0` |
| 7 | `Foundation-0/bayt-al-hikma#44` | `c166c3e9ed02` | `ConceptualInvarianceCore` (`8ac43330dfdc`) | `23` (`23`) | `25` | `3288 / 3390` (`16 / 16`) | `0` | `0` | `0` | `0` | `0` | `5 []`, `3 [propext, choice]`, `17 [std-3]` | `0` |
| 8 | `Foundation-0/math0#667` | `2eacab977173` | `CharPWalshSftLte` (`2cae68d21e73`) | `38` (`72`) | `78` | `4359 / 4478` (`16 / 16`) | `0` | `0` | `0` | `0` | `0` | `40 []`, `1 [propext]`, `1 [propext, Quot.sound]`, `36 [std-3]` | `0` |
| 9 | `Foundation-0/math0#668` | `ad97b4a4ab5f` | `ExceptionalCasesCore` (`7bc9ee4f75a0`) | `26` (`26`) | `111` | `3722 / 3843` (`16 / 16`) | `0` | `0` | `0` | `0` | `0` | `83 []`, `9 [propext]`, `19 [std-3]` | `0` |
| **Total** | **9 PRs** | — | **9 Pure-`Init` Modules** | **`285` public** | **`878`** | — | **9/9 `RC=0`** | **8/9 `RC=0`, 1 wild cache hit** | **`0`** | **`7` (all in `#666`, std axioms only)** | **`0`** | **100% standard-only (`0` custom, `0` `sorryAx`)** | **`0/9`** |

*(Note: `[std-3]` denotes `[propext, Classical.choice, Quot.sound]`. Public theorem totals match ledger tallies — `math0#663`, `kernels#130`, and `math0#667` include `private theorem` helpers that are counted in the `theorem` line count and also audited inside `ROOTS_AUDITED`.)*

---

## Live Wild Hit Transcript (`Foundation-0/math0#666`, `QgkGdnSkiCore.lean`)

Exact output from `uncached_axiom_audit.lean QgkGdnSkiCore --compare-lean-cache --fail-on-cache-bug`:

```text
ROOTS_AUDITED 257
EXACT_GRAPH_NODES 3732 FIXED_POINT_PASSES 16
HARDENED_GRAPH_NODES 3833 FIXED_POINT_PASSES 16
CACHE_UNDERREPORT QgkGdnSkiCore.SFSteps lean_collect=[] uncached_exact=[propext, Classical.choice] missed=[propext, Classical.choice]
CACHE_UNDERREPORT QgkGdnSkiCore.SFStep.congL lean_collect=[] uncached_exact=[propext, Classical.choice] missed=[propext, Classical.choice]
CACHE_UNDERREPORT QgkGdnSkiCore.SFStep.congR lean_collect=[] uncached_exact=[propext, Classical.choice] missed=[propext, Classical.choice]
CACHE_UNDERREPORT QgkGdnSkiCore.SFStep.stepFAtom lean_collect=[] uncached_exact=[propext, Classical.choice] missed=[propext, Classical.choice]
CACHE_UNDERREPORT QgkGdnSkiCore.SFStep.stepS lean_collect=[] uncached_exact=[propext, Classical.choice] missed=[propext, Classical.choice]
CACHE_UNDERREPORT QgkGdnSkiCore.SFSteps.refl lean_collect=[] uncached_exact=[propext, Classical.choice] missed=[propext, Classical.choice]
CACHE_UNDERREPORT QgkGdnSkiCore.SFSteps.below.refl lean_collect=[] uncached_exact=[propext, Classical.choice] missed=[propext, Classical.choice]
SUMMARY policy_violations=0 cache_underreports=7 kernel_closure_extras=0
```

**Why this triggered in `QgkGdnSkiCore.lean`:** `SFStep` and `SFSteps` are ordinary inductive reduction relations whose constructors (`SFStep.congL`, `SFStep.congR`, `SFStep.stepFAtom`, `SFStep.stepS`, `SFSteps.refl`) recursively reference `SFStep`/`SFSteps` while a sibling constructor depends on `propext`/`Classical.choice`. During `QgkGdnSkiCore.olean` export, `CollectAxioms.collect` installed the premature `#[]` sentinel on `SFStep` / `SFSteps` before visiting those sibling constructors, permanently poisoning `exportedAxiomsExt` for all 7 declarations!
