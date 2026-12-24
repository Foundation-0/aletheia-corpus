# Portal 689 — Excavation: *Constant-Time Dynamic Dictionaries Need Randomness* (arXiv:2612.15100v1)
Sorrachai Yingchareonthawornchai (ITS, ETH Zürich) · Goran Zuzic (Google Research) · excavated 2026-12-15

## 1. Static `anc/` audit (no `lake build` was run)
| item | value |
|---|---|
| lean-toolchain | `leanprover/lean4:v4.37.0-rc1` (**not** v4.36.0) |
| dependency | `cslib-frontier` @ `50d84f40…` (transitively Mathlib: `Mathlib.Analysis.SpecialFunctions.Log.Base`) |
| lakefile | libs `Challenge` + `Solution` (14 roots), `autoImplicit=false` |
| comparator.json | 17 theorem names, 0 definition names; permitted axioms `propext, Quot.sound, Classical.choice` |
| files (excl. `.lake`) | 21 (16 `.lean` + 5 config/doc) |
| `sorry` | **17, all in `Challenge.lean`** (exactly 1 per comparator theorem, as the challenge format requires); **0 in `Solution/**`** |
| `axiom` / `native_decide` / `implemented_by` / `extern` / `unsafe` | 0 / 0 / 0 / 0 / 0 |
| `partial` | 1 hit, a **docstring word** (`Solution/CleanState.lean:183` "partial cache μ"), not a `partial def` |

Axiom profile: classical (Mathlib `Real.logb`, `Filter.Tendsto`). It **cannot** be `[]`-axiom. The comparator allows exactly the standard three.

### Challenge.lean ↔ main.tex (17 statements)
`thm_general_worst_case` (thm:general a) · `thm_tradeoff` · `thm_general_amortized` (thm:general b) · `thm_explicit` · `thm_lengths_lower` (thm:lengths a) · `thm_main` · `obs_phi` · `cor_long_amortized` · `cor_long_amortized_startup` · `cor_long_worst_case` · `cor_space` · `wordRAM_symmetric_quantitative_bound` · `wordRAM_positive_resolution` · `wordRAM_long_positive_resolution` · `prop_short` (App. A) · `long_keys_upper_bound` · `thm_lengths_upper` (thm:lengths b).
Headline (`thm_main`): ∀C,V≥1 ∃N₀ ∀N≥N₀, w=2⌈log₂N⌉, ∀ scheme `P : Scheme (Op 2^w) Result (C·N) w` ∃ delete-free distinct-insert `ops`, N≤|ops|≤2N, with **P errs ∨ seqProbes > (1/24)·N·log₂log₂log₂N**.

### Vacuity / hidden-hypothesis audit
- **No vacuity found.** Numeric hypotheses are jointly satisfiable. For example, `hβN : β^(128^(2^d)) ≤ N` with `hβU : N·β^(128^(2^d)) ≤ 2^w` holds once w is large enough. `htu0 ∧ htu` needs β ≥ 2·10⁷(d+1)21^d, which is satisfiable.
- Lower bounds use the **"errs ∨ expensive"** disjunction. Correctness is not assumed, so a wrong scheme cannot satisfy them vacuously. `hquery` (worst-case variants) does constrain P, but such schemes exist (FKS-type, see `J_fks`), so the bound has content.
- `cor_long_amortized_startup` quantifies **∀ P_credit : ℝ**. That makes it strong: it rules out any additive start-up credit.
- Scale caveat: the constants are astronomical. The cert's `H2` shows the d=1 bound only beats the trivial one at log₂N ≥ 414907. The statements are true but not quantitatively practical.
- Toolchain caveat: the brief assumed v4.36.0, but `anc` pins **v4.37.0-rc1**.

## 2. Stage A → Stage B bare operators
- **Stage A (model):** a deterministic cell-probe `Scheme` over `Mem S w`, with S=C·N cells and w-bit words. Ops are insert/delete/query on universe 2^w. The cost measures are `seqProbes` and `cellChanges` (Σ Hamming distance per op).
- **Stage B operators:**
  1. **first-probe pinning:** fix the content of the first cell probed (C_one_probe, E_pinning).
  2. **cache replay / depth collapse d→d−1:** the partial cache μ along the current path (D_replay, `DepthCollapse.lean`).
  3. **inductive potential:** exponent 128^(2^d), so ε_d = 1/(2·128^(2^d)) (A_exponents; 128^(2^d) overtakes 2·A_d from d=4 onward).
  4. **depth-0 Fano counting:** zero-probe answers need ≥3 advice bits (B_depth_zero).
  5. **endgame:** linear probe forcing (G_endgame).
  6. **headroom:** Φ = min(log₂N, w−log₂N)/log₂w, giving the bound log₂log₂Φ (K_headroom, `obs_phi`).
- **Upper side:** a short-key trie with h ≤ 2c levels, (4c+3)N cells and (6c+2)m probes (`prop_short`, I_short_keys). Long-key B⁺-tree (`long_keys_upper_bound`). The FKS randomized contrast uses 225 cells, ≤5 probes and 546 changes at N=32 (J_fks).

## 3. Python certificate (`verify_portal689_cell_probe.py` → `PORTAL689_CERT.json`)
- **698/698 PASS** after a one-check repair. The run is byte-identical ×3 except the `runtime_s` line (stdout sha256 `f0aa66ec…`).
- **Repair (I7 only):** the original I7 scanned log₂N < 160 and **failed** with c=2,3 last-bad=159, a scan-window artifact. An exact rescan to 8192 finds the Prop A.1 "large N" threshold is **finite**: no failure for c=1, last failure at log₂N=569 for c=2, and 2092 for c=3. I7 now scans j<4096 and pins `{1:None, 2:569, 3:2092}`. The backup is at `/tmp/verify_p689.bak`.
  **Finding:** the paper's "for large N" in Prop A.1 (h ≤ ⌈4c/3⌉ ≤ 2c) only takes effect at **N ≥ 2^570 (c=2) / 2^2093 (c=3)**.
- Negative controls / sharpness:
  - B2 has 13104 depth-0 cases with min margin 85/24.
  - C1 is exhaustive over 25 cases.
  - C2 last feasible j at w=2log N, with first paper-pinning room at j=7.
  - G3 last failing k=7.
  - H3 brackets y* ∈ [18215/256, 18216/256].
  - K: peak w=2k has Φ>9, while short/long w has Φ≤2.
- The old cert sha256 was `0b0b0ba9…`. The new cert sha256 is **`d0261c0b…dcc6`**.

## 4. Pure-`Init` Lean 4 clean-room target (`[]` axioms)
The paper's statements depend on ℝ and Filter, so they are out of scope for `[]`. The sharpest Nat-only, kernel-checkable target is the **Prop A.1 trie-parameter lemma**:
```lean
-- Foundation-0/quotient-lp-bounds : PropA1.lean   (Init only, no Mathlib)
def clog2 (x : Nat) : Nat := (x - 1).log2 + 1          -- or bit-length form
def trieOK (c j l : Nat) : Bool :=                      -- w = j + l, bucket bits j, remainder l
  let w := j + l
  if 2^l > j^c ∨ 2^l ≤ w then true else
  let b := (w - clog2 w - 2) / l
  b ≥ 2 && (l + Nat.log2 b - 1) / Nat.log2 b ≤ 2*c
theorem propA1_c2 : ∀ j, 570 ≤ j → ∀ l, trieOK 2 j l = true      -- symbolic, structural proof
theorem propA1_c2_sharp : trieOK 2 569 l₀ = false := by decide    -- boundary witness (sharpness)
```
Steps: (i) a `decide`/`rfl` window certificate for c=1 on j∈[4,4096). (ii) A sharp witness at j=569 (c=2) and j=2092 (c=3). (iii) A symbolic `∀ j ≥ 570` via monotone bounds on `Nat.log2`. Check with `#print axioms` = `[]`, avoiding `omega`/`simp` lemmas that pull in `propext`.
Secondary target: the `cellChangesFrom` additivity identity (F_bookkeeping, 27132 cases) on `Fin S → Nat` memories.

## 5. Turn-0 interposition (SOP-19) — `interpose_p689.json` sha256 `032bdb9e…49a4`
- Pillars hit **2/7**:
  - `verification_swarm` (score 2): `eval_governance_efficiency` via "cache", and `asymptotic_mirage_mutation_gate` via "worst-case".
  - `architecture_silicon` (score 1): `hardware_memory_sparsity` via "cache".
  - 0 hits: bio_connectome, historical_heritage, optimization_quantization, physical_engineering, **pure_math_formal**.
- RAG top hits: P440 (Sliced Amortized OT) and P006. Both are `CANDIDATE_NEEDS_OPERATOR_PROOF`, i.e. lexical ("amortized") and not operator-level.
- **⧅ 2-point gauge differencing** (each pillar compared against the Bayt al-Ḥikma / SOP-16 transmission baseline):
  - The only non-lexical transfer is **verification_swarm ↔ `asymptotic_mirage_mutation_gate`**. The H2/I7 findings (bounds bite only at log₂N ≥ 414907, Prop A.1 at N ≥ 2^570) are a textbook asymptotic mirage, and both points of the gauge agree.
  - architecture_silicon↔"cache" is a **false friend**: the paper's μ is a proof-side partial memory map, not hardware cache. The difference is nonzero, so it is rejected.
  - pure_math_formal = 0 is a **classifier miss**: the real target is §4.
  - SOP-16 (Bayt al-Ḥikma transmission lineage) has no hit. The FKS (1984) → this-paper lineage is a CS-theory transmission, not a historical-heritage one.
- **⧇ Obstructions:**
  - (1) ℝ/Filter/Mathlib dependence blocks a `[]`-axiom port of the statements themselves.
  - (2) Toolchain mismatch: v4.37.0-rc1 vs the house v4.36.0.
  - (3) Constants of size 128^(2^d) make every finite instantiation of the lower bounds astronomically non-decidable. Only the upper-bound arithmetic (Prop A.1) and bookkeeping are kernel-checkable.
  - (4) The interposer's lexical matching gave no exact operator transfer (law5_guard holds: TURN0 candidates only).

**VERDICT: PASS.** The audit is clean (17 challenge `sorry`s by design, 0 in Solution). 698/698 checks pass after an I7 scan-window repair. A `[]`-axiom target is identified.
