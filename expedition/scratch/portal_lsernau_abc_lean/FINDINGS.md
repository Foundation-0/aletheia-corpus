# LPI-144 Wave 2A/2B — FINDINGS
**Repo:** `lsernau/abc-lean` @ `6b1a33c` — 2,515 files, 559K lines, 26,533 theorems. No compilation run.
## Scanner (comment-stripped)
| Kw | Raw | Stripped | Location |
|---|---|---|---|
| `axiom` | 1 | **0** | FP: `WittVanishing/JetDuality/Defs.lean:36` doc-comment |
| `sorry` | 289 | **287** | ALL in `Challenge.lean`; zero elsewhere |
| `admit` | 7 | **0** | English verb in comments only |
| `unsafe`/`opaque`/`native_decide`/`implemented_by`/`partial def` | 0 | **0** | None |
**Challenge.lean:** 287 theorems each `:= sorry`. "Nothing imports it." Fix: `:= @Theorems.X`. **comparator.json:** 287 names; `permitted_axioms=["propext","Quot.sound","Classical.choice"]`. **Check.lean:** `Statements.X.proof := @Theorems.X` + `#print axioms` — compile-time 3-axiom enforcement.
## Verbatim Flagship Statements
**`Theorems.abc`** (`Abc.lean:21`): `∀ε>0, ∃K, ∀a,b,c:ℕ, 0<a→0<b→Coprime a b→a+b=c→ c≤K*(radical(a*b*c))^(1+ε)`. Pure Mathlib. `K=exp(2^(2^(12n+89)))`. Engine: `Abc.le_exp_mul_radical_rpow`.
**`Theorems.riemannHypothesis`** (`Riemann.lean:22`): `: _root_.RiemannHypothesis`. Pure Mathlib. Via `Bridge.re_eq_half_of_LFunction_eq_zero (N:=1)`.
**`Theorems.erdos_szemeredi`** (`SumProduct.lean:24`): `∃c>0, ∀A:Finset ℤ, A.Nonempty→ c*|A|^(2-ε)≤max #(A+A) #(A*A)`. Pure Mathlib. Explicit: `tower 9 (700h²(n+1)+d+1)`.
## src/New/ DAG
`Seed(1)`→`Geodesic(2)`→`Gaussian(3)`→`Adelic(4)`→`ModP(5)`→`Lift(6a)`+`FractionHeight(6b)`→`CastelnuovoSeveri(7)`→`Riemann`; `WittVanishing(8)`→`Vojta/Abc`→`Thm.Abc`,`Thm.AbcNumberField`; →`Vojta(9-13)`→`Thm.Vojta`,`Thm.BombieriLang`; →`ThetaBound(14)`→`Thm.Szpiro`; →`Shimura(15)`→`Period(16)`→`Thm.ZilberPink`,`Thm.Faltings`.
**Core engine:** Liouville inequality (integer divisible by `t^k` and `<t^k` is zero) lifted to Witt coords mod p on filtration space with Arakelov-like height. Space exists by diagonal argument on planar tensor networks. Castelnuovo–Severi for primes → RH. **`Lib.Circuit.Shellsort`:** Pratt's sorting network; used in Seed's circuit diagonalization.
## Top Law-3 Risks
1. **CRITICAL:** `Definitions/Shimura/` hand-rolled, no Deligne/Pink bridge (20+ theorems)
2. **CRITICAL:** `Definitions/Variety/` all custom; canonical/big divisor existence not proved
3. **HIGH:** `IsGeneralType` not bridged to `m K_X`
4. **HIGH:** `SmoothCurve` custom; genus may diverge
5. **MEDIUM:** Tame conductor vs full conductor in Szpiro (weaker)
6. **NONE:** ABC/Riemann/ES/Skolem are pure Mathlib, non-vacuous
## `lake build` Targets
1. `lake build Check` (~5min after deps) 2. `lake build Theorems.Abc` (<2 CPU hrs) 3. `lake build Theorems.Riemann` (<2 CPU hrs) 4. `lake build Theorems.SumProduct` 5. `lake build Statements` (~1min)
## Top 6 Unlock Strikes
1. Close 287 `Challenge.lean` `sorry`s → unblocks `lake comparator --paranoid`
2. Bridge `Definitions/Shimura/` to Deligne/Pink → validates 20+ theorems
3. Bridge `IsGeneralType` to `m K_X` → validates 30+ theorems
4. Sharpen ABC constant `exp(2^(2^(12n+89)))`
5. Extract `src/Lib/` (1,560 files, 17,459 thms) into `Foundation-0/math0`
6. Specialize explicit constants → first Lean-verified effective Erdős bounds
## sop19_interpose.json
2/7 pillars, 8 RAG hits — **all vocabulary false-positives** under Law 5. No exact-operator transfer.
