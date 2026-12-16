# Follow-up questions

Each row names what the sharpened cutoff makes testable and the result that would kill it.

| Question | Why it is now in reach | Kill test |
|---|---|---|
| Does the cutoff exponent have slope $129/11$ for every $j$? | $3h=12j-3\lfloor j/11\rfloor-6$ is exact; with $A=47/4$ the scan to $j<2500$ fits $47j/4+71$, binding near $j=109$, and the margin grows linearly after that | some $j\ge2500$ needs more than $47j/4+71$, or the block-ratio argument fails for slope $47/4$ |
| Does `LogGap 12 (74+ε)` hold for every real $\varepsilon>0$? | `LogGap` takes a real $C$; the `+1` in `A+C+1` only converts $\log_2$ to $\ln$, and $2^{2^n(2^\delta-1)}\ge1/\ln2$ already for tiny $\delta$ once $n\ge86$ | the $j<2$ branch of `logGap_of_bounded_cutoffs` or `tower_le_log_of_triple_log` needs the full unit |
| Do EffectiveRoth and EffectiveSubspace carry the same rounding slack? | both use `heightEnvelope explicitGrowth`; EffectiveRoth bounds it by $2^{2^{49}Wn}$ with $n\ge26$, EffectiveSubspace by `heightEnvelope_explicitGrowth_le` | exact minimal prefactors for those chains equal the published ones |
| Does the Lean realization of the $12j+62$ cutoff go through? | the change is local to `Cutoff.lean` (choice of $K$ and the final `calc`) plus the two specialisations | a kernel failure, or `omega`/`nlinarith` unable to close the block lemma at $2^{40+3q}$ |
| Does the stage-two exponent $3\kappa+3$ buy anything? | `decompose_with_Y` holds under $\delta+G\le2G'+1$ (sharp) | no downstream inequality uses the extra unit (expected: close as `N0`) |

## Internal routing (not shipped)

- `studies/stepanov`: share the two-sided simplex sandwich (C1) as a common lemma between the Dyson-index block and the weighted dimension count; `N0`.
- p-adic tracks (Faulhaber `K=p−1`, E6): the only exact shared invariant is defect valuation 1 of $D_i^p-D_{i+1}$ over ℤ (B4). No slope transfer; do not reopen without a typed map.
- `hawking#1` Bruhat–Tits ↔ RationalAbc Hadamard cone: both CAT(0) (F1); a joint study would need a concrete filtration-to-tree embedding, not yet defined.
- Lean: hold until `LAKE_BUILDS` is allowed; the target is one file.
