# FINDINGS — Wave 2 Lattice/Dither Braid W2-4

## Verdicts
1. **Transfer 1 (OPH fair gate ↔ Schuchman): PASS.** Genuine unlock + exact gap.
2. **Transfer 2 (Hexagon ↔ incentre/point-charges/siliquant): SPLIT.** Lemma 4.1 PASS; Lemma 6.1 dyadic-obstruction **REFUTED**.
3. **Transfer 3 (Erdős V_G ↔ codebook): KILL** (surface analogy); V_G=B_G verified but no matched null.

## Transfer 1 — Schuchman (PASS)
4. Schuchman: subtractive dither, error `e=Q_Δ(x+d)−d−x` independent of `x` & uniform iff `Φ_d(2πk/Δ)=0 ∀k≠0`.
5. CF-zero: RPDF `sin(uΔ/2)/(uΔ/2)`→0; TPDF `sinc²`→0; **Gaussian `e^{−σ²u²/2}>0`, Laplace `1/(1+b²u²)>0` — both fail**.
6. OPH gate = 1-bit **subtractive fair coin** (`lo−hi` cancels `delta`): `P(J=1|R=1)=1/2` **exactly** for any symmetric noise, incl. correlated `ρ<1` & heavy-tail. No correlation threshold; only an asymmetric mean offset biases it.
7. OPH 0.003-nat = **first-moment (unbiasedness)** only, not full independence. Reproduced: left=4.625604, fair=4.625190, **diff=+0.00041 < 0.003**; ceiling−left=3.5e-9.
8. Moment nulls (Δ=1, off-grid x): RPDF/TPDF `bias(x)=0`; Gaussian `bias(x)≠0`; TPDF `var(x)=Δ²/4 const`; subtractive-uniform `var=1/12` (all moments input-free).
9. For SiliQuant (2/3/4-bit, `H_a=H+aI`): subtractive-uniform > TPDF > RPDF > Gaussian (strictly stronger decorrelation).

## Transfer 2 — Hexagon (SPLIT)
10. Lemma 4.1: balanced expansion unique shortest, `‖·‖²` gap ≥ 2 — verified exactly (B=5,k₀=2, gaps≥16). **PASS** (closest-vector isolation).
11. Lemma 6.1: `Σ c_j a_j(z)=1 ∀z`; Example 6.2 `c₀=1,c₂=−15,c₆₆=1/3` — reproduced exactly (`H_h=66`, `(a₀,a₂,a₆₆)=(1,0,0)|(0,1,48)`).
12. **Obstruction REFUTED:** `c₀=c₂=1` (integer, hence dyadic) also works, since `a₀(z)+a₂(z)=1 ∀z`. The `1/3` is a construction artifact, not an obstruction.
13. Source of the 3: `3 ∤ det=4B²=100`; the 3 enters via weight `12hm₀`, `12=2²·3` (from `S₀⁴=I`, `S₀²=(S₀T)³`). No `3|det` / dyadic obstruction theorem holds.

## Transfer 3 — Erdős #361 (KILL for codebook braid)
14. `V_G(ν;d)=B_G(ν;d)` verified: `S(1/4)=P₅(1/4)=1/20`; `5/16` (4∤n), `3/10` (4|n); `S(1/3)=1/12`; period `L(1/20)=12`.
15. (a) `V_G` = packing-under-forbidden-**monoid**-image; siliquant = **covering**-radius avoiding a **point**. Dual + avoidance object differ ⇒ **KILL**.
16. (b) Schuchman ↔ siliquant: **PASS** (exact moment null). (c) Hexagon isolation: **PASS**; common-weight obstruction: **KILL**.

## Top actionable PR
17. `siliquant`: dither-moment-hierarchy study (exact-ℚ Schuchman CF gate + `bias(x)`/`var(x)` nulls vs `shape/certified.py`/`harness/tq.py`).
18. `incentre-lattices`: formalize Lemma 4.1 balanced-expansion isolation (closest-vector + gap≥2) in Pure-Init Lean 4.36.
19. `point-charges` + upstream OPH: corrected obstruction note (3 from `12=2²·3`, not `3|det`; fair gate is first-moment, not full Schuchman).

## Receipt
20. `python3 -I -B`, `-I -O -B`, `-I -B -W error` all exit 0; `__pycache__`/`.pyc` = 0; zero bare `assert`; no pushes/PRs.
