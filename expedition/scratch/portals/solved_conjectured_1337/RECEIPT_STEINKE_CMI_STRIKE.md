# RECEIPT: Steinke CMI Strike (SOP-28)
## Constant Progression (nats)
| Bound | C_I | proper | Source |
|-------|-----|--------|--------|
| Lean baseline | — | 299 / 294.75 | `SteinkeZakynthinou.lean:81` |
| Written loose | ≤ 9 | ≤ 21 | written proof, loose bounds |
| Written exact | < 5.78 | < 13.48 | written proof, exact enclosures |
| **Sharpened C\*** | **< 1.04** | **< 4.01** | **this strike** |
| Method floor | — | ≥ 3.00 | tightness barrier |
Improvement: **3.37×** vs written exact, **74.9×** vs Lean 300.
## Sharpening (SOP-27 Layer Peel)
1. Tight CS: `(r+1)/(r-1)` vs `r²/(r-1)²` — 3.77×; 2. Leaf-cost 3 vs 4 — 9/16;
3. Node charge 4 vs 8 — 1/2; 4. Transport `exp(D_0)` vs `e` — `D_0 ≤ 15/32`.
## Commit
SHA `f6d4ec136e9607df4e4f851e8702b29c8fa06989`, branch
`feat/threshold-cmi-private-tag-sharpening-and-kl-walls`, path
`studies/threshold-cmi-private-tag-sharpening/`, author Ahraz Arifuddin
<ahraz.arifuddin@gmail.com>, NOT pushed.
## Lean (Pure-Init 4.36.0) + Python Verifier (3× R4)
3 modules + root, 37 theorems, all `rw [Rat.lt_iff]; decide`.
`lake build --wfail` RC=0, 0 warnings. `#print axioms`: only `propext`,
`Classical.choice`, `Quot.sound`. `leanchecker -v` + `--fresh` (4 modules) RC=0.
0 placeholders, 0 custom axioms, 0 native computation.
53/53 PASS under `-I -B`, `-I -O -B`, `-I -B -W error`.
stdout SHA-256: `411be55d06b4c2d6ccc647cd642862058d942b7bf52c480e6bd02ac1c9f0db59`.
Zero floats, zero bare asserts; `RG_EXIT=1`.
## Porting Note for `SteinkeZakynthinou.lean:81`
Replace `log 4 ≤ 4`, `log 3 ≤ 3` with exact enclosures → 294.75. Port budget
`C_I = ln2 + L²·CS·node·(1+transport)/(4·A²·omh)` with 4 optimizations → <4.01
nats (>74× collapse). Method floor ≥ 3.00: <4.01 within 1.34× of template optimum;
below 3.00 needs a new mechanism.
