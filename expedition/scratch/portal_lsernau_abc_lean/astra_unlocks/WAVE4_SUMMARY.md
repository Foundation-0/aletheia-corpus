# WAVE 4A-1 — EXECUTIVE SUMMARY (SOP-27 Why-Peel + Downstream Cascade, LPI-144)

**Constraint honoured:** no Lean written, no `lake`/`lean`; read-only `rg` on `repo/src/New/` + `repo/src/Theorems/`.
Full treatise: `SOP27_WHY_PEEL_LPI144_ABC_UNLOCKS.md`.

**1. Downstream cascade (U-1/U-3) — honest verdict:** the sharpening `12n+89 → ⌊23n/2⌋+84`
surfaces in exactly **3 statement-level constants** repo-wide:
- `Theorems.abc`/`abc_explicit` K — `Abc.lean:23,33` (hardcoded; edit on integration).
- `abc_numberField` error term — via `AbcNumberField.lean:88` ← `SlopeOne.lean:178`.
- **FLT threshold** `n > 2^2^89+6` → **`n > 2^2^84+6`** — `Fermat.lean:25`, `FermatEquation.lean:19-22`;
  **NOT automatic**: line 22 hardcodes `rw [show 12*0+89 = 89]` and breaks against the sharpened theorem.

**Different branch (NOT tightened):** Serre `abcBound` uses `abc_inequality_slope_two`
(`Serre/Explicit.lean:35`, `A=2^2^109` unchanged); Mordell imports `WittVanishing.Main` directly
(`Mordell/VanishingChain.lean:2`); Skolem is recurrence-only (`PowerSum/Recurrence/Zeros.lean:1-3`);
Erdős–Szemerédi is combinatorial (`SumProduct/Explicit.lean`); ManyTermAbc uses interpolants.
**ε-form (statement unchanged, internal K tightens):** Pillai, Fermat–Catalan, PrimeFactors,
Roth/Subspace. **Szpiro:** partial — via `Rational.lean:20-21` helper (hardcodes `2^2^(12n+89)`).

**2A. Why-peel, Breakthrough A (bedrock L5):** double exponential = product of two concrete facts:
(i) Witt depth compounds multiplicatively across gluing rounds (`m = 2^l`, bedrock: `|W_m(𝔽_p)| = p^m`,
Liouville "small + divisible ⇒ zero"); (ii) slope ratio `j/r` decays only linearly in `l`, forcing
`l = Ω(n)` (`SlopeOne`: `r = 512(l+3) ≥ 3000(n+1)`). Astra's `j=2868` bought coefficient `12→23/2`;
shape `2^2^(Θ(n))` untouched. **Future-back inversion:** single-exponential requires BOTH swaps —
(1) additive-depth charts (Buium p-jets, depth `l₁+l₂` not `2^(l₁+l₂)`) killing beam (i);
(2) exponential slope decay `j/r ≤ 2^(−l)` via single-point Stepanov-style vanishing killing beam (ii).

**2B. Breakthrough B — partition criterion (bedrock):** ABC closes a problem iff (a) conclusion is
finiteness/tendsto (negation gives infinite abc triples) AND (b) `limsup log rad(abc)/log c < 1`
on that family. #936 (powerful ⇒ `rad ≤ √c`, δ=1/2) and #977 factorial: **CLOSED, unconditional**.
#977 main/schinzel/stewart/lai: radical-sufficient (`rad(2^n−1) ~ 2^n` possible) — **structurally
obstructed**; abc's `c ≤ K·rad^(1+ε)` points the wrong way for existence/infinitude conclusions.

**2C. Breakthrough C (bedrock):** tight moves (Seed `tight_catalytic_iff`) and equality moves
(math0 `finite_power_tight_moves`) are the same object — boundary points of the catalytic cone where
the supporting functional is forced to equality — seen from the duality side and the Positivstellensatz
side. Square obstruction = non-tree functional (`Seed/Main.lean:85-89`) as separating hyperplane.
**Law-5 Stage A→B bare theorem for `Foundation-0/math0`:** restate `catalytic_square_obstruction`
purely in math0-native language (asymptotic restriction `≼`, catalytic cone, monotone functionals);
Seed contributes only the existence proof of the separator, which becomes a hypothesis in math0.

**3. Highest-EV next experiment:** the **additive-depth chart-composition kill-gate** in
`New/WittVanishing/Gluing/` — prove or refute that composing charts of depths `l₁,l₂` yields depth
`l₁+l₂`. All double-exponential constants repo-wide (abc, AbcNumberField, Szpiro, Serre slope-two,
Mordell, Subspace, ManyTermAbc internals) flow from the same two beams; this attacks beam (i) at the
root. If refuted (gluing inherently squares depth), EV shifts to Swap 2 or to certifying the
Erdős closable-vs-obstructed ledger via the 2B criterion. Secondary: apply the 2B criterion to
remaining open `formal-conjectures` entries — cheap, mechanical, immediately actionable.
