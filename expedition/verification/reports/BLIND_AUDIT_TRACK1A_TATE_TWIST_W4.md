# Blinded Referee Audit — Track 1a, Tate twist W4 (signed Bala sums at centre −4)

**Packet:** `scratch/track1a_tate_twist_w4/` (`FINDINGS.md`, `TateLift.lean`, `lakefile.toml`, `lean-toolchain`, `lean.log`, `verify.py`, `verify.log`, `grid.cpp`)
**Date:** 2026-12-15
**Verdict:** **PASS_WITH_MINOR_NOTES**. 0 blocking items, 8 minor items.

Scope and limits of this audit:
- `data.csv` and `jobs.txt` were **not read**, as instructed.
- **Local Lean kernel re-execution was skipped because of the RAM guard** (MemAvailable ≈ 0.75 GiB, below 2 GiB). The Lean status below comes from a line-by-line source audit plus the recorded `lean.log`. Nothing was rebuilt.
- The independent verification is a new script that replaces the staged one. Details are in §3.

---

## 1. Lean 4 source and axiom audit (`TateLift.lean`, `lean.log`)

**Toolchain and log.** `lean-toolchain` is `leanprover/lean4:v4.36.0` and `lakefile.toml` declares the single lib `TateLift`. `lean.log` records Lean 4.36.0, `Build completed successfully`, `lake build RC=0`, `leanchecker --fresh RC=0`, and `#print axioms` for each of the 10 theorems with result `[propext]` only. The log is consistent with the source: 10 `#print axioms` lines sit at lines 158–167, which match the log's line numbers.

**Hygiene scan.** The file has no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `set_option`, `opaque`, `extern` or `implemented_by`. It imports only `Init` and has no Mathlib. `decide` is used only on closed `Nat` literal inequalities, which the kernel checks. `ac_rfl` and `simp only` are standard.

**Declarations: 10 theorems and 2 defs.**

| Decl | Statement (paraphrase) | Audit |
|---|---|---|
| `weaken` | a≤b, pᵇ∣x ⇒ pᵃ∣x | correct |
| `scale` | pᵃ∣x ⇒ p^(a+b)∣pᵇx | correct |
| `first` (def) | d(j+2)+p³d(j) = Q₁ with a=0, indexed so `first d j` = F_{j+2} | matches inert Q₁ = 1+p³L² |
| `staircase` | p^c∣f0, ∀j p^(c+6j+5)∣f(j+1)+p⁵f(j) ⇒ p^(c+5t)∣f(t) | correct; hypothesis is satisfiable (not vacuous) |
| `inert` | p³∣F₂, p⁵∣F₃, ∀i p^(8+3i)∣F_{i+4}+p⁵F_{i+2} ⇒ p^(3+5t)∣F_{2+2t}, p^(5+5t)∣F_{3+2t} | Exactly the FINDINGS implication. 3+5t = ⌊5r/2⌋−2 at r=2+2t and 5+5t = ⌊5r/2⌋−2 at r=3+2t. 8+3i = 3r−4 at r=i+4. Checked by hand on both parities: the odd parity uses the weaker requirement 10+6j ≤ 11+6j. |
| `sharp` | p≠0, p^(c+1)∤f0, ∀j p^(c+5j+6)∣f(j+1)+p⁵f(j) ⇒ p^(c+5t+1)∤f(t) | Correct; uses `p≠0` for cancellation. Instantiation check: depth 4 (c=8) needs 14 ≤ 3·6−4 = 14, and depth 3 (c=5) needs 11+5j ≤ 11+6j. This agrees with "equality at depths 3 and 4 propagates". It is **not instantiated** in the file. |
| `linearLift` | x−p^{b+k}u, y−p^b v, u−v controlled ⇒ p^(b+t+k)∣x−p^k y | Correct: x−p^k y = (x−p^{b+k}u) − p^k(y−p^b v) + p^{b+k}(u−v) |
| `quad` (def) | f(j+2) − p^k a f(j+1) + p^(2k+1) f(j) | matches Q_k = 1 − a p^k L + p^{2k+1} L² |
| `cubicStep` | k≤2, p^(c+3j)∣f j ⇒ p^(c+3i+2k+1)∣Q_k f at i | Correct; the side condition k≤2 is necessary and present |
| `cubicLoss` | p^(3j)∣f j ⇒ p^(8+3i)∣Q₂Q₁f at i | Correct: loss 3 then 1, total 4, i.e. 3r−4 at r=i+4. This matches "the combined loss is four". |
| `quadAdd` | linearity of `quad` | correct |
| `twoLayers` | d = u+v+e, Q₁u=0, Q₂v=0, e cubic ⇒ Q₂Q₁d at 8+3i | Correct; this is the "sufficient stronger condition" of FINDINGS. The decomposition is an unproved hypothesis, and FINDINGS says so explicitly. |

**Scope match.** Every Lean theorem is a conditional statement about integer sequences. None of them mentions V, binomials, traces or the analytic inputs. FINDINGS states this in so many words: "It does not formalize the binomial or analytic inputs". No hypothesis is vacuous; the zero sequence satisfies all of them, and the real data satisfies them too (see M4 in §3). No Lean result is overclaimed as proving the open 3r−4 estimate.

**Lean status:** Source audit is clean, with propext only per the log. The kernel was not re-executed locally because of the RAM guard.

---

## 2. Mathematical proof audit (`FINDINGS.md`)

### 2a. Reflected two-moment proof (steps s∈{1,2}, a=−4, p≥5, h=r+v_p(n))
- **Reflected identity V(x)=ΣA_k.** Confirmed in exact ℚ for s=1,2, with m ∈ {−26,−7,−5,−3,−2,−1} and also m ∈ {1,2,5} via polynomiality.
- **Ratio (2).** Confirmed exactly, including the (C,D) shifts.
- **Digit transfer (3).** Confirmed exactly for both s at p=5 and p=7. I also checked J(l,k) for s=1 by hand.
- **(1) [k^b]_x ∈ x²ℤ_p.** Confirmed termwise. Integrality of U and U(px)−U(x) ∈ pxℤ_p are also confirmed.
- **Mod-p harmonic identities.** T*=3H₂/(2p), S₃=−2T*, h₀=H₂/p−2S₃, T*=2B*+S₃, A*=h₀−3f, O*=2(B*−S₃)=A*−18f, and T*≡B_{p−3}. All confirmed for every prime 5≤p≤43 (the Bernoulli check for p≤31).
- **Cubic zero.** The degree-3 zero (3l+18x for s=1, −9l−3x for s=2) holds as an algebraic identity given the identities above. I checked it by hand and numerically for all residues l, x.
- **Cubic coefficient.** T(x)−1 ≡ 6p³f x³ (mod p⁴x³) is confirmed, and f is a unit at p=5.
- **Ledger.** With y=x/p, the expansion is D₃Δ_r = p⁷y⁴(aE+(p−1)b)U(y)+O(p⁷y⁵). Re-derived by hand from V(px)−V(x)=p³x³aU+p⁴x⁴bU+O(p⁴x⁵) and U(px)=U+pxEU+O(p²x²). Applying D₄ gives 11+5v_p(y/p) = 5h−4. So the bounds **3h, 4h−1 and 5h−4 follow correctly from the stated expansions.**
- **Table (5) and the moment-reduction bookkeeping.** Very compressed. I found no error, but these parts cannot be fully re-derived from the text alone (minor note N1).
- **Arbitrary slope K+1 with finite loss.** This is a qualitative argument, existence only, and FINDINGS correctly claims no optimal loss (N2).
- **Naive triangular loss failures.** p=5, m=−26, n=1, r=3 gives v(D₄D₃Δ₃)=**11** against 12 for **both** s=1 and s=2. The proved 5h−4 bound is attained, so it is sharp. At p=7, K=6 the claim is correct, but FINDINGS and `verify.log` give no explicit witness (N3). This audit supplies one: **p=7, s=1, m=−1, n=1, r=5 gives v(D₆D₅D₄D₃Δ₅)=24 against 7r−10=25.** I also confirmed the K=5 witness at p=5, m=−26, r=4: 17 against 18.

### 2b. Two-step induction and the inert staircase
- The implication [v F₂≥3, v F₃≥5, F_r = −p⁵F_{r−2} + O(p^{3r−4}) for r≥4] ⇒ v F_r ≥ ⌊5r/2⌋−2 is correct. That is the Lean `inert` theorem; the parity bookkeeping was checked above.
- Base cases rely on "the previously established 2r−1 result", which is not contained in this packet (N4). Numerically F₂ and F₃ satisfy ≥3 and ≥5 on all tested inert rows.
- The equivalence of 3r−4 for Δ and for B is correct. Two facts support it. First, the error Δ_r − B_r = N·O(N²) has order ≥3(r+u) ≥ 3r, and both Δ₀ and B₀ are 0. Second, `cubicLoss` shows Q₂Q₁ costs exactly 4 on a cubic error.
- The p∣n caveat is correct, and in fact sharp. At p=5, step 3, m=1, n=5, r=4 the value is v(Q₂Q₁Δ₄)=9, which is below the shifted target 3(r+u)−4=11. The shifted estimate genuinely fails at degree four.

### 2c. m=0, p=5 central-ratio obstruction
- V(N)=(−1)^N C_N at m=0, independent of s, is confirmed exactly for N<30 and s∈{1,2,3,4,6}.
- C_{5^j} is a unit, v₅Δ_r = 3r, and Δ_r/5^{3r} ≡ 3 (mod 5) is constant. Confirmed for r=1..8.
- **Step 3 (a=0).** Q₁ gives exactly 3r−3 for r≥3, and Q₂Q₁ gives exactly 3r−4 for r≥5, by strict dominance. Q₃Q₂Q₁ stays at exactly 3r−4 for r=7,8, which is below 4r−10, so there is no slope 4. D₂ lowers the order to 3r−5 at depth 8. D₃Q₃Q₂Q₁ ≥ 4r−10 holds at r=7,8.
- **Step 4 (a=−2).** I re-derived the tie multipliers (1−a)=3 by hand at the Q₂ factor **and** at the Q₃ factor, where the p³ lag also ties. "Preserves that nonzero digit" is correct in the sense of a unit multiplier.
- **r=4 optimality.** At step 3, m=0 gives only 9 at r=4; FINDINGS correctly uses the row m=n=1, which I confirmed gives exactly 8. (At step 4, m=0 itself already gives 8.) The Status bullet calls the optimality "unconditional". At r=4 it rests on an exact finite computation rather than the central-ratio argument (N5).

### 2d. Second-order constant-term reduction
- The identity X^N G with G^{mN+1} = (1−t⁻¹)^{−mN−1} reproduces the signed binomial. ψ(G)=G holds, so CT(Gσ(Y)) = CT(GY).
- The factorial bound v_p(j!) ≤ j−3 for j≥4 (and 3! a unit for p≥5) gives the O(N²) remainder. Checked.
- The convergence and continuity of CT on the completed ring where H lives is asserted, not spelled out (N6).
- The remaining open item is a decomposition of B into Q₁- and Q₂-annihilated parts plus a cubic error. Equivalently, it is the mod-N² cancellation between the quadratic weight H² and the derivative of the linear weight. It is **identified honestly and not claimed.**

### 2e. Other claims
- **Step 6, p=7, single-trace double product.** Order 5 at (7,−1,1,4) is confirmed. The split pair satisfies ≥2r−2 at r=4.
- **Traces.** a=0 if and only if p≡2 (mod 3) for step 3 and p≡3 (mod 4) for step 4, confirmed for p≤29. At p=5, a₃=0 and a₄=−2.
- **Declaration count.** FINDINGS says "its ten declarations". The file has 10 theorems plus 2 defs (N7).

---

## 3. Independent exact ℤ/ℚ and modular verification

**Script:** `/var/tmp/blind_verify_tate_w4_clean.py`, pure stdlib, written independently of `verify.py`.
- **SHA-256:** `c45465494253978c167ea458fc2c2eb2bd43b6d13dd7f57c43828eb7e4f9b612`
- **Hygiene:** zero `assert` statements; every check raises `RuntimeError` on failure. Run with `PYTHONDONTWRITEBYTECODE=1`.
- **Precision:** the modulus is p^c with c ≥ bound+2 throughout. For the m=0 block, c=27 ≥ 3·8+2.

**Replacement note:** the previously staged script had a wrong expectation. Its test T3 required v(Q₂Q₁Δ₄)=8 at m=0, but the true value is 9. FINDINGS itself states that r=4 is not reached by the m=0 argument. The script was replaced, and the defect was in the script, not the packet. During development I also caught and fixed a precision-cap artifact in my own script, where 3r=c at r=8.

**Run results:** all three runs exit with RC=0, and their outputs are identical once the timing is stripped.

| Run | Result | Time |
|---|---|---|
| `-I -B` | **19,867 checks PASSED** | 1.14 s |
| `-I -O -B` | **19,867 checks PASSED** | 1.16 s |
| `-I -B -W error` | **19,867 checks PASSED** | 1.15 s |

**Coverage:**

| Block | What is checked |
|---|---|
| E1 | m=0 identity; reflected identity; ratio (2); transfer (3); (1) termwise; integrality of U; U(px)−U(x) |
| E2 | Harmonic and Bernoulli identities and the cubic zero for 12 primes; T(x) cubic coefficient |
| M0 | Modular engine against exact ℤ for s∈{1,2,3,4,6}, m∈{−26,−3,−1,0,1,2}; trace classification |
| M1 | p=5, n∈{1,2,5} (includes p∣n), s=1,2, m∈{−26,−6,−1,1,5}: 3h, 4h−1, 5h−4; sharp **11 vs 12**; K=5 **17 vs 18** |
| M2 | p=7 K=6 **24 vs 25**; p=7 bounds for s=1,2 |
| M3 | m=0, p=5 staircase and obstruction, steps 3 and 4, r≤8 |
| M4 | Inert and ordinary Q₁ and Q₂Q₁ at p=5,7,11; Lean `inert` hypotheses evaluated on real data; p∣n shift |
| M5 | Step-6 split |

---

## 4. Findings lists

**Blocking (0):** none.

**Minor (8):**
- **N1.** Table (5) and the moment-reduction/denominator ledger are extremely compressed. Expand the b≥9 inequality check and the p=5 special cases, ideally with a small script.
- **N2.** The general-K "finite loss" is existence only. Say explicitly that no explicit loss function is claimed.
- **N3.** The p=7, K=6 obstruction has no explicit witness in FINDINGS or `verify.log`. Add (p,s,m,n,r) = (7,1,−1,1,5) with order 24 against 25.
- **N4.** The base bounds for the staircase cite a "previously established 2r−1 result" that is outside this packet. Cite it or include it.
- **N5.** Optimality of 3r−4 "for every r≥4" is not uniform in method. r≥5 is proved by the central ratio, while r=4 uses the exact m=n=1 computation. State this in the Status bullet.
- **N6.** The second-order CT lift assumes continuity and convergence of CT on the completed ring containing H. Add one sentence specifying the ring or norm.
- **N7.** "ten declarations" should read "ten theorems (plus two defs)". Also, `sharp` is not instantiated, so the propagation of equality is only conditionally formalized.
- **N8.** The Lean build and `leanchecker` results come from the recorded `lean.log` only. This audit did not re-run the kernel because of the RAM guard.

## 5. Draft-PR readiness conditions
1. Apply the wording fixes N3, N5 and N7 in FINDINGS. These are text-only changes and none of them alters a mathematical claim.
2. Cite or attach the 2r−1 base result (N4).
3. Re-run `check.sh <isolated-dir>` on a host with at least 2 GiB available, and confirm that `lean.log` reproduces: `[propext]` only, and `leanchecker --fresh RC=0`.
4. Keep the "Open" status of v_p(Q₂Q₁Δ_r) ≥ 3r−4 unchanged. No PR text may present the staircase or `twoLayers` as unconditional.

With items 1–3 done, the packet is **ready for a Draft PR**.
