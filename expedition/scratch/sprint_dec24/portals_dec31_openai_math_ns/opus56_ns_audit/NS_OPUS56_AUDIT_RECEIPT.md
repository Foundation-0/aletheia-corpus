# Receipt: `openai/math` @ `a2bbc6fd`, Family 388 (unforced 3D Navier–Stokes)
**SHA-256 of generated files**
- `b38e821d5ee55b6f255be778db45f5c0b54d7246dcdb616e3ea7da2de219c2e9` audit_ns_lean_static.py (output `a0cefe456aa5869bfbe27945326b75641ac540b015d4c99c9b69f2fa34180301`)
- `b045478db87d6b25b7ac99dc3877e97ce5550e2f337eec40b566ef10ddb2844a` verify_ns_ratchet_toy.py (output `a65bca8f1f6d2fa0d7aac571eecc300f08f7836f7cc117ad4a05699f266f442d`)
- `d3eda4cdf2054a34f2dd0d442ee6d551a376c4c5eba40c92f85691929715a667` NS_LEAN_STATEMENT_AUDIT.md
- `22e66d2a3d9c5afeaaa4a4af91dc58cc32242e8c5749174523731f8ee38b81d5` NS_FIVE_PAPER_SYNTHESIS.md
- `c01472793a3eed81db6d7ba979ed8f870b4dee162366f425574d92c490108a9a` SOP27_WHY_PEEL_NS_FAMILY388.md
- Both scripts: exit 0 and identical output under `-I -B`, `-I -O -B`, `-I -B -W error`; stderr 0 B; PYCACHE=0. The receipt cannot list its own hash.

**Lean, static only:** files 4425, lines 1658494, `sorry` 0, axioms 0, `unsafe` 0, `implemented_by` 0, `native_decide` 0, `extern` 0; `admit` 11, all identifiers. Clay closure: 3237 staged files plus 505 modules fetched from the same commit, also 0.
**Statement:** faithful to the Clay text and pressure erratum; `f := 0`; every ν > 0. Deviation (not Clay): extra `sorry` in a definition, `NavierStokesVelocity.lean:454`.
**Not done:** no compilation, `#print axioms`, or Comparator run; the long estimates of Papers I–V were not re-derived.

**Toy, exact (46506 checks), a = e^(−νλ₁), b = e^(−νλ₂), R = U⁻¹DUD:** D = I ⇒ R = I; [D,UUᵀ] = 0 ⇒ ‖R‖ ≤ 1.
- Shear s: ‖R‖ > 1 ⇔ s² > e^(ν(λ₂−λ₁)) sinh(2νλ₁) sinh(2νλ₂)/sinh²(ν(λ₂−λ₁)/2); as ν→0⁺, |s| > 4√(λ₁λ₂)/|λ₂−λ₁|.
- SL₂, g = U₁₂U₂₁ ≥ 0: ρ(R) > 1 ⇔ g > sinh(νλ₁) sinh(νλ₂)/sinh²(ν(λ₂−λ₁)/2). Paper I (frozen model): gain r²k(1 − e^(−νk²t)) per first cycle.
**Premises corrected:** Paper V is not on the path to Clay; (B)/(D) are Lean-only; the ball is open in H³/L^∞/L³, not C_c^∞; normal U can amplify and a weak shear does not.

**Next:** 1. Build at the pinned toolchain; run Comparator with the second kernel on `NavierStokes.json`. 2. Referee uniformity in the generation in Paper IV, Thms 7.1 and 20.1, and the order "C_n before b" in Paper III, Thm 1.1. 3. Write a prose proof of the periodic theorem from `Periodization/`.
