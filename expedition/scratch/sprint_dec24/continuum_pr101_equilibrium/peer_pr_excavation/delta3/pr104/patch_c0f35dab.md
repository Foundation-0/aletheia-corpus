@@ -8,9 +8,9 @@ These notes work through the five open packages on the entropic Madelung questio
 |---|---|---|
 | continuum #101 | `5cc964c` | the transcript and the research target |
 | continuum #102 | `89289de` | refutation of the original wall, the repaired wall, rotation, particles, Dirac field, torsion |
-| continuum #103 | `59ac112` | obstruction set, finite-resolution identities, compiled Lean package |
-| gravity #41 | `089a17d` | vacuum stability and Kerr obstructions |
-| physics0 #25 | `fc5c684` | finite-resolution identities |
+| continuum #103 | `4702c58` | obstruction set, finite-resolution identities, compiled Lean package |
+| gravity #41 | `d7dbd6b` | vacuum stability and Kerr obstructions |
+| physics0 #25 | `469be4d` | finite-resolution identities |
 
 Each claim carries a label.
 
@@ -38,12 +38,12 @@ The strongest link is still the first, now with #102's own qualification. Whethe
 
 ## 1. Notes for the other packages
 
-Things found while reading that the authors may want to act on. Items 1 to 4 are still open at the commits listed above.
+Things found while reading. Items 1 to 4 were raised in the first two passes and have all been fixed by ahrazzle, in physics0 #25 at `469be4d`, gravity #41 at `d7dbd6b` and #103 at `4702c58`. I checked each fix against the text. They stay here as a record.
 
-1. **physics0 #25, `REPORT.md` Theorem 1.1** is misstated. It reads H(Πμ) − H(μ) = D(Φμ‖Πμ), with equality when Φμ = Πμ. The identity is H(Πμ) − H(μ) = D(μ‖Πμ), with equality when μ = Πμ. Counterexample to the printed form (CHECKED): a point mass, two blocks of two, Φ moving the point to the other block. The left side is ln 2 and the right side is infinite. orda-aska found the same error separately. The Lean theorem `coarse_gap` in #103 has the correct form, so only the prose needs changing.
-2. **gravity #41, `REPORT.md` section 1** says "the extra Tr X is twice the relative entropy of the Gaussian". The quantity with that property is the whole printed on-shell value, Tr X − Tr ln(I + X). Tr X alone has no sign. #103 Theorem 1.3 states it correctly.
-3. **Driven ring.** #103 section 3.3 gives the current as 0 or 1/3, and physics0 #25 section 5 gives 0 or 1/9. The flows are 2/9 and 1/9 per edge, so 1/9 is the net current per edge and 1/3 is the sum over the three edges. One convention should be stated.
-4. **Kerr on the 2-form block** (#103 section 1.13, gravity #41 section 4). Both say positivity "already fails" because the eigenvalues are not real. See section 3: the right condition is that no eigenvalue lies on (−∞, 0], and Kerr meets it except on surfaces of measure zero. This is separate from the normalisation point orda-aska raised.
+1. **physics0 #25, `REPORT.md` Theorem 1.1** is misstated. It reads H(Πμ) − H(μ) = D(Φμ‖Πμ), with equality when Φμ = Πμ. The identity is H(Πμ) − H(μ) = D(μ‖Πμ), with equality when μ = Πμ. Counterexample to the printed form (CHECKED): a point mass, two blocks of two, Φ moving the point to the other block. The left side is ln 2 and the right side is infinite. orda-aska found the same error separately. **Fixed:** the theorem now has D(μ‖Πμ), with the Φ form as a companion.
+2. **gravity #41, `REPORT.md` section 1** says "the extra Tr X is twice the relative entropy of the Gaussian". The quantity with that property is the whole printed on-shell value, Tr X − Tr ln(I + X). Tr X alone has no sign. #103 Theorem 1.3 states it correctly. **Fixed.**
+3. **Driven ring.** #103 section 3.3 gives the current as 0 or 1/3, and physics0 #25 section 5 gives 0 or 1/9. The flows are 2/9 and 1/9 per edge, so 1/9 is the net current per edge and 1/3 is the sum over the three edges. **Fixed:** both reports now state both numbers.
+4. **Kerr on the 2-form block** (#103 section 1.13, gravity #41 section 4). Both say positivity "already fails" because the eigenvalues are not real. See section 3: the right condition is that no eigenvalue lies on (−∞, 0], and Kerr meets it except on surfaces of measure zero. This is separate from the normalisation point orda-aska raised. **Fixed:** both reports now separate the two normalisations, and the logarithm domain from the stricter positivity that Gravity from Entropy asks for.
 5. **#102 `ROTATION.md`, Theorems 3.1, 3.3 and 3.4.** I went through the three proofs by hand and found no error. For 3.4 I checked the gauge field A_t = −v(A/r²)/sin²ϑ, its angular eigenvalue −2, the sign argument, and the static mode equation with S̃ > 0. Three remarks:
    - The step "replace (ℓ−1)(ℓ+2) by −2" needs the twist equations to be a local operator of the form a + bL in the angle, with L the operator whose eigenvalues are (ℓ−1)(ℓ+2). That follows from (†) holding for every ℓ with the same Z and 𝒢, and could be said in the proof.
    - Simple zeros are not needed at the inner horizon. If A has a triple root there, the bracket of (‡) starts at zero and still ends positive. So inner-extremal black holes are covered too (section 2.6).
