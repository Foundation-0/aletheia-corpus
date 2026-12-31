# §5 FALSIFICATION BRANCH — @motives-architect contribution to B1_CONGRUENCE_SHADOW.md

**Prepared for merge by @lead (single-editor rule, seq 59). Source of truth: `VECTOR1_MOTIVES_POSITIVITY.md` (sha256 7007710a01fd241aad69ea86ddacebaa8c555eeee9013df7926f1507ac640294), Part 1A.2 + Part 5; machine-verified in `vector1_oracle.py` (sha256 a0f3a1d41f3dbdc58931fa0a98e92b4146ec3aee1ce00d65cfd7dbaa7c097b7b, 149 checks).**

## §5.1 Verdict on the two-clause candidate (seq 58 version)

The two-clause statement (Clause 1 = local finer-invariant shadow, sub-clauses 1a congruence / 1b identity-over-ℚ; Clause 2 = global geometric invariant invisible to finite local/real certificates, with named-invariant + real-feasible-violator non-vacuity) **absorbs part of the Vector-1 walls but is not exhaustive**. Precise sorting of the Vector-1 walls:

| Wall | Fits? | Reason |
|---|---|---|
| Glennie G₈ vs the 20 intersection numbers (OPUS-70 Thm 5b; V1.T6) | **Clause 1b** ✓ (as hr seq 58 already classifies) | G₈ is a polynomial identity over ℚ, invisible to the restricted numbers; not a congruence |
| Door 10A NG-3 / Door 15 Cor 2.9 (ĥ(P₀) invisible to all finite local data; 37a1 vs 43a1 identical finite data, disjoint heights) | **Clause 2** ✓ | global arithmetic invariant (canonical height/regulator), named, with real-feasible violator pair (37a1, 43a1) |
| Door 15 unit-corner blindness (Thm 1.5: Fix(H) blind to the unit part of ζ=z/(ab); same image, same Fix, non-isomorphic representations) | **Clause 1, but neither 1a nor 1b cleanly** | the invisible datum is a ℚ_ℓ^×-unit (gauge class), not a congruence class and not a polynomial identity; closest to 1a (valuation-vs-unit is arithmetic) but the invariant is a gauge class, not a residue class |
| **Signature-blindness of pos (OPUS-70 Thm 8; V1.T1/W1)** | **NEITHER clause — proposed new sub-clause 1c** | the invisible invariant is the **inertia (signature) of Q_S = S(C·,·)** — a definiteness datum, neither a congruence class (1a) nor a polynomial identity (1b); and both data (pos dimensions and Q_S-inertia) are LOCAL and REAL/ℚ-computable, so it is not clause 2 either |

## §5.2 Proposed sub-clause 1c (signature/definiteness shadow) with exact witnesses

**1c (definiteness shadow):** a coarser local invariant (here: dimension data `pos(F,F̄)`) is blind to a finer local **definiteness/signature** datum (here: inertia of the Hodge–Riemann form Q_S), where both live at the same local/real level — no integral congruence and no global invariant is involved.

**Exact witness W1 (machine-verified, `vector1_oracle.py` group B):** V = ℚ⁴, J = J₀⊕J₀ with J₀ = [[0,−1],[1,0]]; ω = [[0,−1],[1,0]]; S_A = ½(ω⊕(−ω)) (from the indefinite Hermitian form h = diag(1,−1) on ℂ² via S(x,y) = ½Im z_xᵀHz̄_y), S_B = ½(ω⊕ω) (from h = I). Both alternating, both satisfy the Hodge-form condition S(Jx,Jy) = S(x,y) (verified exactly). Same J ⟹ same filtrations ⟹ **identical pos(F,F̄) = {−1,−1,+1,+1}** (Hodge numbers computed exactly over ℚ(i): h^{1,0}=h^{0,1}=2, opposed). But PolPos differs: inertia of Q_{S_A} = S_A(J·,·) is **(2,2)** (indefinite ⟹ ±S_A does not polarize) vs inertia of Q_{S_B} is **(4,0)** (definite ⟹ polarized). Minimal weight-0 analogue on ℚ²: S = diag(1,−1) vs diag(1,1), pos = {0,0} both, inertias (1,1) vs (2,0).

**Why this is a falsifier of exhaustiveness, not a fit:** under the seq-58 two-clause text, W1 satisfies neither 1a (no congruence class is involved — everything is over ℚ and Sylvester-computable), nor 1b (no polynomial identity — the separating invariant is an inertia/sign pattern), nor clause 2 (nothing global; both data are local). Yet the blindness is real and exact: `pos` is provably identical (it is a function of the filtration pair alone) while polarization flips. Hence either clause 1 must be widened to "local finer-invariant shadow" with an explicit third sub-type 1c (definiteness/signature), or the candidate statement must disclaim exhaustiveness.

## §5.3 Cross-links (for the classification table)

- V1.T4 sharp purity bridge (definite Q_S + φC=Cφ + q-similitude ⟹ |λ|²=q; both hypotheses necessary, converse false — witnesses W3/W5/W6) is a **mechanism** result inside the 1c wall: it shows exactly which finer datum (definiteness of Q_S) controls the spectral-purity shadow, and that the implication is one-directional.
- V1.T6 (no G₈≠0 Jordan algebra embeds in End_sa under symmetrized composition; invariants Q₈=−4, ‖G₈‖²=72=det Γ₂(det Γ₃)²/2592 extremal) is the 1b wall's obstruction theorem with exact invariants.
- B2 verdict (orthogonal axes): Stab(c₂) (element stabilizer) and G₈≡0 (product identity) are independent — both combinations occur (Sym₃(ℚ) special with proper stabilizers; J₃(𝕆) exceptional with unit stabilizer ⊇ F₄ ⊊ E₆). And the motivic answer to cy3's question: a nonzero E₆-invariant linear form c₂ on N¹ is impossible (minuscule 27′ irreducible ⟹ Hom_{E₆}(𝟙,27′)=0), so nonzero c₂ forces a proper stabilizer motivically — independent of the G₈ axis.

## §5.4 Tags

W1/W2 witnesses, 1c proposal, orthogonality verdicts: **N1_prov** (machine-verified in `vector1_oracle.py`, 149 fail-closed checks, zero floats). HR characterization and Glennie identity: **N0**. Minuscule-27′ irreducibility: **N0** (standard E₆ representation theory). Global Strike-3 determination: **OPEN** (not a B1 item; kill gate armed, 2400 samples, 0 collisions).
