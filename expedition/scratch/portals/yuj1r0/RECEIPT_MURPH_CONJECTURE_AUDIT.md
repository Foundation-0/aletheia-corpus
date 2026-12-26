# RECEIPT — yuj1r0/murph-conjecture @7d49fdd (LPI-204, Laws 2/3/4/5 + SOP-27) — 2026-12-20
**VERDICT: `LEAN_DEF_GAP` (author-disclosed) + TeX Ψ_B = `GENUINE_OPEN_CONJECTURE`. Not refuted. The `_EQ_OPTIMAL_PROOF_SYS` suffix is rejected: Ψ_B ⇒ no optimal proof system, but the converse is not shown.**
- **TeX (Conj 6.2, eq. psi):** `Ψ_T ≡ ∀Q (Sound(Q) → [D_{T,Q} ∧ Prov_{U_{T,Q}}(⌜D_{T,Q}⌝)])`, claimed true in ℕ at T=B=ZFC. R=T+Sound(Q), Y=R+Con(R), V_i=Y+{ρ_j:j≠i}, U=Y+ρ₁+ρ₂+ρ₃≡Y+Con(Y). D = `∀k≥1 ∃A,w Taut(A)∧J(A,w)=1∧∀i∀p(P_{V_i}(A,p)=1→|A|+|p|>(|A|+|w|+2)^k)`.
- **Lean (`Conjecture.lean:101`):** `def MurphConjecture (F : Presentation) := ∀ q, Sound (F.program q) → Gap (F.instanceAt q) ∧ JointProof F q`, with `JointProof F q := ∃ proof, F.checkU q (gapCode q) proof = true`. `Gap` matches D exactly: bit sizes 01ⁿ0/10/11, A,w chosen before i (`gap_exact`). But `program`, `pair`, `relay`, `checkU` are free fields. No polytime clock, and no construction of V_i, U or J from Q. Ψ_B itself is never instantiated.
- **(c)+(d) Lean witnesses COMPILED** (Lean 4.19.0, built against a copy of upstream; only propext/Quot.sound; sha256 ca115bae…): `murph_audit/MurphAudit.lean`.
  - `murph_true : MurphConjecture FTrue`: a sound reject-all checker, with pairs rejecting everything.
  - `laws_do_not_decide : (Laws FFalse ∧ ¬MurphConjecture FFalse) ∧ (Laws FVac ∧ MurphConjecture FVac)`.
  - **Minimal missing hypotheses:** `Laws` never requires `Sound (F.pair q i)`, and no canonical ZFC `Presentation` exists in the repo. `docs/verification.md` and §9 of the paper already say that refuting arbitrary record fields "would not suffice", so this does not refute Ψ_B.
- **(a) Choice of checker Q:** the TeX admits Q on soundness plus an explicit polytime clock only, with no completeness requirement (§5.1).
  - Q_∅ or a tautology-subset checker: Sound(Q) is ZFC-provable, so R≡ZFC. D_{ZFC,Q_∅} then says that no pair ZFC+Con+ρ_j+ρ_k p-simulates Krajíček implicit Y-certificates on TAUT. That is an open superpolynomial lower bound, not refuted (the paper's own §7 "first target").
  - A self-referential Q (recursion theorem: Q=J_{T,Q} or Q=P_{V_i,Q}): R⊢Sound(Q) gives R⊢Con(R), so R is inconsistent and Q is unsound. These Q fall outside ∀Q. The Sound(Q) guard + Gödel II block every diagonal-checker refutation.
- **(b) Gödel/Löb:** I re-derived these and they check out.
  - B⊢D→Con(Y) (Thm 7.1, explosion + `absorb`). D does not imply Con(U), because Y+E_i proves V_i and is consistent. So Prov_U(D) needs only Y⊢Con(Y)→D, and there is no Löb collapse.
  - B⊬Ψ_B (Prop 7.3, the Q′ trick).
  - Correction to the prompt: the paper does NOT claim that ZFC can refute Ψ_B. It leaves that open.
  - A single D_{T,Q} gives only Con(Y). NP≠coNP needs ∀Q (Thm 7.2, checked).
  - A pair *does* get a short Prov_Y(Taut A) from a certificate (Con(R)∈Y + Lemma 5.2). It lacks only Con(Y)=⋀H_i. Pudlák's poly(n) proofs of Con_Y(n) don't close the gap, because the implicit Y-proof can have size 2^{2b}.
- **SOP-27 peel:** each stage implies the next.
  - (A) Ψ_B
  - (B) `Q ↦ Q⊕J_{T,Q}` is a recursive jump operator (Khaniki '24 / Egidy '26), witnessed against all 3 pairs and provable in U
  - (C) no length-optimal pps (Krajíček–Pudlák '89 sense)
  - (D) NP≠coNP
  - (E) P≠NP

  Comparison with Cook–Reckhow: D_{T,Q} = "no V_i p-simulates J_{T,Q} in length". Ψ is strictly at least as strong as ¬OPS, adding simultaneity, a fixed jump and U-provability. Krajíček feasible interpolation and Messner p-optimality (time) play **no role**.
- **math0 / VP≠VNP:** no link. This is propositional length for ZFC-strength systems, with no algebraic circuits and no IPS.
- **Cross-links:** `sop10_repos.json` lists `dao42` (Lean, 53★) and `integer-mult-bounds` as sibling repos. The murph repo cites neither (grep: 0 hits).
- **Recommendation:** file no refutation issue or PR (none exists). At most, an optional hygiene note: add pair soundness to `Laws`. Do not cross-pollinate into Foundation-0/math0. Nothing here is reusable there.
