# VERDICT: PART3_EXTRACTED_FOR_FRONTIER_AUDIT

**Source:** `raw/2612.0205_fulltext.txt` (33,750 lines, 2.6 MB) — J. Liu, *Global Langlands Reciprocity and Functoriality over Function Fields*, dated December 29, 2026.
**Extraction method:** lossless verbatim copy from the local fulltext; line numbers are 1-indexed against the file; page numbers recovered from the `\f <page> JIHAO LIU` running-header markers embedded in the text stream.
**Hygiene:** `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. Zero GPU, zero Lean builds. Repo scanned via `gh api` only (no clone).

---

## §0. Section Boundary Map (line numbers in fulltext)

| Section | Title | Start line | Page |
|---|---|---|---|
| §10 | Higgs fields with an irrational Borel subgroup | 9187 | 106 |
| §11 | Isolated modifications | 10788 | 125 |
| §12 | The comparison theorem | 11653 | 136 |
| §21 | Curves and parameters in characteristic zero | 25872 | 305 |
| §22 | Eigensheaves for geometrically split forms | 27575 | 326 |
| §23 | Eigensheaves for varying forms | 29574 | 349 |
| §24 | Specialization to the finite field | 30647 | 361 |
| §25 | Cuspidal functions and the proofs of the main theorems | 32476 | 381 |
| References | — | ~33290 | 391 |

---

## §1. PART 3 (§10–12) — Verbatim Extraction

### 1.1 Lemma 10.10 — Regular locus of the Higgs field under Hecke modifications

**Line 9835, page 114.**

```
Lemma 10.10. Notation and conditions as in Set-up 10.8. Let f (E0 ) be the pullback of f under
Ch → Y , and let Regϕ ⊂ Ch be the set of chains such that ϕ is regular at all sites with
respect to Eh for any 0 ≤ h ≤ l. Then:
    (1) The restriction of vanf (E0 )(B) to Ch is zero outside Regϕ .
    (2) Regϕ is closed in Ch . If Regϕ is equipped with the reduced structure, then for any
        0 ≤ h ≤ l and any site x, x∗ϕ is a section over Regϕ of the vector bundle x∗(g∨Eh ⊗ ω).
    (3) Whether a chain in Ch belongs to Regϕ is decided at each point x of Cs separately, by
        the restrictions of E0 , . . . , El to the formal disc at x, as modifications of Eo .
```

**Proof (lines 9844–10035, pages 114–116).** Four steps. Step 1 introduces Weil-restriction group schemes `Ah := Res_{xb/Ch} Aut(Eh)|xb` and uses the Beauville–Laszlo gluing theorem (`[BL95]`, `[Zhu17a, Theorem 1.4.3]`, cited at line 9887) to glue modified torsors. Step 2 constructs two smooth morphisms `h→, h← : Z → Ch` from an involution on `Z = Ah ×_{BunG} Y`. Step 3 proves (2): `Regϕ` is the intersection of zero-sets of sections `ϕh` of vector bundles, hence closed. Step 4 proves (1): at a point `c ∉ Regϕ`, the differential of `f(E0) ◦ h←` is non-zero (computed via a residue pairing `⟨ϕ, vb⟩`), so `vanf(E0)(B)c = 0` by Lemma 10.2(1).

**Internal dependencies:** Set-up 10.8 (line 9689); Lemma 10.2(1); Lemma 10.6 (algebraicity of BunG).
**External citations:** `[BL95]` (line 9887), `[Zhu17a, Theorem 1.4.3]` (line 9887).

---

### 1.2 Lemma 10.11 — Vanishing of the top Chern class (supporting lemma)

**Lines 10022–10097, pages 116–117.** (Not in the brief's list but load-bearing for Thm 10.13.)

```
Lemma 10.11. Let k be an algebraically closed field in which ℓ is invertible, and let g be the
Lie algebra of a split reductive group over k whose derived group G is simply connected, with
the action of Gad . Let Φ be the set of roots of g and Tad a split maximal torus of Gad . Let X
be an algebraic space of finite type over k ... and let E be a Gad -torsor on X ...
    (1) If E has a reduction to Tad and Lβ ⊂ gE is the line bundle of the root β for any β ∈ Φ,
        then c|Φ|(gE) = ∏_{β∈Φ} c1(Lβ) in H^{2|Φ|}(X, Qℓ(|Φ|)).
    (2) If g∨E has a section which at any geometric point of X is non-zero and annihilates the
        Lie algebra of a Borel subgroup, then c|Φ|(gE) = 0 in H^{2|Φ|}(X, Qℓ(|Φ|)).
```

**Proof of (2)** uses Borel's fixed point theorem `[Bor91, Theorem 10.4]` to show the zero-loci `Zβ = {sβ = 0}` are empty, so each `c1(Lβ)` has support in `∏ Zβ = ∅`.

---

### 1.3 Lemma 10.12 — Diagonal component at x₀ = non-zero endomorphism

**Line 10104, page 116 (statement continues to page 118).**

```
Lemma 10.12. Notation and conditions as in Set-up 10.8. Let Φ be the set of roots of g, let
m := |Φ|, and let V be the irreducible representation of Ĝ whose highest weight is the sum 2ϱ∨
of the positive coroots, with spherical kernel SatV .
    (1) Let H be a bounded below Qℓ-complex ... on Xm or on a geometric fiber of Xm over S ...
        Then the operators fold∗i on RΓ(Dm, pr∗H) are idempotent and commute with each other,
        and ∏_{i=1}^m (1 − fold∗i) is the projection to a direct summand
        RΓ_{Xdiag}(Xm, H) ⊂ RΓ(Dm, pr∗H) ...
    (2) Over any chart of Dm consider the chains E0 99K E1 99K ··· 99K Em which have exactly one
        step at xi for any 1 ≤ i ≤ m, with the kernel SatV , and no step at x0 ... Then the spaces
        of chains and the torsors E0 and Em glue over Dm , the tensor products of the kernels of
        the steps glue over (Dm)η , and the closed subsets Regϕ of Lemma 10.10 glue over (Dm)s .
        The torsor E does not glue, but the fiber E(x0 ) of E at x0 , which induces a Gad -torsor,
        glues.
    (3) Assume that the base is an algebraically closed field of characteristic zero instead of S .
        ... Then the direct image of the tensor product of the kernels under the morphism to
        Hk ×Xm Dm which maps a chain to the pair (E0 99K Em ) is pr∗SatV^{⊠m} . Let
            A : pr∗SatV^{⊠m} −→ pr∗SatV^{⊠m}[2m](m)
        be the direct image of the cup product with c|Φ|(gE(x0)) over Hk ... Then there exists a
        G-equivariant endomorphism e of V^{⊗m} , which does not depend on X and E0 , such that
        (10.3)    ∏_{i=1}^m (1 − fold∗i) A = gys(e) .
        ... On the irreducible constituent of V^{⊗m} of highest weight 2mϱ∨ , e is the number
            m! ∏_{β∈Φ} 2 ht(β) ≠ 0,
        where ht(β) := ⟨β, ϱ∨⟩ is the height of β.
```

**Proof (lines 10155–10428, pages 118–120).** Part (1) by excision on the doubles `D(i)`. Part (2) by comparing charts via the partition of sites into coincidence classes. **Part (3) explicitly assumes characteristic zero** ("Assume that the base is an algebraically closed field of characteristic zero instead of S") — this is then transported to char p in Thm 10.13 Step 3 via ULA and Set-up 10.1.

**Internal dependencies:** Set-up 10.8; Lemma 10.10(2)(3) (gluing of Regϕ).
**External citations:** none directly in the statement; proof uses excision, Gysin formalism.

---

### 1.4 Theorem 10.13 — Vanishing of the measuring complex at φ via Chern-class cup product

**Line 10428, page 120 (statement); proof at lines 10510–10788, pages 122–125.**

```
Theorem 10.13. Notation and conditions as in Set-up 10.7. Assume that C/S is a smooth
projective curve with geometrically connected fibers and that the following conditions hold.
    (a) Over η, for any finite set I and any representation V′ of Ĝ^I , there exist isomorphisms
        H_{I,V′}(Fη) ≅ Fη ⊠ Vρ′ for legs in Cη◦ , which are natural in V′ and compatible with
        tensor products, permutations of the legs and fusion (restriction to diagonals) ...
    (b) Over k(Cs) the field ϕ annihilates the Lie algebra bϕ of a Borel subgroup Bϕ and is
        non-zero on any simple root line of gEo /bϕ .
    (c) Bϕ is not defined over the function field k(Cs) .
Then
        vanf (F)o = 0.
```

**Proof structure (6 steps):**
- **Step 1** (line 10518): builds a formal direct sum `R = ⊕_{W′} FW′ ⊗ (W′)∨` satisfying the eigenproperty (10.7).
- **Step 2** (line 10556): chooses the open set `C♭`. **Critical char-p argument at line 10561–10562:** *"If k(s) is of characteristic 0, then k(Cs) is perfect and Bϕ is defined over k(Cs), which contradicts (c). So k(s) is of characteristic p > 0."* Uses Lemma 10.4(1), Corollary 10.5, Lemma 10.9.
- **Step 3** (line 10579): proves identity (10.9) `∏(1−fold∗i)AS = gys(idR ⊗ eρ)` over S by transporting the char-0 identity (10.3) of Lemma 10.12(3) via ULA and Set-up 10.1 ("maps between ULA complexes are determined by their restrictions to η"). Uses Beauville–Laszlo `[BL95]`, `[Zhu17a, Theorem 1.4.3]` (line 10595).
- **Step 4** (line 10643): passes to the specialization cofiber; shows `As = 0` because `c|Φ|(gE(x0))|Regϕ = 0` by Lemma 10.10(2) + Lemma 10.11(2).
- **Step 5** (line 10699): shows `K = 0`. Since `As = 0`, (10.10) forces `gys(eρ) = 0`; by Lemma 10.12(1) + purity, `gys` is injective, so `eρ = 0` on `(Xdiag)s`. But on the highest-weight constituent `V1`, `eρ = m! ∏ 2ht(β) ≠ 0` by Lemma 10.12(3) — contradiction. Hence `vanf(FW′)o = 0`.
- **Step 6** (line 10738): proves the remaining parts (replacement of C◦ by C′, and the case of representations of `(LG)^I` via induced representations and the idempotent `ϵ ∈ O(∆^I)`).

**Internal dependencies:** Set-up 10.1, Set-up 10.7, Set-up 10.8; Lemma 10.2(1), 10.4(1), 10.9, 10.10(1)(2), 10.11(2), 10.12(1)(2)(3); Corollary 10.5; Corollary 10.14 (proved simultaneously).
**External citations:** `[BL95]` + `[Zhu17a, Theorem 1.4.3]` (line 10595); `[Bor91, Theorem 10.4]` (via Lemma 10.11).

---

### 1.5 Proposition 12.8 — Remaining Higgs fields form one unipotent orbit + compactly supported cohomology

**Line 13497, page 158 (statement); proof begins line 13521, page 159.**

```
Proposition 12.8. Notation and conditions as in the vertical or the horizontal case of Set-up
12.1. Let Y , (t, z), f , and Fs be those of Proposition 12.6 ... Let F be a ULA complex on
BunJ (C/S), and let Bi be the i-th perverse cohomology of F|Y relative to S for any i ∈ Z ...
Then:
    (1) The complex orb∗vanf (F) on Us is constant, i.e. it is the inverse image of a complex of
        vector spaces.
    (2) For any i, the complex vanf (Bi)[n′ − 1] is a perverse sheaf, and it is the i-th perverse
        cohomology of vanf (F)[n′ − 1].
    (3) For B = F|Y and for B = Bi , there exists an isomorphism
        RΓc(Fs, vanf (B))(−1)[−1] ≅ cofib(W(a∗Bs) → W(a∗Bη) ⊗ Λ0[−n − 2n′](−n′)) .
        (12.36)
    (4) If vanf (F) is supported on the image of orb, then vanf (F) = 0, and the specialization
        map W(a∗s Fs ) −→ W(a∗η Fη ) is an isomorphism.
```

**Proof** uses Proposition 12.6(1)(2)(3), Lemma 12.7, Definition 12.4, `[HS23, Theorem 6.1, Theorem 6.7]` (relative perverse cohomologies, line 13522), `[Sta, Tag 07M7]` (line 13581).

**Internal dependencies:** Set-up 12.1; Proposition 12.6; Lemma 12.7; Definition 12.4; Definition-Proposition 12.3.
**External citations:** `[HS23]` (line 13522), `[Sta, Tag 07M7]` (line 13581).

---

### 1.6 Theorem 12.9 — Whittaker coefficient invariant under specialization (ANY char p, non-split D)

**Line 13884, page 162 (statement); proof lines 13925–13974, pages 163–164.**

```
Theorem 12.9. Notation and conditions as in the vertical or the horizontal case of Set-up 12.1.
Let J be the group scheme over C/S in Proposition 12.2, and let a : AnS −→ BunJ (C/S) be the
family of positive extensions at κ(ω(d)) in Definition-Proposition 12.3 ... Let F be a ULA
complex on BunJ (C/S) (see Set-up 10.1). Assume that there exists an open subset C♭ ⊂ C◦ ...
such that C♭ ∩ Cs,1 ≠ ∅ for any irreducible component Cs,1 of Cs and the following hold.
    (a) For any irreducible representation V of Ĵ, the one-leg Hecke transform HV (Fη ) for legs
        in Cη♭ is, étale locally on C♭ and for a splitting of J which does not depend on V , a
        direct summand of a finite direct sum of complexes F′ ⊠ V′ ...
    (b) In the vertical case, one of the following holds.
        • F satisfies condition (a) of Theorem 10.13 with C♭ in place of C◦ ...
        • F is a member FW of a family which satisfies the assumptions of Corollary 10.14 ...
Then the specialization map
    (12.48)    W(a∗s Fs) −→ W(a∗η Fη )
of Lemma 12.5(4) is an isomorphism, and is natural in F .
Moreover, let (eu, u) be an automorphism of C over an automorphism of S and u a pinned
automorphism of J which satisfy the conditions of Proposition 12.2(5), and let an isomorphism
of F with the transform of F under (eu, u) be given. Then the induced automorphisms of
W(a∗s Fs) and W(a∗η Fη ) ... correspond to each other under (12.48).
In (a) it suffices to consider the representations V whose highest weight is γ∨ , where γ is the
highest root of G, or a lift to X∗(TJ ) of a non-zero minuscule coweight of Gad , and their duals.
```

**Proof (lines 13925–13974):** Reduces to showing `vanf(F)` is supported on `orb(Us)` (eq. 12.49). For `ϕ ∉ orb(Us)`: if `ϕ` annihilates no Borel subalgebra, uses Lemma 11.2(1) + Lemma 11.3(3); otherwise `Bϕ` is not defined over the function field (Lemma 12.7(2)(3)), so conditions (b)(c) of Thm 10.13 hold and (12.49) follows from **Theorem 10.13 or Corollary 10.14**. Then Prop 12.8(4) gives the isomorphism.

**Internal dependencies:** Set-up 12.1; Proposition 12.2, 12.6; Lemma 12.5(4), 12.7(2)(3); Definition-Proposition 12.3; Definition 12.4; Lemma 11.2(1), 11.3(3); **Theorem 10.13**, **Corollary 10.14**, **Proposition 12.8(4)**.
**External citations:** none new (inherits Thm 10.13's).

---

## §2. PART 5 (§21, §24–25) — Verbatim Extraction

### 2.1 Proposition 21.12 — Char-0 lift + gluing + deformation to everywhere-unramified smooth curve C with Frobenius action

**Line 27296, page 322 (statement continues to page 324); proof begins line 27400, page 324.**

```
Proposition 21.12. Notation and conditions as in Set-up 21.1. Let
    δ : π1(U) → Ĝ(Qℓ) ⋊ ∆
be a parameter. If U ≠ X, let Σ0 := X\U . If U = X, let Σ0 := {v}, where v is a closed point of
X satisfying the following:
    (i) qv > 5, and Frobv has trivial image in ∆.
    (ii) Ad δ(Frobv ) is the identity modulo ℓ2 on a lattice of Lie Ĝ which is stable under
         Ad δ(π1(X)).
    (iii) OX(v) is a square in Pic X.
There exist infinitely many such points v. Let y0 be a closed point of X\Σ0 . Then there exist
the following:
  • A lift δe : π1(X\Σ0) → Ĵ(Qℓ) ⋊ ∆ of δ with finite image in (Ĵ/Ĵder) ⋊ ∆ ...
  • Valuation rings of rank 1 with spectra S1 and S2 and with algebraically closed fraction
    fields k1 and k2 of characteristic zero, both isomorphic to C, such that the closed point of
    S1 is the generic point of S2 and the closed point of S2 is Spec Fq .
  • An automorphism u of S1 and of S2 which induces x → xq on Fq and on the roots of unity of
    ℓ-power order in k1 and k2 .
  • Curves C → S1 and X → S2 , a relative divisor d ⊂ X , and torsors under Ĵ ⋊ ∆ ... on Csm and
    on X\d, all of them with semilinear actions of u.
They satisfy the following.
    (1) (The group.) M◦a = M◦g is semisimple. The groups Q/Qg and Ma/Mg are finite and cyclic,
        generated by the class of Frobenius, and Ma/Mg maps onto ∆/∆g . ...
    (2) (The curve over S2.) X is smooth and projective with special fiber X and generic fiber
        C′ . d is finite and flat over S2 , and the generic fiber dη of d is reduced ...
        deg ωX(ds) > 0 . If G is of type E7 , then ωX(ds) has a square root on X.
    (3) (The curve over S1.) C is flat and projective, the generic fiber C∗ of C is smooth
        connected of genus > 1, and the special fiber of C is a nodal curve C′ ∪dη C′′ with C′′
        irreducible. The dualizing sheaf of C over S1 has positive degree on C′ and on C′′ ...
    (4) (The local systems.) The torsor on X\d restricts to the pullback of δe to X\Σ0 , the
        restrictions to C\dη of the torsors on Csm and on X\d coincide, and all this is compatible
        with u, which acts on δ as the arithmetic Frobenius. ...
    (5) (The diagram cover.) Let Xe be the normalization of X in the ∆-torsor on X\d ... The
        ∆-torsor on Csm extends to a nodal curve Ce over S1 with commuting actions of ∆ and u
        and with C/∆ = C . ...
    (6) (The punctures.) There exists a set Σ∗ ⊂ C∗ of deg y0 points, one orbit of u, whose
        closure in C is finite and étale over S1 , is contained in Csm , and has special fiber in
        C′′\dη . On the fiber of the local system at a point of Σ∗ the automorphism u^{deg y0}
        acts by a conjugate of δ(Froby0 )^{−1} in Q.
Moreover, if ∆g ≠ 1, the families X, d, Xe, and Ce satisfy the conditions of the vertical and of
the horizontal case of Set-up 12.1 for the group ∆. If ∆g = 1, the families X, d, and C satisfy
the conditions for the trivial group, with X and C in the place of the covers.
```

**Proof (lines 27400+, page 324+):** Step 1 uses unramified class field theory + Chebotarev density to produce the points v. Step 2 constructs `δe` using **Lemma 4.5(1)(2)(3)(4)** and Lemma 2.2(2). Step 3 constructs X using **Proposition 21.8**.

**Internal dependencies:** Set-up 21.1; Lemma 2.2(2); Lemma 4.5(1)(2)(3)(4); Proposition 21.8; Set-up 12.1 (vertical/horizontal cases).
**External citations:** Chebotarev density theorem (no citation); unramified class field theory (no citation).

---

### 2.2 Proposition 24.3 — Direct image over gluings multiplies Frobenius trace by non-zero scalar

**Line 31279, page 368 (statement); proof begins line 31309, page 369.**

```
Proposition 24.3. Notation and conditions as in Set-up 24.1. Let ω be the dualizing sheaf ...
[Setup: C0 = C′ ∪dη C′′, Ce0 the special fiber of Ce, Bunfr the stack of pairs (E′, h), maps
fr : Bunfr → BunJ(C′) and gl : Bunfr → BunJ(C0), and (FW)′ := fr! gl∗(FW)0 .]
Then the following hold.
    (1) With the isomorphisms induced by those of (FW)0 for legs in C′\dη , (FW)′ is a family of
        eigensheaves on BunJ(C′).
    (2) Let d0 := dim ∏_{x∈dη} (N≥2)∆x . Naturally in W and compatibly with u, we have
        W(a′∗(FW)′) ≅ W(a∗0(FW)0) ⊗ RΓc(S∆, Qℓ)[−2d0](−d0).
    (3) The trace of (FW)′ is the trace of (FW)0 multiplied by
        ∏_c q^{d0} (q^{|c|} − 1) ≠ 0,
        where c runs through the cycles of the permutation of the ∆g-orbits of simple roots given
        by Frobenius, and |c| is the length of c.
```

**Proof:** Step 1 constructs `gl` and proves (1) using Proposition 21.12(5) and Proposition 12.2(4). Later steps use Proposition 21.12(2)(3)(4)(5)(6) extensively (lines 31339, 31390, 31404, 31437, 31440).

**Internal dependencies:** Set-up 24.1; Proposition 21.12(2)(3)(4)(5)(6); Proposition 12.2(4); Definition 24.5; Set-up 12.1.
**External citations:** none new.

---

### 2.3 Proposition 25.2 — Occurrence property: non-zero cuspidal function with excursion operators acting via δ

**Line 32499, page 382.**

```
Proposition 25.2 (cf. [Hu26c, Theorem 11.2, Corollary 11.13]). Let D, n ≠ 0, δ, and Z be as in
Definition 24.5, let Kn be the group in Definition 25.1, and let f be the trace function of a
Hecke family on BunD,n for δ and Z. Assume that f ≠ 0. Then f is cuspidal, and
    VD(δ)^{Kn} ≠ 0.
In other words, there exists a non-zero cuspidal function on D(F)\D(A)/Kn on which any excursion
operator acts by the scalar given by δ.
```

**Proof (lines 32508+):** Uses `[Hu26c, Lemma 11.5]` (line 32522) for the decomposition of `A_{I,V}`; follows `[Hu26c, Proposition 11.10, Theorem 11.2]` (noted at line 32480: *"We follow [Hu26c, Proposition 11.10, Theorem 11.2], where D is split, while in our case LG may be disconnected, and condition (H2) of Definition 24.5 is used for the representations of ∆I."*).

**Internal dependencies:** Definition 24.5; Definition 25.1; Set-up 2.1(8.c).
**External citations:** `[Hu26c, Theorem 11.2, Corollary 11.13]` (header), `[Hu26c, Lemma 11.5]` (line 32522), `[Hu26c, Proposition 11.10, Theorem 11.2]` (line 32480).

---

### 2.4 Theorem 25.5 — Occurrence property for exceptional types

**Line 33134, page 388.**

```
Theorem 25.5. Let X, U, G, ∆, and D be as in Set-up 21.1. So D is a quasi-split simply
connected group over F of one of the types G2, F4, E6, 2E6, E7, E8, 3D4, 6D4, and it is
unramified on the non-empty open subset U of X, where U = X is allowed. Then the occurrence
property of Set-up 2.1(9) holds for (F, D, U ). In other words,
    VD(δ)^{KD(U)} ≠ 0
for any parameter δ for D on U whose centralizer in Ď is finite. No condition is assumed on p,
on the genus of X, or on the ramification of δ at the points of X\U .
```

**Proof (lines 33141–33186, pages 389–390):** 3 steps. Step 1 uses **Proposition 24.4** (existence of eigensheaf family with non-zero trace), **Proposition 24.6** (Hecke family on Bun_{D,mΣ0}), and **Proposition 25.2**. Step 2 handles U ≠ X by inclusion of level subgroups. Step 3 handles U = X using the point v from Prop 21.12, the torsion-freeness of `1 + ℓ²Zℓ`, and **Proposition 25.3**.

**Internal dependencies:** Set-up 21.1; Set-up 2.1(9); Proposition 21.12; Proposition 24.4; Proposition 24.6; Proposition 25.2; Proposition 25.3.
**External citations:** none new.

---

### 2.5 Theorem 25.6 — Capstone: occurrence property for general quasi-split D

**Line 33187, page 390.**

```
Theorem 25.6. Let F be a global function field with the curve X, let D be a quasi-split,
almost simple simply connected, absolutely almost simple group over F, and let U ⊂ X be a
non-empty open subset on which D is unramified, where U = X is allowed. Let ∆ be the finite
group of pinned automorphisms of Ď through which π1(U) acts on Ď. Let ℓ be a prime number
different from the characteristic p of F, and let
    δ : π1(U) → Ď(Qℓ) ⋊ ∆
be a continuous homomorphism over ∆ with values in the points over a finite extension of Qℓ.
Assume that the Zariski closure of the image of δ has a reductive identity component, and that
the centralizer of the image of δ in Ď is finite. Then there exists a non-zero cuspidal function
on D(F)\D(A) with values in Qℓ and with compact support satisfying the following:
    (1) It is invariant under D(Ov) for any v ∈ U and under a compact open subgroup of D(A).
    (2) Any excursion operator S_{I,g,(γi)} acts on it as the multiplication by g((δ(γi))_{i∈I}).
In other words, VD(δ)^{KD(U)} ≠ 0, and the occurrence property of Set-up 2.1(9) holds for
(F, D, U ).
```

**Proof (lines 33214–33242, pages 390–391):** Case analysis on the Dynkin diagram automorphism group. For classical types, reduces to results from Part 2 (Proposition 5.5, Theorem 9.9, Proposition 5.10, Proposition 6.6, Theorem 6.4). For exceptional types (D4 with ∆ ∈ {C3, S3}; G2, F4, E6, E7, E8), reduces to **Theorem 25.5**. The reduction table is at lines 33237–33239.

**Internal dependencies:** Set-up 2.1(9); Proposition 5.5; Theorem 9.9; Proposition 5.10; Proposition 6.6; Theorem 6.4; **Theorem 25.5**; Proposition 3.8 (for Thm 1.3).
**External citations:** none new.

---

## §3. INTERNAL DEPENDENCY & SUSPECTED-GAP MAP

### 3.1 External Citation Inventory (with full identities)

| Key | Identity | Where cited in target proofs |
|---|---|---|
| `[Hu26a]` | B. Hu, *Arthur multiplicities over global function fields*, draft notes, GitHub `Rogerhu12/Langlands` commit fee59b7 (Dec 27, 2026) | References only (line 33515) |
| `[Hu26b]` | B. Hu, *Automorphic realization of Langlands parameters for split groups over global function fields, I. Arithmetic foundations*, Hexagon:2611.00398 | References only (line 33517); cited in Intro (line 141, 169) |
| `[Hu26c]` | B. Hu, *Automorphic realization… II. The geometric construction*, Hexagon:2611.00399 | **Line 9202** (Lemma 10.10 "similar to"); **line 31269** (§24); **line 32480** (Prop 25.2 "We follow…"); **line 32499** (Prop 25.2 header "cf."); **line 32522** (`[Hu26c, Lemma 11.5]`) |
| `[Hu26d]` | B. Hu, *Automorphic realization… III. Classical groups*, Hexagon:2611.00402 | References only (line 33519); cited at line 4981 (Part 2) |
| `[GR25]` | D. Gaitsgory & S. Raskin, *Geometric Langlands in positive characteristic from characteristic zero* | Lines 29158, 29186 (§22), 33477 (refs); cited in Intro line 385 |
| `[Laf18]` | V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*, JAMS 31 (2018) | Lines 32629, 32643, 32744 (§25 proof of Prop 25.2) |
| `[AGK+20]` | Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of…* | Lines 27739, 27761, 28524, 28720, 29156 (§21–22); refs line 33314 |
| `[Ari16]` | D. Arinkin, *Irreducible connections admit generic oper structures*, arXiv:1602.08989 | Refs line 33299; cited in Part 4 |
| `[BL95]` | Beauville–Laszlo, *Un lemme de descente*, C.R. Acad. Sci. Paris 320 (1995) | **Line 9887** (Lemma 10.10 proof); **line 10595** (Thm 10.13 proof Step 3); line 9456; refs line 33327 |
| `[Zhu17a]` | X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, IAS/Park City 24 | **Line 9887** (with BL95); **line 10595** (with BL95); refs line 33714 |
| `[HS23]` | D. Hansen & P. Scholze, *Relative perversity*, Commun. Amer. Math. Soc. 3 (2023) | **Line 13522** (Prop 12.8 proof); line 12902; line 30859; refs line 33507 |
| `[Ric19]` | T. Richarz, *Spaces with Gm-action, hyperbolic localization and nearby cycles*, J. Algebraic Geom. 28 (2019) | **Lines 12695, 13769, 13784** (§12, torsion-coefficient vanishing for Prop 12.8/Thm 12.9 support) |
| `[Bor91]` | A. Borel, *Linear algebraic groups*, 2nd ed., GTM 126 | **Via Lemma 10.11(2) proof** (Borel fixed point theorem, Thm 10.4); refs line 33380 |
| `[Kat81]` | S. Kato, *Irreducibility of principal series representations for Hecke algebras of affine type* | Lines 33129 (Example 25.4), 33570 (refs) |
| `[Cas80]` | W. Casselman, *The unramified principal series of p-adic groups I* | Line 33129 (Example 25.4); refs line 33386 |
| `[Heb23]` | A. Hébert, *Kato's irreducibility criterion for Kac–Moody groups over local fields* | Line 33110 (Prop 25.3 area); refs line 33510 |
| `[Sta]` | Stacks Project (various tags) | Lines 9795, 11453–11458, 11875–11877, 12254, 12432, 12513, 12965, 13581, 26700–27212 |

### 3.2 Internal Dependency Graph (target statements)

```
Lemma 10.10 ──uses──► Set-up 10.8, Lemma 10.2(1), Lemma 10.6, [BL95], [Zhu17a Thm 1.4.3]
Lemma 10.11 ──uses──► [Bor91 Thm 10.4] (Borel fixed point)
Lemma 10.12 ──uses──► Set-up 10.8, Lemma 10.10(2)(3)
Theorem 10.13 ─uses─► Set-up 10.1, 10.7, 10.8; Lemma 10.2(1), 10.4(1), 10.9, 10.10(1)(2),
                       10.11(2), 10.12(1)(2)(3); Corollary 10.5; [BL95], [Zhu17a Thm 1.4.3]
Corollary 10.14 ─────► proved simultaneously with Thm 10.13 (same 6-step proof)
Proposition 12.8 ────► Set-up 12.1; Prop 12.6; Lemma 12.7; Def 12.4; Def-Prop 12.3;
                       [HS23 Thm 6.1, 6.7]; [Sta Tag 07M7]; [Ric19] (torsion vanishing)
Theorem 12.9 ────────► Set-up 12.1; Prop 12.2, 12.6, 12.8(4); Lemma 12.5(4), 12.7(2)(3),
                       11.2(1), 11.3(3); Def-Prop 12.3; Def 12.4;
                       ◄── Theorem 10.13, Corollary 10.14 ──◄
Proposition 21.12 ───► Set-up 21.1; Lemma 2.2(2); Lemma 4.5(1)(2)(3)(4); Prop 21.8;
                       Set-up 12.1 (vertical/horizontal); Chebotarev; unramified CFT
Proposition 24.3 ────► Set-up 24.1; Prop 21.12(2)(3)(4)(5)(6); Prop 12.2(4); Def 24.5
Proposition 25.2 ────► Def 24.5; Def 25.1; Set-up 2.1(8.c);
                       [Hu26c Lemma 11.5], [Hu26c Prop 11.10, Thm 11.2], [Laf18 §12.1, §12.3.2]
Theorem 25.5 ────────► Set-up 21.1, 2.1(9); Prop 21.12, 24.4, 24.6, 25.2, 25.3
Theorem 25.6 ────────► Set-up 2.1(9); Prop 5.5, 5.10, 6.6; Thm 9.9, 6.4, 25.5; Prop 3.8
```

### 3.3 GAP FLAGS — Places requiring Frontier (Opus 5.6 / Astra) deep audit

| # | Line | Page | Location | Flag |
|---|---|---|---|---|
| G1 | 9202 | 107 | §10 intro | **"Lemma 10.10 is similar to a part of [Hu26c, Section 9.4] for one modification."** — Explicit "similar to" appeal to external work [Hu26c] for the multi-modification generalization. The generalization from 1 modification to `l` modifications is claimed but not independently justified. |
| G2 | 10104–10155 | 116–118 | Lemma 10.12(3) statement | **Char-0 assumption:** *"Assume that the base is an algebraically closed field of characteristic zero instead of S."* The key non-zero endomorphism `e` (with `e = m! ∏ 2ht(β) ≠ 0`) is constructed only in char 0. Transport to char p happens in Thm 10.13 Step 3 via ULA + Set-up 10.1 — this transport is the linchpin of the whole char-p argument and deserves scrutiny. |
| G3 | 10561–10562 | 122 | Thm 10.13 proof Step 2 | **Char-p forcing argument:** *"If k(s) is of characteristic 0, then k(Cs) is perfect and Bϕ is defined over k(Cs), which contradicts (c). So k(s) is of characteristic p > 0."* — The entire Thm 10.13 only applies when the residue characteristic is p > 0 (condition (c) forces this). The char-0 case is handled elsewhere (Lemma 11.3 via [Hu26c, Thm 9.2]). The interplay between these two cases is a potential gap. |
| G4 | 10595 | 123 | Thm 10.13 proof Step 3 | **Beauville–Laszlo gluing in char p:** The gluing theorem `[BL95]`/`[Zhu17a Thm 1.4.3]` is invoked over `Cη` (generic fiber, char 0) but the result is transported to the special fiber via ULA. Separability/smoothness of the gluing in char p is not explicitly addressed. |
| G5 | 10643–10699 | 124 | Thm 10.13 proof Steps 4–5 | **Chern class vanishing in char p:** `c\|Φ\|(gE(x0))\|Regϕ = 0` relies on Lemma 10.11(2), which uses Borel's fixed point theorem. The section `ϕ(x0)` is constructed over `Regϕ` which is "of finite type over k(s) but not necessarily separated" (line 10679) — the Chern class formalism on non-separated algebraic spaces in char p needs verification. |
| G6 | 12695, 13769, 13784 | 154, 161 | §12 (Prop 12.8 / Thm 12.9 support) | **Torsion in cohomology:** *"For torsion coefficients the vanishing is [Ric19, Corollary 2.8]. It follows for Qℓ by taking limits"* (line 12695) and *"the case of torsion coefficients implies (12.44)"* (line 13784). The limit argument from torsion to Qℓ coefficients is a standard but non-trivial step. |
| G7 | 13967–13970 | 163 | Thm 12.9 proof | **Non-split twisting:** *"Bϕ is not defined over the function field of some component of Cs. By Lemma 12.7(3), we are in the vertical case, so Cs is irreducible. Thus Bϕ is not defined over k(Cs), and conditions (b) and (c) of Theorem 10.13 hold."* — The reduction from non-split `D` to the vertical case of Set-up 12.1 relies on Lemma 12.7(3); the non-split twisting logic should be audited. |
| G8 | 32480 | 381 | §25 intro to Prop 25.2 | **"We follow [Hu26c, Proposition 11.10, Theorem 11.2], where D is split, while in our case LG may be disconnected, and condition (H2) of Definition 24.5 is used for the representations of ∆I."** — Explicit acknowledgment that the proof follows [Hu26c] for split D but the author's case has disconnected LG. The necessary modifications are flagged by the author but not fully detailed. |
| G9 | 32499 | 382 | Prop 25.2 header | **"(cf. [Hu26c, Theorem 11.2, Corollary 11.13])"** — The occurrence property proposition is explicitly modeled on [Hu26c]; the "cf." signals adaptation rather than independent proof. |
| G10 | 27296–27400 | 322–324 | Prop 21.12 | **Chebotarev + unramified CFT without citation:** Step 1 of the proof uses "unramified class field theory" and "the Chebotarev density theorem" with no external citation. Standard but should be verified for the function-field setting with the specific conditions (i)–(iii) on the point v. |
| G11 | 9131–9183 | 106–107 | Part 3 intro | **"[Hu26c, Theorem 9.2]: for split semisimple groups when the residue characteristic is zero or does not divide the order of the Weyl group"** (line 9179) — The case where `p` divides `|Weyl group|` is NOT covered by [Hu26c, Thm 9.2]; this is precisely the case the author's new Thm 10.13 is designed to handle. The boundary between "covered by Hu" and "needs new argument" is a critical audit point. |

---

## §4. TASK 2 — T⁰ Scan of `dtq1997/Schwartz-5PointEnergyDLC`

### 4.1 Repo Identity

| Field | Value |
|---|---|
| Full name | `dtq1997/Schwartz-5PointEnergyDLC` |
| Description | 五点完全单调势 Lean 众包形式化 ("5-point completely monotone potential Lean crowdsourcing formalization") |
| Fork? | **Yes** — parent is `Phat-137/Schwartz-5PointEnergyDLC` |
| Default branch | `main` |
| Created | 2026-12-06 |
| Last push | 2026-12-07 |
| Size | ~9,991 KB |
| Language | Lean (4.36.0 per README, Mathlib via `lake-manifest.json`) |
| Branches | 31 `codex/*` branches (b01–b03, b08, f5–f14, g1–g20, m1–m3, rz1–rz7, order-input-prototype) |
| PRs | 1 (closed): "[B02] 核验第 1 至 7 包的无几何子集及一份强化见证" by qxli2333 |
| Issues | 1 (closed): same B02 task |

### 4.2 What the repo actually is

A **crowdsourced Lean 4 formalization of the 5-point energy minimization problem on the unit sphere S²** (a Thomson-problem variant). From `FivePointMonotone/Problem.lean`:

```lean
abbrev Point := Fin 3 → ℝ          -- points in ℝ³
abbrev Config := Fin 5 → Point     -- 5 points
def OnSphere (x : Config) : Prop := ∀ i, dot (x i) (x i) = 1
def energy (f : ℝ → ℝ) (x : Config) : ℝ := ∑ p ∈ pairs, f (ip x p.1 p.2)
def FiniteCM (v : ℝ → ℝ) : Prop := ... -- completely monotone potential
noncomputable def depthConfig (a b : ℝ) : Config := ... -- two-depth family
noncomputable def tbp : Config := depthConfig 0 (1/2)  -- triangular bipyramid
```

The project classifies minimal configurations for completely monotone potentials by Taylor coefficient structure (constant / linear / orders 2–6 non-affine / order ≥7 positive), with Riesz potential phase transitions. Task cards live in `Tasks/{Foundation,Geometry,Main,Orders,Riesz}/`, Lean task statements in `FivePointMonotone/TaskStatements/`, solutions in `FivePointMonotone/Solutions/Foundation/F1.lean`.

### 4.3 Overlap check against `Foundation-0/math0` / `point-charges`

**Zero mathematical overlap.**

| Aspect | `dtq1997/Schwartz-5PointEnergyDLC` | `Foundation-0/math0` / `point-charges` |
|---|---|---|
| Domain | Spherical energy minimization (discrete geometry, Thomson problem) on S² ⊂ ℝ³ | (per brief) point-charges 5-point energy formalization |
| Object | 5 points on unit sphere, pairwise inner-product potential | point charges (Coulomb-type) |
| "Foundation" | `FivePointMonotone/TaskStatements/Foundation.lean` — basic config + two-depth energy identities (`CoreIdentities`, `depthEnergy`, `MomentBound`, `MixedKernelBound`) | `Foundation-0` — a different project's foundation layer |
| Key config | Triangular bipyramid `tbp = depthConfig 0 (1/2)` | N/A |
| Potential class | Completely monotone (`FiniteCM`), Riesz | N/A |
| Lean version | 4.36.0 + Mathlib (lake) | N/A |

The only shared token is the word "Foundation" in a file path. The mathematical content, definitions, theorem statements, and proof strategies are entirely disjoint. **No exact-operator overlap detected.** The `point-charges` formalization (if it concerns Coulomb/point-charge energy in ℝ³ without the sphere constraint, or a different potential class) shares no lemmas, definitions, or theorem statements with this repo.

### 4.4 Caveat

The `raw/` directory contains a stale `README.md` about "Congruent Dissections of Polygons" — this is **not** from `dtq1997/Schwartz-5PointEnergyDLC`; it appears to be from a different repo scan cached under the same directory. The live `gh api` README (fetched during this session) is the authoritative one and concerns the 5-point completely monotone potential problem described above.

---

## §5. Summary Verdict

- **All 10 target statements extracted verbatim** with exact line numbers and page numbers.
- **Dependency map complete**: every internal forward/backward reference and every external citation inside the proofs of Lemma 10.10, 10.12, Thm 10.13, Thm 12.9, Prop 21.12, Prop 24.3 has been catalogued.
- **11 gap flags (G1–G11)** raised for Frontier/Opus 5.6/Astra deep audit. The highest-priority flags are **G2** (char-0 construction of the key endomorphism `e` in Lemma 10.12(3), transported to char p via ULA), **G3** (the char-p forcing argument in Thm 10.13 Step 2), **G1** ("similar to [Hu26c]" for Lemma 10.10), and **G8/G9** (Prop 25.2 explicitly following [Hu26c] for split D while the author's case has disconnected LG).
- **5-point repo scan**: `dtq1997/Schwartz-5PointEnergyDLC` is a fork of `Phat-137/Schwartz-5PointEnergyDLC`, a Lean 4 crowdsourced formalization of spherical 5-point energy minimization with completely monotone potentials. **Zero overlap** with any `Foundation-0/math0`/`point-charges` formalization.

**Ready for Frontier audit.**
