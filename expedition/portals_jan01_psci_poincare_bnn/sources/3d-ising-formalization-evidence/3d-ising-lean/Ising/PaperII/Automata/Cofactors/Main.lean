import Ising.PaperII.Automata.Cofactors.Paper

/-!
# Stage AI: entry points (Section `mod:sec-matchings`, tex l.1925-2097)

One theorem per inventory entry of stage AI of `manuscript/cubic_ising_ams.tex`
("Arithmetic and finite-volume representations for the cubic Ising pressure"):

* `cubAI_main_I51`: Definition `mod:def-matchings` (l.1933-1957), the hafnian, the crossing
  number and the crossing-sign Pfaffian of the signed matrix;
* `cubAI_main_I52`: the remark l.1959-1966, the crossing sign is the usual Pfaffian sign;
* `cubAI_main_I53`: Lemma `mod:lem-pf-det` (l.1968-2011), `det A = (Pf A)²` over every
  commutative ring and invertibility over `ℤ⟦z⟧`, with the congruence formula of its proof;
* `cubAI_main_I54`: Lemma `mod:lem-cofactor` (l.2013-2097), the constrained Pfaffian identity,
  its integrality and its independence of orientations and block order.

Supplement for the later stages (not a separate inventory entry): `cubAI_main_logDeriv`, the
logarithmic derivative of a Pfaffian used in the proof of Prop. `mod:prop-euler` (l.2193-2213).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

/-- **[I51] Definition `mod:def-matchings`** (tex l.1933-1957). For a matrix `W` on a finite
linear order `V` (only its entries above the diagonal enter, so the paper's assumptions that `W`
is symmetric with zero diagonal are not needed) and signs `ε u v ∈ {1, -1}`, the signed matrix
`A = cubAI_signMat W ε` (`A_{uv} = ε_{uv} w_{uv}` for `u < v`, `A_{vu} = -A_{uv}`, `A_{uu} = 0`)
is skew-symmetric with zero diagonal and has the underlying graph of `W`; the hafnian
`cubAI_Haf W = ∑_{M ⊆ E perfect} w(M)` is the library's `evenDetHaf`; `Pf A` is
`∑_M (-1)^{cr M} ∏_{{u<v} ∈ M} A_{uv}` over the perfect matchings `M` of the underlying graph;
`cr M` is the number of unordered crossing pairs of `M` (`2 cr M` ordered crossing pairs); the
definitions apply to the restriction of `A` to any ordered subset `S ⊆ V`, and the empty
Pfaffian is `1`. -/
theorem cubAI_main_I51 (W : Matrix V V R) (ε : V → V → ℤˣ) :
    cubAI_IsAlt (cubAI_signMat W ε) ∧
      (∀ u v, u < v → cubAI_signMat W ε u v = ((ε u v : ℤ) : R) * W u v) ∧
      cubAI_graph (cubAI_signMat W ε) = cubAI_graph W ∧
      cubAI_Haf W = evenDetHaf (fun e ↦ W e.inf e.sup) ∧
      cubAI_Pf (cubAI_signMat W ε) =
        ∑ M ∈ cubAI_perfectMatchings (cubAI_graph W),
          (-1) ^ cubAI_cr M * ∏ e ∈ M, cubAI_signMat W ε e.inf e.sup ∧
      (∀ M : Finset (Sym2 V),
        2 * cubAI_cr M = ((M ×ˢ M).filter fun p ↦ cubAI_cross p.1 p.2).card) ∧
      (∀ S : Finset V, cubAI_Pf ((cubAI_signMat W ε).submatrix (Subtype.val : S → V)
        Subtype.val) = cubAI_pfOn (cubAI_signMat W ε) S) ∧
      cubAI_pfOn (cubAI_signMat W ε) ∅ = 1 := by
  refine ⟨cubAI_signMat_isAlt W ε, fun u v h ↦ cubAI_signMat_of_lt W ε h,
    cubAI_graph_signMat W ε, cubAI_Haf_eq_evenDetHaf W, ?_, cubAI_two_mul_cr,
    cubAI_Pf_restrict _, cubAI_pfOn_empty _⟩
  rw [← cubAI_graph_signMat W ε]
  exact cubAI_Pf_eq_sum_graph _

/-- **[I52] The crossing sign is the usual Pfaffian sign** (tex l.1959-1966). Over every
commutative ring: the crossing Pfaffian satisfies the first-row recursion
`Pf A = ∑_{j=2}^{2q} (-1)^j A_{1j} Pf(A_{\hat 1 \hat j})` (written 0-based: the partner `j.succ`
of `0` carries the sign `(-1)^j`); it is the unique family with `Pf = 1` in size `0`, `Pf = 0`
in size `1` and this recursion (the recursive definition of the usual Pfaffian); and for a
skew-symmetric `A` with zero diagonal it expands along every row `a` with the usual sign
`(-1)^{pos a + pos j + [a < j]}` (0-based positions). -/
theorem cubAI_main_I52 :
    (∀ (k : ℕ) (B : Matrix (Fin (k + 2)) (Fin (k + 2)) R),
      cubAI_Pf B = ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * B 0 j.succ *
        cubAI_Pf (B.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))) ∧
    (∀ f : ∀ k : ℕ, Matrix (Fin k) (Fin k) R → R, (∀ B, f 0 B = 1) → (∀ B, f 1 B = 0) →
      (∀ (k : ℕ) (B : Matrix (Fin (k + 2)) (Fin (k + 2)) R),
        f (k + 2) B = ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * B 0 j.succ *
          f k (B.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))) →
      ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) R), f k B = cubAI_Pf B) ∧
    (∀ A : Matrix V V R, cubAI_IsAlt A → ∀ a : V,
      cubAI_Pf A = ∑ j ∈ univ.erase a,
        (-1) ^ (cubAI_pos univ a + cubAI_pos univ j + if a < j then 1 else 0) * A a j *
          cubAI_pfOn A ((univ.erase a).erase j)) :=
  ⟨fun _ B ↦ cubAI_Pf_succ_succ B, fun f h0 h1 hrec ↦ cubAI_Pf_unique f h0 h1 hrec,
    fun A hA a ↦ cubAI_Pf_expand_row A hA a⟩

/-- **[I53] Lemma `mod:lem-pf-det`** (tex l.1968-2011). For a skew-symmetric matrix with zero
diagonal over any commutative ring, `det A = (Pf A)²`. If `A` has entries in `ℤ⟦z⟧` and
`Pf A(0) = 1`, then `A` is invertible over `ℤ⟦z⟧` (with inverse `A⁻¹ = adj(A) / det A`). The
congruence formula `Pf(Sᵀ A S) = det S · Pf A` of the proof (l.1988) holds as well. -/
theorem cubAI_main_I53 :
    (∀ A : Matrix V V R, cubAI_IsAlt A → A.det = cubAI_Pf A ^ 2) ∧
    (∀ A : Matrix V V (PowerSeries ℤ), cubAI_IsAlt A →
      PowerSeries.constantCoeff (cubAI_Pf A) = 1 → IsUnit A ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1) ∧
    (∀ A S : Matrix V V R, cubAI_IsAlt A →
      cubAI_Pf (S.transpose * A * S) = S.det * cubAI_Pf A) :=
  ⟨fun A hA ↦ cubAI_det_eq_Pf_sq A hA,
    fun A hA h0 ↦ cubAI_isUnit_of_constantCoeff_eq_one A hA h0,
    fun A S hA ↦ cubAI_Pf_congr A S hA⟩

/-- **[I54] Lemma `mod:lem-cofactor`** (constrained Pfaffian identity, tex l.2013-2097). Let `A`
be skew-symmetric with zero diagonal over `ℤ⟦z⟧` with `Pf A(0) = 1`, and `G = A⁻¹`. For
distinct edges `e_i = {u_i, v_i}` forming a matching (the endpoint list
`I = (u_1, v_1, …, u_r, v_r)` has no repetition), with arbitrary orientations,
`(1 / Pf A) ∑_{M ⊇ {e_1, …, e_r}} (-1)^{cr M} ∏_{{u<v} ∈ M} A_{uv}`
`= (-1)^r (∏_i A_{u_i v_i}) Pf(G_I)`
(the sum over the perfect matchings of the underlying graph). The right-hand side is integral:
`G` is an inverse of `A` over `ℤ⟦z⟧`, and the right-hand side computed over `ℚ⟦z⟧` with the
rational inverse is the image of the integral one. It is independent of the orientations and of
the order of the edge blocks. -/
theorem cubAI_main_I54 (A : Matrix V V (PowerSeries ℤ)) (hA : cubAI_IsAlt A)
    (h0 : PowerSeries.constantCoeff (cubAI_Pf A) = 1) :
    (∀ (r : ℕ) (u v : Fin r → V), Function.Injective (cubAI_pairList r u v) →
      Ring.inverse (cubAI_Pf A) *
          ∑ M ∈ (cubAI_perfectMatchings (cubAI_graph A)).filter
            (fun M ↦ ∀ i, s(u i, v i) ∈ M), (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup =
        (-1) ^ r * (∏ i, A (u i) (v i)) *
          cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v))) ∧
    (A * A⁻¹ = 1 ∧ A⁻¹ * A = 1) ∧
    (∀ (r : ℕ) (u v : Fin r → V),
      PowerSeries.map (Int.castRingHom ℚ) ((-1) ^ r * (∏ i, A (u i) (v i)) *
          cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v))) =
        (-1) ^ r * (∏ i, (A.map (PowerSeries.map (Int.castRingHom ℚ))) (u i) (v i)) *
          cubAI_Pf ((A.map (PowerSeries.map (Int.castRingHom ℚ)))⁻¹.submatrix
            (cubAI_pairList r u v) (cubAI_pairList r u v))) ∧
    (∀ (r r' : ℕ) (u v : Fin r → V) (u' v' : Fin r' → V),
      Function.Injective (cubAI_pairList r u v) → Function.Injective (cubAI_pairList r' u' v') →
      univ.image (fun i ↦ s(u i, v i)) = univ.image (fun i ↦ s(u' i, v' i)) →
      (-1) ^ r * (∏ i, A (u i) (v i)) *
          cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v)) =
        (-1) ^ r' * (∏ i, A (u' i) (v' i)) *
          cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r' u' v') (cubAI_pairList r' u' v'))) := by
  have hPf : IsUnit (cubAI_Pf A) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one)
  exact ⟨fun r u v hI ↦ cubAI_constrained_pfaffian A hA h0 r u v hI,
    (cubAI_isUnit_of_constantCoeff_eq_one A hA h0).2,
    fun r u v ↦ cubAI_constrained_integral A hA h0 r u v,
    fun r r' u v u' v' hI hI' hE ↦ cubAI_constrained_indep A hA hPf u v u' v' hI hI' hE⟩

/-- **Supplement: logarithmic derivative of a Pfaffian** (proof of Prop. `mod:prop-euler`,
tex l.2193-2213; used by the later stages). For a skew-symmetric `A` with zero diagonal over a
commutative ring with a derivation `D` (e.g. `d/dz` on `S⟦z⟧`) and a left inverse `G` of `A`,
`D (Pf A) = -Pf A · ∑_{u<v} D(A_{uv}) G_{uv}`; for `A = A₀ + z A₁` over `S⟦z⟧` this is
`(Pf A)' / Pf A = -∑_{u<v} (A₁)_{uv} G_{uv}`. -/
theorem cubAI_main_logDeriv {K : Type*} [CommRing K] [Algebra K R] (D : Derivation K R R)
    (A G : Matrix V V R) (hA : cubAI_IsAlt A) (hGA : G * A = 1) :
    D (cubAI_Pf A) =
      -(cubAI_Pf A * ∑ u, ∑ v ∈ univ.filter (fun v ↦ u < v), D (A u v) * G u v) :=
  cubAI_derivation_Pf D A G hA hGA

end Ising3D
