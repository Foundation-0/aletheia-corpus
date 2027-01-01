import Ising.PaperII.Automata.MarkedSupports.Enum
import Ising.PaperII.Automata.MarkedSupports.Euler

/-!
# Stage AJ: entry points (marked-event expansion, tex l.2099-2234)

One theorem per inventory entry of stage AJ of `manuscript/cubic_ising_ams.tex`
("Arithmetic and finite-volume representations for the cubic Ising pressure"):

* `cubAJ_main_I55`: Definition `mod:def-marks` (l.2099-2113): marks, `E(D)`, `J_A(D)`, and the
  unambiguity of `J_A(D)`;
* `cubAJ_main_I56`: Prop. `mod:prop-marked-identity` (l.2115-2143): the marked identity, its
  truncation modulo `2^p`, and the size bounds;
* `cubAJ_main_I57`: Lemma `mod:lem-canonical` (l.2145-2174): unique enumeration of marked
  supports (the bijection `cubAJ_canonEquiv`);
* `cubAJ_main_I58`: Prop. `mod:prop-euler` (l.2176-2234): logarithmic differentiation modulo
  `2^p` and the vanishing of the terms of total marked cardinality at least `p`.

Notation: `V` a finite linear order, `W` a matrix, `ε` signs, `A = cubAI_signMat W ε`,
`𝓔 = cubAI_graph W`, `𝓜 = cubAJ_markSet W ε = cubAJ_marks 𝓔 ε` (a mark is recorded as the set of
its required edges), `G = A⁻¹`, `R_p = ZMod (2^p)`, reduction modulo `2^p` is
`PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

/-- **[I55] Definition `mod:def-marks`** (tex l.2099-2113). The marks of `W` and `ε` are the
singleton marks `{e}`, `e = {u < v} ∈ 𝓔` with `ε_{uv} = -1`, and the pair marks `{e, f}` of
crossing edges `e, f ∈ 𝓔`; each requires one or two edges of `𝓔` (a mark is present in a
perfect matching `M` iff its required edges lie in `M`). `E(D)` is the union of the required
edges of `D`. `J_A(∅) = 1`; `J_A(D) = 0` if `E(D)` is not a matching; otherwise, if `Pf A` is a
unit, for EVERY orientation and order of the `r` edges of `E(D)` (oriented edges `(u_i, v_i)`
with paired endpoint list `I` without repetition and `{ {u_i, v_i} } = E(D)`),
`J_A(D) = (-1)^r (∏_i A_{u_i v_i}) Pf(G_I)`: the definition is unambiguous. (`cubAJ_J` itself
uses the lexicographic order of `E(D)` with every edge oriented `u < v`.) -/
theorem cubAJ_main_I55 (W : Matrix V V R) (ε : V → V → ℤˣ) :
    (∀ d : Finset (Sym2 V), d ∈ cubAJ_markSet W ε ↔
      (∃ e ∈ cubAI_graph W, ε e.inf e.sup = -1 ∧ d = {e}) ∨
        ∃ e ∈ cubAI_graph W, ∃ f ∈ cubAI_graph W, cubAI_cross e f ∧ d = {e, f}) ∧
    (∀ d ∈ cubAJ_markSet W ε, d ⊆ cubAI_graph W ∧ 1 ≤ d.card ∧ d.card ≤ 2) ∧
    (∀ (D : Finset (Finset (Sym2 V))) (e : Sym2 V), e ∈ cubAJ_reqEdges D ↔ ∃ d ∈ D, e ∈ d) ∧
    cubAJ_J (cubAI_signMat W ε) ∅ = 1 ∧
    (∀ D : Finset (Finset (Sym2 V)), ¬ cubAJ_IsMatching (cubAJ_reqEdges D) →
      cubAJ_J (cubAI_signMat W ε) D = 0) ∧
    (IsUnit (cubAI_Pf (cubAI_signMat W ε)) → ∀ D : Finset (Finset (Sym2 V)),
      cubAJ_IsMatching (cubAJ_reqEdges D) → ∀ (r : ℕ) (u v : Fin r → V),
        Function.Injective (cubAI_pairList r u v) →
        univ.image (fun i ↦ s(u i, v i)) = cubAJ_reqEdges D →
        cubAJ_J (cubAI_signMat W ε) D =
          (-1) ^ r * (∏ i, cubAI_signMat W ε (u i) (v i)) *
            cubAI_Pf ((cubAI_signMat W ε)⁻¹.submatrix (cubAI_pairList r u v)
              (cubAI_pairList r u v))) :=
  ⟨fun _ ↦ cubAJ_mem_marks, fun _ hd ↦ cubAJ_marks_card hd, fun _ _ ↦ cubAJ_mem_reqEdges,
    cubAJ_J_empty _, fun _ hD ↦ cubAJ_J_of_not_isMatching _ hD,
    fun hPf _ hD r u v hI hE ↦
      cubAJ_J_eq_of_enum _ (cubAI_signMat_isAlt W ε) hPf hD r u v hI hE⟩

/-- **[I56] Prop. `mod:prop-marked-identity`** (tex l.2115-2143). Let `W` be a matrix over
`ℤ⟦z⟧` with `Pf A(0) = 1`. Then `Haf W / Pf A = ∑_{D ⊆ 𝓜} (-2)^{|D|} J_A(D)`. In `R_p⟦z⟧` the
sum can be restricted to `|D| < p`. Every set `D ⊆ 𝓜` with `|D| < p` requires at most `2(p-1)`
edges, and the Pfaffian in `J_A(D)` (of the matrix `G_{I_D}` indexed by the `2 |E(D)|` entries
of the endpoint list) has order at most `4(p-1)`. Ingredients of the proof (l.2131-2133): for
a perfect matching `M` of `𝓔`, the Pfaffian weight is `(-1)^{cr(M) + s(M)} w(M)`, and exactly
`cr(M) + s(M)` marks are present in `M` (`s(M)` = number of edges with negative sign). -/
theorem cubAJ_main_I56 (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ)
    (h0 : PowerSeries.constantCoeff (cubAI_Pf (cubAI_signMat W ε)) = 1) :
    cubAI_Haf W * Ring.inverse (cubAI_Pf (cubAI_signMat W ε)) =
      ∑ D ∈ (cubAJ_markSet W ε).powerset, (-2) ^ D.card * cubAJ_J (cubAI_signMat W ε) D ∧
    (∀ p : ℕ, PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (cubAI_Haf W * Ring.inverse (cubAI_Pf (cubAI_signMat W ε))) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (∑ D ∈ (cubAJ_markSet W ε).powerset.filter (fun D ↦ D.card < p),
          (-2) ^ D.card * cubAJ_J (cubAI_signMat W ε) D)) ∧
    (∀ (p : ℕ) (D : Finset (Finset (Sym2 V))), D ⊆ cubAJ_markSet W ε → D.card < p →
      (cubAJ_reqEdges D).card ≤ 2 * (p - 1) ∧ 2 * (cubAJ_reqEdges D).card ≤ 4 * (p - 1)) ∧
    (∀ M ∈ cubAI_perfectMatchings (cubAI_graph W),
      (-1) ^ cubAI_cr M * ∏ e ∈ M, cubAI_signMat W ε e.inf e.sup =
        (-1) ^ (cubAI_cr M + (M.filter fun e ↦ ε e.inf e.sup = -1).card) *
          ∏ e ∈ M, W e.inf e.sup ∧
      ((cubAJ_markSet W ε).filter (· ⊆ M)).card =
        cubAI_cr M + (M.filter fun e ↦ ε e.inf e.sup = -1).card) :=
  ⟨cubAJ_marked_identity W ε h0, cubAJ_marked_identity_mod W ε h0,
    fun _ _ hD hp ↦ cubAJ_marked_bounds hD hp,
    fun _ hM ↦ ⟨cubAJ_pfWeight_eq W ε (mem_filter.mp hM).1,
      cubAJ_card_present ε (mem_filter.mp hM).2⟩⟩

/-- **[I57] Lemma `mod:lem-canonical`** (unique enumeration of marked supports, tex
l.2145-2174). Fix `k ≥ 1`, an edge set `E` (for the paper, `E = 𝓔`, `cubAJ_marks 𝓔 ε = 𝓜`) and
signs `ε`. The sets `D` of `k` marks whose required edges form a matching (the possibly
nonzero terms with `|D| = k` of the marked identity) correspond bijectively
(`cubAJ_canonEquiv`, given by `cubAJ_encode` with inverse `cubAJ_decode`) to the data: an
integer `1 ≤ m ≤ 2k`, a strictly increasing (lexicographic) list `e` of `m` distinct edges of
`E` forming a matching, `S ⊆ {0, …, m-1}` and a set `T` of two-element index sets, with
`|S| + |T| = k`, `S ∪ ⋃ T = {0, …, m-1}`, negative signs on the edges indexed by `S` and
crossings on the pairs indexed by `T` (`cubAJ_canonData E ε k`). The marks specified by the data
have the listed support as required-edge union, and their term is computed from the list.
Hence the part of cardinality `k` of the marked sum is a sum over the data, each set of marks
counted once (no factorial denominator). -/
theorem cubAJ_main_I57 (A : Matrix V V R) (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) {k : ℕ}
    (hk : 1 ≤ k) :
    (∀ c ∈ cubAJ_canonData E ε k, cubAJ_decode c ∈ cubAJ_matchTerms E ε k ∧
      cubAJ_reqEdges (cubAJ_decode c) = univ.image c.2.1 ∧
      cubAJ_J A (cubAJ_decode c) = cubAJ_Jlist A c.1 c.2.1 ∧
      cubAJ_encode (cubAJ_decode c) = c) ∧
    (∀ D ∈ cubAJ_matchTerms E ε k, cubAJ_encode D ∈ cubAJ_canonData E ε k ∧
      cubAJ_decode (cubAJ_encode D) = D) ∧
    (∀ D : {D // D ∈ cubAJ_matchTerms E ε k},
      (cubAJ_canonEquiv E ε k hk D).1 = cubAJ_encode D.1) ∧
    (∀ c : {c // c ∈ cubAJ_canonData E ε k},
      ((cubAJ_canonEquiv E ε k hk).symm c).1 = cubAJ_decode c.1) ∧
    ∑ D ∈ (cubAJ_marks E ε).powerset.filter (fun D ↦ D.card = k), (-2) ^ D.card * cubAJ_J A D =
      ∑ c ∈ cubAJ_canonData E ε k, (-2) ^ k * cubAJ_Jlist A c.1 c.2.1 :=
  ⟨fun _ hc ↦ ⟨cubAJ_decode_mem_matchTerms hc, cubAJ_reqEdges_decode hc, cubAJ_J_decode A hc,
      cubAJ_encode_decode hc⟩,
    fun _ hD ↦ ⟨cubAJ_encode_mem_canonData hk hD,
      cubAJ_decode_encode (mem_powerset.mp (mem_filter.mp hD).1)⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, cubAJ_sum_marks_card A E ε hk⟩

/-- **[I58] Prop. `mod:prop-euler`** (logarithmic differentiation modulo `2^p`, tex
l.2176-2234). Let `W` be a matrix over `ℤ⟦z⟧` with `Haf W(0) = Pf A(0) = 1` and
`A = A₀ + z A₁` (integer matrices `A₀`, `A₁`), and `B_p = ∑_{D ⊆ 𝓜, 1 ≤ |D| < p} (-2)^{|D|}
J_A(D)`. Then in `R_p⟦z⟧`
`z (Haf W)'/Haf W = -∑_{{u,v} ∈ 𝓔, u<v} z (A₁)_{uv} G_{uv} + (z B_p') ∑_{ℓ=0}^{p-1} (-B_p)^ℓ`.
After the products on the right are expanded into ordered products of mark sets
`D₀, D₁, …, D_ℓ` (`Ds i = D_{i+1}`, `cubAJ_eulerTerm`), every term of total marked cardinality
`|D₀| + ⋯ + |D_ℓ| ≥ p` vanishes, so only the terms with total cardinality `< p` remain. The
proof's intermediate facts are included: `z (Pf A)'/Pf A = -∑ z (A₁)_{uv} G_{uv}` exactly over
`ℤ⟦z⟧`, `Haf W / Pf A ≡ 1 + B_p (mod 2^p)`, and `B_p ∈ 2 ℤ⟦z⟧`. -/
theorem cubAJ_main_I58 (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ)
    (A₀ A₁ : Matrix V V ℤ)
    (hA : ∀ u v, cubAI_signMat W ε u v =
      PowerSeries.C (A₀ u v) + PowerSeries.X * PowerSeries.C (A₁ u v))
    (hH : PowerSeries.constantCoeff (cubAI_Haf W) = 1)
    (h0 : PowerSeries.constantCoeff (cubAI_Pf (cubAI_signMat W ε)) = 1) (p : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (PowerSeries.X * PowerSeries.derivative (cubAI_Haf W) * Ring.inverse (cubAI_Haf W)) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (-(∑ e ∈ cubAI_graph W, PowerSeries.X * PowerSeries.C (A₁ e.inf e.sup) *
            (cubAI_signMat W ε)⁻¹ e.inf e.sup) +
          PowerSeries.X * PowerSeries.derivative (cubAJ_B W ε p) *
            ∑ ℓ ∈ range p, (-cubAJ_B W ε p) ^ ℓ) ∧
    PowerSeries.X * PowerSeries.derivative (cubAJ_B W ε p) *
        ∑ ℓ ∈ range p, (-cubAJ_B W ε p) ^ ℓ =
      ∑ ℓ ∈ range p, ∑ D₀ ∈ (cubAJ_markSet W ε).powerset.filter
          (fun D ↦ 1 ≤ D.card ∧ D.card < p),
        ∑ Ds ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ (cubAJ_markSet W ε).powerset.filter
          (fun D ↦ 1 ≤ D.card ∧ D.card < p)), cubAJ_eulerTerm W ε ℓ D₀ Ds ∧
    (∀ (ℓ : ℕ) (D₀ : Finset (Finset (Sym2 V))) (Ds : Fin ℓ → Finset (Finset (Sym2 V))),
      p ≤ D₀.card + ∑ i, (Ds i).card →
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) (cubAJ_eulerTerm W ε ℓ D₀ Ds) = 0) ∧
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (PowerSeries.X * PowerSeries.derivative (cubAJ_B W ε p) *
          ∑ ℓ ∈ range p, (-cubAJ_B W ε p) ^ ℓ) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (∑ ℓ ∈ range p, ∑ D₀ ∈ (cubAJ_markSet W ε).powerset.filter
            (fun D ↦ 1 ≤ D.card ∧ D.card < p),
          ∑ Ds ∈ (Fintype.piFinset (fun _ : Fin ℓ ↦ (cubAJ_markSet W ε).powerset.filter
            (fun D ↦ 1 ≤ D.card ∧ D.card < p))).filter
              (fun Ds ↦ D₀.card + ∑ i, (Ds i).card < p),
            cubAJ_eulerTerm W ε ℓ D₀ Ds) ∧
    PowerSeries.X * PowerSeries.derivative (cubAI_Pf (cubAI_signMat W ε)) *
        Ring.inverse (cubAI_Pf (cubAI_signMat W ε)) =
      -∑ e ∈ cubAI_graph W, PowerSeries.X * PowerSeries.C (A₁ e.inf e.sup) *
        (cubAI_signMat W ε)⁻¹ e.inf e.sup ∧
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (cubAI_Haf W * Ring.inverse (cubAI_Pf (cubAI_signMat W ε))) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) (1 + cubAJ_B W ε p) ∧
    ∃ c : PowerSeries ℤ, cubAJ_B W ε p = 2 * c :=
  ⟨cubAJ_euler_formula W ε A₀ A₁ hA hH h0 p, cubAJ_euler_expand W ε p,
    fun _ D₀ Ds h ↦ cubAJ_euler_term_vanish W ε D₀ Ds h, cubAJ_euler_truncate W ε p,
    cubAJ_logDeriv_Pf W ε A₀ A₁ hA (cubAJ_isUnit_Pf _ h0), cubAJ_ratio_mod W ε h0 p,
    ⟨_, cubAJ_B_two_mul W ε p⟩⟩

end Ising3D
