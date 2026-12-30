import PCurvature.Frobenius.Lengths.CompletedIntegers

noncomputable section
namespace PCurvatureTheory.Frob.Lengths
open Polynomial Matrix Data Conjugate Hull NumberField Filter
open scoped PowerSeries Kronecker
variable {p : ℕ} [Fact p.Prime] {K ι κ Λ : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype Λ] (i : K →+* ℂ_[p])

theorem image_lattice {D : Data K ι} {E : Data (ints i) ι} (e : E.map (ints i).subtype = D.map i) {N W : ℕ} (m : ℕ)
    (ord : ∀ h : Matrix ι ι ℂ_[p][X], (∀ a b, (h a b).degree < N) → (∀ l : Fin W, (pair h ((D.map i).Y false)).coeff l ∈ ints i) →
      ∀ a b k, (h a b).coeff k ∈ ints i) :
    (Ideal.Quotient.mk (prime i ^ m) ∘ ·) '' lattice (D.vec (κ := κ) N W).range = Set.range ((E.map (red i m)).vec N W) := by
  ext x
  constructor
  · rintro ⟨v, ⟨J, hJ⟩, rfl⟩
    have hv (x) : (D.map i).vec N W (fun l => (J l).map (PowerSeries.map i)) x = i (v x) := by rw [vec_map, hJ]
    have up (l a b) : ∃ h : (ints i)[X], h.map (ints i).subtype = (D.map i).sect false N ((J l).map (PowerSeries.map i)) a b :=
      (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, ord _ ((D.map i).degree_sect (b := false) ((J l).map (PowerSeries.map i)))
        (fun k => (congrArg (· ∈ ints i) (hv (.inl l, k))).mpr (toInts i (v _)).2) a b k⟩, rfl⟩)
    choose h hh using up
    refine ⟨fun l => ((of (h l)).map (tay E.α) * E.Z false).map (PowerSeries.map (red i m)), funext fun x => ?_⟩
    rw [vec_map]
    refine (congrArg _ (Subtype.ext ?_)).trans (red_toInts i m (v x))
    rw [coe_toInts, ← hv, ← Subring.subtype_apply, ← vec_map]
    simp only [map_flat, e]
    refine congrFun (vec_congr _ fun l => ?_) x
    rw [show (of (h l)).map (Polynomial.map (ints i).subtype) = _ from Matrix.ext (hh l), jet_sect]
  · rintro ⟨J', rfl⟩
    choose J hJ using fun l a b => PowerSeries.map_surjective _ Ideal.Quotient.mk_surjective (J' l a b)
    let v := D.vec N W fun l => (of (J l)).map (PowerSeries.map (algebraMap _ K))
    let v' := E.vec N W fun l => (of (J l)).map (PowerSeries.map (toInts i))
    have hv (x) : i (v x) = v' x := by rw [← Subring.subtype_apply, ← vec_map, ← vec_map, e]; rfl
    choose s a hs ha using fun x => exists_den i m ((congrArg _ (hv x)).trans_le (norm_integers_le_one₃ i _))
    choose b hb using fun x => Finset.dvd_prod_of_mem s (Finset.mem_univ x)
    have eq (x) : ((∏ x, s x : 𝓞 K) : K) * v x = (a x * b x : 𝓞 K) := by rw [hb x]; simp only [map_mul]; linear_combination (b x : K) * ha x
    refine ⟨a * b, ⟨_, ((D.vec N W).map_smul _ _).trans (funext eq : _ • v = _)⟩, funext fun x => ?_⟩
    have : toInts i (a x * b x) = toInts i (∏ x, s x) * v' x := Subtype.ext (by rw [coe_toInts, ← eq, map_mul, hv]; rfl)
    refine (red_toInts i m (a x * b x)).symm.trans ?_
    rw [this, map_mul, red_toInts, map_prod, Finset.prod_eq_one fun x _ => hs x, one_mul, ← vec_map]
    exact congrFun (congrArg _ (by ext; simp [← hJ])) x

variable (κ Λ) in
theorem exists_length {T : Sys ℤ_[p] ι} (Φ : Crystal T) {S : Sys K ι} (hS : T.map (algebraMap ℤ_[p] ℂ_[p]) = S.map i)
    {n : ℕ} (hn : 0 < n) {α : K} (hα : i α ∈ T.points n) (fix : α ^ p ^ n = α) (h : S.q.eval α ≠ 0) :
    ∃ M, M * Φ.rel n (i α) = 1 ∧ ∀ f : Matrix Λ (κ ⊕ κ) (𝓞 K), ∀ᶠ w : ℕ in atTop, ∀ N m : ℕ, w * m ≤ N →
      |length (prime i ^ m) (onJets₁ f _) (pairs κ S (S.expand (p ^ n) (NeZero.ne _)) α N (w * N)) -
        N * ((block (f.map (i ·)) M).rank * Real.log (Nat.card (𝓞 K ⧸ prime i ^ m)))| ≤ w * (N + m * Real.log (Nat.card (𝓞 K ⧸ prime i ^ m))) := by
  have h' : IsUnit ((S.expand (p ^ n) (NeZero.ne _)).q.eval α) := by simpa [Sys.expand, fix]
  obtain ⟨E, P, Q, C, e, hY, inv, H⟩ := exists_data i Φ hS hn hα h.isUnit h'
  refine ⟨_, inv, fun f => ?_⟩
  obtain ⟨w₀, ord⟩ := order Φ
  obtain ⟨c, hc⟩ := size_rank (ints i).subtype Subtype.val_injective (block (f.map (toInts i)) (Qᵀ ⊗ₖ P)) (red i) fun _ => card_quotient_le i
  filter_upwards [eventually_ge_atTop (2 * w₀), eventually_ge_atTop C, eventually_ge_atTop (Nat.card (Λ × ι × ι) * C),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop c] with w l₁ l₂ l₃ l₄ N m l
  have Y {R : Type} [CommRing R] (ρ : ints i →+* R) : Φ.Y.map (PowerSeries.map (ρ.comp (ofPadic i))) = (E.map ρ).Y false := by rw [map_Y, hY]; rfl
  obtain ⟨u, G, r, deg, u0, u1⟩ := H m
  have a := r.size (N := N) (W := w * N) deg u0 u1 (fun h deg d => by
    ext a b k
    obtain ⟨c, e⟩ := ord _ ((red i m).comp (ofPadic i)) _ h deg a b k
    have : w₀ * (N + C * m) ≤ w * N := by grw [l₂, l, ← l₁]; linarith
    rw [e, Y]
    exact Finset.sum_eq_zero fun l _ => by rw [PowerSeries.X_pow_dvd_iff.1 d l (by omega), mul_zero]) (f.map (Ideal.Quotient.mk _))
  have b := image_lattice (κ := κ) (N := N) (W := w * N) i e m fun h deg d a b k => by
    obtain ⟨c, e'⟩ := ord _ ((ints i).subtype.comp (ofPadic i)) _ h deg a b k
    rw [e', Y, e]
    exact sum_mem fun l _ => mul_mem (ofPadic i _).2 (d ⟨l, l.2.trans_le (by gcongr; omega)⟩)
  have len : length (prime i ^ m) (onJets₁ f _) (pairs κ S (S.expand (p ^ n) (NeZero.ne _)) α N (w * N)) =
      size fun J => onJets₁ (f.map (Ideal.Quotient.mk _)) _ *ᵥ (E.map (red i m)).vec N (w * N) J := by
    rw [pairs_eq h.isUnit h', length, size, Set.range_comp' (mulVec _), ← b, Set.image_image, Nat.card_coe_set_eq]
    congr! 4 with v
    ext x
    simp [RingHom.map_mulVec, onJets₁, blockDiagonal_map]
  replace hc := hc m
  rw [block_map, block_map, Matrix.map_map, Matrix.map_map, show (Qᵀ ⊗ₖ P).map (red i m) = (Q.map (red i m))ᵀ ⊗ₖ P.map (red i m) by ext; simp] at hc
  simp only [Function.comp_def, red_toInts] at hc
  rw [len, mul_add, add_comm]
  refine (abs_sub_le _ _ _).trans (add_le_add (a.trans ?_) ?_)
  · rw [Nat.cast_mul, ← mul_assoc, mul_assoc]; gcongr; exact mod_cast l₃
  · rw [← mul_sub, abs_mul, Nat.abs_cast, mul_comm]; gcongr; exact hc.trans l₄

end PCurvatureTheory.Frob.Lengths
