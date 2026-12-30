import PCurvature.Units.SymbolFiltration.Filtration
import PCurvature.Units.SymbolFiltration.RowPairing

noncomputable section
namespace PCurvatureTheory.Diag.Micro
open MvPolynomial Matrix
open scoped PowerSeries
open PowerSeries (derivative)
variable {K ι : Type*} [Field K] {k : ℕ} (w : ι → ℕ) (h : Fin k → MvPolynomial ι K)

def Bd (m : ℕ) (c : ℤ) (τ : Module.Dual (MvPolynomial ι K) (MvPolynomial (Fin k) (MvPolynomial ι K))) : Prop :=
  ∀ d f, Fil w h m d f → Low w (d + c) (τ f)

def top (a : Fin k) : MvPolynomial (Fin k) (MvPolynomial ι K) := X a ^ k - ∑ b, h b • X a ^ b.rev.1

theorem top_eq (a) : top h a = ∑ b : Fin k, X a ^ b.rev.1 * gen h b := by
  rw [top, ← sum_ell, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [gen, smul_eq_C_mul]; ring

variable {w h} {m : ℕ} {c s : ℤ} {θ : Matrix (Fin k) (Fin k) (MvPolynomial ι K)⟦X⟧} {a : Fin k} {v y H : Fin k → (MvPolynomial ι K)⟦X⟧}
  {τ : Module.Dual (MvPolynomial ι K) (MvPolynomial (Fin k) (MvPolynomial ι K))}

theorem Bd.slow (B : Bd w h m c (atRow θ a v)) {u : (MvPolynomial ι K)⟦X⟧} (hu : ∀ n : ℕ, Low w (n + s) (PowerSeries.coeff n u)) :
    Bd w h m (c + s) (atRow θ a (u • v)) := fun d f F => by
  obtain ⟨N, hN⟩ := exists_nat_gt d
  induction N generalizing d f u s with
  | zero => rw [F.eq_zero hN, map_zero]; exact low_zero
  | succ N ih =>
    have : u • v = (PowerSeries.X : (MvPolynomial ι K)⟦X⟧) • PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) u) • v +
        PowerSeries.coeff 0 u • v := by
      nth_rw 1 [u.eq_X_mul_shift_add_const]
      ext1 x; simp [PowerSeries.smul_eq_C_mul, add_mul, mul_assoc]
    rw [this, map_add, LinearMap.add_apply, atRow_X_smul, (atRow θ a).map_smul]
    refine low_add (low_le (ih (s := s + 1) (fun n => ?_) _ _ (F.deriv a) (by omega)) (by omega)) (low_mul (hu 0) (B d f F) (by omega))
    rw [PowerSeries.coeff_mk]; exact low_le (hu _) (by omega)

theorem Bd.operator (B : Bd w h m c (pair θ)) (a) (n : Fin k → ℕ) {u : Fin k → (MvPolynomial ι K)⟦X⟧}
    (hu : ∀ z (i : ℕ), Low w (i + (s - 2 * n z)) (PowerSeries.coeff i (u z))) :
    Bd w h m (c + s) (atRow θ a (∑ z, u z • fun x => derivative^[n z] (θ a x))) := fun d f F => by
  rw [map_sum, LinearMap.sum_apply]
  refine low_sum fun z _ => low_le (Bd.slow (c := c + 2 * n z) (fun d f F => ?_) (hu z) d f F) (by omega)
  rw [← atRow_mul_pow, atRow_self, X_pow_eq_monomial]
  exact low_le (B _ _ (F.mul (fil_monomial _) le_rfl le_rfl)) (by rw [Finsupp.degree_single]; omega)

theorem low_gen (hh : ∀ b : Fin k, Low w (2 * b.1 + 2) (h b)) (alt : ∀ a b f, a ≠ b → rename (Equiv.swap a b) f = f → τ f = 0)
    (T : ∀ a d f, Fil w h 0 d f → Low w (d + c + 2 * k - 1) (τ (f * top h a))) (b : Fin k) (e : Fin k →₀ ℕ) :
    Low w (2 * (e.degree : ℕ) + c + 2 * b.1 + 1) (τ (monomial e 1 * gen h b)) := by
  have rep (b) (e : Fin k →₀ ℕ) (x y) (n : x ≠ y) (q : e x = e y) : τ (monomial e 1 * gen h b) = 0 := by
    have : e.mapDomain (Equiv.swap x y) = e := by ext z; simp [Equiv.apply_swap_eq_self q]
    exact alt x y _ n (by simp [gen, rename_ell, rename_monomial, this])
  induction hN : e.degree using Nat.strong_induction_on generalizing e with | _ N ih
  by_cases! big : ∃ a, k ≤ e a
  · obtain ⟨a, ha⟩ := big
    obtain ⟨e, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 ha)
    rw [map_add, Finsupp.degree_single] at hN
    have : monomial (e + .single a k) 1 * gen h b =
        monomial e 1 * gen h b * top h a + ∑ z, h z • (monomial (e + .single a z.rev.1) 1 * gen h b) := by
      simp only [top, monomial_add_single, mul_sub, Finset.mul_sum, mul_smul_comm, mul_right_comm _ (gen h b), sub_mul, Finset.sum_mul,
        smul_mul_assoc, sub_add_cancel]
    have G : Fil w h 0 (2 * b.1 + 2) (gen h b) := by simpa [gen, sub_eq_add_neg] using (fil_ell b).add (.const (low_neg (hh b)))
    simp only [this, map_add, map_sum, map_smul]
    refine low_add (low_le (T a _ _ ((fil_monomial e).mul G le_rfl le_rfl)) (by omega)) (low_sum fun z _ => ?_)
    exact low_mul (hh z) (ih (e.degree + z.rev) (by omega) _ (by rw [map_add, Finsupp.degree_single])) (by rw [Fin.val_rev]; omega)
  by_cases! two : ∃ x y, x ≠ y ∧ e x = e y
  · obtain ⟨x, y, n, q⟩ := two; rw [rep b e x y n q]; exact low_zero
  have onto (z : Fin k) : ∃ a, e a = z := by
    simpa [Fin.ext_iff] using Finite.surjective_of_injective (f := fun a => (⟨e a, big a⟩ : Fin k))
      (fun x y q => by_contra fun n => two x y n (congrArg Fin.val q)) z
  obtain ⟨a, ha⟩ := onto b.rev
  have E := congrArg Finsupp.degree (e.erase_add_single a)
  rw [map_add, Finsupp.degree_single, ha, Fin.val_rev] at E
  have := T a _ _ (fil_monomial (e.erase a))
  simp only [top_eq, Finset.mul_sum, ← mul_assoc, ← monomial_add_single, map_sum] at this
  rw [Fintype.sum_eq_single b, ← ha, e.erase_add_single] at this
  · exact low_le this (by omega)
  intro z hz
  obtain ⟨x, hx⟩ := onto z.rev
  have n : x ≠ a := by rintro rfl; exact hz (Fin.rev_injective (by omega))
  exact rep z _ x a n (by simp [n, hx])

theorem bd_of_monomials {M : ℕ} (T : ∀ (B : List (Fin k)) (e : Fin k →₀ ℕ), B.length ≤ M →
    Low w (2 * (e.degree : ℕ) + (B.map fun b => (2 * b.1 + 1 : ℤ)).sum) (τ (monomial e 1 * (B.map (gen h)).prod))) : Bd w h M 0 τ := by
  suffices ∀ m d f, Fil w h m d f → ∀ (B : List (Fin k)) (e : Fin k →₀ ℕ), B.length + m ≤ M →
      Low w (d + (2 * (e.degree : ℕ) + (B.map fun b => (2 * b.1 + 1 : ℤ)).sum)) (τ (f * (monomial e 1 * (B.map (gen h)).prod))) from
    fun d f F => by simpa using this M d f F [] 0 (by simp)
  intro m d f F B e hB
  induction F generalizing B e with
  | const hr => rw [C_mul', map_smul]; exact low_mul hr (T B e (by omega)) le_rfl
  | add _ _ i j => rw [add_mul, map_add]; exact low_add (i B e hB) (j B e hB)
  | var a _ _ ih =>
    convert low_le (ih B (e + .single a 1) hB) ?_ using 2
    · rw [monomial_add_single]; ring
    · rw [map_add, Finsupp.degree_single]; omega
  | eqn b _ _ _ ih =>
    convert low_le (ih (b :: B) e (by rw [List.length_cons]; omega)) ?_ using 2
    · rw [List.map_cons, List.prod_cons]; ring
    · rw [List.map_cons, List.sum_cons]; omega

theorem bd_solutions [CharZero K] (hh : ∀ b : Fin k, Low w (2 * b.1 + 2) (h b))
    (hH : ∀ (b : Fin k) (i : ℕ), Low w (i + 2 * b.1 + 1) (PowerSeries.coeff i (H b - .C (h b))))
    (hy : ∀ x (n : ℕ), Low w (2 * n) (PowerSeries.coeff n (y x))) (eq : ∀ x, derivative^[k] (y x) = ∑ b, H b * derivative^[b.rev] (y x)) (m) :
    Bd w h m 0 (pair (of fun _ => y)) := by
  induction m using Nat.strong_induction_on with | _ m ih
  refine bd_of_monomials fun B e hB => ?_
  obtain _ | ⟨b, B⟩ := B
  · have := low_det (M := of fun x => jet (e x) y) (d := fun a => 2 * e a) fun a x => by
      rw [of_apply, jet_apply, ← map_natCast C, C_mul']; exact low_smul _ (hy x _)
    simpa [pair_monomial, Finsupp.degree_eq_sum, Finset.mul_sum] using! this
  have G (B : List (Fin k)) : Fil w h B.length (B.map fun b => (2 * b.1 + 1 : ℤ)).sum (B.map (gen h)).prod := by
    induction B with
    | nil => exact .one
    | cons b B ih => rw [List.map_cons (f := gen h), List.prod_cons, mul_comm]; exact ih.eqn b (by simp) (by rw [List.map_cons, List.sum_cons]; omega)
  simp only [List.map_cons, List.sum_cons, List.prod_cons, ← mul_assoc]
  refine low_le (low_gen (τ := pair (of fun _ => y) ∘ₗ .mulRight _ (B.map (gen h)).prod) (c := (B.map fun b => (2 * b.1 + 1 : ℤ)).sum) hh
    (fun a b f n q => ?_) (fun a d f F => ?_) b e) (by omega)
  · have S : rename (Equiv.swap a b) (B.map (gen h)).prod = (B.map (gen h)).prod := by
      rw [map_list_prod, List.map_map]; congr 2; ext1 b; simp [gen, rename_ell]
    have := pair_swap y n (f * (B.map (gen h)).prod)
    rwa [map_mul, q, S, CharZero.eq_neg_self_iff] at this
  · have E (f) : pair (of fun _ => y) (f * top h a) =
        atRow (of fun _ => y) a (∑ z, (H z - .C (h z)) • fun x => derivative^[z.rev] (y x)) f := by
      have : (∑ z, (H z - .C (h z)) • fun x => derivative^[z.rev] (y x)) =
          (fun x => derivative^[k] (y x)) - ∑ z, h z • fun x => derivative^[z.rev] (y x) := by
        ext1 x; simp [eq, sub_mul, PowerSeries.smul_eq_C_mul]
      rw [this, ← atRow_self _ a]
      simp only [top, mul_sub, Finset.mul_sum, mul_smul_comm, map_sub, map_sum, map_smul, atRow_mul_pow, LinearMap.sub_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, of_apply]
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_right_comm, E]
    exact low_le ((ih B.length hB).operator (s := 2 * k - 1) a (·.rev) (fun z i => low_le (hH z i) (by simp only [Fin.val_rev]; omega)) _ _
      (F.mul (G B) (by omega) le_rfl)) (by omega)

theorem bd_mul (B : ∀ m, Bd w h m 0 (pair (of fun _ => y))) {A : Matrix (Fin k) (Fin k) (MvPolynomial ι K)⟦X⟧} (hA : ∀ x z, Slow w (A x z)) :
    ∃ c, ∀ m, Bd w h m c (pair (A * of fun (z : Fin k) x => derivative^[z] (y x))) := by
  suffices ∀ S : Finset (Fin k), ∃ c, ∀ m, Bd w h m c (pair (of fun a x => if a ∈ S then ∑ z, A a z * derivative^[z] (y x) else y x)) by
    simpa using! this .univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, B⟩
  | insert a S ha ih =>
    obtain ⟨c, B⟩ := ih
    choose t ht using hA a
    obtain ⟨s, hs⟩ := Finite.exists_le fun z : Fin k => t z + 2 * z.1
    refine ⟨c + s, fun m => ?_⟩
    have := (B m).operator (s := s) a Fin.val fun z i => low_le (ht z i) (by have := hs z; omega)
    rw [atRow_apply] at this
    convert this using 2
    ext1 b x; by_cases e : b = a <;> simp [e, ha]

end PCurvatureTheory.Diag.Micro
