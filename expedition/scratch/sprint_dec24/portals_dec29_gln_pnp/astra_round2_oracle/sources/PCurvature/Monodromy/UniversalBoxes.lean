import PCurvature.Monodromy.PolynomialBodies
import PCurvature.Monodromy.Boxes
import PCurvature.Monodromy.VersalFamily.Main
import PCurvature.UniversalBoxes.Main

noncomputable section
namespace PCurvatureTheory.Monodromy
open Hull Filter Real MvPolynomial Module
open Fintype (card)
variable {F r R R' : Type} [Field F] [NumberField F] [Fintype r] [DecidableEq r] {ι : F →+* ℂ} {P : Finset ℂ} {e : ℕ}

section
variable {G G' 𝓕 : Type} [Monoid G] [Monoid G'] [FunLike 𝓕 G G'] [MonoidHomClass 𝓕 G G'] (f : 𝓕) {M : Cochain P G}

theorem map_word (γ) : f (holonomy M γ) = holonomy (fun i j => f (M i j)) γ := by
  simp [holonomy, map_list_prod, Function.comp_def]

theorem rep_map (h : IsRep e M) : IsRep e fun i j => f (M i j) :=
  ⟨⟨by simp [h.refl], fun a b c => by rw [← map_mul, h.trans a b c]⟩, fun c => by rw [← map_word, ← map_pow, h.turn, map_one]⟩

end

variable (F P r e) in
theorem exists_relations : ∃ rel : Finset (MvPolynomial (Entry P r) F), ∀ {R : Type} [Ring R] (θ : MvPolynomial (Entry P r) F →+* R),
    IsRep e (cochain fun x => θ (X x)) ↔ ∀ h ∈ rel, θ h = 0 := by
  classical
  let M := cochain (X : Entry P r → MvPolynomial _ F)
  let eq : Chart P ⊕ Option P ⊕ {t : Chart P × Chart P × Chart P // ∃ z ∈ t.1.set, z ∈ t.2.1.set ∧ z ∈ t.2.2.set} → _ :=
    Sum.elim (fun i => M i i - 1) (Sum.elim (fun c => holonomy M (Chart.turn c) ^ e - 1) fun t => M t.1.1 t.1.2.1 * M t.1.2.1 t.1.2.2 - M t.1.1 t.1.2.2)
  refine ⟨Finset.univ.image fun x : _ × r × r => eq x.1 x.2.1 x.2.2, fun θ => Iff.trans (b := ∀ t, θ.mapMatrix (eq t) = 0) ?_ ?_⟩
  · simp only [Sum.forall, eq, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_pow, map_one, sub_eq_zero, map_word]
    exact ⟨fun h => ⟨h.refl, h.turn, fun ⟨_, _, a, b, c⟩ => h.trans a b c⟩, fun h => ⟨⟨h.1, fun a b c => h.2.2 ⟨(_, _, _), _, a, b, c⟩⟩, h.2.1⟩⟩
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, Prod.forall, ← Matrix.ext_iff]; rfl

variable (ι r) in
def approx (U : Universal P) : Approx (Entry P r) ι where
  X := U.W × r × r
  p x := holonomy (cochain X) (U.word x.1) x.2.1 x.2.2
  S N := ⋃ ac, (fun f x => if x.2 = ac then f x.1 else 0) '' (exists_boxed ι U.box U.A).choose N
  boxed 𝒰 top := .iUnion fun ac => by
    classical
    have := ((exists_boxed ι U.box U.A).choose_spec.1 𝒰 top).image (fun _ (x : U.W × r × r) γ => ι (if γ = x.1 then if x.2 = ac then 1 else 0 else 0))
      fun _ _ => Scale.mem_small ι top (Small.const top _)
    simpa [apply_ite ι] using this

variable [NormedCommRing R] [NormedAlgebra ℂ R] {U : Universal P} {N : ℕ}

theorem of_mem_approx {f} (h : f ∈ (approx r ι U).S N) (W : ℕ) :
    ∃ b ∈ U.jets W N, ∃ ac, ∀ (x : U.W × r × r) (k : Fin W), (f x).coeff k = if x.2 = ac then b x.1 k else 0 := by
  obtain ⟨ac, f, hf, rfl⟩ := Set.mem_iUnion.1 h
  exact ⟨_, ((exists_boxed ι U.box U.A).choose_spec.2 W N _).2 ⟨f, hf, rfl⟩, ac, fun x k => apply_ite (Polynomial.coeff · k) ..⟩

variable (ι) in
theorem exists_mem_approx {W b} (h : b ∈ U.jets W N) (ac : r × r) :
    ∃ f ∈ (approx r ι U).S N, ∀ (x : U.W × r × r) (k : Fin W), (f x).coeff k = if x.2 = ac then b x.1 k else 0 := by
  obtain ⟨f, hf, rfl⟩ := ((exists_boxed ι U.box U.A).choose_spec.2 W N _).1 h
  exact ⟨_, Set.mem_iUnion.2 ⟨ac, f, hf, rfl⟩, fun x k => apply_ite (Polynomial.coeff · k) ..⟩

theorem ev_eq {W} {f : (approx r ι U).X → Polynomial ℂ} {b : U.W → Fin W → ℂ} {ac}
    (h : ∀ (x : U.W × r × r) (k : Fin W), (f x).coeff k = if x.2 = ac then b x.1 k else 0) (v : _ → R) :
    ev W f v = fun k => ∑ γ, b γ k • v (γ, ac) := by
  ext k
  refine (Fintype.sum_prod_type (α₁ := U.W) (α₂ := r × r) _).trans ?_
  simp [h]

theorem val_approx [Ring R'] [Algebra ℂ R'] (θ : MvPolynomial (Entry P r) ℂ →ₐ[ℂ] R') (γ ac) :
    θ (map ι ((approx r ι U).p (γ, ac))) = holonomy (cochain fun x => θ (X x)) (U.word γ) ac.1 ac.2 := by
  refine (congrFun₂ (map_word (θ.toRingHom.comp (map ι)).mapMatrix (M := cochain X) (U.word γ)) ac.1 ac.2).trans ?_
  exact congrArg (holonomy (G := Matrix r r R') · _ ac.1 ac.2) (by ext; simp [cochain])

theorem ev_val {W} {f : (approx r ι U).X → Polynomial ℂ} {b : U.W → Fin W → ℂ} {ac}
    (h : ∀ (x : U.W × r × r) (k : Fin W), (f x).coeff k = if x.2 = ac then b x.1 k else 0) (θ : MvPolynomial (Entry P r) ℂ →ₐ[ℂ] R) :
    ev W f ((approx r ι U).val θ) = fun k => U.value b (cochain fun x => θ (X x)) k ac.1 ac.2 := by
  rw [ev_eq h]; ext; simp [Approx.val, val_approx, Universal.value, Matrix.sum_apply]

variable (r ι) (O : Orbifold) (ν : ℕ)

theorem bounded (w : ℕ) : ∃ C, ∀ L, (approx r ι (O.universal ν w L)).Bounded w C := by
  obtain ⟨C, h⟩ := O.bound ν w
  refine ⟨max C 0, fun L => ⟨by simp, (h L).mono fun N h f hf x k hk => ?_⟩⟩
  obtain ⟨b, hb, ac, e⟩ := of_mem_approx hf (w * N)
  rw [e x ⟨k, hk⟩]; split
  · exact (h b hb ..).trans (exp_le (by simp))
  · simp [exp_nonneg]

variable {r}

theorem reaches [FiniteDimensional ℂ R] [Algebra ℚ R] (w : ℕ) (L : ℝ) (θ : MvPolynomial (Entry O.P r) ℂ →ₐ[ℂ] R) {S : Sys R r}
    (hS : S.HasMonodromy (cochain fun x => θ (X x))) (rep : IsRep O.e (cochain fun x => θ (X x))) :
    (approx r ι (O.universal ν w L)).Reaches θ w L fun N => O.solutions S (ν * N) := by
  obtain ⟨m, o, a, c, h⟩ := O.lower ν w L hS rep
  filter_upwards [h, const_le (∑ μ, ‖o μ‖)] with N h hN y hy
  obtain ⟨b, hb, h⟩ := h y hy
  choose f hf e using fun μ => exists_mem_approx ι (hb μ) (a μ, c μ)
  refine ⟨∑ μ, o μ • ev _ (f μ) (Approx.val _ θ), (Combo.sum _ fun μ _ => ?_).mono hN, (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => ?_⟩
  · obtain h | h := eq_or_ne (o μ) 0
    · simpa [h] using Combo.zero
    rw [← smul_inv_smul₀ (show (‖o μ‖ : ℂ) ≠ 0 by simpa) (o μ • _)]
    exact ((Combo.mem (by exact ⟨(‖o μ‖ : ℂ)⁻¹ • o μ, by simp [norm_smul, h], f μ, hf μ, (smul_assoc ..).symm⟩)).smul _).mono (by simp)
  simpa [fun μ => ev_val (e μ) θ, cut] using h k

theorem combo_solutions : ∃ C : ℝ, ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra ℚ R] (S : Sys R r) (N : ℕ), ∀ j ≤ N, ∀ a b,
    Combo (O.solutions S (1 * N)) (exp (C * N)) (.X ^ j * S.fund a b) := by
  let C := ∑ i ∈ Finset.range (O.q.natDegree + 1), ‖O.q.coeff i‖
  refine ⟨C, fun {R} _ _ _ S N j hj a b => ?_⟩
  let q : PowerSeries R := O.q.map (algebraMap ℂ R)
  have unit : IsUnit q := PowerSeries.isUnit_iff_constantCoeff.2 (by
    rw [Polynomial.constantCoeff_coe]
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using (Ne.isUnit (mt (O.roots 0).1 O.zero)).map (algebraMap ℂ R))
  have sum : q = ∑ i ∈ Finset.range (O.q.natDegree + 1), O.q.coeff i • .X ^ i := by
    ext k; simp +contextual [q, PowerSeries.coeff_X_pow, Algebra.algebraMap_eq_smul_one, Polynomial.coeff_eq_zero_of_natDegree_lt]
  obtain ⟨u, hu⟩ := (unit.pow N).dvd (a := S.fund a b)
  have (k : ℕ) : ∀ j, j + k * O.q.natDegree ≤ N * (1 + O.q.natDegree) → Combo (O.solutions S (1 * N)) (C ^ k) (.X ^ j * (q ^ k * u)) := by
    induction k with
    | zero => exact fun j h => (Combo.mem (by exact ⟨j, by simpa using h, a, b, by rw [hu]; ring⟩)).mono (by simp)
    | succ k ih =>
      intro j h
      convert Combo.sum (.range (O.q.natDegree + 1)) fun i hi => (ih (j + i) (by linarith [Finset.mem_range.1 hi])).smul (O.q.coeff i) using 1
      · rw [← Finset.sum_mul, pow_succ']
      rw [pow_succ']; nth_rw 1 [sum]; simp [Finset.sum_mul, Finset.mul_sum, pow_add, mul_assoc]
  exact hu ▸ (this N j (by linarith)).mono (by rw [mul_comm, exp_nat_mul]; gcongr; linarith [add_one_le_exp C])

theorem inside : ∃ ν' : ℕ, ∀ (w : ℕ) (L : ℝ) {z : Entry O.P r → ℂ} {S : Sys ℂ r}, S.Tame → S.HasMonodromy (cochain z) → IsRep O.e (cochain z) →
    (approx r ι (O.universal ν w L)).Inside (aeval z) w L fun N => O.solutions S (ν' * N) := by
  refine (O.upper ν).imp fun ν' h w L z S tame hS rep => (h w L r S _ tame hS rep).mono fun N h f hf => ?_
  obtain ⟨b, hb, ac, e⟩ := of_mem_approx hf (w * N)
  obtain ⟨y, hy, h⟩ := h b hb ac.1 ac.2
  refine ⟨cut _ y, Submodule.apply_mem_span_image_of_mem_span (LinearMap.pi fun k : Fin (w * N) => PowerSeries.coeff k) hy,
    (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => ?_⟩
  simpa [ev_val e, cut] using h k

theorem thin {rel : Set (MvPolynomial (Entry O.P r) F)}
    (hrel : ∀ {R : Type} [Ring R] (θ : MvPolynomial (Entry O.P r) F →+* R), (∀ h ∈ rel, θ h = 0) → IsRep O.e (cochain fun x => θ (X x)))
    (n : ℕ) [NeZero n] (d μ B : ℕ) (le : d ≤ 2 * n) (G : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ L in atTop, (approx r ι (O.universal ν w L)).Thin (Fin n) rel d μ B w (G * w + 2) ε := by
  filter_upwards [O.gain ν B (r × Fin μ) (Fin n) (Fin d) (by simpa) (G + 2) hε, eventually_ge_atTop 1] with w h hw
  filter_upwards [h] with L ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, h.mono fun N h ζ rel hB => ?_⟩
  obtain ⟨E, hE, h⟩ := h _ (rep_map (Matrix.compRingEquiv r (Fin μ) _) (M := cochain fun x => ζ (X x))
    (by simpa using hrel (ζ.toRingHom.comp (map ι)) rel)) fun i j a c => hB ..
  refine ⟨E.map (LinearMap.funLeft ℂ ℂ Prod.snd), le_trans (mod_cast Submodule.finrank_map_le ..) hE, fun t ht f hf a c => ?_⟩
  choose b hb ac e using fun s => of_mem_approx (hf s) (w * N)
  obtain ⟨z, hz, h⟩ := h t ht b hb (fun s => ((ac s).1, a s)) fun s => ((ac s).2, c s)
  refine ⟨_, ⟨z, hz, rfl⟩, (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => le_of_eq_of_le ?_
    ((h k.2).trans (by rw [← mul_assoc]; exact exp_le (by linarith [(Nat.one_le_cast (α := ℝ)).2 hw])))⟩
  refine congrArg (‖· - z k.2‖) (Finset.prod_congr rfl fun s _ => ?_)
  simp only [ev_eq (e s), val_approx, Universal.value, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun γ _ => congrArg _ ?_
  exact congrFun₂ (map_word ((eval t).mapMatrix.comp (Matrix.compRingEquiv r (Fin μ) _).toRingHom) _) ((ac s).1, a s) ((ac s).2, c s)

end PCurvatureTheory.Monodromy
