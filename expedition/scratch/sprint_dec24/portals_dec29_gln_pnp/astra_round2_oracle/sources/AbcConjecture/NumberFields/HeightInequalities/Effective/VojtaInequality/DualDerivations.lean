module
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V.EffectiveHeightInequalities.Field AbcNumberFields.V.Charts
open Fintype (card)

namespace VojtaDualWith

theorem bounded_mono {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded g p) :
    Bounded g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono h hb, hz⟩

theorem algOfSize_mono {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  exceptional_mono h hx

theorem quotOfSize_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, bounded_mono h ha, bounded_mono h hb, h0, he⟩

theorem pairBounded_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : PairBounded g P T) : PairBounded g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => algOfSize_mono h (hP.2.2.1 b), fun j => bounded_mono h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem add_two_le (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem iterate_le_iterate (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => (Nat.le_add_right x 2).trans (add_two_le hG x)) c _

theorem iterate_mono (hG : Good G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem apply_le (hG : Good G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem add_mul_le (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set c := G^[i] b
  have hc : c * c + 2 * c ≤ G c := by
    have h2 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 c
    nlinarith
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul hx hy]⟩

end Bounds

section Points
variable {K F : Type} [Field K] [Field F]

theorem val_of_mem (z : Point K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ :=
  by
  simp [Point.val, h]

theorem val_mul (z : Point K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_of_mem z ha, val_of_mem z hb, val_of_mem z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem aeval_mem_val {ι : Type} (z : Point K F) (w : ι → K) (hw : ∀ l, w l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  set w' : ι → z.A := fun l => ⟨w l, hw l⟩
  have h1 : aeval w p = (aeval w' p : z.A) :=
    (MvPolynomial.comp_aeval_apply w' z.A.subtype.toIntAlgHom p).symm
  have h2 : z.φ (aeval w' p) = aeval (fun l => z.val (w l)) p := by
    rw [show z.φ (aeval w' p) = z.φ.toIntAlgHom (aeval w' p) from rfl, MvPolynomial.comp_aeval_apply w' z.φ.toIntAlgHom p]
    congr 2
    funext l
    exact (val_of_mem z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, val_of_mem z (aeval w' p).2]
  exact h2

end Points

theorem logHeight_le_of_proportional {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι] {v w : ι → F}
    (hw : w ≠ 0) (hvw : ∀ i j, v i * w j = v j * w i) : logHeight v ≤ logHeight w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hi : w i₀ ≠ 0 := hi₀
  have hv : v = (v i₀ / w i₀) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hvw i i₀, mul_div_assoc, div_self hi, mul_one]
  by_cases hc : v i₀ / w i₀ = 0
  · rw [hv, hc, zero_smul, logHeight_zero]
    exact logHeight_nonneg w
  · rw [hv, logHeight_smul_eq_logHeight w hc]

theorem log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem final_le {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (hFS : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have hd0 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have hR0 : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) hR0) (mul_nonneg hL hd0.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ hd0.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ hd0]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem lift_bounds (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R dn, m ≤ g → R ≤ G g → m * G (G g + dn) + (m + 2) * R ≤ G' (g + dn)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi => (iterate_le_iterate hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := iterate_le_iterate hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (add_mul_le hG h1 le_rfl).1
    exact (apply_le hG (apply_le hG h2)).trans (top 5 g (by norm_num))
  · intro m R dn hm hR
    set b := g + dn
    have hg : g ≤ G^[0] b := Nat.le_add_right g dn
    have hdn : dn ≤ G^[1] b := (Nat.le_add_left dn g).trans (iterate_le_iterate hG (Nat.zero_le 1) b)
    have hGg : G g ≤ G^[1] b := apply_le hG hg
    have h2 : G g + dn ≤ G^[2] b := (add_mul_le hG hGg hdn).1
    have h3 : G (G g + dn) ≤ G^[3] b := apply_le hG h2
    have hm3 : m ≤ G^[3] b := (hm.trans hg).trans (iterate_le_iterate hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + dn) ≤ G^[4] b := (add_mul_le hG hm3 h3).2
    have hm2 : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (add_two_le hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (add_mul_le hG hm2 (hR.trans hGg)).2.trans (iterate_le_iterate hG (by norm_num) b)
    exact (add_mul_le hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

end Bounds

theorem of_forms_zero {G' : ℕ → ℕ} (hCount : CountOverPlaces) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have hzero : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [hzero, logHeight_zero, zero_div]
  have := (hCount P F y).2.1
  have := logHeight_nonneg y
  have := log_abs_discr_nonneg F
  positivity

end VojtaDualWith

open VojtaDualWith in
theorem vojtaDualWithOf : VojtaDualWithOf := by
  classical
  intro hSum hCount G G' hL hModuleSystemLawsStatement hPoint hCover hFrames g P T m k N f 𝒞 p q hDual hPB hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, hb3, hb4⟩ := lift_bounds hL g
  by_cases hf : f = 0
  · exact Or.inr (of_forms_zero hCount hf hpq F y hy)
  obtain ⟨n, R, u, 𝒢₁, hnR, hFew₁, hf𝒢, hR, hu, hJ, hpt₁⟩ := hCover g P T m k N f 𝒞 hf hPB hDual hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (add_two_le hG g)
  obtain ⟨𝒢₂, hFew₂, hpt₂⟩ := hFrames (G g) P T (Fin n) u (pairBounded_mono hg₁ hPB) hDual
    (by rw [Fintype.card_fin]; omega) (fun β i => quotOfSize_mono hg₁ (hu β i)) hJ
  let E : Based := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hPB.2.1 }
  have hGG : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (add_two_le hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (hPB.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := hPB.1; have := add_two_le hG g; omega
  have hFam : E.Fam (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => algOfSize_mono (by omega) (hPB.2.2.1 l)⟩
  have hFew : IsSmallSetOfBoundedSize (G g + G (G g)) E.y (𝒢₁ ∪ 𝒢₂) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hFew₁.1 hFew₂.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact algOfSize_mono (by omega) (hFew₁.2 a ha)
    · exact algOfSize_mono (by omega) (hFew₂.2 a ha)
  obtain ⟨h, hhB, hh0, hpt₃⟩ := hPoint E _ (Fin (P.M + 1)) P.x (𝒢₁ ∪ 𝒢₂) hFam P.adjoin_x hFew
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, hH0, hHB, hHz⟩ := hModuleSystemLawsStatement.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => algOfSize_mono ((hg₁.trans hGG).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (add_two_le hG _)))) (hPB.2.2.1 l)) hhB hh0
    exact Or.inl ⟨H, hH0, bounded_mono hb2 hHB, hHz F y hy hyh⟩
  obtain ⟨z, hz𝒢, hzx⟩ := hpt₃ F y hy hyh
  have hval : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases hpt₂ F z (fun a ha => hz𝒢 a (Finset.mem_union_right _ ha)) with hE | hFS
  · refine Or.inl (exceptional_mono hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, hJz, huz, hgz, atInf, atFin, hLB⟩ := hpt₁ F z (fun a ha => hz𝒢 a (Finset.mem_union_left _ ha))
  rw [hval] at hLB hgz
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := hSum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ atInf atFin hR hfz hy0 hJz huz
    ((hCount P F y).2.2 hgz) hLB
  have hmem : ∀ i, f i ∈ z.A := fun i => hz𝒢 _ (Finset.mem_union_left _ (hf𝒢 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine logHeight_le_of_proportional hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := aeval_mem_val z P.x hxA (p i)
    have hj := aeval_mem_val z P.x hxA (p j)
    rw [hval] at hi hj
    rw [← hi.2, ← hj.2, ← val_mul z hi.1 (hmem j), ← val_mul z hj.1 (hmem i), hK]
  have hFS' : ∑ l : Fin m, frameSum (fun a => z.val (P.logJacobian (u a))) (fun a i => z.val (u a i)) (atInf l)
      (atFin l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        (G (G g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => hFS (atInf l) (atFin l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hval] at this
    exact_mod_cast this
  rw [(hCount P F y).1]
  exact final_le (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) (log_abs_discr_nonneg F) hR
    (by positivity) hpf hS hFS' (by exact_mod_cast hb4 m (by have := hCB.1; omega))
    (by exact_mod_cast hb3 m R _ (by have := hCB.1; omega) (by omega))
end AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
