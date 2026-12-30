import PCurvature.ZeroEstimate.Exponents.StableLine

noncomputable section
namespace PCurvatureTheory.Zero.Expo
open Polynomial Matrix Finset
open Submodule (span)
set_option linter.unusedSectionVars false

variable {R κ ι : Type} [CommRing R] [Field κ] [Fintype ι] [DecidableEq ι]
  {q : κ[X]} {G : ℕ → Matrix ι ι κ[X]} {Y : Matrix ι ι κ[X]} {p d B D M j : ℕ}

def minor (h : Fin j → ι → R) (a : Fin j → ι) : R := (of fun k l => h k (a l)).det

theorem minor_cons (h : Fin (j + 1) → ι → R) (a : Fin j → ι) :
    (fun b => minor h (Fin.cons b a)) = ∑ k : Fin (j + 1), ((-1) ^ (k : ℕ) * minor (h ∘ k.succAbove) a) • h k := by
  funext b
  rw [minor, det_succ_column_zero, Finset.sum_apply]
  exact sum_congr rfl fun k _ => mul_right_comm _ _ _

theorem minor_vecMul (h : Fin j → ι → R) (Y : Matrix ι ι R) (b : Fin j → ι) :
    minor (fun k => h k ᵥ* Y) b = ∑ a, minor h a * ∏ l, Y (a l) (b l) := by
  simp only [minor, det_apply', of_apply, vecMul, dotProduct, Fintype.prod_sum, prod_mul_distrib, Finset.mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem dvd_minor_sub {h h' : Fin j → ι → R} {x : R} (e : ∀ k b, x ∣ h k b - h' k b) (a : Fin j → ι) : x ∣ minor h a - minor h' a := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, minor, RingHom.map_det] at e ⊢
  exact congrArg det (Matrix.ext fun _ _ => e _ _)

theorem minor_le {h : Fin j → ι → R[X]} (e : ∀ k b, (h k b).natDegree ≤ D) (a : Fin j → ι) : (minor h a).natDegree ≤ j * D := by
  rw [minor, det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simpa using sum_le_card_nsmul univ _ _ fun l _ => e (σ l) (a l)

def sat (h : Fin j → ι → κ[X]) : Submodule κ[X] (ι → κ[X]) where
  carrier := {x | ∃ g : κ[X], g ≠ 0 ∧ g • x ∈ span κ[X] (.range h)}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨f, f0, hf⟩ ⟨g, g0, hg⟩ => ⟨f * g, mul_ne_zero f0 g0, by
    convert add_mem (Submodule.smul_mem _ g hf) (Submodule.smul_mem _ f hg) using 1; module⟩
  smul_mem' := fun f x ⟨g, g0, hg⟩ => ⟨g, g0, smul_comm f g x ▸ Submodule.smul_mem _ f hg⟩

theorem mem_sat {h : Fin j → ι → κ[X]} {x : ι → κ[X]} {a : Fin j → ι} (h0 : minor h a ≠ 0) (e : ∀ a, minor (Fin.cons x h) a = 0) : x ∈ sat h := by
  have := (minor_cons (Fin.cons x h) a).symm
  simp only [e, ← Pi.zero_def] at this
  rw [Fin.sum_univ_succ, add_eq_zero_iff_eq_neg] at this
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.cons_zero, Fin.cons_succ, Fin.cons_comp_succ] at this
  exact ⟨_, h0, this ▸ neg_mem (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))⟩

theorem sat_stable [CharP κ p] (hp : p.Prime) {h : Fin j → ι → κ[X]} (e : ∀ i ≤ p, ∀ k, divided q G i (h k) ∈ sat h) :
    ∀ i ≤ p, ∀ x ∈ sat h, divided q G i x ∈ sat h := by
  rintro i hi x ⟨g, g0, hg⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Submodule.smul_mem _ (g ^ (p ^ 2 - 1)) hg)
  rw [smul_smul, pow_sub_one_mul (pow_ne_zero 2 hp.ne_zero)] at hc
  obtain ⟨f, f0, hf⟩ : g ^ p ^ 2 • divided q G i x ∈ sat h := by
    rw [← divided_pow_smul hp (by nlinarith [hp.two_le]), ← hc]
    refine sum_induction _ (divided q G i · ∈ sat h) (fun _ _ a b => by simpa only [divided_add] using add_mem a b) (by simp) fun k _ => ?_
    rw [divided_smul]
    exact sum_mem fun l hl => Submodule.smul_mem _ _ (e _ (by simp at hl; omega) k)
  exact ⟨f * g ^ p ^ 2, by simp [f0, g0], by rwa [mul_smul]⟩

theorem sat_zero (h : Fin j → ι → κ[X]) : ∃ c : Fin j → ι → κ, ∀ x ∈ sat h, (fun b => (x b).coeff 0) ∈ span κ (.range c) := by
  obtain ⟨c, hc, e, ind⟩ := Submodule.exists_fun_fin_finrank_span_eq κ ((fun (x : ι → κ[X]) b => (x b).coeff 0) '' sat h)
  generalize Module.finrank κ (span κ ((fun (x : ι → κ[X]) b => (x b).coeff 0) '' sat h)) = m at c
  choose x hx hc using hc
  choose g g0 hg using hx
  have ind : LinearIndependent κ[X] fun k => g k • x k := Fintype.linearIndependent_iff.2 fun f hf k => by
    have key (n) : ∀ k, X ^ n ∣ f k * g k := by
      induction n with
      | zero => simp
      | succ n ih =>
        choose u hu using ih
        refine fun k => hu k ▸ mul_dvd_mul_left _ (X_dvd_iff.2 (Fintype.linearIndependent_iff.1 ind (fun k => (u k).coeff 0) (funext fun b => ?_) k))
        simp only [smul_smul, hu] at hf
        simpa [← hc, mul_assoc, coeff_X_pow_mul'] using congr(($hf b).coeff n)
    exact (mul_eq_zero.1 (Polynomial.ext fun n => X_pow_dvd_iff.1 (key _ k) n n.lt_succ_self)).resolve_right (g0 k)
  have le : m ≤ j := by
    simpa [finrank_span_eq_card ind] using (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hg))).trans (finrank_range_le_card h)
  refine ⟨fun k => if h : k < m then c ⟨k, h⟩ else 0, fun x hx => Submodule.span_mono ?_ (e.ge (Submodule.subset_span ⟨x, hx, rfl⟩))⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨k.castLE le, by simp⟩

theorem Reduced.constant [CharP κ p] (H : Reduced q G Y p d) (hp : p.Prime) {N : Set (ι → κ[X])} {N₀ : Submodule κ (ι → κ)}
    (stable : ∀ i ≤ p, ∀ x ∈ N, Expo.divided q G i x ∈ N) (h : ∀ x ∈ N, (fun b => (x b).coeff 0) ∈ N₀) :
    ∀ n < p ^ 2, ∀ x ∈ N, (fun b => ((x ᵥ* Y) b).coeff n) ∈ N₀ := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro hn x hx
  obtain rfl | n0 := n.eq_zero_or_pos
  · simpa only [H.coeff_zero] using h x hx
  obtain ⟨i, hi, ne⟩ : ∃ i, (i = 1 ∨ i = p) ∧ (n.choose i : κ) ≠ 0 := by
    by_contra! c; exact hn.not_ge (Nat.le_of_dvd n0 (sq_dvd hp c))
  have := hp.pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 fun c : n < i => ne (by simp [Nat.choose_eq_zero_of_lt c]))
  have : ∑ k ∈ antidiagonal m, ((q ^ i).coeff k.1 * (k.2 + i).choose i) • (fun b => ((x ᵥ* Y) b).coeff (k.2 + i)) ∈ N₀ := by
    convert ih m (by omega) (by omega) _ (stable i (by omega) x hx) using 1
    funext b
    rw [sub_eq_zero.1 ((coeff_sub _ _ _).symm.trans (X_pow_dvd_iff.1 (H.divided (i := i) (by omega) x b) m (by omega)))]
    simp [coeff_mul, hasseDeriv_coeff, mul_assoc]
  rw [← add_sum_erase _ _ (a := (0, m)) (by simp), Submodule.add_mem_iff_left _ (sum_mem fun ⟨a, b⟩ hk => by
    simp at hk; exact Submodule.smul_mem _ _ (ih (b + i) (by omega) (by omega) x hx))] at this
  refine (Submodule.smul_mem_iff _ (mul_ne_zero ?_ ne)).1 this
  rw [← constantCoeff_apply, map_pow]; exact pow_ne_zero _ H.q_zero

theorem Reduced.exists_bounded [CharP κ p] (H : Reduced q G Y p d) (hp : p.Prime) {h : Fin (j + 1) → ι → κ[X]} {a} (h0 : minor h a ≠ 0)
    (deg : ∀ a, (minor h a).natDegree ≤ D) (stable : ∀ i ≤ p, ∀ k, Expo.divided q G i (h k) ∈ sat h)
    {Z : Matrix (Fin (j + 1) → ι) (Fin (j + 1) → ι) κ[X]} (hZ : ∀ a b, X ^ p ^ 2 ∣ Z a b - ∏ l, Y (a l) (b l)) (L : Lines Z p D B) :
    ∃ (g : κ[X]) (x : ι → κ[X]), g ≠ 0 ∧ x ≠ 0 ∧ g.natDegree ≤ D ∧ (∀ b, (x b).natDegree ≤ B) ∧ g • x ∈ span κ[X] (.range h) := by
  obtain ⟨c, hc⟩ := sat_zero h
  choose! f hf using fun n hn k => (Submodule.mem_span_range_iff_exists_fun _).1
    (H.constant hp (sat_stable hp stable) hc n hn (h k) ⟨1, one_ne_zero, Submodule.subset_span ⟨k, by simp⟩⟩)
  let Φ : Matrix _ _ κ[X] := of fun k l => ∑ n ∈ range (p ^ 2), monomial n (f n k l)
  obtain ⟨g, w, e, hw⟩ := L (minor h) (minor c) Φ.det (Function.ne_iff.2 ⟨a, h0⟩) deg fun b => by
    convert (dvd_sum fun a (_ : a ∈ univ) => (hZ a b).mul_left (minor h a)).add
      (dvd_minor_sub (h := fun k => h k ᵥ* Y) (h' := fun k b => ∑ l, Φ k l * C (c l b)) (fun k b => X_pow_dvd_iff.2 fun n hn => by
        simp [← congrFun (hf n hn k) b, Φ, coeff_monomial, hn]) b) using 1
    simp only [mul_sub, sum_sub_distrib, minor_vecMul, sub_add_sub_cancel]
    rw [smul_eq_C_mul, mul_comm, minor, RingHom.map_det, ← det_mul]; rfl
  have h0 : g * w a ≠ 0 := by simpa [e] using h0
  refine ⟨g, fun b => w (Fin.cons b (Fin.tail a)), left_ne_zero_of_mul h0, Function.ne_iff.2 ⟨a 0, by simpa using right_ne_zero_of_mul h0⟩,
    (natDegree_le_of_dvd (dvd_mul_right _ _) h0).trans (by simpa [e] using deg a), fun b => hw _, ?_⟩
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (minor_cons h (Fin.tail a)).symm.trans (by rw [e]; rfl)⟩

theorem Reduced.exists_relation [CharP κ p] (H : Reduced q G Y p d) (hp : p.Prime) {r : ℕ} (hr : Fintype.card ι ≤ r)
    (L : ∀ j < r, ∃ Z : Matrix (Fin (j + 1) → ι) (Fin (j + 1) → ι) κ[X],
      (∀ a b, X ^ p ^ 2 ∣ Z a b - ∏ l, Y (a l) (b l)) ∧ Lines Z p (r * (D + r * (p * d))) B)
    {W : ℕ} (big : r * (D + r * (p * d)) + M + r * p ≤ W) (small : W ≤ p ^ 2) {c : ι → κ} {x : ι → κ[X]} (x0 : x ≠ 0)
    (deg : ∀ b, (x b).natDegree ≤ D) (dvd : X ^ W ∣ ∑ b, c b • (x ᵥ* Y) b) :
    ∃ x : ι → κ[X], x ≠ 0 ∧ (∀ b, (x b).natDegree ≤ B) ∧ X ^ M ∣ ∑ b, c b • (x ᵥ* Y) b := by
  let V (j : ℕ) (x : ι → κ[X]) := (∀ b, (x b).natDegree ≤ D + j * (p * d)) ∧ X ^ (W - j * p) ∣ ∑ b, c b • (x ᵥ* Y) b
  have mono {j k x} (h : V j x) (le : j ≤ k) : V k x := ⟨fun b => (h.1 b).trans (by gcongr), (pow_dvd_pow _ (by gcongr)).trans h.2⟩
  let P (j : ℕ) := ∃ (h : Fin (j + 1) → ι → κ[X]) (a : _), (∀ k, V j (h k)) ∧ minor h a ≠ 0
  have lt {j} : P j → j < r := fun ⟨h, a, _, h0⟩ => hr.trans' <| by
    simpa using Fintype.card_le_of_injective a fun k l e => by_contra fun ne => h0 (det_zero_of_column_eq ne (by simp [e]))
  obtain ⟨j, hj, top⟩ : ∃ j, P j ∧ ¬ P (j + 1) := by
    by_contra! all
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (lt (Nat.rec (motive := P) ⟨fun _ => x, fun _ => a, by simp [V, deg, dvd], by simpa [minor] using ha⟩ all r)).false
  have lt := lt hj
  obtain ⟨h, a, hV, h0⟩ := hj
  obtain ⟨Z, hZ, L⟩ := L j lt
  have next (i) (hi : i ≤ p) (k) : V (j + 1) (Expo.divided q G i (h k)) := by
    refine ⟨fun b => (H.natDegree_le i (hV k).1 b).trans (by nlinarith), ?_⟩
    have : (j + 1) * p ≤ r * p := Nat.mul_le_mul_right p lt
    rw [add_mul] at this ⊢
    exact (dvd_sub_left ((dvd_hasseDeriv ((pow_dvd_pow _ (by omega)).trans (hV k).2)).mul_left _)).1
      ((pow_dvd_pow _ (by omega)).trans (H.pair hi (h k) c))
  obtain ⟨g, x, g0, x0, hg, hx, mem⟩ := H.exists_bounded hp h0 (fun a => (minor_le (fun k => (mono (hV k) lt.le).1) a).trans (Nat.mul_le_mul_right _ lt))
    (fun i hi k => mem_sat h0 fun a => by_contra fun ne => top ⟨_, a, Fin.cases (next i hi k) fun k => mono (hV k) j.le_succ, ne⟩) hZ L
  refine ⟨x, x0, hx, dvd_of_degree (N := W - r * p) g0 ?_ (by omega)⟩
  obtain ⟨f, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 mem
  convert dvd_sum fun k (_ : k ∈ univ) => (mono (hV k) lt.le).2.mul_left (f k) using 1
  simp only [Finset.mul_sum]
  rw [sum_comm]
  simpa [sum_vecMul, smul_vecMul, Finset.smul_sum] using congr(∑ b, c b • ($e.symm ᵥ* Y) b)

end PCurvatureTheory.Zero.Expo
