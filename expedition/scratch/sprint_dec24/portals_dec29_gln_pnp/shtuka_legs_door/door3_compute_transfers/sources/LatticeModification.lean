import GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.Shtuka
import GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.NaturalPolynomial

noncomputable section

namespace ArthurParameters.Ground

open RamanujanBound RamanujanBound.Witt Ambient Matrix Ambient.Poly
open scoped MatrixGroups

variable {𝔊 : Ground} {n I R S : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S]
  {w D : ℕ} {J : Ideal R} {J' : Ideal S} {Γ : Subgroup SL(𝔊.N n, 𝔊.F₀.K)} (f : 𝔊.Hom R S)

theorem comp_map (x y : Inclusion I (𝔊.ι R)) : (x.comp y).map f.toRingHom f.comm = (x.map f.toRingHom f.comm).comp (y.map f.toRingHom f.comm) := by
  simp only [Inclusion.map, Inclusion.comp, Matrix.map_mul, fromCols_map]; rfl

@[simps b, reducible] def cut (o : I) (g : GL I (𝔊.W R)) : Inclusion I (𝔊.ι R) := .comp (.unit (g⁻¹.map Witt.σ.toRingHom)) ⟨Unit, wt _ {o},
  .of fun i _ => if i = o then 1 else 0, ⟨.of fun _ i => if i = o then 1 else 0, 1, by
    rw [mul_one]; ext i j; simp [wt, mul_apply, diagonal_apply, one_apply, apply_ite res]; grind⟩, by simp [wt]⟩

theorem cut_map (o : I) (g : GL I (𝔊.W R)) : (cut o g).map f.toRingHom f.comm = cut o (g.map f.witt.toRingHom) := by
  rw [cut, comp_map]; congr 1
  · simp only [Inclusion.map, Inclusion.unit]; congr 1; exacts [by ext; exact map_pow f.toRingHom .., by simp]
  · simp only [Inclusion.map, map_wt]; congr 1; ext; simp

theorem exists_step : ∃ (e : ℕ) (s : Step (𝔊.ι R) (𝔊.ι R) e), s.φ = Witt.σ := by
  obtain ⟨e, h⟩ := Nat.exists_eq_succ_of_ne_zero 𝔊.F₀.f_pos.ne'
  exact ⟨e, fun c => by simpa only [frob, h] using (𝔊.frob R).comm c, by
    ext z i; exact congr(z.coeff i ^ 𝔊.p ^ $h).symm⟩

theorem square_cut (o : I) {g g' h : GL I (𝔊.W R)} {c : R} (e : g'.1.map res o ᵥ* h.1.map res = c • g.1.map res o) :
    ∃ L : GL I (𝔊.W R), (cut o g).Square (h.1.map Witt.σ) (cut o g') L (c ^ 𝔊.q) := by
  obtain ⟨_, s, φ⟩ := exists_step (𝔊 := 𝔊) (R := R)
  have row (j : I) : res ((g' * h * g⁻¹) o j) = if o = j then c else 0 := by
    refine .trans (b := (g'.1.map res o ᵥ* h.1.map res ᵥ* g⁻¹.1.map res) j) (by simp [-coe_units_inv, mul_apply, vecMul, dotProduct]) ?_
    rw [e, smul_vecMul, ← mul_apply_eq_vecMul, ← Matrix.map_mul, g.mul_inv]; simp [one_apply]
  let Q : ParahoricSubring (𝔊.ι R) {o} := ⟨(g' * h * g⁻¹).1, fun i a j b => by rw [Finset.mem_singleton] at a b; rw [a, row, ite_eq_right (Ne.symm b)]⟩
  rw [← one_mul (c ^ 𝔊.q)]
  refine ⟨((ParahoricSubring.isUnit_iff (h := Q) |>.2 (g' * h * g⁻¹).isUnit).map s.Φ).unit, .comp (h := Q.1.map Witt.σ) (.unit ?_) ⟨φ ▸ (s.wt_mul_Φ Q).symm, ?_⟩⟩
  · change _ * g⁻¹.1.map Witt.σ = g'⁻¹.1.map Witt.σ * _
    simp only [← Matrix.map_mul, Q, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  refine ⟨.refl _, .of fun _ _ => c ^ 𝔊.q, .of fun i _ => res (Q.1 i o) ^ 𝔊.q, det_unique _, ?_⟩
  replace row : res (Q.1 o o) = c := (row o).trans (ite_eq_left rfl)
  ext i; by_cases a : i = o <;> simp [mul_apply, wt, diagonal_apply, a, row]

theorem cut_dvd (o : I) {g : GL I (𝔊.W R)} {M : Matrix I I (𝔊.W R)} (z : g.1.map res o ᵥ* M.map res = 0) : (cut o g).b ∣ M.map Witt.σ := by
  obtain ⟨_, s, φ⟩ := exists_step (𝔊 := 𝔊) (R := R)
  rw [← mul_apply_eq_vecMul, ← Matrix.map_mul] at z
  refine ⟨.of fun i j => if i = o then s.δ ((g.1 * M) o j) else Witt.σ ((g.1 * M) i j), ?_⟩
  conv_lhs => rw [← g.inv_mul_cancel_left M, Matrix.map_mul]
  refine .trans (congrArg _ (Matrix.ext fun i j => ?_)) (mul_assoc ..).symm
  by_cases a : i = o <;> simp [-Matrix.map_mul, wt, a, s.ϖ_mul_δ (congrFun z j), φ]

variable (n w) in
abbrev Top : Type := Σ _ : n, Fin w

def Flag (o : Fin (𝔊.N n)) (v : Top n w → R) (g : GL (Fin (𝔊.N n)) (𝔊.W R)) : Prop := g.1.map res o = v ᵥ* (𝔊.layers R fun _ : n => w)ᵀ

variable {o : Fin (𝔊.N n)} {v v' : Top n w → R} {g : GL (Fin (𝔊.N n)) (𝔊.W R)}

theorem Flag.map (h : Flag o v g) : Flag o (f.toRingHom ∘ v) (g.map f.witt.toRingHom) :=
  funext fun i => congr(f.toRingHom ($h i)).trans (by rw [RingHom.map_vecMul, transpose_map, map_layers])

theorem Flag.dvd (h : Flag o v g) : (cut o g).b ∣ 𝔊.shift n R w :=
  (cut_dvd o (M := 𝔊.shift n R w) (by rw [h, vecMul_vecMul, layers_mul_diag, vecMul_zero])).trans (by simp [σ_toW, diag, shift])

theorem Flag.span (h : Flag o v g) : Ideal.span (.range v) = ⊤ := by
  have := congr(($h ᵥ* g⁻¹.1.map res) o)
  rw [← mul_apply_eq_vecMul, ← Matrix.map_mul, g.mul_inv, vecMul_vecMul, map_apply, one_apply_eq, map_one] at this
  rw [Ideal.eq_top_iff_one, this]; exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

variable (o) in
theorem exists_flag (le : w ≤ 𝔊.r) {s} (u : IsUnit (v s)) : ∃ g, Flag o v g := by
  let i : Fin (𝔊.N n) := idx (s.1, s.2.castLE le)
  let M := ((1 : 𝔊.Big n R).updateRow i (v ᵥ* (𝔊.layers R fun _ : n => w)ᵀ)).submatrix (Equiv.swap o i) (Equiv.refl _)
  refine ⟨(isUnit_matrix_iff (h := M.map (teich (𝔊.ι R))) |>.2 (show IsUnit M from ?_)).unit, funext fun j => by simp [M]⟩
  rw [isUnit_submatrix_equiv, isUnit_iff_isUnit_det, ← cramer_transpose_apply, transpose_one, cramer_one, Module.End.one_apply, vecMul_transpose]
  have := layers_mul (𝔊 := 𝔊) (fun _ : n => w) (𝔊.layers R (fun _ : n => w) * replicateCol Unit v) (s.2.2.trans_le le) ()
  rw [← Matrix.mul_assoc, layers_mul_layers fun _ => le, Matrix.one_mul] at this
  exact (congrArg IsUnit this).mp u

theorem complete_of_nil {l : ℕ} (h : J ^ l = ⊥) : IsAdicComplete J R where
  haus' x k := by simpa [h] using k l
  prec' x k := ⟨x l, fun i => (le_total i l).elim k fun le => by rw [show x l = x i by simpa [h] using k le]⟩

namespace Linear

variable (x : 𝔊.Linear n w D J) (E : Embedding (4 * w + D) (w * Fintype.card n + 1) Γ) (i : Fin E.Φ.count)

def move (h : Flag o v g) : 𝔊.Pair n (4 * w + D) (w * Fintype.card n + 1) J where
  __ := x.pair
  left := x.pair.left.comp (cut o g)
  right := x.right.comp ((cut o g).map (𝔊.frob R).toRingHom (𝔊.frob R).comm)
  left_length := Fintype.card_sum.trans congr($x.pair.left_length + 1)
  right_length := Fintype.card_sum.trans congr($x.length + 1)
  left_dvd := (mul_dvd_mul_left _ h.dvd).trans (mul_shift_dvd dvd_rfl (by omega))
  right_dvd := by rw [cut_map, Inclusion.comp_b, x.eq]; exact (mul_dvd_mul_left _ (h.map _).dvd).trans (mul_shift_dvd x.dvd (by omega))
  frob := by
    have := x.pair.frob.mul_right ((cut o g).b.map Witt.σ)
    rwa [sub_mul, ← Matrix.map_mul, mul_assoc, mul_assoc] at this
  near := (mul_dvd_mul_left _ ((mul_dvd_mul_left (𝔊.shift n R w) h.dvd).trans (by rw [← map_mul, diag_mul]))).trans
    (mul_shift_dvd (e' := w + w) x.near (by omega))

variable [IsAdicComplete J R] [IsAdicComplete J' S]

variable (o v) in
def Moved (r : R) : Prop := ∃ g, ∃ h : Flag o v g, E.val (x.move h) i = r

variable {x E i} {y : 𝔊.Linear n w D J} {r r' u c : R} {U : GL n (𝔊.Δ R)}

theorem Moved.map (a : R →ₐ[𝔊.k] S) (l : J ≤ J'.comap (Hom.of a).toRingHom) : x.Moved o v E i r → (x.map (.of a) l).Moved o (a ∘ v) E i (a r) := by
  rintro ⟨g, h, rfl⟩
  refine ⟨_, h.map (.of a), .trans ?_ (E.val_map _ a l i)⟩
  have : (g.map (𝔊.frob R).witt.toRingHom).map (Hom.of a).witt.toRingHom = (g.map (Hom.of a).witt.toRingHom).map (𝔊.frob S).witt.toRingHom :=
    Units.ext ((Hom.of a).map_σ _)
  congr 1; simp only [move, Pair.map, Pair.mk.injEq, pair, map_toW]
  rw [comp_map, comp_map (.of a) x.right, cut_map, cut_map, cut_map, cut_map, power_map, this]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Moved.iso (I : x.Iso Γ y (U.map Δ.σ) u) (p : x.Moved o v E i r) (q : y.Moved o v' E i r') (e : v' ᵥ* top U.1 (fun _ => w) = c • v) :
    (u * (c ^ 𝔊.q) ^ 𝔊.q) ^ E.Φ.deg * r = (c ^ 𝔊.q) ^ (𝔊.p ^ 2 * E.Φ.deg) * r' := by
  obtain ⟨g, p, rfl⟩ := p
  obtain ⟨g', q, rfl⟩ := q
  have le : w ≤ 𝔊.r := by have := E.le; omega
  obtain ⟨L, s⟩ := square_cut o (g := g) (g' := g') (h := Units.map toW.toMonoidHom U) (c := c) (show _ ᵥ* (toW U.1).map res = _ by
    rw [p, q, vecMul_vecMul, layers_mul_toW (fun _ => le) (diag_comm ..), ← vecMul_vecMul, e, smul_vecMul])
  replace s : (cut o g).Square (toW (U.1.map Δ.σ)) (cut o g') L (c ^ 𝔊.q) := σ_toW U.1 ▸ s
  have t := s.map (𝔊.frob R).toRingHom (𝔊.frob R).comm
  rw [map_toW, frob_apply] at t
  simpa only [one_mul] using E.val_iso (x := x.move p) (y := y.move q) (U := Units.map toW.toMonoidHom (U.map Δ.σ)) ((I.left le).comp s) (I.square.comp t) I.agree i

variable (E) in
def degree : ℕ := 𝔊.q * (𝔊.q - 𝔊.p ^ 2) * E.Φ.deg

theorem Moved.scale (le : 𝔊.p ^ 2 ≤ 𝔊.q) (unit : IsUnit c) (p : x.Moved o v E i r) (q : x.Moved o (c • v) E i r') : r' = c ^ degree E * r := by
  have one : top (1 : Matrix n n (𝔊.Δ R)) (fun _ => w) = 1 := by simpa [top] using layers_mul_layers fun _ => (by have := E.le; omega)
  have := p.iso (U := 1) (u := 1) (c := c) ⟨by simpa using .refl _, by simp [one], by simpa using .refl ..⟩ q (by simp [one])
  refine ((unit.pow _).pow _).mul_left_cancel (this.symm.trans ?_)
  simp only [degree, one_mul, ← mul_assoc, ← pow_mul, ← pow_add, ← add_mul, ← mul_add, Nat.add_sub_cancel' le]

variable (o x E i) in
theorem exists_moved {s} (u : IsUnit (v s)) : ∃ r, x.Moved o v E i r := let ⟨g, h⟩ := exists_flag o (by have := E.le; omega) u; ⟨_, g, h, rfl⟩

variable (Λ : Interpolation 𝔊.k (Top n w) (degree E))

variable (o x i) in
theorem exists_value (s) : ∃ r, x.Moved o (algebraMap _ _ ∘ Λ.point s) E i r :=
  let ⟨t, n⟩ := Function.ne_iff.1 (Λ.ne s); x.exists_moved o E i (s := t) ((Ne.isUnit n).map (algebraMap 𝔊.k R))

variable (o x i) in
def poly : MvPolynomial (Top n w) R := ∑ s, .C (x.exists_value o i Λ s).choose * (Λ.form s).map (algebraMap _ _)

theorem homog_poly : (x.poly o i Λ).IsHomogeneous (degree E) := .sum _ _ _ fun s _ => ((Λ.homog s).map _).C_mul _

variable (le : 𝔊.p ^ 2 ≤ 𝔊.q)
include le

theorem poly_map (a : R →ₐ[𝔊.k] S) (l : J ≤ J'.comap (Hom.of a).toRingHom) : (x.map (.of a) l).poly o i Λ = (x.poly o i Λ).map a.toRingHom := by
  simp only [poly, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [((x.exists_value o i Λ s).choose_spec.map a l).scale (r' := (exists_value ..).choose) le isUnit_one
    (by convert ((x.map (.of a) l).exists_value o i Λ s).choose_spec using 1; ext; simp)]
  simp

variable [Nontrivial (Top n w)]

omit le in
theorem le_map (J : Ideal R) (a : R →ₐ[𝔊.k] S) : J ≤ (J.map a).comap (Hom.of a).toRingHom := Ideal.le_comap_map (f := a)

open MvPolynomial in
theorem Moved.eval (h : x.Moved o v E i r) : (x.poly o i Λ).eval v = r := by
  have key {R : Type} [CommRing R] [Algebra 𝔊.k R] {J : Ideal R} [IsAdicComplete J R] {l : ℕ} (nil : J ^ l = ⊥) {x : 𝔊.Linear n w D J} {v r}
      (h : x.Moved o v E i r) : (x.poly o i Λ).eval v = r := by
    have (S : Type) [CommRing S] [Algebra 𝔊.k S] (a : R →ₐ[𝔊.k] S) : IsAdicComplete (J.map a) S := complete_of_nil (by rw [← Ideal.map_pow, nil, Ideal.map_bot])
    obtain ⟨P, homog, e⟩ := exists_natural (k := 𝔊.k) (D := degree E) (fun _ _ _ a v => (x.map (.of a) (le_map J a)).Moved o v E i)
      (fun _ _ _ _ _ _ => exists_moved _ _ _ _)
      (fun _ _ _ _ _ _ b a _ _ h => by
        have l : J.map a ≤ (J.map (b.comp a)).comap (Hom.of b).toRingHom := Ideal.map_le_iff_le_comap.2 fun _ => Ideal.mem_map_of_mem (b.comp a)
        exact x.map_map _ (le_map J a) _ l _ (le_map J (b.comp a)) rfl ▸ Moved.map b l h) fun _ _ _ _ _ _ _ _ => Moved.scale le
    replace e {v r} (h : x.Moved o v E i r) : P.eval v = r := e v r (h.map (.id _ _) _) h.choose_spec.1.span
    rw [← e h, ← Λ.eq (algebraMap _ _) homog]; simp only [e (x.exists_value o i Λ _).choose_spec, poly]
  refine (IsHausdorff.eq_iff_smodEq (I := J)).2 fun l => ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
  have nil : J.map (Ideal.Quotient.mkₐ 𝔊.k (J ^ l)) ^ l = ⊥ := by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _
  have := complete_of_nil nil
  refine .trans ?_ (key nil (h.map (Ideal.Quotient.mkₐ 𝔊.k _) (le_map ..)))
  rw [poly_map Λ le, eval_map]; exact eval₂_comp ..

theorem poly_iso (I : x.Iso Γ y (U.map Δ.σ) u) : y.poly o i Λ = .C (u ^ E.Φ.deg) * compose (top U.1 fun _ => w) (x.poly o i Λ) := by
  refine .trans (Finset.sum_congr rfl fun s _ => ?_) (Λ.eq (algebraMap _ _) ((homog_compose (homog_poly Λ) _).C_mul _))
  have q := (y.exists_value o i Λ s).choose_spec
  obtain ⟨g, h, -⟩ := id q
  have p : x.Moved o (algebraMap _ _ ∘ Λ.point s ᵥ* top U.1 fun _ => w) E i _ := ⟨g * Units.map toW.toMonoidHom U, show (g.1 * toW U.1).map res o = _ by
    rw [Matrix.map_mul, mul_apply_eq_vecMul, h, vecMul_vecMul, layers_mul_toW (fun _ => by have := E.le; omega) (diag_comm ..), vecMul_vecMul], rfl⟩
  have := p.iso I q (one_smul R _).symm
  simp only [one_pow, mul_one, one_mul] at this
  rw [map_mul, MvPolynomial.eval_C, eval_compose, p.eval Λ le, this]

end Linear

end ArthurParameters.Ground
