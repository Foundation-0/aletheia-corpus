module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.CharacterFactors
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def var (l : ι) (k : ℕ) (h : k < dep l) : Var dep := ⟨(l, k), h⟩

theorem tw_zero : tw p (0 : Mon dep) = 0 := funext fun _ => map_zero _

theorem tw_add (I J : Mon dep) : tw p (I + J) = tw p I + tw p J := funext fun _ => map_add _ _ _

theorem tw_smul (n : ℕ) (I : Mon dep) : tw p (n • I) = n • tw p I := funext fun _ => map_nsmul _ _ _

theorem tw_single (v : Var dep) (s : ℕ) : tw p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l
  rw [tw, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem tw_single_var (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    tw p (Finsupp.single (var l k h) s) = Pi.single l (s * p ^ k) :=
  tw_single _ _

theorem exists_tw_pos (hp : 0 < p) {I : Mon dep} (hI : I ≠ 0) : ∃ l, 1 ≤ tw p I l := by
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 hI
  have e : I - Finsupp.single v 1 + Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hv))
  refine ⟨v.1.1, ?_⟩
  rw [← e, tw_add, tw_single, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def Iso (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (O A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (tw p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, tw_zero]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, tw_add]
    exact SetLike.mul_mem_graded (hP _) (hQ _)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomial_mem_iso {J : Mon dep} {a : A} (ha : a ∈ Φ (tw p J)) : monomial J a ∈ Iso p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _

end iso

def powPiece (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem gradedMonoid_powPiece (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (powPiece w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [powPiece, powPiece, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s + t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (powPiece w₀ ν) := gradedMonoid_powPiece w₀ ν

omit [DecidableEq ι] in
theorem exists_of_mem_powPiece {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A} (hx : x ∈ powPiece w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  by_cases h : ∃ s : ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have : powPiece w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν ^ s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have : powPiece w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0

omit [DecidableEq ι] in
theorem coeff_linear_mul (v : Var dep) (P Q : O A dep) :
    (P * Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1) * constantCoeff Q + constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : O A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem coeff_linear_prod {β : Type} (v : Var dep) (s : Finset β) {f : β → O A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeff_linear_mul, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def chars : Submonoid (O A dep) where
  carrier := {T | IsWittGroupCharacter p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem mem_chars {T : O A dep} : T ∈ chars p dep A ↔ IsWittGroupCharacter p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : O A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_mem_coeffSpanOfDegree (T : O A dep) (I : Mon dep) : T.coeff I ∈ coeffSpanOfDegree p K T (tw p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem gradedMonoid_coeffSpanOfDegree (h : IsWittGroupCharacter p T) : SetLike.GradedMonoid (coeffSpanOfDegree p K T) where
  one_mem := by
    have := coeff_mem_coeffSpanOfDegree (p := p) K T 0
    rwa [tw_zero, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.mul_mem K hx hy

theorem coeff_linear_eq_pow (hp : (p : A) = 0) (h : IsWittGroupCharacter p T) (l : ι) (h0 : 0 < dep l) (k : ℕ) (hk : k < dep l) :
    T.coeff (Finsupp.single (var l k hk) 1) = T.coeff (Finsupp.single (var l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.coeff_pow hp l k 1 hk).symm

theorem coeff_linear_pow_dep (hp : (p : A) = 0) (h : IsWittGroupCharacter p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (var l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have := h.coeff_pow_top hp (var l k (by omega)) hk.symm one_ne_zero
  rw [coeff_linear_eq_pow hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this

end AbcFoundations.WittJets.WittPolynomials.CharacterFactors
