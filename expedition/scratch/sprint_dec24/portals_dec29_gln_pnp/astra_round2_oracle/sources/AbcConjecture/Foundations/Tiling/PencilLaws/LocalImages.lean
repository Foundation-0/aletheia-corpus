module

public import AbcConjecture.Foundations.Tiling.PencilLaws.LocalKernels

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.End
variable {A B : Type}

def Loc (e e' : End A) : Prop :=
  ∃ K ∈ localKernelSubmonoid e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.tot x ≤ e'.tot x'

def HasNoNewPlace (e : End A) (e' : End B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem step_iff {e e' : End A} : e.Step e' ↔ e.HasNoNewPlace e' ∧ e.Loc e' :=
  and_congr_right fun _ => sites_iff e.T e'.T fun x x' => e.tot x ≤ e'.tot x'

theorem Loc.img {e e' : End A} (h : e.Loc e') (h' : e.HasNoNewPlace e') : e.Img e' :=
  Relation.ReflTransGen.single (step_iff.2 ⟨h', h⟩)

theorem Loc.of_pull {e e' : End A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l') (f : (∀ l, e.X l) → ℚ)
    (hf : (fun x _ => f x) ∈ localKernelSubmonoid e.X e'.X e.d e'.d) (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.tot x ≤ e'.tot (ψ x)) : e.Loc e' := by
  refine ⟨fun x x' => f x * chi (x' = ψ x), mul_mem_localKernelSubmonoid hf (indicator_mem_localKernelSubmonoid e'.d (fun l x x' => x' l = ψ x l)
    (fun l _ _ _ _ h h' => by simp only [hψ l _ _ h, h' l rfl]) fun _ _ => funext_iff), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · simp only [hT, mul_assoc, ← mul_sum, sum_chi_mul]
  · obtain ⟨hf0, hx⟩ := mul_ne_zero_iff.1 h'
    obtain rfl : x' = ψ x := chi_ne_zero.1 hx
    exact hw ω x (hT ω x ▸ mul_ne_zero hf0 h)

theorem Loc.of_basis {e e' : End A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ) (hT' : ∀ ω x', e'.T ω x' = ∑ p, chi (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ localKernelSubmonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.tot x ≤ e'.tot (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h h' => ?_⟩
  · simp only [hT, hT', mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (K x _), sum_chi_mul]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h)
    obtain rfl := chi_ne_zero.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) h'

theorem Loc.refl (e : End A) : e.Loc e :=
  Loc.of_pull id (fun l _ _ h => h l rfl) (fun _ => 1) (const_mem_localKernelSubmonoid 1) (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem HasNoNewPlace.refl (e : End A) : e.HasNoNewPlace e := fun l => Or.inr ⟨l, rfl⟩

theorem Step.refl (e : End A) : e.Step e := step_iff.2 ⟨HasNoNewPlace.refl e, Loc.refl e⟩

def lin (e : End A) [Fintype A] (q : B → A → ℚ) : End B := { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.lin [Fintype A] {e e' : End A} (h : e.Loc e') (q : B → A → ℚ) : (e.lin q).Loc (e'.lin q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β x => ?_, fun β x x' h h' => ?_⟩
  · change ∀ l, e.X l at x
    change ∑ α, q β α * e.T α x = ∑ x' : ∀ l, e'.X l, K x x' * ∑ α, q β α * e'.T α x'
    simp only [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hw α x x' (right_ne_zero_of_mul hα) h'

theorem Loc.comap {e e' : End A} (h : e.Loc e') (f : B → A) : (e.comap f).Loc (e'.comap f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun β => hT (f β), fun β => hw (f β)⟩

theorem tot_up (e : End A) (c : ℝ) (x) : (e.up c).tot x = e.tot x + c := (add_assoc _ _ _).symm

theorem Loc.up {e e' : End A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h h' => (tot_up e c x).trans_le
    ((add_le_add (hw ω x x' h h') hc).trans_eq (tot_up e' c' x').symm)⟩

theorem Loc.flip {e e' : End A} (h : e.Loc e') : e.flip.Loc e'.flip :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, comp_mem_localKernelSubmonoid hK refl2 id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem tot_scale (e : End A) (t : ℝ) (x : ∀ l, e.X l) : (e.scale t).tot x = t * e.tot x := by
  rw [show e.tot x = ∑ l, e.wt l (x l) + e.w0 from rfl, mul_add, mul_sum]
  rfl

theorem Loc.scale {e e' : End A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) : (e.scale t).Loc (e'.scale t) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, comp_mem_localKernelSubmonoid hK (t • ·) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, fun ω x x' h h' =>
    (tot_scale e t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h h') ht).trans_eq (tot_scale e' t x').symm)⟩

theorem tot_mul (e : End A) (f : End B) (x) :
    (e.mul f).tot x = e.tot (fun l => x (.inl l)) + f.tot fun l => x (.inr l) := by
  refine (congrArg (· + (e.w0 + f.w0)) (Fintype.sum_sum_type fun l => (e.mul f).wt l (x l))).trans ?_
  exact add_add_add_comm ..

theorem sum_sum_pi {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)} {_ : Fintype (∀ l, X (.inl l))}
    {_ : Fintype (∀ l, X (.inr l))} (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : End A} {f f' : End B} (h : e.Loc e') (h' : f.Loc f') : (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l)) fun l => x' (.inr l),
    mul_mem_localKernelSubmonoid (comp_mem_localKernelSubmonoid hK id _ _ (fun l _ _ h => h (.inl l) rfl) fun l _ _ h => h (.inl l) rfl)
      (comp_mem_localKernelSubmonoid hK' id _ _ (fun l _ _ h => h (.inr l) rfl) fun l _ _ h => h (.inr l) rfl), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · exact (congrArg₂ (· * ·) (hT _ _) (hT' _ _)).trans ((sum_sum_pi (X := (e'.mul f').X) _ _).symm.trans
      (sum_congr rfl fun _ _ => mul_mul_mul_comm ..))
  · rw [tot_mul, tot_mul]
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul h'))
      (hw' _ _ _ (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))

theorem tot_pi {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, End (A p)) (x) :
    (pi e).tot x = ∑ p, (e p).tot fun l => x ⟨p, l⟩ := by
  refine (congrArg (· + ∑ p, (e p).w0) (Fintype.sum_sigma fun l => (pi e).wt l (x l))).trans ?_
  exact sum_add_distrib.symm

theorem HasNoNewPlace.mul {A' B' : Type} {e : End A} {e' : End A'} {f : End B} {f' : End B'} (h : e.HasNoNewPlace e') (h' : f.HasNoNewPlace f') :
    (e.mul f).HasNoNewPlace (e'.mul f') := by
  rintro (l | l)
  · exact (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  · exact (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem refl2_zero : refl2 0 = 0 := by
  ext i
  fin_cases i <;> simp [refl2]

theorem refl2_refl2 (p : E2) : refl2 (refl2 p) = p := by
  ext i
  fin_cases i <;> simp [refl2]

theorem flip_flip (e : End A) : e.flip.flip = e := by
  simp only [flip, refl2_refl2]

theorem Img.lift {e e' : End A} (h : e.Img e') (Φ : End A → End B)
    (hΦ : ∀ e e', e.HasNoNewPlace e' → e.Loc e' → (Φ e).HasNoNewPlace (Φ e') ∧ (Φ e).Loc (Φ e')) : (Φ e).Img (Φ e') :=
  Relation.ReflTransGen.lift Φ (fun _ _ h => step_iff.2 (hΦ _ _ (step_iff.1 h).1 (step_iff.1 h).2)) _ _ h

end AbcFoundations.Tiling.End
