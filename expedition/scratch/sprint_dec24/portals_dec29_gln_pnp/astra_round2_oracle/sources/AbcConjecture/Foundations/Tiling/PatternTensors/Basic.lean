module

public import AbcConjecture.Foundations.Tiling.WeightedTensorLaws

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PatternTensors
open Flat (V1)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : WeightedPlacedTensor} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def IsPatternTensor (a : WeightedPlacedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def KnowsAt (a : WeightedPlacedTensor) (φ : S → ∀ v, a.X v) (p : E2) {M : Type} (lab : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → lab s = lab s'

theorem IsPatternTensor.exists_eq (h : IsPatternTensor a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra hne
  push Not at hne
  exact hx (by rw [h x]; exact sum_eq_zero fun s _ => ite_eq_right (hne s))

theorem isPatternTensor_of_injective (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : IsPatternTensor a μ φ := fun x => by
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [sum_eq_single s (fun s' _ hne => ite_eq_right fun h => hne (hφ h).symm) (by simp), ite_eq_left rfl, h1]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨s, h⟩]
    exact not_not.1 fun h => hx (h0 x h)

theorem IsPatternTensor.up (h : IsPatternTensor a μ φ) (c : ℝ) : IsPatternTensor (a.up c) μ φ := h

theorem IsPatternTensor.reindex {S' : Type} [Fintype S'] (h : IsPatternTensor a μ φ) (e : S' ≃ S) : IsPatternTensor a (μ ∘ e) (φ ∘ e) := fun x => by
  classical
  rw [h x, ← e.sum_comp]
  rfl

theorem IsPatternTensor.restrict {S' : Type} [Fintype S'] (h : IsPatternTensor a μ φ) {f : S' → S} (hf : Function.Injective f)
    (h0 : ∀ s ∉ Set.range f, μ s = 0) : IsPatternTensor a (μ ∘ f) (φ ∘ f) := fun x =>
  (h x).trans (Fintype.sum_of_injective f hf _ _ (fun s hs => by rw [h0 s hs, ite_self]) fun _ => rfl).symm

theorem IsPatternTensor.ex_eq_zero [IsEmpty S] (h : IsPatternTensor a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 := by
  have : a.T = 0 := funext fun x => by rw [h x]; simp
  simp [WeightedPlacedTensor.ex, this]

theorem tot_up (a : WeightedPlacedTensor) (c : ℝ) (x) : (a.up c).tot x = a.tot x + c :=
  (add_assoc _ _ _).symm

open Classical in
def patternSites (a b : WeightedPlacedTensor) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : Sites ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset E2)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun hv => by rw [h v (Subtype.ext hv)]
    · exact forall_congr' fun v => forall_congr' fun hv => by rw [h' v (Subtype.ext hv)]

theorem patternSites_ne_zero (hk : ∀ v, KnowsAt b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (patternSites a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have hz := h ((patternSites a b φ ψ).p v)
  simp only [patternSites, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  obtain ⟨s', h1, h2⟩ := hz
  exact (h1 v rfl).trans (hk v s' s fun u hu => (h2 u hu).symm)

open Classical in
theorem prod_patternSites (hk : ∀ v, KnowsAt b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (patternSites a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hx
  · exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun v _ => congrFun hx v, fun _ _ => rfl⟩
  · by_contra hne
    exact hx (patternSites_ne_zero hk fun z => prod_ne_zero_iff.1 hne z (mem_univ z))

theorem IsPatternTensor.img (ha : IsPatternTensor a μ φ) (hb : IsPatternTensor b μ ψ) (hk : ∀ v, KnowsAt b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.tot (φ s) ≤ b.tot (ψ s)) : a.Img b := by
  classical
  refine WeightedPlacedTensor.Step.img ⟨patternSites a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp only [hb _, mul_sum]
    rw [ha x, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hne => by rw [ite_eq_right hne, mul_zero]) (by simp), prod_patternSites hk,
      ite_eq_left rfl, ite_mul, one_mul, zero_mul]
    congr
  · obtain ⟨s, rfl⟩ := hb.exists_eq hx'
    rw [patternSites_ne_zero hk hA]
    exact hw s

theorem IsPatternTensor.ex_le (ha : IsPatternTensor a μ φ) (hb : IsPatternTensor b μ ψ) (hk : ∀ v, KnowsAt b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.tot (φ s) ≤ b.tot (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← WeightedPlacedTensor.ex_up]
  exact (ha.img (hb.up c) hk fun s => (hw s).trans_eq (tot_up b c _).symm).ex_le F hG

def mulPattern {S' : Type} (a b : WeightedPlacedTensor) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') : ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem IsPatternTensor.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : IsPatternTensor a μ φ)
    (hb : IsPatternTensor b ν ψ) : IsPatternTensor (a.mul b) (fun s => μ s.1 * ν s.2) (mulPattern a b φ ψ) := fun x => by
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  by_cases h : x = mulPattern a b φ ψ (s, s')
  · subst h
    exact (congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (not_not.1 fun h => h1 (ite_eq_right h)) v, congrFun (not_not.1 fun h => h2 (ite_eq_right h)) v]

theorem isPatternTensor_unit {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M] (y : V → E2) :
    IsPatternTensor (WeightedPlacedTensor.unit M y) (fun _ : M => 1) fun m _ => m := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine isPatternTensor_of_injective (fun _ _ h => congrFun h v₀) (fun _ => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  refine ⟨x v₀, funext fun v => ?_⟩
  by_contra hne
  exact hx (ite_eq_right fun h => hne (h v v₀))

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : WeightedPlacedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (lab : S → M) (q : Q → E2) : WeightedPlacedTensor where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  finX := Sum.rec a.finX fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => lab s)
    if x = Sum.rec (φ s) (fun _ => lab s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  w0 := a.w0

def extensionPattern (a : WeightedPlacedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (lab : S → M) (q : Q → E2) (s : S) :
    ∀ v, (ext a μ φ lab q).X v := Sum.rec (φ s) fun _ => lab s

theorem isPatternTensor_ext (lab : S → M) (q : Q → E2) : IsPatternTensor (ext a μ φ lab q) μ (extensionPattern a μ φ lab q) := fun _ => rfl

theorem tot_ext (lab : S → M) (q : Q → E2) (s : S) :
    (ext a μ φ lab q).tot (extensionPattern a μ φ lab q s) = a.tot (φ s) :=
  congrArg (· + a.w0) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

theorem KnowsAt.ext {p : E2} {N : Type} {l : S → N} (h : KnowsAt a φ p l) (lab : S → M) (q : Q → E2) :
    KnowsAt (ext a μ φ lab q) (extensionPattern a μ φ lab q) p l :=
  fun s s' hs => h s s' fun v hv => hs (.inl v) hv

theorem knowsAt_ext (lab : S → M) (q : Q → E2) (p : Q) :
    KnowsAt (ext a μ φ lab q) (extensionPattern a μ φ lab q) (q p) lab :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem knowsAt_leg (v : a.V) : KnowsAt a φ (a.y v) fun s => φ s v := fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem KnowsAt.mono {p : E2} {N N' : Type} {l : S → N} {l' : S → N'} (h : KnowsAt a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : KnowsAt a φ p l' := fun s s' hs => hl s s' (h s s' hs)

def toldPattern (a : WeightedPlacedTensor) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → E2) (s : S) :
    ∀ v, (a.addLabelLegs v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem IsPatternTensor.isPatternTensor_addLabelLegs (h : IsPatternTensor a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → E2) :
    IsPatternTensor (a.addLabelLegs v₀ c q) μ (toldPattern a φ v₀ c q) := fun x => by
  classical
  simp only [WeightedPlacedTensor.addLabelLegs]
  split_ifs with hx
  · refine (h _).trans <| sum_congr rfl fun s _ => if_congr ⟨fun h => funext ?_, fun h => ?_⟩ rfl rfl
    · rintro (v | p)
      exacts [congrFun h v, (hx p).trans (congrArg c (congrFun h v₀))]
    · subst h
      rfl
  · exact (sum_eq_zero fun s _ => ite_eq_right fun h => hx (by subst h; exact fun _ => rfl)).symm

omit [Fintype S] in
theorem tot_labelExtension_pattern (v₀ : a.V) (c : a.X v₀ → M) (q : Q → E2) (s : S) :
    (a.addLabelLegs v₀ c q).tot (toldPattern a φ v₀ c q s) = a.tot (φ s) :=
  congrArg (· + a.w0) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

end AbcFoundations.Tiling.PatternTensors
