module
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Defs
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.ConeDuality

@[expose] public section

namespace SpectralPoints
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
lemma Res.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : Res S T) (h' : Res T R) : Res S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype X] in
lemma Res.sub {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : Res S T := by
  classical
  refine ⟨fun v x y => a v x * if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [hv]), zero_mul]

omit [Fintype X] in
lemma Res.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : Res S T :=
  Res.sub (fun _ _ => 1) g (by simpa using h)

lemma Res.refl (S : (V → X) → K) : Res S S := Res.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma Res.loc {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : Res S T :=
  Res.sub (fun v x => if v = o then a x else 1) g (by simpa using h)

def kr (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma Res.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : Res S T) (h' : Res S' T') : Res (kr S S') (kr T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1 * B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [kr, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

def attachIndex₂ (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma Res.res_local_sum_attachIndex (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    Res (fun z : V → Y => ∑ t, a (z o) t * G t z) (attachIndex₂ o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have : IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra hne
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul hne) v (mem_univ v)
    by_cases hv : v = o
    · subst hv; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ hv => by simp [hv]) (by simp)]
    simp [attachIndex₂]

lemma Res.restricts_of_local_sum (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : Res S (attachIndex₂ o G) := by
  rw [funext h]; exact Res.res_local_sum_attachIndex o a G

open Classical in
noncomputable def ind (p : Prop) : K := if p then 1 else 0
lemma ind_eq (p : Prop) [Decidable p] : (ind p : K) = if p then 1 else 0 := by
  unfold ind; congr
@[simp] lemma ind_true : (ind True : K) = 1 := by simp [ind]
@[simp] lemma ind_false : (ind False : K) = 0 := by simp [ind]
lemma ind_mul (p q : Prop) : (ind p * ind q : K) = ind (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma prod_ind (p : X → Prop) : (∏ i, ind (p i) : K) = ind (∀ i, p i) := by
  classical
  simp only [ind_eq, prod_boole]; congr 1; simp
@[simp] lemma sum_ind (a : X) (f : X → K) : ∑ i, ind (a = i) * f i = f a := by
  classical simp [ind_eq]
@[simp] lemma sum_ind' (a : X) (f : X → K) : ∑ i, ind (i = a) * f i = f a := by
  classical simp [ind_eq]

structure BundledTensor (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] BundledTensor.fin
abbrev tn (f : (V → X) → K) : BundledTensor K V := ⟨X, f⟩
instance : Mul (BundledTensor K V) := ⟨fun S T => tn (kr S.f T.f)⟩
instance : One (BundledTensor K V) := ⟨tn fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => Res (BundledTensor.f S) (BundledTensor.f T)

structure Gauge (ψ : BundledTensor K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (tn (F + G)) ≤ ψ (tn F) + ψ (tn G)
  zero : ∀ (X : Type) [Fintype X], ψ (tn (0 : (V → X) → K)) = 0

variable {ψ φ : BundledTensor K V → ℝ}

lemma Gauge.res (h : Gauge ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : Res S T) :
    ψ (tn S) ≤ ψ (tn T) := h.mono _ _ H
lemma Gauge.sub (h : Gauge ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (tn S) ≤ ψ (tn T) := h.res (Res.sub' g H)

lemma Gauge.sum (h : Gauge ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (tn (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (tn (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]

lemma Gauge.sum_le (h : Gauge ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (tn (F i)) ≤ b) :
    ψ (tn G) ≤ Fintype.card ι * b := by
  have : G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.sum _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma Gauge.nonneg (h : Gauge ψ) (T) : 0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (Res.loc default (fun _ => 0) (fun _ x => x) fun x => by simp)

open Classical in
lemma delta_res (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    Res (fun x => if x = y then F y else 0) T := by
  refine Res.sub (fun v s => (if v = default then F y * (T t)⁻¹ else 1) * if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]

lemma Gauge.bd (h : Gauge ψ) (T : BundledTensor K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  refine h.sum_le (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert delta_res T.f y (1 : BundledTensor K V).f (fun _ => ()) one_ne_zero

lemma gauge_cone : Cone (fun T : BundledTensor K V => (Fintype.card (V → T.X) : ℝ)) {ψ | Gauge ψ} where
  closed := by
    have : {ψ : BundledTensor K V → ℝ | Gauge ψ} = (⋂ (S) (T) (_ : S ≼ T), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S : BundledTensor K V) (G), {ψ | ψ (tn (S.f + G)) ≤ ψ S + ψ (tn G)}) ∩
        ⋂ (S : BundledTensor K V), {ψ | ψ (tn (0 : (V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (tn F) G, fun X _ => h.2 (tn (0 : (V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((Res.refl _).mul h),
    fun X _ F G => by
      have : kr S.f (F + G) = kr S.f F + kr S.f G := funext fun z => by simp [kr, mul_add]
      show f (tn (kr S.f (F + G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have : kr S.f (0 : (V → X) → K) = 0 := funext fun z => by simp [kr]
      show f (tn (kr S.f (0 : (V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have : ∀ S T U, f (S * (T * U)) ≤ f (T * (S * U)) := fun S T U =>
      hf.mono _ _ (Res.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (Res.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (Res.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  bd f hf U := ⟨hf.nonneg U, hf.bd U⟩

structure Sp (φ : BundledTensor K V → ℝ) : Prop extends Gauge φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem Gauge.sp (h : Gauge ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × BundledTensor K V × ℝ × BundledTensor K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, Sp φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨g, hg, g1, gm⟩ := (gauge_cone.cut R).mult (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, gm⟩, fun r hr => by simpa [gm, g1] using hg.2 r hr 1⟩

lemma Sp.mul' (h : Sp φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (tn (kr S T)) = φ (tn S) * φ (tn T) := h.mul (tn S) (tn T)

lemma Sp.one_le (h : Sp φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (tn T) := by
  rw [← h.one]
  exact h.mono _ _ (Res.loc default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)

lemma Sp.loc_le (h : Sp φ) (o : V) (a : X → K) : φ (tn fun z : V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (Res.loc o a (fun _ _ => ()) fun x => (mul_one _).symm)

def pw (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma Sp.pow (h : Sp φ) (T : (V → X) → K) (n : ℕ) : φ (tn (pw n T)) = φ (tn T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.loc_le default fun _ => 1) (h.one_le _ default (by simp [pw]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (Res.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (Res.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [pw, kr, Fin.prod_univ_succ, Fin.tail]

end SpectralPoints
