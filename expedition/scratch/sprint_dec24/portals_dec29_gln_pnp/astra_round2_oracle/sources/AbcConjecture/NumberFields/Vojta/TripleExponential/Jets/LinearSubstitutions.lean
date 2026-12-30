module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.TensorSection
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Forms AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.SharpDiscriminant.Rat (Jet wittEval)
open AbcNumberFields.SharpDiscriminant.Core (Eqn)
open Fintype (card)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
lemma lin_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : Var fun _ : ι => m + 1) :
    lin p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
lemma lin_C {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    lin p m J (C s : O S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _

lemma lin_lin {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : O S fun _ : ι => m + 1) :
    lin p m B (lin p m J P) = lin p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (lin p m B).comp (lin p m J) = lin p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, lin_X, lin_X, map_sum]
    simp only [map_mul, lin_C, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [lin_X]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h

omit [Fact p.Prime] in
lemma map_lin {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : O S fun _ : ι => m + 1) :
    (lin p m J P).map f = lin p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (lin p m J).toRingHom =
      (lin p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lin_C,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lin_X,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h

lemma map_ev {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : Pt p ι S) (Q : O K dep) :
    f (ev K dep z Q) = ev K dep (Pt.map (f : S →+* S') z) Q := by
  simp only [AbcFoundations.WittJets.WittPolynomials.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

lemma map_shift {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : Pt p ι S) (Q : Jet K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (Pt.map (f : S →+* S') x) Q := by
  have h := map_ev (MvPolynomial.mapAlgHom (σ := Var fun _ : ι => m + 1) f)
    (Pt.map (C : S →+* O S fun _ : ι => m + 1) x + uni p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : Pt.map ((MvPolynomial.mapAlgHom (σ := Var fun _ : ι => m + 1) f :
      O S (fun _ : ι => m + 1) →ₐ[K] O S' fun _ : ι => m + 1) :
      O S (fun _ : ι => m + 1) →+* O S' fun _ : ι => m + 1)
      (Pt.map (C : S →+* O S fun _ : ι => m + 1) x + uni p _ S) =
      Pt.map (C : S' →+* O S' fun _ : ι => m + 1) (Pt.map (f : S →+* S') x) + uni p _ S' := by
    funext l
    simp only [Pt.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, AbcFoundations.WittJets.WittPolynomials.uni, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]

omit [Fact p.Prime] in
lemma map_part {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : O S fun _ : ι => m + 1) : (part p m w P).map f = part p m w (P.map f) := by
  classical
  ext a
  simp only [part, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

omit [Fact p.Prime] in
lemma above_map {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : O S fun _ : ι => m + 1} (h : Above p m w P) : Above p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)

lemma shift_congr {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : Pt p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : Jet K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply AbcFoundations.WittJets.WittPolynomials.ev_congr
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [Pt.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]

omit [Fact p.Prime] in
lemma coeff_uni {ι S : Type} [CommRing S] (v : Var fun _ : ι => m + 1) :
    (AbcFoundations.WittJets.WittPolynomials.uni p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold AbcFoundations.WittJets.WittPolynomials.uni
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
lemma ev_uni_monomial {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : Mon fun _ : ι => m + 1) :
    ev K _ (uni p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [AbcFoundations.WittJets.WittPolynomials.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (coeff_uni (p := p) v)

lemma coeff_shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (Q : Jet K (m + 1) ι) (a : Mon fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := taylor (Pt.map (C : S →+* O S fun _ : ι => m + 1) x) (uni p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (Pt.map (C : S →+* O S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [AbcFoundations.WittJets.WittPolynomials.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, ev_uni_monomial, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [D_apply, h, map_zero]

lemma shift_support {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : Pt p ι S) (Q : Jet K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, tw p a l ≤ tw p b l := by
  intro a ha
  rw [mem_support_iff, coeff_shift] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := tw_D ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩

lemma coeff_eq_constantCoeff {ι K : Type} [Field K] (Q : Jet K (m + 1) ι)
    (a : Mon fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : Pt p ι K) Q = Q := by
    have h0 : Pt.map (C : K →+* O K fun _ : ι => m + 1) (0 : Pt p ι K) + uni p _ K =
        uni p _ K := by
      funext l
      simp [Pt.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [AbcFoundations.WittJets.WittPolynomials.ev]
    congr 2
    funext v
    exact coeff_uni v
  have h2 := coeff_shift (p := p) (m := m) (0 : Pt p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [AbcFoundations.WittJets.WittPolynomials.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl

omit [Fact p.Prime] in
lemma le_tw {ι : Type} [DecidableEq ι] (a : Mon fun _ : ι => m + 1)
    (v : Var fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ tw p a v.1.1 := by
  classical
  rw [tw, Finsupp.weight_apply, Finsupp.sum]
  by_cases hv : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) hv)
    simp
  · rw [Finsupp.notMem_support_iff.mp hv, zero_mul]
    exact Nat.zero_le _

lemma exists_initial {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (Q : Jet K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, Above p m w (shift p m x Q) ∧ part p m w (shift p m x Q) ≠ 0 := by
  classical
  have hne : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (tw p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := tw_D ha'
      have hle : tw p I ≤ tw p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have hge := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, tw p a' l = 0 := by
        intro l
        have h1 := hge l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra hv
      have h1 := le_tw (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero hv) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
      omega
    have hDC : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeff_eq_constantCoeff (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, coeff_zero]
    rw [coeff_shift, hDC] at h1
    simp only [AbcFoundations.WittJets.WittPolynomials.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hne)
  obtain ⟨a₀, ha₀, hmin⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : Var (fun _ : ι => m + 1) => levelWeight p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : Var (fun _ : ι => m + 1) => levelWeight p m v.1.2) a₀,
    fun a ha => hmin a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : O Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [coeff_zero] at h1
  rw [part, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1

omit [Fact p.Prime] in
lemma sum_tw_eq_weight {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : Mon dep)
    (U : Finset ι) :
    ∑ k ∈ U, tw p a k =
      Finsupp.weight (fun v : Var dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [tw, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

omit [Fact p.Prime] in
lemma weight_single_one {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

lemma weight_mul_le {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)

lemma weight_pow_le {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := weight_mul_le ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]

lemma weight_prod_le {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact weight_mul_le ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha

lemma lin_support_tw {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : O S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (lin p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, tw p a k ≤ ∑ l ∈ V, tw p b l := by
  classical
  set ωU : Var (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set ωV : Var (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : Var (fun _ : ι => m + 1), ∀ a ∈ (lin p m J (X v)).support,
      Finsupp.weight ωU a ≤ ωV v := by
    intro v a ha
    simp only [lin, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have hz0 := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst hz0
    rw [zero_add]
    erw [weight_single_one]
    simp only [ωU, ωV]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have hmon : ∀ (b : Mon fun _ : ι => m + 1) (c : S), ∀ a ∈ (lin p m J (monomial b c)).support,
      Finsupp.weight ωU a ≤ Finsupp.weight ωV b := by
    intro b c a ha
    simp only [lin, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (O S fun _ : κ => m + 1) c).support, Finsupp.weight ωU a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := weight_prod_le ωU b.support (fun v => (lin p m J (X v)) ^ b v) (fun v => b v * ωV v)
      (fun v _ => weight_pow_le ωU (hX v) (b v))
    have := weight_mul_le ωU h1 (by simpa [Finsupp.prod, lin] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [sum_tw_eq_weight, sum_tw_eq_weight]
  exact hmon b _ a hab

lemma deg_eq_tw {ι : Type} [Fintype ι] [DecidableEq ι] (I : Mon fun _ : ι => m + 1) :
    deg p (1 : ι → ℝ) I = ((∑ i, tw p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, tw p I i) = ∑ i ∈ Finset.univ, tw p I i from rfl, sum_tw_eq_weight]
  simp only [deg, dv, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

lemma isWeightedHomogeneous_aeval {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
lemma lin_part_weight {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : O S fun _ : ι => m + 1) :
    ∀ a ∈ (lin p m J (part p m w P)).support,
      Finsupp.weight (fun v => levelWeight p m v.1.2) a = w := by
  intro a ha
  have hom := isWeightedHomogeneous_aeval
    (w := fun v : Var (fun _ : ι => m + 1) => levelWeight p m v.1.2)
    (w' := fun v : Var (fun _ : κ => m + 1) => levelWeight p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : Var fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : Var (fun _ : κ => m + 1) => levelWeight p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : Var (fun _ : κ => m + 1) => levelWeight p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : Var fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)

def towerMap (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Var (fun _ : μ => m + 1) → Var (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩

lemma towerMap_injective (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (towerMap m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [towerMap, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2

omit [Fact p.Prime] in
lemma lin_rename {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : O S fun _ : μ => m + 1) :
    lin p m (fun i j => a (e.symm i) (e.symm j)) (rename (towerMap m e) P) =
      rename (towerMap m e) (lin p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [lin, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [towerMap]
  · exact (rename_X (R := S) (towerMap m e) (⟨(k, v.1.2), v.2⟩ : Var fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
lemma tw_mapDomain {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : Mon fun _ : μ => m + 1) (i : μ) :
    tw p (Finsupp.mapDomain (towerMap m e) I) (e i) = tw p I i := by
  unfold tw
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [towerMap]

lemma triangular_equiv (hT : Triangular) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : O S fun _ : μ => m + 1)
    (I : Mon fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => tw p I' (e.symm i)) ≤
      toLex (fun i => tw p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (lin p m a P).coeff I = (∏ i, a i i ^ tw p I i) * P.coeff I := by
  classical
  have htw : ∀ J : Mon fun _ : μ => m + 1,
      tw p (Finsupp.mapDomain (towerMap m e) J) = fun i => tw p J (e.symm i) := by
    intro J
    funext i
    simpa using tw_mapDomain (p := p) e J (e.symm i)
  have key := hT p m n S (rename (towerMap m e) P) (Finsupp.mapDomain (towerMap m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [lin_rename, coeff_rename_mapDomain _ (towerMap_injective m e),
      coeff_rename_mapDomain _ (towerMap_injective m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [tw_mapDomain]
  · intro I' hI'
    rw [support_rename_of_injective (towerMap_injective m e), Finset.mem_image] at hI'
    obtain ⟨J, hJ, rfl⟩ := hI'
    rw [htw, htw]
    exact hI J hJ
  · intro i j hij
    apply ha
    simpa using hij

lemma triangular_sum (hT : Triangular) {r' r : ℕ} {S : Type} [CommRing S]
    (P : O S fun _ : Fin r' ⊕ Fin r => m + 1) (I : Mon fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => tw p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => tw p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (lin p m a P).coeff I = (∏ i, a i i ^ tw p I i) * P.coeff I :=
  triangular_equiv hT finSumFinEquiv P I a hI ha


end Helpers

end AbcNumberFields.V.Four.TensorSection
