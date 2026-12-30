module
public import AbcConjecture.NumberFields.Vojta.Taylor.Statement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic
public import AbcConjecture.Preliminaries.WittJets.Carry
public import AbcConjecture.Preliminaries.WittJets.WeightFiltration

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.Types
open AbcNumberFields.SharpDiscriminant.Core (Model)

namespace TaylorExpansion

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (κ : Class Φ B s)

theorem tower_mul {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.tower 𝓜 (v * w) u = κ.tower 𝓜 v u * κ.tower 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [Class.tower] <;> ring

theorem gain_mul {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.gain 𝓜 l D (v * w) u = κ.gain 𝓜 l D v u * κ.gain 𝓜 l D w 1 := by
  simp [Class.gain]
  ring

theorem gain_add {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.gain 𝓜 l (D + D') v u = κ.gain 𝓜 l D v u * v κ.top ^ D' := by
  simp only [Class.gain, pow_add]
  ring

theorem tower_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R) (u : Bool → Rˣ)
    (i : Tower Φ s) : κ.tower 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.tower 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [Class.tower, ← map_zpow]

theorem gain_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.gain 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.gain 𝓜 l D v u) := by
  simp [Class.gain, ← map_inv, ← map_pow]

theorem tower_truncate {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ) {v v' : Φ → WittVector p R}
    (u : Bool → (WittVector p R)ˣ) (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g))
    (i : Tower Φ s) : WittVector.truncate n (κ.tower 𝓜 v u i) = WittVector.truncate n (κ.tower 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [Class.tower, h]

theorem gain_coeff_zero {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ) (v : Φ → WittVector p R)
    (u : Bool → (WittVector p R)ˣ) : (κ.gain 𝓜 l D v u).coeff 0 = (v (𝓜.ph κ.frame)).coeff 0 ^ l *
      (v κ.top).coeff 0 ^ D * ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [Class.gain, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ)

def levelWeight {ι : Type} {dep : ι → ℕ} (a : Mon dep) : ℤ :=
  Finsupp.weight (fun v : Var dep => (p : ℤ) ^ v.1.2) a

theorem levelWeight_add {ι : Type} {dep : ι → ℕ} (a b : Mon dep) :
    levelWeight p (a + b) = levelWeight p a + levelWeight p b := map_add _ _ _

theorem levelWeight_zero {ι : Type} {dep : ι → ℕ} : levelWeight p (0 : Mon dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem deg_mul_pow {ι : Type} (n : ℕ) (a : Mon fun _ : ι => n) :
    deg p 1 a * (p : ℝ) ^ n = p * (levelWeight p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg, levelWeight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul, Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, dv]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem deg_le_iff {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mon fun _ : ι => n) (k : ℝ) :
    deg p 1 a ≤ k ↔ (levelWeight p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := deg_mul_pow p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (levelWeight p a : ℝ) = deg p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem C_mem_dLe_zero {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) : (C c : O K dep) ∈ weightedDegreeLE p dep K 1 0 := by
  classical
  rw [mem_dLe]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def taylorSub (x : ℤ) : AddSubgroup (O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weightedDegreeLE p _ K 1 (N * deg p 1 J) ∧
    (x < levelWeight p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem C_C_mem {h : O K fun _ : Φ => n} (hh : h ∈ weightedDegreeLE p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ taylorSub p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJ
  · rw [coeff_C]
    split_ifs with ha
    · subst hJ ha
      refine ⟨by simpa [deg] using hh, fun h => ?_⟩
      rw [levelWeight_zero] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem map_C_mem {P : O (O K fun _ : Φ => n) fun _ : κ => n} (hP : ∀ J, P.coeff J ∈ weightedDegreeLE p _ K 1 (N * deg p 1 J)) :
    (MvPolynomial.map C P : O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ taylorSub p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [levelWeight_zero]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem C_X_mem (v : Var fun _ : ι => n) :
    (C (X v) : O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ taylorSub p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJ
  · subst hJ
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [deg] using C_mem_dLe_zero p (1 : K),
        fun h => absurd h (by subst ha; simp [levelWeight, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def taylorFil : WittJetsTheory.Fil (O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := taylorSub p n N
  one := by simpa using C_C_mem (ι := ι) (κ := κ) (N := N) (C_mem_dLe_zero p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hJ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := dLe_mul (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← deg_add, hJ] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, levelWeight_add] at h
      rcases lt_or_ge x (levelWeight p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem taylorFil_mono : Monotone (taylorFil (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem taylorFil_alg (c : K) :
    algebraMap K (O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈ (taylorFil p n N).F 0 := by
  have : algebraMap K (O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c = C (C (C c)) := rfl
  rw [this]
  exact C_C_mem (C_mem_dLe_zero p c) le_rfl

theorem pow_mem_zero {S : Type} [CommRing S] (Ψ : WittJetsTheory.Fil S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) : a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B)
  (κ : Class Φ B s) (n : ℕ)

def onePlus (ρ : Pt p Φ (O (O K fun _ : Φ => n) fun _ : Fin s => n)) :
    Pt p Φ (O (O (O K fun _ : Φ => n) fun _ : Tower Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def towerPoint : Pt p (Tower Φ s) (O (O (O K fun _ : Φ => n) fun _ : Tower Φ s => n) fun _ : Fin s => n) :=
  Pt.map C (uni p (fun _ : Tower Φ s => n) (O K fun _ : Φ => n))

def taylorUniv (l E : ℕ) (ρ : Pt p Φ (O (O K fun _ : Φ => n) fun _ : Fin s => n)) (R : O K fun _ : Tower Φ s => n) :
    O (O (O K fun _ : Φ => n) fun _ : Tower Φ s => n) fun _ : Fin s => n :=
  (κ.gain 𝓜 l E (onePlus p n ρ) 1).coeff 0 ^ p ^ (n - 1) * ev K _ (towerPoint p n * κ.tower 𝓜 (onePlus p n ρ) 1) R

variable {p} in
theorem tower_inFiltration {S : Type} [CommRing S] {Ψ : WittJetsTheory.Fil S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, WittJetsTheory.ComponentsInFiltration Ψ 0 m (w f)) (i : Tower Φ s) : WittJetsTheory.ComponentsInFiltration Ψ 0 m (κ.tower 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [Class.tower] using hw (𝓜.inv κ.top)
  · simpa [Class.tower] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [Class.tower] using (WittJetsTheory.ComponentsInFiltration.one : WittJetsTheory.ComponentsInFiltration Ψ 0 m (1 : WittVector p S))
  · simpa [Class.tower] using hw (𝓜.fr κ.frame i)
  · simpa [Class.tower] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem taylorUniv_mem (hn : 0 < n) (N : ℝ) (ρ : Pt p Φ (O (O K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightedDegreeLE p _ K 1 (N * deg p 1 J)) (l E k : ℕ)
    (R : O K fun _ : Tower Φ s => n) (hR : R ∈ weightedDegreeLE p _ K 1 k) :
    taylorUniv p 𝓜 κ n l E ρ R ∈ (taylorFil p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := taylorFil (K := K) (Φ := Φ) (ι := Tower Φ s) (κ := Fin s) p n N
  have hw : ∀ f, WittJetsTheory.ComponentsInFiltration Ψ 0 (n - 1) (onePlus p n ρ f) := fun f =>
    WittJetsTheory.ComponentsInFiltration.one.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact map_C_mem (hρ f j (by omega))
  have hZ : ∀ i, WittJetsTheory.ComponentsInFiltration Ψ 1 (n - 1) (towerPoint p n i) := fun i j hj => by
    rw [towerPoint, Pt.map, WittVector.map_coeff, WittTaylor.uni_coeff_mkVar (by omega : j < n), one_mul]
    exact C_X_mem _
  have hg : WittJetsTheory.ComponentsInFiltration Ψ 0 (n - 1) (κ.gain 𝓜 l E (onePlus p n ρ) 1) := by
    simp only [Class.gain, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).of_eq (by ring)
  have hbar : (κ.gain 𝓜 l E (onePlus p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    pow_mem_zero Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, WittJetsTheory.ComponentsInFiltration Ψ 1 (n - 1) (towerPoint p n i * κ.tower 𝓜 (onePlus p n ρ) 1 i) := fun i =>
    ((hZ i).mul (tower_inFiltration 𝓜 κ hw i)).of_eq (by ring)
  have hev : ev K _ (towerPoint p n * κ.tower 𝓜 (onePlus p n ρ) 1) R ∈ Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine WittJetsTheory.Fil.aeval_le Ψ taylorFil_mono taylorFil_alg (fun v => (p : ℤ) ^ v.1.2) _ _ R (fun v _ => ?_)
      fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (deg_le_iff p hn a k).1 (mem_dLe.1 hR a ha)
      change levelWeight p a ≤ _
      exact_mod_cast this
  unfold taylorUniv
  simpa only [zero_add] using Ψ.mul hbar hev
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : Model γ s Φ B) (κ : Class Φ B s)

def pullFirst (n : ℕ) : O K (fun _ : Option Φ => n) →ₐ[K] O K fun _ : Tower Φ s => n :=
  ev K _ fun o => uni p (fun _ : Tower Φ s => n) K (Sum.inl o)

variable {p} in
theorem ev_pullFirst {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Tower Φ s) S)
    (X : O K fun _ : Option Φ => n) : ev K _ z (pullFirst p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (pullFirst (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, pullFirst, ev_X]
    rw [WittTaylor.uni_coeff_mkVar (dep := fun _ : Tower Φ s => n) (l := Sum.inl v.1.1) v.2, ev_X]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
theorem pullFirst_mem {n : ℕ} (hn : 0 < n) {X : O K fun _ : Option Φ => n} {c : ℝ} (hX : X ∈ weightedDegreeLE p _ K 1 c) :
    pullFirst (s := s) p n X ∈ weightedDegreeLE p _ K 1 c := by
  have h : aeval (fun v : Var (fun _ : Option Φ => n) =>
      (uni p (fun _ : Tower Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (WittJetsTheory.filLe K fun v : Var (fun _ : Tower Φ s => n) => (p : ℤ) ^ v.1.2).F ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WittJetsTheory.Fil.aeval_le _ (WittJetsTheory.filLe_mono _) (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ a)
      (fun v : Var (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [WittTaylor.uni_coeff_mkVar v.2]
      exact WittJetsTheory.X_mem_filLe _ _
    · exact Int.le_floor.2 (by exact_mod_cast (deg_le_iff p hn a c).1 (mem_dLe.1 hX a ha))
  have e : pullFirst (s := s) p n X = aeval (fun v : Var (fun _ : Option Φ => n) =>
      (uni p (fun _ : Tower Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_dLe]
  intro b hb
  rw [deg_le_iff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem exists_cleared (clear : ClearRing) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : O (O K fun _ : Φ => n) fun _ : Tower Φ s => n)
    (hH : ∀ a, H.coeff a ∈ weightedDegreeLE p _ K 1 c ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < levelWeight p a → H.coeff a = 0)) :
    ∃ R' : O K (fun _ : Tower Φ s => n), R' ∈ weightedDegreeLE p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.tower 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have hc := fun (h : O K fun _ : Φ => n) (hh : h ∈ weightedDegreeLE p _ K 1 c) => clear p K Φ n c h hn hh
  choose Rc hRdeg hRev using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * pullFirst p n (Rc (H.coeff a) (hH a).1), sum_mem fun a ha => ?_, ?_⟩
  · have hk : deg p 1 a ≤ k := by
      rw [deg_le_iff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : O K fun _ : Tower Φ s => n) ∈ weightedDegreeLE p _ K 1 k := by
      rw [mem_dLe]
      intro b hb
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := pullFirst_mem (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (mem_dLe.2 fun b hb => le_of_eq (mem_dEq.1 (hRdeg (H.coeff a) (hH a).1) b hb))
    simpa using dLe_mul h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : Mon fun _ : Tower Φ s => n) (r : O K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.tower 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : Var (fun _ : Tower Φ s => n) =>
        (κ.tower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.tower 𝓜 v u (Sum.inl o)) = fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, ev_pullFirst, e, hRev _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

end TaylorExpansion
end AbcNumberFields.V.Taylor
