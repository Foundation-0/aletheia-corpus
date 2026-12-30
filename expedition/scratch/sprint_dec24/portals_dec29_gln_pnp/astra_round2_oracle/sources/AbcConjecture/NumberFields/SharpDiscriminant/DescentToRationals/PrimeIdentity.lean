module
public import AbcConjecture.NumberFields.SharpDiscriminant.DescentToRationals.Statements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc
open Polynomial AbcFoundations AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Core

theorem evalAtParams_comp_rename {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (x : ι' → S) (e : ι → ι') :
    (evB c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) e)).toRingHom = evB c (x ∘ e) := by
  refine RingHom.ext fun P => ?_
  show MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ P) = MvPolynomial.eval₂ _ _ P
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_map]
  rfl

theorem coeff_zero_ne_zero_of_isUnit {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {w : WittVector p S} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem isUnit_coeff_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {w : WittVector p S} (hw : IsUnit w) :
    IsUnit (w.coeff 0) :=
  hw.map (WittVector.constantCoeff (p := p) (R := S))

theorem evalAtParams_X_inr {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (v : ι) :
    evB c x (MvPolynomial.X (Sum.inr v)) = x v := by
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂_X]
  rfl

theorem primeClsOf : PrimeClsOf := by
  intro hSplitPointIdentity hWittRoots δ n
  obtain ⟨cA, hcA⟩ := hSplitPointIdentity δ n
  refine ⟨cA, ?_⟩
  intro γ σ ν η ζ φ _ _ 𝒜 κ₀ k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW hmz hcert hholds hR1 hR2 hform hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (JetTheory.Kb p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (old (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ old
  have hcomp : (evB c x).comp up = evB c x' := evalAtParams_comp_rename c x old
  have hpoly : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (evB c x) t = evP c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have hCW : (universalClass 𝒜 δ f).W = 𝒜.W.map up := rfl
  have hCmz : ∀ i, (universalClass 𝒜 δ f).mz i = (𝒜.mz (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hCth : ∀ i, (universalClass 𝒜 δ f).th i = (𝒜.th (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hCzz : ∀ i, (universalClass 𝒜 δ f).zz i = (𝒜.zz (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hCy : ∀ j, (universalClass 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have hCbe : (universalClass 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hDx : evB c x (universalClass 𝒜 δ f).D = evB c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have hβx : evB c x (universalClass 𝒜 δ f).β = x (slot f (.inr (.inr 1))) := evalAtParams_X_inr c x _
  have hunit : IsUnit (evB c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨hDu, hvpu, hWsep, hmzsep⟩ := (hcert (WittVector p Ω) (evB c x)).1 hunit
  have hDu' : IsUnit (evB c x' 𝒜.D) := hDx ▸ hDu
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := hWittRoots p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have hWmon : ((universalClass 𝒜 δ f).W.map (evB c x)).Monic := by
    rw [hCW]
    exact (𝒜.monic.1.map up).map _
  have hmzmon : ∀ i, (((universalClass 𝒜 δ f).mz i).map (evB c x)).Monic := by
    intro i
    rw [hCmz]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, hΘi⟩ := roots _ hWmon hWsep
  choose ρ hρ hρi using fun i => roots _ (hmzmon i) (hmzsep i)
  have hdegW : ((universalClass 𝒜 δ f).W.map (evB c x)).natDegree = 𝒜.W.natDegree := by
    rw [hCW, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have hdegmz : ∀ i, (((universalClass 𝒜 δ f).mz i).map (evB c x)).natDegree = (𝒜.mz (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [hCmz, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((universalClass 𝒜 δ f).W.map (evB c x)).natDegree) := ⟨⟨0, by rw [hdegW]; exact hW⟩⟩
  have hΘroot : ∀ a, evP c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((universalClass 𝒜 δ f).W.map (evB c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, hCW, hpoly] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((universalClass 𝒜 δ f).th i).eval₂ (evB c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((universalClass 𝒜 δ f).mz i).map (evB c x)).eval (((universalClass 𝒜 δ f).th i).eval₂ (evB c x) (Θ a)) = 0 := by
      rw [eval_map, hCmz, hCth, hpoly, hpoly]
      exact (hholds (WittVector p Ω) x' (Θ a) hDu' (hΘroot a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (universalClass 𝒜 δ f).Spl (evB c x) (Fin ((universalClass 𝒜 δ f).W.map (evB c x)).natDegree)
      (fun i => Fin (((universalClass 𝒜 δ f).mz i).map (evB c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨hΘi, hρi⟩, spl := ⟨hΘ, hρ⟩, th := hs }
  obtain ⟨T, r', hfits, hok, hr', hrange⟩ := ((hcert (WittVector p Ω) (evB c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, hTvp, hTβ, hTz, hTa⟩ := hfits
  have hrr : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have hforms : T.forms ⊆ Set.range r := by
    rw [← hrr, hrange]
  have hvp0 : T.vp.coeff 0 ≠ 0 := by
    rw [hTvp]
    exact coeff_zero_ne_zero_of_isUnit hvpu
  have hcard : ∀ i, Fintype.card (Fin (((universalClass 𝒜 δ f).mz i).map (evB c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, hdegmz]
    exact hmz i
  have hmain : ∀ a, ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (JetTheory.Kb p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine hform Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (isUnit_coeff_zero hDu') (fun j _ => by rw [hΘroot a]) ?_ ?_ ?_
    · intro j
      have h := (hTa a).2.2 j
      rw [hDx, hCy, hpoly] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : evB c x' 𝒜.D * T.z i (T.s i a) =
          evP c x' (evP c x' (Θ a) (𝒜.th (f.getD 𝒜.inf) i)) (𝒜.zz (f.getD 𝒜.inf) i) := by
        have h := (hTz i (T.s i a)).2.2
        rw [hDx] at h
        rw [h, hTs]
        show ((universalClass 𝒜 δ f).zz i).eval₂ (evB c x) (ρ i (s i a)) = _
        rw [← hs i a, hCzz, hCth, hpoly, hpoly]
      exact fun j _ => by rw [e]
    · have h := (hTa a).2.1
      rw [hDx, hCbe, hpoly] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hcA p (JetTheory.Kb p) Ω κ₀ k η ζ _ (Fin M) _ T r
    (ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀) R hn hcard hok hvp0 hforms hR1 hR2 hmain
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, hTβ, hβx]
  rfl

end AbcNumberFields.SharpDiscriminant.Loc
