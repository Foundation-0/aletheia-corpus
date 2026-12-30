import PCurvature.Frobenius.Defs
import PCurvature.Frobenius.FramedSystems

namespace PCurvatureTheory.AtSplitPrimes
open Polynomial Filter
variable {Q Q' : ∀ (p : ℕ) [Fact p.Prime], Prop}

theorem of_eventually {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, Q p) : AtSplitPrimes fun p _ => Q p :=
  (eventually_atTop.1 h).imp fun _ h => ⟨1, one_ne_zero, fun p _ l _ => h p l⟩

theorem mono (h : AtSplitPrimes Q) (k : ∀ (p : ℕ) [Fact p.Prime], Q p → Q' p) : AtSplitPrimes Q' :=
  let ⟨p₀, P, ne, h⟩ := h; ⟨p₀, P, ne, fun p _ l s => k p (h p l s)⟩

theorem all {Γ : Type} [Finite Γ] {Q : Γ → ∀ (p : ℕ) [Fact p.Prime], Prop} (h : ∀ σ, AtSplitPrimes (Q σ)) :
    AtSplitPrimes fun p _ => ∀ σ, Q σ p := by
  have := Fintype.ofFinite Γ
  choose p₀ P ne h using h
  obtain ⟨p₁, l⟩ := Finite.exists_le p₀
  have ne : ∏ σ, P σ ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => ne σ
  exact ⟨p₁, _, ne, fun p _ k s σ => h σ p ((l σ).trans k)
    (s.of_dvd (Polynomial.map_ne_zero ne) (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem P (Finset.mem_univ σ))))⟩

theorem and (h : AtSplitPrimes Q) (h' : AtSplitPrimes Q') : AtSplitPrimes fun p _ => Q p ∧ Q' p :=
  (all (Q := fun b : Bool => cond b Q Q') (Bool.rec h' h)).mono fun _ _ h => ⟨h true, h false⟩

end PCurvatureTheory.AtSplitPrimes

namespace PCurvatureTheory.Frob
variable {R R' R'' ι κ : Type} [CommRing R] [CommRing R'] [CommRing R''] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b : ℕ}

theorem sys_map_map (T : Sys R ι) (f : R →+* R') (g : R' →+* R'') : (T.map f).map g = T.map (g.comp f) := by
  simp [Sys.map, Polynomial.map_map, Function.comp_def]

theorem Framed.map_map (T : Framed R ι κ m b) (f : R →+* R') (g : R' →+* R'') : (T.map f).map g = T.map (g.comp f) := by
  simp only [Framed.map, sys_map_map]; rfl

end PCurvatureTheory.Frob
