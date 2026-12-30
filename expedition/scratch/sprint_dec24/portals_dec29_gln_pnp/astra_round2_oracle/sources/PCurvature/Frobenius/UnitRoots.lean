import PCurvature.Frobenius.Antecedent
import PCurvature.Frobenius.CrystalLimit.Main
import PCurvature.Frobenius.PoleBounds.Main
import PCurvature.Frobenius.Primes.Main
import PCurvature.Frobenius.RemovablePoles.Main
import PCurvature.Frobenius.NearlyHorizontalMaps.Main
import PCurvature.Frobenius.SplitPrimes
import PCurvature.Frobenius.Semistability.Main

namespace PCurvatureTheory.Frob
open Polynomial Filter PadicInt
variable {F O ι : Type} [Field F] [NumberField F] [CommRing O] [Fintype ι] [DecidableEq ι] {p : ℕ}

theorem Wide.mono {T : Sys O ι} {E E' : ℕ} (h : Wide p T E) (l : E' ≤ E) (pos : 0 < E') (hp : 0 < p) : Wide p T E' :=
  h.imp fun _ h n i j => (h n i j).trans (mul_dvd_mul_right (pow_dvd_pow _ (by gcongr)) _)

namespace Model
variable {V : (F ≃ₐ[ℚ] F) → Sys F ι} (𝓜 : Model V) (hV : Conjugates V)

theorem matched (hO : Adic O p) {f : away F 𝓜.M →+* O} {φ} (hf : IsFrob p f φ) (σ τ) :
    Matched p ((𝓜.T σ).map f) ((𝓜.T τ).map (f.comp (conj φ))) := by
  refine ⟨?_, fun a => by simpa [Framed.map, 𝓜.pt_eq σ τ] using hf _⟩
  obtain ⟨k, _, _, ⟨π⟩⟩ := hO.exists_residue
  have := Fact.mk hO.prime
  have e : π.comp (f.comp (conj φ)) = (frobenius k p).comp (π.comp f) := RingHom.ext fun x => by
    simpa [sub_eq_zero, frobenius_def] using (hO.map_eq_zero π).2 (hf x)
  rw [← hO.poly_map_eq_zero π, Polynomial.map_sub, Polynomial.map_pow, ← map_frobenius_expand]
  simp [Framed.map, Sys.map, Polynomial.map_expand, Polynomial.map_map, e, 𝓜.q_eq σ τ]

include hV

theorem towers : ∃ E > 0, ∀ᶠ p in atTop, ∀ (O k : Type) [CommRing O] [Field k] [CharP k p], Adic O p →
    ∀ (f : away F 𝓜.M →+* O) (π : O →+* k) φ σ, IsFrob p f φ → Wide p ((𝓜.T (φ * σ)).toSys.map f) E →
      Tower p π ((𝓜.T (φ * σ)).map f) ((𝓜.T σ).map (f.comp (conj φ))) := by
  obtain ⟨D, rough⟩ := exists_rough hV 𝓜
  obtain ⟨E, pos, D', approx⟩ := exists_approx ι (Fin 𝓜.n) 𝓜.m 𝓜.b D
  obtain ⟨E', pos', tower⟩ := exists_tower ι (Fin 𝓜.n) 𝓜.m 𝓜.b D'
  refine ⟨E + E', by omega, ?_⟩
  filter_upwards [rough, eventually_gt_atTop (E + E')] with p rough l O k _ _ _ hO f π φ σ hf wide
  have m := 𝓜.matched hO hf (φ * σ) σ
  exact tower p (by omega) O hO _ _ m (wide.mono (by omega) pos' hO.prime.pos)
    (approx p (by omega) O hO _ _ m (wide.mono (by omega) pos hO.prime.pos) (rough O hO f φ hf σ)) k π

variable [IsGalois ℚ F] (flat : (V 1).Flat)
include flat

theorem invertible (σ) : ∀ᶠ p in atTop, ∀ (k : Type) [Field k] [CharP k p] (f : away F 𝓜.M →+* k) G,
    Cartier p ((𝓜.T σ).map f) ((𝓜.T σ).map f) G → G.det ≠ 0 := by
  obtain ⟨E, pos, tower⟩ := 𝓜.towers hV
  rw [← 𝓜.map_T] at flat
  have irr := 𝓜.map_T σ ▸ hV.irred σ
  have : Algebra.IsAlgebraic ℤ (away F 𝓜.M) := ⟨fun _ =>
    (isAlgebraic_algebraMap_iff (A := F) Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (.of_finite _ _))⟩
  obtain ⟨D, h⟩ := eventually_det_ne_zero (𝓜.T σ) <| (frequently_isFrob 𝓜.M_pos σ⁻¹).mp <| by
    filter_upwards [tower, eventually_wide flat 𝓜.M_pos pos, eventually_invertible flat irr] with p tower wide inv ⟨O, _, f, hO, hf⟩
    obtain ⟨k, _, _, ⟨π⟩⟩ := hO.exists_residue
    have := tower O k hO f π _ σ hf
    rw [inv_mul_cancel] at this
    obtain ⟨G, h⟩ := inv O k hO _ _ π (this (wide O hO f))
    rw [(𝓜.T σ).map_map] at h
    exact ⟨k, _, ‹_›, _, _, G, h⟩
  obtain ⟨W, irr⟩ := eventually_irredBelow irr D
  filter_upwards [h, irr] with p h irr k _ _ f G using h k f _ G W (irr k f)

theorem conjugates_are_unit_root_crystals {Q : ∀ (p : ℕ) [Fact p.Prime], Prop} (hQ : AtSplitPrimes Q) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : away F 𝓜.M →+* ℤ_[p]) (e : F →+* ℚ_[p]), Q p ∧
      (∀ σ, ((𝓜.T σ).map f).toSys.map (algebraMap ℤ_[p] ℚ_[p]) = (V σ).map e) ∧ ∀ σ, ∃ (Φ : Crystal ((𝓜.T σ).map f).toSys) (G : _),
        Cartier p (((𝓜.T σ).map f).map toZMod) (((𝓜.T σ).map f).map toZMod) G ∧ Reduces p toZMod ((𝓜.T σ).map f) Φ.g G := by
  obtain ⟨E, pos, tower⟩ := 𝓜.towers hV
  obtain ⟨D, crystal⟩ := exists_crystal ι (Fin 𝓜.n) 𝓜.m 𝓜.b
  choose W irr using fun σ => eventually_irredBelow (𝓜.map_T σ ▸ hV.irred σ) D
  obtain ⟨p, _, f, e, ⟨q, tower, h⟩, comm, wide⟩ := exists_wide (T := fun σ => (𝓜.T σ).toSys) (fun σ => 𝓜.map_T σ ▸ hV.isG σ) 𝓜.M_pos pos
    (hQ.and (.of_eventually (tower.and (eventually_all.2 fun σ => (irr σ).and (𝓜.invertible hV flat σ)))))
  have hO : Adic ℤ_[p] p := { prime := Fact.out, irreducible := irreducible_p }
  refine ⟨p, _, f, e, q, fun σ => ?_, fun σ => crystal p _ (W σ) ?_ ?_ ?_⟩
  · rw [← 𝓜.map_T, sys_map_map, ← comm, ← sys_map_map]; rfl
  · rw [Framed.map_map]; exact (h σ).1 _ _
  · rw [Framed.map_map]; exact (h σ).2 _ _
  · exact tower _ _ hO f toZMod 1 σ (fun x => (hO.map_eq_zero toZMod).1 (by simp [show conj 1 x = x from rfl])) (wide _)

end PCurvatureTheory.Frob.Model
