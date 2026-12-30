import GaussianModel.Varieties.Pascal.GaloisScaleAction

namespace PCurvatureTheory.Hull.Lucas
open GaussianFoundations GaussianFoundations.Motives.Fields Filter NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar GalQ)

variable {F : Type} [Field F] [NumberField F]

theorem eventually_notMem {y : 𝓞 F} (n : y ≠ 0) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : HeightOneSpectrum (𝓞 F), ↑p ∈ 𝔭.asIdeal → y ∉ 𝔭.asIdeal := by
  filter_upwards [eventually_gt_atTop (Ideal.absNorm (.span {y}))] with p l prime 𝔭 m k
  obtain ⟨a, b, e⟩ := (Nat.coprime_of_lt_prime (by simpa) l prime).cast (R := 𝓞 F)
  exact 𝔭.2.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ m) (Ideal.mul_mem_left _ _ ((Ideal.span_singleton_le_iff_mem _).2 k (Ideal.absNorm_mem _))))

theorem eventually_frob (e : F →+* Qbar) : ∀ᶠ n in atTop, ∃ j : F →+* layer n, (algebraMap _ _).comp j = e ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ 𝔭 φ, IsFrob p 𝔭 φ → ∃ 𝔓 g, NumberFieldEmbedding.under j 𝔓 = 𝔭 ∧ IsFrob p 𝔓 (GalQ.res (layer n) g) ∧ ∀ x, g (e x) = e (φ x) := by
  filter_upwards [eventually_all.2 fun k => GaussianVarieties.Pascal.eventually_mem_layer (e (Module.finBasis ℚ F k))] with n h
  have mem x : e x ∈ layer n := by
    rw [← (Module.finBasis ℚ F).sum_repr x, map_sum]
    exact sum_mem fun k _ => by rw [Rat.smul_def, map_mul, map_ratCast]; exact mul_mem (SubfieldClass.ratCast_mem ..) (h k)
  obtain ⟨j, rfl⟩ : ∃ j : F →+* layer n, (algebraMap _ _).comp j = e := ⟨e.codRestrict _ mem, rfl⟩
  let J := RingOfIntegers.mapRingHom j
  have same (g : layer n ≃ₐ[ℚ] layer n) (φ : F ≃ₐ[ℚ] F) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔓 : Ideles.Place (layer n), ↑p ∈ 𝔓.asIdeal →
      (∀ x, g • J x - J (φ • x) ∈ 𝔓.asIdeal) → ∀ x, g • J x = J (φ • x) := by
    by_cases! k : ∀ x, g • J x = J (φ • x)
    · exact .of_forall fun _ _ _ _ _ => k
    exact k.elim fun x k => (eventually_notMem (sub_ne_zero.2 k)).mono fun p h prime 𝔓 m l => (h prime 𝔓 m (l x)).elim
  refine ⟨j, rfl, (eventually_all.2 fun g => eventually_all.2 (same g)).mono fun p same prime 𝔭 φ f => ?_⟩
  obtain ⟨𝔓, rfl⟩ : ∃ 𝔓, NumberFieldEmbedding.under j 𝔓 = 𝔭 := by
    let := j.toAlgebra
    obtain ⟨⟨P, a, b⟩⟩ := 𝔭.asIdeal.nonempty_primesOver (S := 𝓞 (layer n))
    exact ⟨⟨P, a, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.3 P⟩, HeightOneSpectrum.ext b.over.symm⟩
  have m : ↑p ∈ 𝔓.asIdeal := map_natCast J p ▸ f.mem
  obtain ⟨g, frob⟩ := GaussianVarieties.Pascal.exists_frob prime m
  replace same := same (GalQ.res _ g) φ prime 𝔓 m fun x => by simpa using sub_mem (frob.sub_mem (J x)) (show J _ ∈ 𝔓.asIdeal from f.sub_mem x)
  have : (g : Qbar →+* Qbar).comp ((algebraMap _ _).comp j) = ((algebraMap _ _).comp j).comp (φ : F →+* F) :=
    IsFractionRing.ringHom_ext (A := 𝓞 F) fun x => (GaussianVarieties.Pascal.coe_res g _).symm.trans (congrArg (fun y : 𝓞 (layer n) => ((y : layer n) : Qbar)) (same x))
  exact ⟨𝔓, g, rfl, frob, DFunLike.congr_fun this⟩

end PCurvatureTheory.Hull.Lucas
