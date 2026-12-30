import AbcConjecture.NumberFields.Effective.Fiber.StatementImplications
import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.FiberAtSix
import AbcConjecture.Foundations.Places.Words
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Fiber.FiberCurveBound.FibRep
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Fiber

theorem core (hHatShear : HatShear) (hHatOff : HatOff) (hOffSymm : OffSymm) (hCA : CurveAt)
    {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : Degree A} {n : ℕ} (S : Lev d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (h2k : 2 * k + 8 ≤ S.pmin)
    (hint : Interlace (fun j => a (α, j)) (fun j => a (γ, j)))
    (htrk : ∀ (g : GG) E, HatAt ((P : ℕ) ^ n) (mvF g Z) E p → dist (A.reduceFiltration P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (hred : dist (A.reduceFiltration P (F.fib s)) (hS (K := AlgebraicClosure (ZMod P)) P (fun v => ptK (N v : ZMod P))
        (fun v => A.reduceFiltration P (F.E.z v)) (ptK ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : HatAt ((P : ℕ) ^ n) Z E (p - π')) :
    let Es := Function.update E α fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := nrm (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass n S.κ (fun j => a (α, j)) - mass n S.κ (fun j => a (γ, j)) + S.eCB k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ ip (A.reduceFiltration P (F.fib s)) (S.ζ P Es a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.reduceFiltration P (F.fib s)) (S.ζ P Es a) ≤ δ / k + √(2 * μ / k) ∧
      nrm (A.reduceFiltration P (F.fib s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.reduceFiltration P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := hHatShear ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := hHatOff ((P : ℕ) ^ n) _ (mvF (F.g v) Z) _ (p - π') π' h1 (hOffSymm _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := htrk (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.lab v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.eCB k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.reduceFiltration P (F.E.z v)) (A.reduceFiltration P (F.fib s))
    (S.isZeta P hP) (S.cb P hP α γ a k hαγ hint h2k) hn hαγ hk hE.1 hinj hnd hu hred

theorem isUnit_of_not_dvd (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩

theorem fibRep_of : FibRep_of := by
  intro hV hW hR _ _ _ _ hCA hRF
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHatOff, -, -, hHatShear, hHatInverseShear, -, hOffSymm, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, hMostAnd, -, hMostExists, -⟩ := hW
  obtain ⟨-, -, -, -, -, hDistZeta, -, -, -, hZetaEquivariant, -, -, hTrackingMoveAll, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hpm hOk hT
  obtain ⟨h2k, h2H⟩ := hpm
  intro δ μ m'
  have h1 := hTrackingMoveAll S Z (fun P E => S.ζ P E a) y e p m hrep (hZetaEquivariant S a).1 hLoc
  have h2 := hRF F S s T hOk h2H hT
  obtain ⟨B, hB, hgood⟩ := hMostAnd S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP hPB E' hE' => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨htrk, hnd, hinj, -, hred⟩ := hgood P hP hPB
    obtain ⟨E, hE, rfl⟩ := hHatInverseShear _ Z E' (p - π') α γ s.2 s.1 hαγ (isUnit_of_not_dvd P n s.2 hnd) hE'
    have hc := core hHatShear hHatOff hOffSymm hCA F S s a e p P hP hn hαγ hk h2k hint htrk hnd hinj hred E hE
    dsimp only at hc
    show dist (A.reduceFiltration P ((k : ℝ≥0)⁻¹ • F.fib s)) _ ≤ _
    rw [Arith.reduceFil_smul]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨htrk, hnd, hinj, -, hred⟩, E, hE⟩ :=
      hMostExists S _ _ (hMostAnd S _ _ _ _ ⟨B, hB', hgood⟩ hF) hcard
    have hc := core hHatShear hHatOff hOffSymm hCA F S s a e p P hP hn hαγ hk h2k hint htrk hnd hinj hred E hE
    dsimp only at hc
    obtain ⟨c1, -, c3⟩ := hc
    have hEs := (hHatShear _ Z E (p - π') α γ s.2 s.1 hE hαγ (isUnit_of_not_dvd P n s.2 hnd)).1
    obtain ⟨Es, hEs_def⟩ : ∃ Es, Es = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← hEs_def] at hEs c1
    have hr : nrm (S.ζ P E a) = gd S a 0 := (hDistZeta S P E a a hP hE.1).2.1
    have hrs := (hDistZeta S P _ a a hP hEs).2.1
    have hmean := (S.isZeta P hP).mean _ a hEs
    have hip := Fil.inner_centered_centered (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFiltration P (F.fib s)) (S.ζ P Es a)
    rw [hmean, mul_zero, sub_zero] at hip
    have e2 : nrm (A.reduceFiltration P (F.fib s)).ctr = nrm (F.fib s).ctr := by
      rw [← JetTheory.Lift.reduction_center₂, Arith.norm_reduceFil]
    rw [hr] at c1 c3
    refine ⟨c1.trans ?_, (Fil.norm_centered_le (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((abs_coneInner_le _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (Fil.norm_centered_le (L := (A.res P).M.Sub Unit) (A.res P).mass _) (nrm_nonneg _)
    · rw [← Arith.norm_reduceFil P (F.fib s)]
      exact c3

end AbcNumberFields.E.Fiber.FiberCurveBound.FibRep
