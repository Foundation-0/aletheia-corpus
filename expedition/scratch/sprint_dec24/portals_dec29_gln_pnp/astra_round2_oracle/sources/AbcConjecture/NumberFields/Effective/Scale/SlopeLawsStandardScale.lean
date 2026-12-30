import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂ wordSize_map)

theorem abs_le_exp_of_lp_le {M : ℤ} {c : ℝ} (h : AbcNumberFields.lp M ≤ c) : |(M : ℝ)| ≤ Real.exp c := by
  have hpos : (0 : ℝ) < max 1 |(M : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(M : ℝ)| ≤ max 1 |(M : ℝ)| := le_max_right _ _
    _ = Real.exp (AbcNumberFields.lp M) := (Real.exp_log hpos).symm
    _ ≤ Real.exp c := Real.exp_le_exp.2 h

theorem pow_mul_intCast_eq {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ : (((q : ℤ) ^ e * y' : ℤ) : ZMod N) = ((y : ℤ) : ZMod N) :=
    (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  have hk : (q : ZMod N) ^ k = (q : ZMod N) ^ (k - e) * (q : ZMod N) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  push_cast at h₂ ⊢
  rw [hk, mul_assoc, h₂, mul_comm]

theorem slopeLawsAtStdScaleOf_holds₂ : SlopeLawsAtStdScaleOf := by
  intro kits templateShape numerators frameFacts anchorExists valsExist wordTop atomTight congruence
    liouville reduction templateSlopeLaws
  intro A d T K s m Q' hK hT hQ hQ'
  have hN : K.Nums := hK.num
  obtain ⟨hsh, hlen, -⟩ := templateShape T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.mN
      rw [h0] at h
      norm_num at h
    · exact h0
  have hmQ : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM hlp
  have hMe : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (abs_le_exp_of_lp_le hlp).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hmQ) hN.J_pos.le))
  obtain ⟨a, haM, hslab⟩ := anchorExists K T.dep T.τ hK hsh (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM hMe
  refine ⟨a.q, a.q.2, haM, (hN.win a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := numerators T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := valsExist a hK hsh
  have hsl : ∀ r ∈ T.rules, a.HasNearlyFixedCutPoint r.ω := fun r hr =>
    hslab r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := templateSlopeLaws T a V s m Q' y e hN hT hQ hQ' hy hsl (wordTop a hN hsh V)
    (atomTight a hN hsh V) (congruence a hK hsh V) (liouville a hN hsh V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := kits.words T s m hT
  let g : MachineQ.At T → G.Atom T.dep (T.ι → ℤ) :=
    G.Atom.map fun v : MachineQ.PointWithRole T => numer a.q a.Mx y e v.1
  have hok : ∀ x ∈ (MachineQ.words T s).map (fun x => x.map g), x.All a.IsAdmissibleAtomAuxPrime := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact LatticeWord.All.bind (q := fun i => a.IsAdmissibleAtomAuxPrime (g i)) (fun i hi => (LatticeWord.all_atom _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have hsz : (((MachineQ.words T s).map fun x => x.map g).map wordSize₂).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (wordSize₂ ∘ fun x : LatticeWord (MachineQ.At T) => x.map g) = wordSize₂ := funext fun x => wordSize_map g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, hPq, hPM, E', hE', hred⟩ :=
    reduction a hN hsh V ((MachineQ.words T s).map fun x => x.map g) M hok hsz hM hMe
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => hPq (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.sig_bounds
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, auxiliaryPrimeFrame a.q a.Mx 0 E',
    ?_, ?_, (frameFacts ((P : ℕ) ^ T.n) a.q a.Mx 0 E' hunit).1 hE', ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact hPq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact hPM h
  · rw [hN.sig_sq]
    exact K.S.exact P hPW
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hmQ
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.mul_pow_le (i := 1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.lam_ge
    linarith [hσ.1, hN.Q_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sig_pos.le (by linarith [hσ.2, hN.lam_pos]) 3
      _ ≤ _ := (hN.win P hPW).1
  · intro y' hy'
    have hfr : ∀ v, G.fr T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (auxiliaryPrimeFrame a.q a.Mx 0 E') =
        auxiliaryPrimeFrame a.q a.Mx (numer a.q a.Mx y e v) E' := fun v =>
      (frameFacts ((P : ℕ) ^ T.n) a.q a.Mx (numer a.q a.Mx y e v) E' hunit).2 _ fun l =>
        pow_mul_intCast_eq (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have hQr : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.pow_pos' 4) (by positivity), hQr]
      have e4 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [e4]
      nlinarith [mul_le_mul_of_nonneg_left hm6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [wordSize_map] at h1
    have h2 : (x.map g).eval (fun i => a.stp i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.Atom.map fun v : MachineQ.PointWithRole T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.atP (K.S.ζ' P) (auxiliaryPrimeFrame a.q a.Mx 0 E') K.sig) := by
      rw [LatticeWord.eval_map, LatticeWord.eval_map]
      congr 1
      funext i
      show (K.S.ζ' P (auxiliaryPrimeFrame a.q a.Mx (numer a.q a.Mx y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.fr T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (auxiliaryPrimeFrame a.q a.Mx 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end AbcNumberFields.E.Scale
