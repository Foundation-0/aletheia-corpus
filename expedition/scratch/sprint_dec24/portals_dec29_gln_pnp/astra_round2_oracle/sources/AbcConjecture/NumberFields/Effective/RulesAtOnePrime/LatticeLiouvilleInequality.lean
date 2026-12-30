import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

private theorem sum_map_le_sum_map_add {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem sum_map_mul_const {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

theorem lattice_rule_of_slope_laws : RuleLOf := by
  intro hPl hTW hSm hMv hWs hUp hML _hRS hW1 hKGe
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, hKk, -, -, hlen, -⟩ := hW1 T hH.wf T.k le_rfl r hr
  have hN := s.N_pos
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.mN
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hm1' : 1 ≤ m := by exact_mod_cast hm1
  have hkm := hH.k
  have hSok : (up T s true r.S).All (fun a => At.IsOccurringAtom T m a ∧ At.For T (some r.z) a) :=
    hMv T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have hKok : (up T s false (r.K T.o)).All (fun a => At.IsOccurringAtom T m a ∧ At.For T none a) :=
    hSm T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hSsz : wordSize₂ (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [AbcNumberFields.Rule.S, wordSize₂] using hWs T s m hH true r.S
  have hKsz : wordSize₂ (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : wordSize₂ (r.K T.o) ≤ m := hKk.trans hkm
    calc wordSize₂ (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * wordSize₂ (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hm23 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1' (by norm_num)
  have hsz : wordSize₂ (up T s true r.S) + wordSize₂ (up T s false (r.K T.o)) ≤ w := by omega
  have hcut : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.Scale.cut T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.Scale.M T.dep s : LatticeWord (At T)).eval L.val ⊓ L.val (G.Scale.cut T.dep s r.ω r.γ)) ⊔
        (G.Scale.O T.dep s : LatticeWord (At T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (hKGe T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      ValLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.ix r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.liouville₂ r hr _ _ (hSok.mono fun _ h => h.1) (hKok.mono fun _ h => h.1) (hSok.mono fun _ h => h.2)
      (hKok.mono fun _ h => h.2) hsz
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) hcut
  have hTS : -((3 * (wordSize₂ (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    hTW T s m dp w ε L (some r.z) _ hSok (by omega)
  have hTK : -((3 * (wordSize₂ (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    hTW T s m dp w ε L none _ hKok (by omega)
  have hszR : (wordSize₂ (up T s true r.S) : ℝ) + wordSize₂ (up T s false (r.K T.o)) ≤ w := by exact_mod_cast hsz
  have hslope : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hszR hε
    nlinarith
  have hplaces : (r.pl.map fun f => L.ix r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ValLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        ValLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sum_map_le_sum_map_add r.pl (fun f => L.ix r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (ValLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        ValLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [sum_map_mul_const] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sum_map_mul_const _ _ _
  rw [hC] at hl
  have hlenR : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans hkm
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hlen10 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hlenR hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hdiv : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hdiv]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      ValLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      ValLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

end AbcNumberFields.E.MachineQ
