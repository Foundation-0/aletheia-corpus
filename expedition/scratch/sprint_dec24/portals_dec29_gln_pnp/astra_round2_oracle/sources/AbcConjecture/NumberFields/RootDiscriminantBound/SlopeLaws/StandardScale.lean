import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.Scale.Lemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂ wordSize_map)

namespace SlopeLawsAtOneStdScale

theorem eval_congr {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : LatticeWord α} (hx : x.All q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)

theorem isUnit_natCast {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hne : q ≠ p) :
    IsUnit ((q : ℕ) : Witt p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (JetTheory.Kb p) p q).1 h
  exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm

end SlopeLawsAtOneStdScale

open SlopeLawsAtOneStdScale in
theorem slopeLawsAtStdScaleOf_holds : SlopeLawsAtStdScaleOf := by
  intro templateShape numerators frameFacts anchorExists valsExist wordTop atomTight congruence
    liouville reduction templateSlopeLaws A T K s m Q' hK hT hOne hQ hQ' M hM hlp
  have hN : K.Nums := hK.num
  obtain ⟨hsh, hlen, hcard, -, occ, hocc, hzocc, hwocc⟩ := templateShape T K s m hT hQ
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
  have hMQ : logNorm M ≤ K.Q * K.J :=
    hlp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmQ) hN.J_pos.le)
  obtain ⟨a, haM, hslab⟩ := anchorExists K T.dep T.τ hK hsh (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM hMQ
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := numerators T a Q' M occ y e hK hQ' hocc hcard hy
  obtain ⟨V⟩ := valsExist a hK hsh
  have hsl : ∀ r ∈ T.rules, r.z ∈ occ ∧ a.HasNearlyFixedRayPoint r.ω := fun r hr =>
    ⟨hzocc r hr, hslab r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := templateSlopeLaws T a V s m Q' M m₀ occ y e c hN hT hOne hQ hM haM hy hsl hc
    (wordTop a hN hsh V) (atomTight a hN hsh V) (congruence a hN hsh V) (liouville a hN hsh V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := AbcNumberFields.E.Scale.scalePrerequisites_holds.words T s m hT
  let g : E.MachineQ.At T → G.Atom T.dep (T.ι → K.C → ℤ) :=
    G.Atom.map fun v : E.MachineQ.PointWithRole T => c v.1
  have hok : ∀ x ∈ (E.MachineQ.words T s).map (fun x => x.map g), x.All a.IsAdmissibleAtom := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact LatticeWord.All.bind (q := fun i => a.IsAdmissibleAtom (g i)) (fun i hi => (LatticeWord.all_atom _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have hsz : (((E.MachineQ.words T s).map fun x => x.map g).map wordSize₂).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (wordSize₂ ∘ fun x : LatticeWord (E.MachineQ.At T) => x.map g) = wordSize₂ :=
      funext fun x => wordSize_map g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, hPq, hPM, hPm, E', hE', hred⟩ :=
    reduction a hN hsh V ((E.MachineQ.words T s).map fun x => x.map g) M hok hsz hM hMQ m₀ hc.ne.1
      hc.ne.2
  have hqu : IsUnit (((a.q : ℕ) : ℕ) : Witt P.1) :=
    isUnit_natCast a.q.2 fun h => hPq (Subtype.ext h.symm)
  obtain ⟨w, hwF, hval⟩ :=
    frameFacts K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : Witt P.1) ^ a.Mx l) hPW hE' fun l =>
      hPm.mul (hqu.pow _)
  have hσ := hN.sig_bounds
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.res P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, BlockVariableName T.dep × K.C, inferInstance, inferInstance, E', w, fun h => hPq (Subtype.ext h), hPM,
    ?_, hE', hwF, ?_, ?_, ?_⟩
  · rw [Ctx.Nums.sig_sq]
    exact K.S.cont P hPW
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hmQ
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.mul_pow_le (i := 1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.lam_ge
    linarith [hσ.1, hN.Q_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sig_pos.le (by linarith [hσ.2, hN.lam_pos]) 3
      _ ≤ _ := (hN.win P hPW).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ occ, ∀ l, P.2 m₀ * ((a.q : ℕ) : Witt P.1) ^ a.Mx l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v hv l
      rw [hc.val v hv l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have hQr : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.pow_pos' 4) (by positivity), hQr]
      have e4 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [e4]
      nlinarith [mul_le_mul_of_nonneg_left hm6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [wordSize_map] at h1
    have h2 : (x.map g).eval (fun i => stp K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.Atom.map fun v : E.MachineQ.PointWithRole T => y' v.1)).eval
          (atomValue (K.S.ξ P.1) E' w K.sig) := by
      rw [LatticeWord.eval_map, LatticeWord.eval_map]
      exact eval_congr (hwocc x hx) fun i hi => (hval (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end AbcNumberFields.DegreeFree.Layer.Bounded
