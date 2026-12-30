import SharpApplication

set_option autoImplicit false
namespace Door13Application
open Door13 Primrec

theorem power_rec : Primrec₂ fun a b : ℕ => a^b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem log_rec : Primrec Nat.log2 := by
  refine Primrec.of_graph ⟨_, Primrec.id, Nat.log2_le_self⟩ ?_
  have h : PrimrecRel fun a b : ℕ => (a = 0 ∧ b = 0) ∨
      (2^b ≤ a ∧ a < 2^(b+1)) :=
    ((Primrec.eq.comp fst (const 0)).and (Primrec.eq.comp snd (const 0))).or
      ((nat_le.comp (power_rec.comp (const 2) snd) fst).and
        (nat_lt.comp fst (power_rec.comp (const 2) (nat_add.comp snd (const 1)))))
  refine h.of_eq fun a b => ?_
  by_cases ha : a = 0
  · simp [ha, eq_comm]
  · simp [ha, Nat.log2_eq_iff ha]

theorem cap_rec : Primrec cap :=
  nat_add.comp (nat_add.comp (nat_div.comp (nat_mul.comp (const 11799) Primrec.id) (const 1600))
    (nat_mul.comp (const 3) (log_rec.comp (nat_add.comp Primrec.id (const 2))))) (const 67)

theorem bitCeil_rec : Primrec bitCeil :=
  nat_add.comp (log_rec.comp (nat_sub.comp Primrec.id (const 1))) (const 1)

theorem price_rec : Primrec₂ price := by
  have d := nat_add.comp (nat_mul.comp (const 3200) (snd (α := ℕ) (β := ℕ))) (const 6900)
  have t := nat_mul.comp (nat_add.comp (fst (α := ℕ) (β := ℕ)) (const 2)) (const 11799)
  have diff := nat_sub.comp d t
  have num := nat_mul.comp (nat_mul.comp (const 8) d) (nat_add.comp fst (const 2))
  have r := nat_max.comp (const 2) (nat_div.comp
    (nat_sub.comp (nat_add.comp num diff) (const 1)) diff)
  have m := power_rec.comp (const 2) (snd (α := ℕ) (β := ℕ))
  have w := nat_div.comp (nat_sub.comp (nat_add.comp
    (nat_mul.comp (nat_add.comp (nat_mul.comp (const 20) (nat_add.comp r m)) (const 1)) r)
    d) (const 1)) d
  have b := bitCeil_rec.comp (nat_add.comp (nat_mul.comp (nat_mul.comp
    (nat_mul.comp (const 2) (nat_add.comp m (const 1))) w)
    (nat_add.comp (nat_mul.comp (const 2) d) (const 11799))) (const 2))
  exact bitCeil_rec.comp (nat_mul.comp (nat_mul.comp
    (nat_mul.comp (const (degree*25)) (nat_add.comp (nat_mul.comp (const 15) r) (const 18)))
    (nat_add.comp m (const 1))) (nat_add.comp (const 1) (nat_mul.comp (nat_add.comp m (const 2)) b)))

theorem scan_rec : Primrec₂ scan := by
  have upd : Primrec₂ fun (n : ℕ) (p : ℕ × ℕ) => update n p.1 p.2 :=
    Primrec.ite (nat_le.comp (const 6) (fst.comp snd))
      (Primrec.ite
        (nat_lt.comp (nat_mul.comp (nat_add.comp fst (const 2)) (const 11799))
          (nat_add.comp (nat_mul.comp (const 3200) (fst.comp snd)) (const 6900)))
        (nat_min.comp (snd.comp snd) (price_rec.comp fst (fst.comp snd))) (snd.comp snd))
      (snd.comp snd)
  refine (nat_rec cap_rec upd).of_eq fun n i => ?_
  induction i with
  | zero => rfl
  | succ i ih => simp only [scan, ih]

theorem sharp_rec : Primrec sharp := by
  have o : Primrec optimum := scan_rec.comp Primrec.id cap_rec
  exact Primrec.ite (Primrec.eq.comp Primrec.id (const 0)) (nat_min.comp (const 59) o) o

theorem K_rec : Primrec K := power_rec.comp (const 2) (nat_mul.comp (const 185)
  (power_rec.comp (const 2) (nat_sub.comp (power_rec.comp (const 2) sharp_rec) (const 7))))

theorem threshold_rec : Primrec X0 := power_rec.comp
  (power_rec.comp (K_rec.comp (nat_add.comp Primrec.id (const 4)))
    (nat_add.comp Primrec.id (const 5))) (const 2)

theorem effective_Q : AbcVojtaHyperbolicity.AbcQEff :=
  ⟨K,K_rec.to_comp,sharp_real⟩
end Door13Application

#print axioms Door13Application.power_rec
#print axioms Door13Application.log_rec
#print axioms Door13Application.cap_rec
#print axioms Door13Application.bitCeil_rec
#print axioms Door13Application.price_rec
#print axioms Door13Application.scan_rec
#print axioms Door13Application.sharp_rec
#print axioms Door13Application.K_rec
#print axioms Door13Application.threshold_rec
#print axioms Door13Application.effective_Q
