import OMAReductions.R_oeis_a379441_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9811475aebb6c9fd5feca5ca3515844e1ac8ab0/proofs/oeis-a379441.R1.H1.lean (via LTS Wiki, @Cameron-Lyons)
open OMA.S_oeis_a379441 UniqueFactorizationMonoid

-- The cofactor h * L.sum + 1 exceeds the sum and is coprime to h.
private lemma valid (L : List ℕ) (h : ℕ) (eq : L.headD 0 = h) (hh : 1 < h) :
    next L ∉ L ∧ Adm h (next L) := by
  let q := h * L.sum + 1
  have hq : L.sum < q := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))
  have hp : 0 < h * radical h := Nat.mul_pos (by omega) (Nat.radical_pos _)
  have h0 : 0 < q := by omega
  subst h
  change next L ∈ {m : ℕ | m ∉ L ∧ Adm (L.headD 0) m}
  apply Nat.sInf_mem
  let h := L.headD 0
  refine ⟨h * radical h * q, ?_, Nat.mul_pos hp h0, ?_, ?_⟩
  · intro bad
    exact hq.not_ge ((Nat.le_mul_of_pos_left _ hp).trans (List.le_sum_of_mem bad))
  · rw [mul_assoc, Nat.gcd_eq_right (dvd_mul_right h _)]
    omega
  · intro p pm
    have prime := Nat.prime_of_mem_primeFactors pm
    have hd := Nat.dvd_of_mem_primeFactors pm
    have nd : ¬ p ∣ q := fun d => prime.not_dvd_one
      ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd L.sum)).mp d)
    have hr : p ∣ radical h := Nat.dvd_of_mem_primeFactors (by rw [Nat.primeFactors_radical]; exact pm)
    rw [Nat.factorization_mul hp.ne' h0.ne', Nat.factorization_mul (by omega) radical_ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nd,
      Nat.factorization_eq_one_of_squarefree squarefree_radical prime hr]
    simp

theorem OMA.solution : OMA.R_oeis_a379441_R1.H1 := by
  have bound (k : ℕ) : 1 < (terms k).headD 0 := by
    induction k with
    | zero => decide
    | succ k ih =>
      obtain ⟨_,pos,hg,_⟩ := valid (terms k) _ rfl ih
      change 1 < next (terms k)
      by_contra! small
      rw [show next (terms k) = 1 by omega, Nat.gcd_one_left] at hg
      exact hg rfl
  intro k
  have h := valid (terms k) _ rfl (bound k)
  exact ⟨h.2.1,h.1⟩
