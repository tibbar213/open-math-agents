import OMAReductions.R_oeis_a373350_R1

-- Credit: @erubboli

open OMA.S_oeis_a373350 Filter

private theorem fresh {i j : ℕ} (hij : i < j) : a j ≠ a i := by
  by_cases h : j < 2
  · rw [a.eq_def j, dif_pos h, a.eq_def i, dif_pos (hij.trans h)]
    omega
  -- Both the size and the number of prime factors of a primorial tend to infinity.
  obtain ⟨b, hb, hc⟩ := ((eventually_gt_atTop ((Finset.range j).sup a)).and
    (Nat.tendsto_primeCounting.eventually_gt_atTop
      (primeCount (a (j - 1)) + primeCount (a (j - 2))))).exists
  have big : (Finset.range j).sup a < primorial b := hb.trans_le le_primorial_self
  have rank : primeCount (primorial b) = Nat.primeCounting b := by
    rw [primeCount, primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]
  have ne : {k : ℕ | 0 < k ∧ (∀ r : Fin j, k ≠ a r.val) ∧
      primeCount k ≠ primeCount (a (j - 1)) ∧ primeCount k ≠ primeCount (a (j - 2))}.Nonempty := by
    refine ⟨primorial b, primorial_pos _, ?_, by omega, by omega⟩
    exact fun r => (lt_of_le_of_lt (Finset.le_sup (f := a) (Finset.mem_range.mpr r.isLt)) big).ne'
  rw [a.eq_def j, dif_neg h]
  exact (Nat.sInf_mem ne).2.1 ⟨i, hij⟩

theorem OMA.solution : OMA.R_oeis_a373350_R1.H1 := by
  intro i j eq
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (fresh lt eq.symm).elim
  · rfl
  · exact (fresh gt eq).elim
