import OMAReductions.R_oeis_a373323_R1

-- Credit: @PhantasticUniverse

open OMA.S_oeis_a373323 Filter

private theorem kernel {m b : ℕ} (h : m ≤ b) : PrimorialKernel (m * primorial b) := by
  intro p q hp hq hpq hd
  by_cases hm : m = 0
  · simp [hm]
  have bound : q ≤ b := by
    rcases hq.dvd_mul.mp hd with hqm | hqb
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hqm).trans h
    · exact hq.dvd_primorial_iff.mp hqb
  exact dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr (hpq.trans bound)) _

private theorem fresh (l : List ℕ) : 0 < next l ∧ next l ∉ l := by
  let i := l.getD 1 0
  let j := l.getD 0 0
  -- One large primorial suffices even when the previous counts agree.
  obtain ⟨b, hb, hc⟩ := ((eventually_gt_atTop (l.sum + i * j)).and
    (Nat.tendsto_primeCounting.eventually_gt_atTop (omega j))).exists
  have big : l.sum < primorial b := lt_of_lt_of_le (by omega : l.sum < b) le_primorial_self
  have ne : {k : ℕ | 0 < k ∧ k ∉ l ∧ (omega i = omega j → omega k ≠ omega j) ∧
      PrimorialKernel (i * j * k)}.Nonempty := by
    refine ⟨primorial b, primorial_pos _, fun h => big.not_ge (List.le_sum_of_mem h), ?_,
      kernel (by omega)⟩
    intro _
    rw [omega, primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]
    exact hc.ne'
  exact ⟨(Nat.sInf_mem ne).1, (Nat.sInf_mem ne).2.1⟩

theorem OMA.solution : OMA.R_oeis_a373323_R1.H2 := fun k => fresh (terms k)
