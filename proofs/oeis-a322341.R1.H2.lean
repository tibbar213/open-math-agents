import OMAReductions.R_oeis_a322341_R1

-- Credit: @AaronChapman

open OMA.S_oeis_a322341 OMA.R_oeis_a322341_R1

/-- The least positive digit budget that suffices is attained exactly. -/
private theorem budget (s : ℕ) : ∃ d : ℕ, 0 < d ∧ ndig (s + d) = d := by
  have ex : ∃ d : ℕ, 0 < d ∧ ndig (s + d) ≤ d := by
    refine ⟨s + 2, by omega, (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr ?_⟩
    rw [pow_succ]
    have : s + 1 < 10 ^ (s + 1) := Nat.lt_pow_self (by decide)
    omega
  obtain ⟨hd, h⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, hd, h.antisymm (Nat.find_min' ex ⟨?_, ?_⟩)⟩
  · exact List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  · exact Nat.le_length_digits_le 10 _ _ (Nat.add_le_add_left h s)

private theorem fresh (n : ℕ) : 0 < next (pre n) ∧ next (pre n) ∉ pre n := by
  have step (k : ℕ) (bound : ∀ x ∈ pre k, x ≤ ((pre k).map ndig).sum) :
      0 < next (pre k) ∧ next (pre k) ∉ pre k ∧
        next (pre k) ∣ ((pre k).map ndig).sum + ndig (next (pre k)) := by
    obtain ⟨d, hd, he⟩ := budget ((pre k).map ndig).sum
    apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ pre k ∧ m ∣ ((pre k).map ndig).sum + ndig m})
    exact ⟨((pre k).map ndig).sum + d, by omega, fun h => (Nat.lt_add_of_pos_right hd).not_ge (bound _ h), by rw [he]⟩
  have bound (k : ℕ) : ∀ x ∈ pre k, x ≤ ((pre k).map ndig).sum := by
    induction k with
    | zero => simp [pre]
    | succ k ih =>
      intro x hx
      simp only [pre, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rcases mem_pre_succ.mp hx with h | rfl
      · exact (ih x h).trans (Nat.le_add_right _ _)
      obtain ⟨hp, _, hd⟩ := step k ih
      have : 0 < ndig (next (pre k)) :=
        List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne')
      exact Nat.le_of_dvd (by omega) hd
  exact ⟨(step n (bound n)).1, (step n (bound n)).2.1⟩

theorem OMA.solution : OMA.R_oeis_a322341_R1.H2 := by
  have sep {i j : ℕ} (h : i < j) : next (pre i) ≠ next (pre j) := by
    intro eq
    exact (fresh j).2 (mem_pre_mono h (mem_pre_succ.mpr (Or.inr eq.symm)))
  constructor
  · rintro (_ | n) hn
    · exact ((by decide : ¬ 1 ≤ 0) hn).elim
    · change 1 ≤ a (n + 1)
      rw [a_succ]
      exact (fresh n).1
  · rintro (_ | i) hi (_ | j) hj h <;> try exact ((by decide : ¬ 1 ≤ 0) (by assumption)).elim
    rw [a_succ, a_succ] at h
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (sep lt h).elim
    · rfl
    · exact (sep gt h.symm).elim
