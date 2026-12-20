import OMAReductions.R_oeis_a257314_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9811475aebb6c9fd5feca5ca3515844e1ac8ab0/proofs/oeis-a257314.R1.H1.lean (via LTS Wiki, @KOTATOYADA)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9811475aebb6c9fd5feca5ca3515844e1ac8ab0/proofs/oeis-a257313.R1.H1.lean (via LTS Wiki, Dirichlet with the entire odd modulus)
open OMA.S_oeis_a257314

private lemma head_eq (k : ℕ) : a (k+2) = (f k).headD 0 := by simp [a]

private lemma seen (k i : ℕ) (hi : 1 ≤ i) (hk : i ≤ k+2) : a i ∈ f k := by
  induction k with
  | zero => interval_cases i <;> decide
  | succ k ih =>
    by_cases h : i = k+3
    · rw [h, head_eq (k+1), f]
      simp
    rw [f]
    exact List.mem_cons_of_mem _ (ih (by omega))

-- A prime congruent to -16 modulo the previous term yields a fresh multiple.
private lemma legal (k : ℕ) : (a (k+2)-16).Prime ∧ ∀ i, 1 ≤ i → i < k+2 → a i ≠ a (k+2) := by
  induction k with
  | zero =>
    refine ⟨by decide, ?_⟩
    intro i hi hj
    interval_cases i
    decide
  | succ k ih =>
    let x := a (k+2)
    have hp : (x-16).Prime := ih.1
    have h18 : x ≠ 18 := (ih.2 1 (by decide) (by omega)).symm
    have hx := hp.two_le
    have odd : Odd x := Nat.odd_iff.mpr (by
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      omega)
    have : NeZero x := ⟨by omega⟩
    have unit : IsUnit (16 : ZMod x) := by
      exact_mod_cast (ZMod.isUnit_iff_coprime 16 x).2 (odd.coprime_two_left.pow_left 4)
    obtain ⟨p,gt,prime,res⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit.neg (f k).sum
    have hd : x ∣ p+16 := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [res]; ring
    have mem : a (k+3) ∈ {m : ℕ | (m-16).Prime ∧ m ∉ f k ∧ 1 < m.gcd ((f k).headD 0)} := by
      rw [head_eq (k+1)]
      apply Nat.sInf_mem
      refine ⟨p+16, by simpa using prime, ?_, ?_⟩
      · intro h
        have := List.le_sum_of_mem h
        omega
      · rw [← head_eq, Nat.gcd_eq_right hd]
        omega
    exact ⟨mem.1, fun i hi hj e => mem.2.1 (e ▸ seen k i hi (by omega))⟩

theorem OMA.solution : OMA.R_oeis_a257314_R1.H1 := by
  have prime (n : ℕ) (hn : 1 ≤ n) : (a n-16).Prime := by
    match n with
    | 1 => decide
    | k+2 => exact (legal k).1
  refine ⟨prime, ?_⟩
  intro i hi j hj e
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have eq : a i = a j := by
    have := (prime i hi).two_le
    have := (prime j hj).two_le
    dsimp at e
    omega
  have sep (u v : ℕ) (hu : 1 ≤ u) (h : u < v) : a u ≠ a v := by
    obtain ⟨k,rfl⟩ : ∃ k, v = k+2 := ⟨v-2, by omega⟩
    exact (legal k).2 u hu h
  exact le_antisymm (le_of_not_gt fun h => sep j i hj h eq.symm) (le_of_not_gt fun h => sep i j hi h eq)
