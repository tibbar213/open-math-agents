import OMAStatements.S_oeis_a380728
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0c16813a6527cdba92c0750339e91367240dd89/proofs/oeis-a380728.lean

open OMA.S_oeis_a380728

private theorem weight_bit0 (n : ℕ) : weight (2 * n) = weight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · simp [weight, Nat.bit0_bits n hn]

private theorem weight_bit1 (n : ℕ) : weight (2 * n + 1) = weight n + 1 := by
  simp [weight, Nat.bit1_bits]

private theorem weight_shift (k n : ℕ) : weight (2 ^ k * n) = weight n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, weight_bit0, ih]

private theorem odd_part (n : ℕ) (hn : 0 < n) : ∃ k d : ℕ, n = 2 ^ k * (2 * d + 1) := by
  obtain ⟨k, _, ⟨d, rfl⟩, h⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  exact ⟨k, d, h⟩

private theorem weight_pos {n : ℕ} (hn : 0 < n) : 0 < weight n := by
  obtain ⟨k, d, rfl⟩ := odd_part n hn
  rw [weight_shift, weight_bit1]
  omega

private theorem power_iff_weight {n : ℕ} : PowerOfTwo n ↔ weight n = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    simpa only [mul_one, show weight 1 = 1 by decide] using weight_shift k 1
  · intro hw
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h,weight] at hw
    obtain ⟨k, d, rfl⟩ := odd_part n hn
    rw [weight_shift, weight_bit1] at hw
    have hd : d = 0 := by
      by_contra h
      have := weight_pos (Nat.pos_of_ne_zero h)
      omega
    exact ⟨k, by simp [hd]⟩

-- Shifting the bits above the units bit of the odd part gives arbitrarily large candidates.
private theorem eligible_above {n : ℕ} (hn : 0 < n) (hp : ¬ PowerOfTwo n)
    (B : ℕ) : ∃ m, B < m ∧ Eligible n m := by
  obtain ⟨k, d, rfl⟩ := odd_part n hn
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => hp ⟨k,by simp [e]⟩
  let e := (2 * d + 1).totient * B
  let m := 2 * (2 ^ e * (2 * d)) + 1
  have hodd : Nat.Coprime 2 (2 * d + 1) := Nat.coprime_two_left.mpr ⟨d, rfl⟩
  have hpow : 2 ^ e ≡ 1 [MOD 2 * d + 1] := by
    dsimp [e]
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient hodd).pow B
  have hmOddPart : Nat.Coprime m (2 * d + 1) := by
    have hmod := ((hpow.mul_right (2 * d)).mul_left 2).add_right 1
    rw [Nat.Coprime, hmod.gcd_eq]
    have he : 2 * (1 * (2 * d)) + 1 = 2 * d + (2 * d + 1) := by omega
    rw [he, ← Nat.Coprime, Nat.coprime_add_self_left, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hmTwo : Nat.Coprime m 2 :=
    Nat.coprime_two_right.mpr ⟨2 ^ e * (2 * d), rfl⟩
  have he : B ≤ e := by
    have hpos : 0 < (2 * d + 1).totient := Nat.totient_pos.mpr (by omega)
    exact Nat.le_mul_of_pos_left _ hpos
  have hm : B < m := by
    have hle : 2 ^ e ≤ 2 ^ e * (2 * d) := Nat.le_mul_of_pos_right _ (by omega)
    have hlt : e < 2 ^ e := Nat.lt_two_pow_self
    dsimp [m]
    omega
  refine ⟨m, hm, by omega, ((hmTwo.pow_right k).mul_right hmOddPart).symm, ?_⟩
  dsimp only [m]
  rw [weight_bit1, weight_shift, weight_bit0, weight_shift, weight_bit1]

private theorem a_zero : a 0 = 0 := by rw [a]; simp

private theorem a_of_power {n : ℕ} (hn : 0 < n) (hp : PowerOfTwo n) : a n = n := by
  rw [a, if_neg hn.ne', if_pos hp]

private theorem chosen_spec {n : ℕ} (hn : 0 < n) (hp : ¬ PowerOfTwo n) :
    IsLeast {m | Available n (fun i => a i.val) m} (a n) := by
  classical
  obtain ⟨m,hm,h⟩ := eligible_above hn hp ((Finset.range n).sup a)
  have ex : ∃ m, Available n (fun i => a i.val) m :=
    ⟨m,h,fun i _ e => hm.not_ge (e ▸ Finset.le_sup (f := a) (Finset.mem_range.mpr i.isLt))⟩
  rw [a, if_neg hn.ne', if_neg hp, dif_pos ex]
  exact ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩

private theorem invariant {n : ℕ} (hn : 0 < n) : 0 < a n ∧ weight (a n) = weight n := by
  by_cases hp : PowerOfTwo n
  · rw [a_of_power hn hp]; exact ⟨hn,rfl⟩
  · have h := (chosen_spec hn hp).1.1
    exact ⟨h.1,h.2.2⟩

private theorem a_injective : Function.Injective a := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij he
  have hj : 0 < j := by omega
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact (invariant hj).1.ne (a_zero.symm.trans he)
  by_cases hp : PowerOfTwo j
  · rw [a_of_power hj hp] at he
    have hpi := power_iff_weight.mpr ((invariant hi).2.symm.trans
      (he ▸ power_iff_weight.mp hp))
    exact hij.ne ((a_of_power hi hpi).symm.trans he)
  exact (chosen_spec hj hp).1.2 ⟨i,hij⟩ hi he

-- Beyond the finitely many indices with output at most y, a missing y
-- would force another such index by symmetry of the eligibility conditions.
private theorem a_surjective_pos {y : ℕ} (hy : 0 < y) :
    ∃ n, 0 < n ∧ a n = y := by
  by_cases hp : PowerOfTwo y
  · exact ⟨y, hy, a_of_power hy hp⟩
  · by_contra hmissing
    obtain ⟨B, hB⟩ := ((Set.finite_Iic y).preimage a_injective.injOn).bddAbove
    obtain ⟨n, hBn, hn⟩ := eligible_above hy hp B
    have hnp : ¬ PowerOfTwo n := by
      intro h
      exact hp (power_iff_weight.mpr (hn.2.2.symm.trans (power_iff_weight.mp h)))
    have hav : Available n (fun i => a i.val) y :=
      ⟨⟨hy, hn.2.1.symm, hn.2.2.symm⟩, fun i hip h => hmissing ⟨i.val, hip, h⟩⟩
    have hle := (chosen_spec hn.1 hnp).2 hav
    exact (not_le_of_gt hBn) (hB hle)

private theorem a_one : a 1 = 1 := a_of_power (by decide) ⟨0, rfl⟩
private theorem a_two : a 2 = 2 := a_of_power (by decide) ⟨1, rfl⟩
private theorem a_four : a 4 = 4 := a_of_power (by decide) ⟨2, rfl⟩

private theorem chosen_eq {n m : ℕ} (hn : 0 < n) (hp : ¬ PowerOfTwo n)
    (hav : Available n (fun i => a i.val) m) (hmin : ∀ j < m, ¬ Eligible n j) : a n = m := by
  obtain ⟨ha, h⟩ := chosen_spec hn hp
  exact le_antisymm (h hav) (le_of_not_gt fun hlt => hmin _ hlt ha.1)

private theorem a_three : a 3 = 5 := by
  apply chosen_eq (n := 3) (m := 5) (by decide) (by rw [power_iff_weight]; decide)
  · refine ⟨by unfold Eligible; decide, ?_⟩
    intro i _
    change a i.val ≠ 5
    fin_cases i <;> norm_num [a_zero, a_one, a_two]
  · intro j hj
    interval_cases j <;> unfold Eligible <;> decide

private theorem a_five : a 5 = 3 := by
  apply chosen_eq (n := 5) (m := 3) (by decide) (by rw [power_iff_weight]; decide)
  · refine ⟨by unfold Eligible; decide, ?_⟩
    intro i _
    change a i.val ≠ 3
    fin_cases i <;> norm_num [a_zero, a_one, a_two, a_three, a_four]
  · intro j hj
    interval_cases j <;> unfold Eligible <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a380728.main := by
  refine ⟨⟨fun _ hn => (invariant hn).1, a_injective.injOn, fun y hy => a_surjective_pos hy⟩, ?_⟩
  exact ⟨3, 5, by rw [a_three, a_five]; decide⟩
