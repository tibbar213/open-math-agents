import OMAReductions.R_oeis_a358209_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/208b0d9a90c28f366f34ba43b557314416f6d2e7/proofs/oeis-a358209.R1.H1.lean (via LTS Wiki, @sashaMSU)
open OMA.S_oeis_a358209 ArithmeticFunction Finset

private noncomputable def entry : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k+2 => nextTerm (L k)

private lemma prefix_eq (k : ℕ) : L k = (List.range (k+2)).map entry := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change L k ++ [entry (k+2)] = (List.range ((k+2)+1)).map entry
    rw [List.range_succ, List.map_append, ← ih]
    rfl

private lemma read_entry (i : ℕ) : a (i+1) = entry i := by
  simp [a, prefix_eq, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le]

private def total (n : ℕ) := ∑ k ∈ Icc 1 n, sigma 1 k

private lemma ok (k : ℕ) : 0 < entry (k+2) ∧ entry (k+2) ∉ L k := by
  let n := (L k).length
  have hn : 2 ≤ n := by simp [n,prefix_eq]
  have ht : 1 < total n := by
    have h : sigma 1 2 ≤ total n := single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨by decide, hn⟩)
    have h2 : sigma 1 2 = 3 := by simpa using sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    omega
  let m := total n * ((L k).sum+1)
  have big : (L k).sum < m := Nat.le_mul_of_pos_left _ (by omega : 0 < total n)
  have h : entry (k+2) ∈ {x | 0 < x ∧ x ∉ L k ∧ 1 < Nat.gcd x (total n)} := by
    apply Nat.sInf_mem
    refine ⟨m,by omega,fun h => big.not_ge (List.le_sum_of_mem h),?_⟩
    rwa [Nat.gcd_eq_right (dvd_mul_right (total n) _)]
  exact ⟨h.1,h.2.1⟩

private lemma inj : Function.Injective entry := by
  apply Function.Injective.of_lt_imp_ne
  intro i j h
  match j with
  | 0 => omega
  | 1 => interval_cases i; decide
  | k+2 =>
    intro e
    apply (ok k).2
    rw [prefix_eq]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr h,e⟩

-- The summatory divisor function changes parity at every power of two.
private lemma late (B : ℕ) : ∃ n > B, 2 ≤ n ∧ Even (total n) := by
  let N := 2^(B+3)
  have big : B+3 < N := Nat.lt_pow_self (by decide)
  have odd (i : ℕ) : sigma 1 (2^i) % 2 = 1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    induction i with
    | zero => decide
    | succ i ih => rw [sum_range_succ, Nat.add_mod, ih, pow_succ]; simp
  have add : total N = sigma 1 N + total (N-1) := by
    have eq : Icc 1 N = insert N (Icc 1 (N-1)) := by ext; simp; omega
    unfold total
    rw [eq, sum_insert (by simp; omega)]
  have parity : sigma 1 N % 2 = 1 := odd _
  by_cases h : Even (total (N-1))
  · exact ⟨N-1,by omega,by omega,h⟩
  rw [Nat.even_iff] at h
  exact ⟨N,by omega,by omega,Nat.even_iff.mpr (by omega)⟩

theorem OMA.solution : OMA.R_oeis_a358209_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · omega
    rw [read_entry]
    match i with
    | 0 | 1 => decide
    | k+2 => exact (ok k).1
  · rintro (_ | i) hi (_ | j) hj e <;> simp_all [read_entry, inj.eq_iff]
  intro m hm he
  by_contra miss
  obtain ⟨B,hB⟩ := ((Set.finite_le_nat m).preimage inj.injOn).bddAbove
  obtain ⟨n,hn,h2,even⟩ := late B
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  apply hn.not_ge
  apply hB
  change entry (k+2) ≤ m
  apply Nat.sInf_le
  refine ⟨hm, ?_, ?_⟩
  · rw [prefix_eq]
    intro h
    obtain ⟨i,_,e⟩ := List.mem_map.mp h
    exact miss ⟨i+1,by omega,(read_entry i).trans e⟩
  · rw [show (L k).length = k+2 by simp [prefix_eq]]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
      (Nat.dvd_gcd (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp even))
