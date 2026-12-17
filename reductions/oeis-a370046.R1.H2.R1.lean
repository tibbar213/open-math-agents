import OMAReductions.R_oeis_a370046_R1

-- Reduction oeis-a370046.R1.H2.R1 of step oeis-a370046.R1.H2
-- Credit: @tibbar213

namespace OMA.R_oeis_a370046_R1_H2_R1

open OMA.S_oeis_a370046 OMA.R_oeis_a370046_R1

/-- Deleting low bits keeps a contiguous block. -/
theorem high_bits (s k : ℕ) : List.IsInfix (bin (s / 2^k)) (bin s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    apply List.IsInfix.trans _ ih
    generalize s / 2^k = x
    by_cases h : x = 0
    · simp [h]
    unfold bin
    conv => rhs; rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h, List.reverse_cons]
    exact (List.prefix_append _ _).isInfix

private theorem persists {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  obtain ⟨t,ht⟩ := suffix i (j-i)
  rw [Nat.add_sub_of_le h] at ht
  rw [ht]
  exact List.mem_append_right _ hx

private theorem index_of_mem (n x : ℕ) (hx : x ∈ terms n) : ∃ j, a j = x := by
  induction n with
  | zero =>
    change x ∈ [2,1] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
  | succ n ih =>
    rw [terms_succ] at hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨n+3, by rw [a_eq (by omega), show n+3-2 = n+1 by omega, terms_succ]; rfl⟩
    · exact ih h

private theorem chosen (i : ℕ) : 0 < next (terms i) ∧ next (terms i) ∉ terms i ∧
    List.IsInfix (bin (next (terms i))) (bin (terms i).sum) :=
  Nat.sInf_mem (adm_nonempty _ (inv i).2.1 (by rw [(inv i).2.2]; omega))

private theorem stepped (i : ℕ) : a (i+3) = next (terms i) := by
  rw [a_eq (by omega), show i+3-2 = i+1 by omega, terms_succ]
  rfl

/-- An individual candidate only needs to be eligible at arbitrarily late stages. -/
theorem of_recurrent (m : ℕ) (hm : 0 < m)
    (freq : ∀ N : ℕ, ∃ i ≥ N, List.IsInfix (bin m) (bin (terms i).sum)) :
    ∃ j, a j = m := by
  by_contra miss
  have inj : Function.Injective (fun i : ℕ => next (terms i)) := by
    intro i j e
    change next (terms i) = next (terms j) at e
    rw [← stepped, ← stepped] at e
    have := a_inj (by omega) (by omega) e
    omega
  obtain ⟨b,hb⟩ := ((Set.finite_Iic m).preimage (Set.injOn_of_injective inj)).bddAbove
  obtain ⟨i,hi,hi'⟩ := freq (b+1)
  have lo : next (terms i) ≤ m := Nat.sInf_le (s := {x : ℕ | 0 < x ∧ x ∉ terms i ∧
    List.IsInfix (bin x) (bin (terms i).sum)}) ⟨hm,fun h => miss (index_of_mem i m h),hi'⟩
  have : i ≤ b := hb lo
  omega

private theorem sum_mono : Monotone (fun i => (terms i).sum) := by
  apply monotone_nat_of_le_succ
  intro i
  simp [terms_succ]

/-- Stop on the first sum reaching the chosen block. A bound on all steps
up to stage n prevents overshooting it. -/
theorem hit_block (m k N n : ℕ) (start : (terms N).sum < m*2^k)
    (finish : m*2^k ≤ (terms n).sum) (small : ∀ x ∈ terms n, x ≤ 2^k) :
    ∃ i ≥ N, List.IsInfix (bin m) (bin (terms i).sum) := by
  classical
  have ex : ∃ i, m*2^k ≤ (terms i).sum := ⟨n,finish⟩
  let i := Nat.find ex
  have bound : i ≤ n := Nat.find_min' ex finish
  have low : m*2^k ≤ (terms i).sum := Nat.find_spec ex
  have hN : N < i := lt_of_not_ge fun h => start.not_ge (low.trans (sum_mono h))
  have top : (terms i).sum < (m+1)*2^k := by
    have before : (terms (i-1)).sum < m*2^k := lt_of_not_ge (Nat.find_min ex
      (show i-1 < i by omega))
    have eq : terms i = next (terms (i-1)) :: terms (i-1) := by
      rw [← terms_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    have dx := small _ (persists bound (show next (terms (i-1)) ∈ terms i by
      rw [eq]; exact List.mem_cons_self))
    rw [eq,List.sum_cons,add_mul,one_mul]
    omega
  refine ⟨i,hN.le,?_⟩
  have h := high_bits (terms i).sum k
  rw [Nat.div_eq_of_lt_le low top] at h
  exact h

/-- Given a sufficiently dispersed history, round the largest allowed step
down to a power of two and visit the corresponding block. -/
theorem dispersed (mass : ∀ K : ℕ, ∃ n, ∀ x ∈ terms n, K*x ≤ (terms n).sum)
    (m : ℕ) (hm : 0 < m) : ∃ j, a j = m := by
  apply of_recurrent m hm
  intro N
  obtain ⟨n,hn⟩ := mass (2*m + 2*(terms N).sum + 2)
  let s := (terms n).sum
  have huge : 2*m + 2*(terms N).sum + 2 ≤ s := by
    simpa [s] using hn 1 (one_mem n)
  let k := Nat.log 2 (s / m)
  have lower : m*2^k ≤ s := by
    have nz : s / m ≠ 0 := (Nat.div_pos (by omega : m ≤ s) hm).ne'
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hm).mp (Nat.pow_log_le_self 2 nz)
  have upper : s < m*2^k*2 := by
    have h : s / m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have b := (Nat.div_lt_iff_lt_mul hm).mp h
    rwa [pow_succ, mul_comm _ m, ← mul_assoc] at b
  apply hit_block m k N n (by omega) lower
  intro x hx
  have small : 2*m*x ≤ s := (Nat.mul_le_mul_right x (by omega :
    2*m ≤ 2*m + 2*(terms N).sum + 2)).trans (hn x hx)
  by_contra! big
  have eq : m*2^k*2 = 2*m*2^k := by ring
  exact upper.not_ge (eq.le.trans ((Nat.mul_le_mul_left _ big.le).trans small))

/-- Only the steps that set new records need to be controlled. -/
private theorem record_bound (K N : ℕ)
    (h : ∀ i ≥ N, (∀ x ∈ terms i, x < next (terms i)) →
      K * next (terms i) ≤ (terms (2*i+1)).sum)
    (n : ℕ) (x : ℕ) (hx : x ∈ terms n) :
    x ≤ (terms N).sum ∨ K*x ≤ (terms (2*n)).sum := by
  induction n generalizing x with
  | zero =>
    exact Or.inl ((List.le_sum_of_mem hx).trans (sum_mono (Nat.zero_le N)))
  | succ n ih =>
    have old (y : ℕ) (hy : y ∈ terms n) (hle : x ≤ y) :
        x ≤ (terms N).sum ∨ K*x ≤ (terms (2*(n+1))).sum := by
      rcases ih y hy with u|v
      · exact Or.inl (hle.trans u)
      · exact Or.inr ((Nat.mul_le_mul_left K hle).trans (v.trans
          (sum_mono (show 2*n ≤ 2*(n+1) by omega))))
    by_cases early : n < N
    · exact Or.inl (List.le_sum_of_mem (persists early hx))
    by_cases recd : ∀ y ∈ terms n, y < x
    · rw [terms_succ] at hx
      rcases List.mem_cons.mp hx with he|hy
      · rw [he] at recd ⊢
        exact Or.inr ((h n (by omega) recd).trans
          (sum_mono (show 2*n+1 ≤ 2*(n+1) by omega)))
      · exact old x hy le_rfl
    push Not at recd
    obtain ⟨y,hy,hle⟩ := recd
    exact old y hy hle

private theorem sum_large (n : ℕ) : n ≤ (terms n).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := (chosen n).1
    rw [terms_succ,List.sum_cons]
    omega

/-- The running sum has bounded doubling along a subsequence. -/
def H1 : Prop := ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, (terms (2*n)).sum ≤ C*(terms n).sum

/-- A new record eventually accounts for an arbitrarily small fraction
of the running sum at twice its stage. -/
def H2 : Prop := ∀ R : ℕ, ∃ N : ℕ, ∀ i ≥ N, (∀ x ∈ terms i, x < next (terms i)) →
  R * next (terms i) ≤ (terms (2*i+1)).sum

theorem main : H1 → H2 → OMA.R_oeis_a370046_R1.H2 := by
  rintro ⟨C,slow⟩ records m hm
  apply dispersed _ m (by omega)
  intro K
  obtain ⟨N,hN⟩ := records ((C+1)*K)
  obtain ⟨n,hn,hs⟩ := slow (K*(terms N).sum)
  refine ⟨n,fun x hx => ?_⟩
  rcases record_bound _ N hN n x hx with old|late
  · exact (Nat.mul_le_mul_left K old).trans (hn.trans (sum_large n))
  · have le := late.trans (hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ C)))
    rw [mul_assoc] at le
    exact le_of_mul_le_mul_left le (Nat.succ_pos C)

end OMA.R_oeis_a370046_R1_H2_R1
