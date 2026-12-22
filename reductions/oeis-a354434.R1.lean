import OMAStatements.S_oeis_a354434

/-
A354434. First appearances of prime divisors force long dilated intervals.
If q is new at a term qt, every neighbor that shares a factor with qt
already shares one with t. Thus t,2t,...,(q-1)t have all been used.
Prime divisors cannot be bounded, since then one fixed factorial times
an unseen prime would be a legal candidate forever.

In particular every positive integer has arbitrarily large multiples
among the terms. This proves H1. H2 is the remaining local question.
-/
namespace OMA.R_oeis_a354434_R1
open OMA.S_oeis_a354434 Finset

/-- Each prime occurs as a divisor arbitrarily late. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n > B, p ∣ a (n+1)

/-- Does recurrent divisibility propagate to the whole incoming neighborhood? -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (∀ B : ℕ, ∃ n > B, p ∣ a (n+1)) →
  ∀ B : ℕ, ∃ n > B, ∀ j < n, Adj (cell j) (cell n) → a (j+1) ≠ 1 → p ∣ a (j+1)

lemma len (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma step (n : ℕ) : a (n+1) = OMA.S_oeis_a354434.next (terms n) := by
  unfold a
  rw [terms, List.getD_append_right _ _ _ _ (by simp [len])]
  simp [len]

lemma lookup {i n : ℕ} (hi : i < n) : (terms n).getD i 0 = a (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · rw [terms, List.getD_append _ _ _ _ (by simpa [len] using h)]
      exact ih h
    · have : i = n := by omega
      subst i
      rfl

lemma used {n m : ℕ} : m ∈ terms n ↔ ∃ j < n, a (j+1) = m := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms, List.mem_append, ih, Nat.exists_lt_succ_right, step n]
    simp [eq_comm, or_comm]

lemma shared {u v d : ℕ} (hu : 0 < u) (hd : 1 < d) (hu' : d ∣ u) (hv' : d ∣ v) :
    1 < Nat.gcd u v :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hu) (Nat.dvd_gcd hu' hv'))

lemma legal (n : ℕ) : IsLeast {m : ℕ | 0 < m ∧ m ∉ terms n ∧
    ∀ j < n, Adj (cell j) (cell n) → a (j+1) ≠ 1 → 1 < Nat.gcd m (a (j+1))} (a (n+1)) := by
  let S := {m : ℕ | 0 < m ∧ m ∉ terms n ∧
    ∀ j < n, Adj (cell j) (cell n) → a (j+1) ≠ 1 → 1 < Nat.gcd m (a (j+1))}
  let M := (range n).sup (fun j => a (j+1))
  have bound (j : ℕ) (hj : j < n) : a (j+1) ≤ M :=
    le_sup (f := fun j => a (j+1)) (mem_range.mpr hj)
  have nonempty : S.Nonempty := by
    let x := (M+2).factorial
    have hx : 0 < x := Nat.factorial_pos _
    have big : M+2 ≤ x := Nat.le_of_dvd hx (Nat.dvd_factorial (by omega) le_rfl)
    refine ⟨x, hx, ?_, ?_⟩
    · intro h
      obtain ⟨j,hj,e⟩ := used.mp h
      have := bound j hj
      omega
    · intro j hj _ hne
      have := bound j hj
      by_cases hz : a (j+1) = 0
      · rw [hz, Nat.gcd_zero_right]
        omega
      exact shared hx (show 1 < a (j+1) by omega) (Nat.dvd_factorial (by omega) (by omega)) dvd_rfl
  have eq : a (n+1) = sInf S := by
    rw [step, OMA.S_oeis_a354434.next, len]
    congr 1
    ext m
    simp only [S, Set.mem_ofPred_eq]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h j hj => by simpa only [lookup hj] using h j hj,
       fun h j hj => by simpa only [lookup hj] using h j hj⟩
  rw [eq]
  exact isLeast_csInf nonempty

lemma inj : Function.Injective (fun n => a (n+1)) :=
  .of_lt_imp_ne fun i j h e => (legal j).1.2.1 (used.mpr ⟨i,h,e⟩)

lemma late (m : ℕ) : ∃ N : ℕ, ∀ n > N, m < a (n+1) := by
  obtain ⟨N,hN⟩ := ((Set.finite_Iic m).preimage inj.injOn).bddAbove
  exact ⟨N,fun n hn => lt_of_not_ge fun h => hn.not_ge (hN h)⟩

/-- Some term has a prime divisor above any prescribed bound. -/
theorem unbounded_primes (B : ℕ) : ∃ q > B, q.Prime ∧ ∃ n, q ∣ a (n+1) := by
  by_contra! h
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (B+1)
  let x := q * B.factorial
  have hx : 0 < x := Nat.mul_pos hprime.pos (Nat.factorial_pos _)
  obtain ⟨N,hN⟩ := late x
  apply (hN (N+1) (by omega)).not_ge
  apply (legal (N+1)).2
  refine ⟨hx, ?_, ?_⟩
  · intro he
    obtain ⟨j,_,ej⟩ := used.mp he
    exact h q hq hprime j (ej.symm ▸ (dvd_mul_right q B.factorial))
  · intro j _ _ hne
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hne
    have small : r ≤ B := le_of_not_gt fun e => h r e hr j hd
    exact shared hx hr.one_lt ((Nat.dvd_factorial hr.pos small).trans (dvd_mul_left _ q)) hd

/-- At the first term divisible by q, remove q without losing any shared factor. -/
theorem dilation (B : ℕ) : ∃ t : ℕ, 0 < t ∧ ∀ k : ℕ, 0 < k → k ≤ B →
    ∃ n, a (n+1) = k*t := by
  classical
  obtain ⟨q,hq,hprime,occ⟩ := unbounded_primes B
  let i := Nat.find occ
  obtain ⟨t,ht⟩ := Nat.find_spec occ
  change a (i+1) = q*t at ht
  have hp := (legal i).1.1
  have htpos : 0 < t := Nat.pos_of_ne_zero fun e => by simp [ht,e] at hp
  refine ⟨t, htpos, fun k hk hb => ?_⟩
  by_cases old : k*t ∈ terms i
  · obtain ⟨n,_,e⟩ := used.mp old
    exact ⟨n,e⟩
  have small : k*t < a (i+1) := ht.symm ▸ Nat.mul_lt_mul_of_pos_right (hb.trans_lt hq) htpos
  apply False.elim (small.not_ge ((legal i).2 ⟨Nat.mul_pos hk htpos,old,?_⟩))
  intro j hj ha hn
  have big := (legal i).1.2.2 j hj ha hn
  obtain ⟨r,hr,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp (show ¬ (a (i+1)).Coprime (a (j+1)) from ne_of_gt big)
  rw [ht] at h1
  have rt : r ∣ t := by
    rcases hr.dvd_mul.mp h1 with h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq hr hprime).mp h
      exact (Nat.find_min occ hj (eq ▸ h2)).elim
    exact h
  exact shared (Nat.mul_pos hk htpos) hr.one_lt (rt.trans (dvd_mul_left t k)) h2

/-- Every positive integer divides terms at arbitrarily late indices. -/
theorem multiples (m : ℕ) (hm : 0 < m) (B : ℕ) : ∃ n > B, m ∣ a (n+1) := by
  let M := (range (B+1)).sup (fun j => a (j+1))
  let k := m * (M+1)
  have hl : M < k := by unfold k; exact Nat.le_mul_of_pos_left _ hm
  obtain ⟨t,ht,h⟩ := dilation k
  obtain ⟨n,hn⟩ := h k (by omega) le_rfl
  have big : k ≤ a (n+1) := by rw [hn]; exact Nat.le_mul_of_pos_right _ ht
  refine ⟨n, ?_, by rw [hn]; exact (dvd_mul_right m _).trans (dvd_mul_right k _)⟩
  by_contra! e
  have : a (n+1) ≤ M := le_sup (f := fun j => a (j+1)) (mem_range.mpr (by omega))
  omega

theorem recurrent : H1 := fun p hp => multiples p hp.pos

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354434.main := by
  intro recurs spread m hm
  by_contra miss
  obtain ⟨N,hN⟩ := late m
  have test (n : ℕ) (hn : N < n)
      (h : ∀ j < n, Adj (cell j) (cell n) → a (j+1) ≠ 1 → 1 < m.gcd (a (j+1))) : False := by
    apply (hN n hn).not_ge
    refine (legal n).2 ⟨hm, fun old => ?_, h⟩
    obtain ⟨i,_,e⟩ := used.mp old
    exact miss ⟨i+1, Nat.le_add_left _ _, e⟩
  by_cases he : m = 1
  · have h : 1 ∉ terms 0 := by simp [terms]
    have hle : a (0+1) ≤ 1 := (legal 0).2 ⟨Nat.one_pos,h,fun j hj => by omega⟩
    exact miss ⟨1, le_rfl, (le_antisymm hle (legal 0).1.1).trans he.symm⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  obtain ⟨n,hn,good⟩ := spread p hp (recurs p hp) N
  exact test n hn fun j hj ha hne => shared hm hp.one_lt hd (good j hj ha hne)

theorem of_neighborhoods : H2 → type_of% @OMA.S_oeis_a354434.main := main recurrent

/-- Conversely, a sufficiently large power of p forces a neighborhood of p-multiples. -/
theorem of_powers (powers : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ n, a (n+1) = p^k) : H2 := by
  intro p hp _ B
  let M := (range (B+1)).sup (fun j => a (j+1))
  obtain ⟨n, hn⟩ := powers p hp M
  have hbig : M < a (n+1) := by
    rw [hn]
    exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le _)
  refine ⟨n, ?_, ?_⟩
  · by_contra! e
    exact hbig.not_ge (le_sup (f := fun j => a (j+1)) (mem_range.mpr (by omega)))
  · intro j hj ha he
    have hg := (legal n).1.2.2 j hj ha he
    rw [hn] at hg
    obtain ⟨r,hr,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp
      (show ¬ (p^M).Coprime (a (j+1)) from ne_of_gt hg)
    have e := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
    exact e ▸ h2

theorem neighborhood_iff : H2 ↔ (∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  refine ⟨of_neighborhoods, fun all => of_powers ?_⟩
  intro p hp k
  obtain ⟨n, hn, h⟩ := all (p^k) (pow_pos hp.pos k)
  exact ⟨n-1, by rwa [Nat.sub_add_cancel hn]⟩

end OMA.R_oeis_a354434_R1
