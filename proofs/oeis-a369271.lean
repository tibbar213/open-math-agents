import OMAStatements.S_oeis_a369271

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9f82d28d1e7a422348e2dae3b236487c5d76e852/proofs/oeis-a369271.lean (via LTS Wiki, @Robertboy18)
open OMA.S_oeis_a369271

private lemma least (n : ℕ) (hn : 0 < n) : (lp n).Prime ∧ ¬ lp n ∣ n := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (n+1)
  exact Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ ¬ q ∣ n})
    ⟨p,prime,fun h => hp.not_gt (Nat.lt_succ_of_le (Nat.le_of_dvd hn h))⟩

private lemma spec (k : ℕ) : a (k+1) ∈ {m | 0 < m ∧ m ∉ terms k ∧ lp (k+1) ∣ m} := by
  have hp := (least (k+1) (by omega)).1.pos
  let x := lp (k+1)*((terms k).sum+1)
  have hx : (terms k).sum < x := Nat.le_mul_of_pos_left _ hp
  exact Nat.sInf_mem ⟨x,by omega,fun h => hx.not_ge (List.le_sum_of_mem h),dvd_mul_right _ _⟩

private lemma history (k m : ℕ) : m ∈ terms k ↔ ∃ i < k, a (i+1) = m := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    change m ∈ a (k+1) :: terms k ↔ _
    rw [List.mem_cons, ih, Nat.exists_lt_succ_right,
      show m = a (k+1) ↔ a (k+1) = m from eq_comm, or_comm]

private lemma inj : Function.Injective (fun i => a (i+1)) :=
  Function.Injective.of_lt_imp_ne fun i j h e => (spec j).2.1 ((history j _).mpr ⟨i,h,e⟩)

-- All smaller primes divide the factorial and q divides neither factor.
private lemma special {q : ℕ} (hq : q.Prime) (t : ℕ) :
    lp ((q-1).factorial*(q*t+1)) = q := by
  let n := (q-1).factorial*(q*t+1)
  have hn : 0 < n := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  have nd : ¬ q ∣ n := by
    intro d
    rcases hq.dvd_mul.mp d with h | h
    · rw [hq.dvd_factorial] at h
      have := hq.two_le
      omega
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q t)).mp h)
  have le : lp n ≤ q := Nat.sInf_le ⟨hq,nd⟩
  obtain ⟨p,h⟩ := least n hn
  exact le.antisymm (le_of_not_gt fun lt => h (dvd_mul_of_dvd_left (p.dvd_factorial.mpr (by omega)) _))

theorem OMA.solution : type_of% @OMA.S_oeis_a369271.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | k) h
    · exact (Nat.not_succ_le_zero _ h).elim
    exact (least (k+1) h).1.two_le.trans (Nat.le_of_dvd (spec k).1 (spec k).2.2)
  · rintro (_ | i) hi (_ | j) hj e <;> simp_all [show ∀ i j, a (i+1) = a (j+1) ↔ i = j from fun _ _ => inj.eq_iff]
  intro m hm
  change 2 ≤ m at hm
  by_contra miss
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨B,hB⟩ := ((Set.finite_le_nat m).preimage inj.injOn).bddAbove
  let k := (q-1).factorial*(q*(B+1)+1)-1
  have h := Nat.le_mul_of_pos_left (q*(B+1)+1) (Nat.factorial_pos (q-1))
  have := Nat.le_mul_of_pos_left (B+1) hq.pos
  have eq : k+1 = (q-1).factorial*(q*(B+1)+1) := by unfold k; omega
  have fresh : m ∉ terms k := by
    rw [history]
    rintro ⟨i,_,e⟩
    exact miss ⟨i+1,by simp,e⟩
  have bound : a (k+1) ≤ m := Nat.sInf_le ⟨by omega,fresh,by rwa [eq,special hq]⟩
  have : k ≤ B := hB bound
  omega
