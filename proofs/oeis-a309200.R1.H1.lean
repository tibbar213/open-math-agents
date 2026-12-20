import OMAReductions.R_oeis_a309200_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0f6ec1fa0ce72e2475682c2fb8c9a2ad11e610c6/proofs/oeis-a309200.lean (via LTS Wiki, @AssamTx)
open OMA.S_oeis_a309200

private lemma recurrence (n : ℕ) :
    (n + 2) * catalan (n+1) = 2 * (2*n+1) * catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n+1), ← succ_mul_catalan_eq_centralBinom n] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  nlinarith only [h]

private lemma pos (n : ℕ) : 0 < catalan n := by
  have h := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom] at h
  exact Nat.pos_of_mul_pos_left h

private lemma past (n x : ℕ) : x ∈ used n ↔ ∃ i < n, a i = x := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    change (x = a n ∨ x ∈ used n) ↔ _
    rw [ih, Nat.exists_lt_succ_right, show x = a n ↔ a n = x from eq_comm, or_comm]

private lemma picked (n : ℕ) : a n ∈ candidates n (used n) := by
  have inc : StrictMono (fun k => catalan (k+1)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have h := Nat.mul_lt_mul_of_pos_right
      (show k+1+2 < 2*(2*(k+1)+1) by omega) (pos (k+1))
    rw [← recurrence] at h
    exact Nat.lt_of_mul_lt_mul_left h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply Nat.sInf_mem
    refine ⟨catalan (n+1), pos _, dvd_rfl, ?_⟩
    rw [past]
    rintro ⟨j, hj, eq⟩
    have h := Nat.le_of_dvd (pos _) (ih j hj).2.1
    rw [eq] at h
    exact (inc hj).not_ge h

private lemma inj : Function.Injective a :=
  Function.Injective.of_lt_imp_ne fun i j h e =>
    (picked j).2.2 ((past j _).mpr ⟨i, h, e⟩)

theorem OMA.solution : OMA.R_oeis_a309200_R1.H1 := inj
