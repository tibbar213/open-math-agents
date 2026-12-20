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

theorem OMA.solution : OMA.R_oeis_a309200_R1.H2 := by
  apply Set.ext
  intro m
  constructor
  · rintro ⟨i, rfl⟩
    exact (picked i).1
  change 0 < m → m ∈ Set.range a
  intro hm
  by_contra miss
  obtain ⟨B,hB⟩ := ((Set.finite_le_nat m).preimage inj.injOn).bddAbove
  let n := 6*m*(B+1)-3
  have big : B < n := by
    have h := Nat.mul_le_mul_right (B+1) (show 6 ≤ 6*m by omega)
    unfold n
    omega
  have hd : 6*m ∣ (n+1)+2 := ⟨B+1, by unfold n; omega⟩
  have diff : (n+1)+2 ∣ 6*catalan (n+1) := by
    refine ⟨4*catalan (n+1)-catalan (n+2), ?_⟩
    rw [Nat.mul_sub, recurrence (n+1)]
    have h : (n+1+2)*(4*catalan (n+1)) = 2*(2*(n+1)+1)*catalan (n+1)+6*catalan (n+1) := by ring
    omega
  apply big.not_ge
  apply hB
  change a n ≤ m
  apply Nat.sInf_le
  refine ⟨hm, (Nat.mul_dvd_mul_iff_left (by decide : 0 < 6)).mp (hd.trans diff), ?_⟩
  rw [past]
  rintro ⟨i, _, hi⟩
  exact miss ⟨i, hi⟩
