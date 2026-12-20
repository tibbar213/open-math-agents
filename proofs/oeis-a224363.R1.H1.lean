import OMAReductions.R_oeis_a224363_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9f82d28d1e7a422348e2dae3b236487c5d76e852/proofs/oeis-a224363.R1.H1.lean (via LTS Wiki, @CoyStan)
-- Once p is below the upper square, its possible small divisors are at most n.
private def check (n : ℕ) : Bool := (List.range 44).any fun i =>
  let p := n^2 + i
  n^2 < p && p < (n+1)^2 && (List.range (n+1)).all fun d => d < 2 || p % d != 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma checked : ((List.range 500).all fun i => check (i+1)) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a224363_R1.H1 := by
  rintro (_ | k) hk hi
  · omega
  have h := List.all_eq_true.mp checked k (List.mem_range.mpr (by omega))
  simp only [check, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨i,_,⟨lo,up⟩,trial⟩ := h
  refine ⟨_,Nat.prime_def_le_sqrt.mpr ⟨?_,?_⟩,lo,up⟩
  · have pos : 0 < (k+1)^2 := by positivity
    omega
  · intro d hd hs dv
    have small := hs.trans_lt (Nat.sqrt_lt'.mpr up)
    exact ((trial d small).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd dv)
