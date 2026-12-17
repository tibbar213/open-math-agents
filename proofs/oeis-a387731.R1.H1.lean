import OMAReductions.R_oeis_a387731_R1

-- Source: https://oeis.org/A387731
-- The explicit multiple construction also appears in reductions/oeis-a387731.R1.H3.R2.lean.
open OMA.S_oeis_a387731

private lemma heads (i : ℕ) :
    ∃ p q t, hist i = p :: q :: t ∧ 1 < p ∧ 1 < q ∧ p.Coprime q := by
  induction i with
  | zero => exact ⟨3,2,[1],rfl,by decide,by decide,by decide⟩
  | succ i ih =>
    obtain ⟨p,q,t,h,hp,hq,co⟩ := ih
    rw [hist, h]
    let l := p :: q :: t
    have good : ok l p q (next l) := by
      classical
      unfold l next
      simp only
      split_ifs with hs
      · exact (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2
      apply (Nat.sInf_mem (s := {k | p < k ∧ ok l p q k}) ?_).2
      have big : l.sum < q * (1 + p * l.sum) := by
        apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (by omega : 0 < q))
        have := Nat.le_mul_of_pos_left l.sum (by omega : 0 < p)
        omega
      have := (List.le_sum_of_mem (show p ∈ l from List.mem_cons_self)).trans_lt big
      refine ⟨_,this,by omega,fun e => big.not_ge (List.le_sum_of_mem e),
        co.symm.mul_left ?_,?_⟩
      · rw [Nat.coprime_add_mul_left_left]; exact Nat.coprime_one_left _
      · rwa [Nat.gcd_mul_right_left]
    exact ⟨_,p,q :: t,rfl,good.2.2.2.trans_le
      (Nat.le_of_dvd good.1 (Nat.gcd_dvd_left _ _)),hp,good.2.2.1⟩

theorem OMA.solution : OMA.R_oeis_a387731_R1.H1 := by
  intro n hn
  unfold a
  split
  · exact hn
  obtain ⟨p,q,t,h,hp,-⟩ := heads (n - 3)
  rw [h, List.headD_cons]
  omega
