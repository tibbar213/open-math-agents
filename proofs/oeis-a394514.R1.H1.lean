import OMAReductions.R_oeis_a394514_R1

-- Source: https://oeis.org/A394514
-- Uses the common prefix argument of the previous proof and desk note 1214832.
open OMA.S_oeis_a394514

private lemma step (l : List ℕ) (h : 1 < l.getD 0 0) :
    next l ∉ l ∧ 1 < next l := by
  let q := l.getD 0 0
  let p := l.getD 1 0
  have high : p + l.sum < q * (p + l.sum + 1) :=
    Nat.lt_succ_self _ |>.trans_le (Nat.le_mul_of_pos_left _ (by unfold q; omega))
  have avail : {m | p < m ∧ m ∉ l ∧ 1 < Nat.gcd m q}.Nonempty :=
    ⟨_, (Nat.le_add_right _ _).trans_lt high,
      fun e => high.not_ge ((List.le_sum_of_mem e).trans (Nat.le_add_left _ _)),
      by rwa [Nat.gcd_mul_right_left]⟩
  unfold next
  simp only
  split_ifs with g
  · have a := Nat.findGreatest_of_ne_zero
      (P := fun m => 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m q) rfl g
    exact ⟨a.2.1,a.2.2.trans_le (Nat.gcd_le_left _ a.1)⟩
  · obtain ⟨u,v,w⟩ := Nat.sInf_mem avail
    exact ⟨v,w.trans_le (Nat.gcd_le_left _ (Nat.zero_le _ |>.trans_lt u))⟩

private lemma invariants (k : ℕ) : (terms k).Nodup ∧ (∀ z ∈ terms k, 1 ≤ z) ∧
    1 < (terms k).getD 0 0 ∧ (terms k).length = k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨nd,pos,head,len⟩ := ih
    obtain ⟨fresh,gt⟩ := step _ head
    rw [terms]
    refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,?_,by simpa using gt,by simp [len]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact gt.le
    · exact pos _ hz

private lemma readAt (n k : ℕ) (h : n ≤ k) :
    a n = (terms k).reverse[n-1]'(by rw [List.length_reverse,(invariants k).2.2.2]; omega) := by
  rw [← List.getD_eq_getElem _ 0]
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [terms,List.reverse_cons,List.getD_append _ _ _ _
      (by rw [List.length_reverse,(invariants k).2.2.2]; omega),ih]

theorem OMA.solution : OMA.R_oeis_a394514_R1.H1 := by
  refine ⟨fun n _ => ?_, fun i hi j hj h => ?_⟩
  · change 1 ≤ a n
    rw [readAt n n le_rfl]
    exact (invariants n).2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
  · change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [readAt i _ (le_max_left i j),readAt j _ (le_max_right i j)] at h
    have := (List.Nodup.getElem_inj_iff (List.nodup_reverse.mpr (invariants (max i j)).1)).mp h
    omega
