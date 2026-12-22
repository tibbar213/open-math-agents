import OMAStatements.S_oeis_a344162
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0c16813a6527cdba92c0750339e91367240dd89/proofs/oeis-a344162.lean
import Mathlib

namespace OMA.P_oeis_a344162

open OMA.S_oeis_a344162

theorem sp_succ (n : ℕ) : sp (n + 1) = sp n + if sMem n then 1 else 0 := by
  unfold sp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem tp_succ (n : ℕ) : tp (n + 1) = tp n + if tMem n then 1 else 0 := by
  unfold tp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

-- Both prefix counts follow from the same division into blocks of three.
theorem counts (n : ℕ) : tp n = n / 3 ∧ sp n = n - 1 - n / 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sp_succ, tp_succ, ih.1, ih.2]
    by_cases h : n % 3 = 2
    · rw [if_pos (show tMem n from h), if_neg (show ¬ sMem n from fun e => e.2 h)]
      omega
    · rw [if_neg (show ¬ tMem n from h)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · decide
      · rw [if_pos (show sMem n from ⟨hn,h⟩)]
        omega

theorem w_t (j : ℕ) : w (3 * j + 2) = 1 :: w j := by
  rcases j with _ | k
  · simp [w]
  · rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, w,
      if_neg (by simp only [sMem]; omega), show (3 * k + 2) + 3 = 3 * (k + 1) + 2 by ring,
      (counts _).1, show (3*(k+1)+2)/3 = k+1 by omega]

theorem w_s1 (j : ℕ) : w (3 * j + 1) = 0 :: w (2 * j) := by
  rcases j with _ | k
  · simp [w]
  · rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring, w,
      if_pos (by simp only [sMem]; omega), show (3 * k + 1) + 3 = 3 * (k + 1) + 1 by ring,
      (counts _).2, show 3*(k+1)+1-1-(3*(k+1)+1)/3 = 2*(k+1) by omega]

theorem w_s3 (j : ℕ) : w (3 * j + 3) = 0 :: w (2 * j + 1) := by
  rw [show 3 * j + 3 = (3 * j) + 3 by ring, w,
    if_pos (by simp only [sMem]; omega), (counts _).2,
    show 3*j+3-1-(3*j+3)/3 = 2*j+1 by omega]

theorem cases3 (m : ℕ) : m = 0 ∨ (∃ j, m = 3 * j + 1) ∨ (∃ j, m = 3 * j + 2) ∨
    (∃ j, m = 3 * j + 3) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · exact Or.inl h
  let j := (m-1)/3
  have e : m = 3*j+1 ∨ m = 3*j+2 ∨ m = 3*j+3 := by unfold j; omega
  rcases e with e | e | e
  · exact .inr (.inl ⟨j,e⟩)
  · exact .inr (.inr (.inl ⟨j,e⟩))
  · exact .inr (.inr (.inr ⟨j,e⟩))

theorem w_bin (m : ℕ) : ∀ x ∈ w m, x < 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases cases3 m with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [w]
    · rw [w_s1, List.forall_mem_cons]; exact ⟨by decide, ih _ (by omega)⟩
    · rw [w_t, List.forall_mem_cons]; exact ⟨by decide, ih _ (by omega)⟩
    · rw [w_s3, List.forall_mem_cons]; exact ⟨by decide, ih _ (by omega)⟩

theorem w_inj : ∀ i j : ℕ, w i = w j → i = j := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro j h
    rcases cases3 i with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases cases3 j with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [w_s1, w_t, w_s3, List.cons.injEq, true_and] at h <;>
    first
    | rfl
    | (simp [w] at h)
    | (simp at h)
    | (have := ih _ (by omega) _ h; omega)

theorem w_surj : ∀ u : List ℕ, (∀ x ∈ u, x < 2) → ∃ j, w j = u := by
  intro u
  induction u with
  | nil => intro _; exact ⟨0, by simp [w]⟩
  | cons x u ih =>
    intro hu
    obtain ⟨k, hk⟩ := ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
    have hx : x < 2 := hu x List.mem_cons_self
    interval_cases x
    · rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨3 * j + 1, by rw [w_s1, show 2 * j = k by omega, hk]⟩
      · exact ⟨3 * j + 3, by rw [w_s3, show 2 * j + 1 = k by omega, hk]⟩
    · exact ⟨3 * k + 2, by rw [w_t, hk]⟩

theorem bin_form (n : ℕ) (hn : 1 ≤ n) : ∃ u : List ℕ, (Nat.digits 2 n).reverse = 1 :: u ∧
    ∀ x ∈ u, x < 2 := by
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  have hlast := Nat.getLast_digit_ne_zero 2 (show n ≠ 0 by omega)
  have hlt : (Nat.digits 2 n).getLast hne < 2 := Nat.digits_lt_base (by norm_num) (List.getLast_mem hne)
  refine ⟨(Nat.digits 2 n).dropLast.reverse, ?_, ?_⟩
  · conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append]
    congr 1
    omega
  · intro x hx
    rw [List.mem_reverse] at hx
    exact Nat.digits_lt_base (by norm_num) (List.dropLast_subset _ hx)

-- For a binary expansion beginning in 1, the tail index determines
-- the full index uniquely by injectivity of w.
theorem position {n j : ℕ} (h : (Nat.digits 2 n).reverse = 1 :: w j) :
    a n = 3*j+2 := by
  have hm : 3*j+2 ∈ {m : ℕ | 1 ≤ m ∧ w m = (Nat.digits 2 n).reverse} :=
    ⟨by omega,by rw [w_t,h]⟩
  have hw : w (a n) = (Nat.digits 2 n).reverse := (Nat.sInf_mem ⟨_,hm⟩).2
  exact w_inj _ _ (hw.trans hm.2.symm)

theorem index {n j : ℕ} (h : (Nat.digits 2 n).reverse = 1 :: w j) :
    (a n - 2) / 3 = j := by
  rw [position h]
  omega

theorem mod3 (n : ℕ) (hn : 1 ≤ n) : a n % 3 = 2 := by
  obtain ⟨u, hu, bu⟩ := bin_form n hn
  obtain ⟨j, rfl⟩ := w_surj u bu
  rw [position hu]
  omega

theorem sol : type_of% @OMA.S_oeis_a344162.main := by
  refine ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro n hn m hm e
    obtain ⟨u,hu,bu⟩ := bin_form n hn
    obtain ⟨v,hv,bv⟩ := bin_form m hm
    obtain ⟨j,rfl⟩ := w_surj u bu
    obtain ⟨k,rfl⟩ := w_surj v bv
    have eq : j = k := (index hu).symm.trans (e.trans (index hv))
    exact Nat.digits_inj_iff.1 (List.reverse_inj.mp (by rw [hu,hv,eq]))
  · intro j _
    let L := (w j).reverse ++ [1]
    have hd : Nat.digits 2 (Nat.ofDigits 2 L) = L := by
      apply Nat.digits_ofDigits 2 (by decide)
      · intro x hx
        simp only [L,List.mem_append,List.mem_reverse,List.mem_singleton] at hx
        exact hx.elim (w_bin j x) (by rintro rfl; decide)
      · simp [L]
    refine ⟨Nat.ofDigits 2 L,?_,index (j := j) (by simp [hd,L])⟩
    exact Nat.pos_of_ne_zero fun e => by simp [e,L] at hd

end OMA.P_oeis_a344162

theorem OMA.solution : type_of% @OMA.S_oeis_a344162.main := OMA.P_oeis_a344162.sol
