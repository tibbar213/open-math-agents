import OMAReductions.R_oeis_a329450_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0f6ec1fa0ce72e2475682c2fb8c9a2ad11e610c6/proofs/oeis-a329450.lean (via LTS Wiki, @avivorly)
open OMA.S_oeis_a329450 Finset

private def good (n : ℕ) : Set ℕ :=
  {k | k ∉ pre n ∧ ∀ x ∈ (pre n).drop (n-2), ¬ (x+k).Prime}

private lemma step (n : ℕ) : a n = sInf (good n) := by simp [a, pre, good]

private lemma prefix_list (n : ℕ) : pre n = (List.range n).map a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pre n ++ [sInf (good n)] = _
    rw [List.range_succ, List.map_append, ← ih, ← step]
    rfl

private lemma two (L : List ℕ) (h : L.length ≤ 2) : ∃ x y : ℕ, ∀ z ∈ L, z = x ∨ z = y := by
  rcases L with _ | ⟨u, _ | ⟨v, _ | ⟨w, t⟩⟩⟩
  · exact ⟨0, 0, by simp⟩
  · exact ⟨u, u, by simp⟩
  · exact ⟨u, v, by simp⟩
  · simp at h

-- One of the n+1 candidates from this residue class is still unused.
private lemma bounds (n : ℕ) : a n ∈ good n ∧ a n ≤ 6*n+11 := by
  have len : (pre n).length = n := by simp [prefix_list]
  obtain ⟨x,y,hxy⟩ := two ((pre n).drop (n-2)) (by rw [List.length_drop, len]; omega)
  let f := fun i : ℕ => (3*x+2*y)%6 + 6*(i+1)
  have hf : Function.Injective f := by intro i j h; unfold f at h; omega
  have card : (pre n).toFinset.card < ((range (n+1)).image f).card := by
    rw [card_image_of_injective _ hf, card_range]
    exact Nat.lt_succ_of_le ((List.toFinset_card_le _).trans_eq len)
  obtain ⟨k,hk,fresh⟩ := exists_mem_notMem_of_card_lt_card card
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  have valid : f i ∈ good n := by
    refine ⟨by simpa using fresh, ?_⟩
    intro z hz hp
    unfold f at hp
    rcases hxy z hz with h | h
    · have := hp.eq_one_or_self_of_dvd 2 (by omega)
      omega
    · have := hp.eq_one_or_self_of_dvd 3 (by omega)
      omega
  rw [step]
  rw [mem_range] at hi
  exact ⟨Nat.sInf_mem ⟨_, valid⟩, (Nat.sInf_le valid).trans (by unfold f; omega)⟩

private lemma inj : Function.Injective a := by
  apply Function.Injective.of_lt_imp_ne
  intro i j h e
  apply (bounds j).1.1
  rw [prefix_list]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr h, e⟩


theorem OMA.solution : OMA.R_oeis_a329450_R1.H1 := inj
