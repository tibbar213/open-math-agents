import OMAStatements.S_oeis_a329405

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0f6ec1fa0ce72e2475682c2fb8c9a2ad11e610c6/proofs/oeis-a329450.lean (via LTS Wiki, @avivorly)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9811475aebb6c9fd5feca5ca3515844e1ac8ab0/proofs/oeis-a329405.lean (via LTS Wiki, @avivorly)
open OMA.S_oeis_a329405 Finset

private noncomputable def b (i : ℕ) := a (i+1)

private def good (n : ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ k ∉ pre n ∧ ∀ x ∈ (pre n).drop (n-2), ¬ (x+k).Prime}

private lemma step (n : ℕ) : b n = sInf (good n) := by simp [b, a, pre, good]

private lemma prefix_list (n : ℕ) : pre n = (List.range n).map b := by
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
private lemma bounds (n : ℕ) : b n ∈ good n ∧ b n ≤ 6*n+11 := by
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
    refine ⟨by unfold f; omega, by simpa using fresh, ?_⟩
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

private lemma inj : Function.Injective b := by
  apply Function.Injective.of_lt_imp_ne
  intro i j h e
  apply (bounds j).1.2.1
  rw [prefix_list]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr h, e⟩

private lemma surj (m : ℕ) (hm : 1 ≤ m) : ∃ n, b n = m := by
  by_contra miss
  obtain ⟨B,hB⟩ := ((Set.finite_le_nat (m+4^13)).preimage inj.injOn).bddAbove
  have large (n : ℕ) (hn : B < n) : m+4^13 < b n :=
    lt_of_not_ge fun h => hn.not_ge (hB (show n ∈ b ⁻¹' {i | i ≤ m+4^13} from h))
  -- Each disjoint pair in the tail must block m at the very next step.
  have block (i : ℕ) : ∃ j, B+2*i < j ∧ j ≤ B+2*i+2 ∧ (b j+m).Prime := by
    let n := B+2*i+3
    by_contra! none
    have valid : m ∈ good n := by
      refine ⟨hm, ?_, ?_⟩
      · rw [prefix_list]
        intro h
        obtain ⟨j,_,hj⟩ := List.mem_map.mp h
        exact miss ⟨j,hj⟩
      · intro x hx
        rw [prefix_list] at hx
        obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hx
        rw [List.getElem_drop, List.getElem_map, List.getElem_range]
        simp only [List.length_drop, List.length_map, List.length_range] at hk
        exact none _ (by unfold n; omega) (by unfold n at *; omega)
    have h := large n (by unfold n; omega)
    rw [step] at h
    exact h.not_ge ((Nat.sInf_le valid).trans (by omega))
  choose j hj using block
  let N := 6*B+12+m
  let p := fun i => b (j i)+m
  let S := (range N).image p
  have hp : Function.Injective p := by
    intro s t h
    have e := inj (Nat.add_right_cancel (show b (j s)+m = b (j t)+m from h))
    have := hj s
    have := hj t
    omega
  have card : S.card = N := by unfold S; rw [card_image_of_injective _ hp, card_range]
  have sub : S ⊆ Nat.primesLE (13*N-1) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    rw [mem_range] at hi
    obtain ⟨_,h,prime⟩ := hj i
    have bound := (bounds (j i)).2
    exact Nat.mem_primesLE.mpr ⟨by unfold p N; unfold N at hi; omega, prime⟩
  -- Force a product strictly larger than the primorial bound at 13*N-1.
  have lo : (4^13)^S.card ≤ ∏ q ∈ S, q := by
    apply pow_card_le_prod
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    have h := (hj i).1
    have := large (j i) (by omega)
    unfold p
    omega
  have hi := prod_le_prod_of_subset_of_one_le' sub
    (fun q hq _ => (Nat.prime_of_mem_primesLE hq).one_lt.le)
  rw [card, ← pow_mul] at lo
  have bad := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 4)).mp
    (lo.trans (hi.trans (primorial_le_four_pow _)))
  unfold N at bad
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a329405.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | n) hn
    · omega
    exact (bounds n).1.1
  · intro i j hi hj e
    have h : b (i-1) = b (j-1) := by
      unfold b
      rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
    have := inj h
    omega
  · intro m hm
    obtain ⟨n,hn⟩ := surj m hm
    exact ⟨n+1, by omega, hn⟩
