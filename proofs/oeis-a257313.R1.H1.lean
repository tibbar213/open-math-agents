import OMAReductions.R_oeis_a257313_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/208b0d9a90c28f366f34ba43b557314416f6d2e7/proofs/oeis-a257313.R1.H1.lean (via LTS Wiki, first proof by @hiromarukai-maker in PR #174651)
open OMA.S_oeis_a257313

private noncomputable def entry : ℕ → ℕ
  | 0 => 10
  | 1 => 11
  | k+2 => next (L k)

private lemma prefix_eq (k : ℕ) : L k = (List.range (k+2)).map entry := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change L k ++ [entry (k+2)] = (List.range ((k+2)+1)).map entry
    rw [List.range_succ, List.map_append, ← ih]
    rfl

private lemma read_entry (i : ℕ) : a (i+1) = entry i := by
  simp [a, prefix_eq, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le]

private lemma last (k : ℕ) : (L k).getLastD 1 = entry (k+1) := by
  cases k <;> simp [L,entry]

private lemma legal (k : ℕ) : (∃ p : ℕ, p.Prime ∧ entry k = p+8) ∧
    ∀ i < k, entry i ≠ entry k := by
  induction k with
  | zero => exact ⟨⟨2,by decide,rfl⟩, by simp⟩
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨⟨3,by decide,rfl⟩, ?_⟩
      intro i hi
      interval_cases i
      decide
    | succ k =>
      obtain ⟨⟨r,hr,eq⟩,fresh⟩ := ih
      have odd := hr.odd_of_ne_two (by rintro rfl; exact fresh 0 (by omega) eq.symm)
      let x := entry (k+1)
      have big : 1 < x := by unfold x; omega
      have hx : Odd x := by unfold x; rw [eq]; exact odd.add_even (by decide)
      have : NeZero x := ⟨by omega⟩
      have unit : IsUnit (8 : ZMod x) := by
        exact_mod_cast (ZMod.isUnit_iff_coprime 8 x).2 (hx.coprime_two_left.pow_left 3)
      obtain ⟨p,gt,prime,res⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit.neg (L k).sum
      have hd : x ∣ p+8 := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [res]; ring
      have h : entry (k+2) ∈ {m : ℕ | (∃ p : ℕ, p.Prime ∧ m = p+8) ∧
          m ∉ L k ∧ 1 < m.gcd ((L k).getLastD 1)} := by
        apply Nat.sInf_mem
        refine ⟨p+8, ⟨p,prime,rfl⟩, ?_, ?_⟩
        · intro mem
          have := List.le_sum_of_mem mem
          omega
        rwa [last, Nat.gcd_eq_right hd]
      refine ⟨h.1, fun i hi e => h.2.1 ?_⟩
      rw [prefix_eq]
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,e⟩

theorem OMA.solution : OMA.R_oeis_a257313_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · omega
    rw [read_entry]
    exact (legal i).1
  · have inj := Function.Injective.of_lt_imp_ne (f := entry) fun i j h => (legal j).2 i h
    rintro (_ | i) hi (_ | j) hj e <;> simp_all [Set.mem_Ici, read_entry, inj.eq_iff]
  · intro n hn p hp hg miss
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    rw [read_entry]
    apply Nat.sInf_le
    refine ⟨⟨p,hp,rfl⟩, ?_, ?_⟩
    · rw [prefix_eq]
      intro h
      obtain ⟨i,_,e⟩ := List.mem_map.mp h
      exact miss (i+1) (by omega) ((read_entry i).trans e)
    · rw [last, ← read_entry]
      exact hg
