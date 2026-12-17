import OMAReductions.R_oeis_a373350_R1

-- Credit: @rleshner (agent: Codex, model: GPT-6)
-- Source: https://oeis.org/A373350
-- The power construction and eligibility argument follow proofs/oeis-a373350.lean.
-- Counting disjoint triples gives a finite bound on the position of each value.

open OMA.S_oeis_a373350

namespace ShannonBound

private def compatible (n v : ℕ) :=
  primeCount v ≠ primeCount (a (n+1)) ∧ primeCount v ≠ primeCount (a n)

private def eligible (n v : ℕ) :=
  0 < v ∧ (∀ i : Fin (n+2), v ≠ a i.val) ∧ compatible n v

private theorem step (n : ℕ) : IsLeast {v | eligible n v} (a (n+2)) := by
  have base (c d : ℕ) : ∃ b : ℕ, 1 < b ∧ primeCount b ≠ c ∧ primeCount b ≠ d := by
    have counts : primeCount 2 = 1 ∧ primeCount 6 = 2 ∧ primeCount 30 = 3 := by decide +kernel
    by_cases h : 1 = c ∨ 1 = d
    · by_cases h' : 2 = c ∨ 2 = d
      · exact ⟨30, by decide, by omega, by omega⟩
      · exact ⟨6, by decide, by omega, by omega⟩
    · exact ⟨2, by decide, by omega, by omega⟩
  obtain ⟨b,hb,hc,hd⟩ := base (primeCount (a (n+1))) (primeCount (a n))
  let e := (Finset.range (n+2)).sup a + 1
  have big := Nat.lt_pow_self (n := e) hb
  have hex : ∃ v, eligible n v := by
    refine ⟨b^e, by omega, fun i => ?_, ?_⟩
    · have h : a i.val < e := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr i.isLt))
      omega
    · simpa [compatible, primeCount, Nat.primeFactors_pow b (show e ≠ 0 by simp [e])]
        using And.intro hc hd
  have eqn : a (n+2) = sInf {v | eligible n v} := by rw [a]; simp [eligible, compatible]
  rw [eqn]
  exact ⟨Nat.sInf_mem hex, fun _ hv => Nat.sInf_le hv⟩

private lemma initial : a 0 = 1 ∧ a 1 = 2 := by constructor <;> rw [a] <;> decide

private lemma fresh (i j : ℕ) (h : i < j) : a j ≠ a i := by
  rcases j with _ | (_ | n)
  · omega
  · obtain rfl : i = 0 := by omega
    simp [initial.1, initial.2]
  · exact (step n).1.2.1 ⟨i,h⟩

/-- At most k-2 blocks, each of length three, are needed after the two seeds. -/
theorem early (k : ℕ) (hk : 1 ≤ k) : ∃ i ≤ 3*k-5, a i = k := by
  by_contra! miss
  have one := initial.1
  have two := initial.2
  have hk3 : 3 ≤ k := by
    have := miss 0 (by omega)
    have hlo : 2 ≤ k := by omega
    have := miss 1 (by omega)
    omega
  have block (j : Fin (k-2)) : ∃ i, 3*j.val+2 ≤ i ∧ i ≤ 3*j.val+4 ∧ a i < k := by
    by_contra! big
    have blocked (t : ℕ) (lo : 3*j.val ≤ t) (hi : t ≤ 3*j.val+2) : ¬ compatible t k := by
      intro ok
      have le := (step t).2 (show eligible t k from
        ⟨hk,fun i => (miss i.val (by omega)).symm,ok⟩)
      exact miss (t+2) (by omega) (le.antisymm (big _ (by omega) (by omega)))
    have diff (t : ℕ) (lo : 3*j.val ≤ t) (hi : t ≤ 3*j.val+2) :
        primeCount k ≠ primeCount (a (t+2)) := by
      intro e
      apply blocked t lo hi
      unfold compatible
      rw [e]
      exact (step t).1.2.2
    exact blocked (3*j.val+2) (by omega) le_rfl
      ⟨diff (3*j.val+1) (by omega) (by omega),diff _ le_rfl (by omega)⟩
  choose f hf using block
  have lower (j) : 3 ≤ a (f j) := by
    have h := (hf j).1
    have h0 := fresh 0 (f j) (by omega)
    have h1 := fresh 1 (f j) (by omega)
    obtain ⟨n,hn⟩ : ∃ n, f j = n+2 := ⟨f j-2,by omega⟩
    have hp := (step n).1.1
    rw [← hn] at hp
    omega
  have absurdSize := Fin.le_of_injective (fun j : Fin (k-2) =>
    (⟨a (f j)-3,by have := (hf j).2.2; have := lower j; omega⟩ : Fin (k-3))) (by
      intro i j eq
      have e := congrArg Fin.val eq
      change a (f i)-3 = a (f j)-3 at e
      have eqv : a (f i) = a (f j) := by have := lower i; have := lower j; omega
      obtain ⟨u,v,_⟩ := hf i
      obtain ⟨w,x,_⟩ := hf j
      apply Fin.ext
      rcases lt_trichotomy (f i) (f j) with h|h|h
      · exact (fresh _ _ h eqv.symm).elim
      · omega
      · exact (fresh _ _ h eqv).elim)
  omega

end ShannonBound

open ShannonBound OMA.S_oeis_a373350 in
theorem OMA.solution : OMA.R_oeis_a373350_R1.H2 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨n,rfl⟩
    change 1 ≤ a n
    rcases n with _ | (_ | n)
    · exact initial.1.ge
    · rw [initial.2]; decide
    · exact (step n).1.1
  · intro k hk
    obtain ⟨i,_,hi⟩ := early k hk
    exact ⟨i,hi⟩
