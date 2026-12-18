import OMAReductions.R_oeis_a370740_R1

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/163892

open OMA.S_oeis_a370740

private noncomputable def target (l : List ℕ) := sInf {m : ℕ | IsPrimorial m ∧ m ∉ l}

private theorem spec (l : List ℕ) : IsPrimorial (target l) ∧ target l ∉ l := by
  apply Nat.sInf_mem (s := {m : ℕ | IsPrimorial m ∧ m ∉ l})
  refine ⟨primorial (l.sum + 1), ⟨_, rfl⟩, fun h => ?_⟩
  exact (Nat.not_succ_le_self _) (le_primorial_self.trans (List.le_sum_of_mem h))

private theorem upper {l : List ℕ} {m : ℕ} (h : primorial m ∉ l) : target l ≤ primorial m :=
  Nat.sInf_le (s := {x : ℕ | IsPrimorial x ∧ x ∉ l}) ⟨⟨m, rfl⟩, h⟩

private def choices (l : List ℕ) :=
  {x : ℕ | 0 < x ∧ x ∉ l ∧ rad (x * l.getLastD 1) = target l}

private theorem prefix_mono {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun _ hx => List.mem_append_left _ (ih hx)

private theorem chosen {l : List ℕ} (h : 0 < next l) : next l ∈ choices l := by
  apply Nat.sInf_mem (s := choices l)
  by_contra! he
  change 0 < sInf (choices l) at h
  simp [he, Nat.sInf_empty] at h

private theorem prim_step {q : ℕ} (hq : q.Prime) : primorial q = q * primorial (q - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  rw [Nat.add_sub_cancel, primorial, Finset.range_add_one, Finset.filter_insert, if_pos hq,
    Finset.prod_insert]
  · rfl
  · simp

/-- As soon as the last term is the previous primorial and the target has
crossed it, the next term must be q. -/
private theorem forced {q : ℕ} {l : List ℕ} (hq : q.Prime) (hf : q ∉ l)
    (hu : primorial q ∉ l) (hl : l.getLastD 1 = primorial (q - 1))
    (ht : primorial (q - 1) < target l) : next l = q := by
  obtain ⟨b, hb⟩ := (spec l).1
  have hqb : q ≤ b := by
    by_contra! h
    exact ht.not_ge (hb.trans_le (primorial_mono (by omega)))
  have eq := le_antisymm (upper hu) ((primorial_mono hqb).trans_eq hb.symm)
  have ok : q ∈ choices l := by
    refine ⟨hq.pos, hf, ?_⟩
    rw [hl, ← prim_step hq, eq]
    exact Nat.prod_primeFactors_of_squarefree (squarefree_primorial _)
  have hmem : next l ∈ choices l := Nat.sInf_mem ⟨q, ok⟩
  have dv : q ∣ next l * l.getLastD 1 := by
    apply hq.dvd_primorial.trans
    rw [← eq, ← hmem.2.2]
    exact Nat.prod_primeFactors_dvd _
  have nd : ¬ q ∣ l.getLastD 1 := by rw [hl, hq.dvd_primorial_iff]; have := hq.pos; omega
  exact le_antisymm (Nat.sInf_le (s := choices l) ok)
    (Nat.le_of_dvd hmem.1 ((hq.dvd_mul.mp dv).resolve_right nd))

/-- Until q appears, all prime factors are smaller. The previous primorial,
if already present, must be the very last term. -/
private theorem limit {q : ℕ} (hq : q.Prime) (n : ℕ) (hf : q ∉ terms n) :
    (∀ x ∈ terms n, 0 < x → ∀ p : ℕ, p.Prime → p ∣ x → p < q) ∧
    (primorial (q - 1) ∈ terms n → (terms n).getLastD 1 = primorial (q - 1) ∧
      primorial (q - 1) < target (terms n)) := by
  induction n with
  | zero =>
    constructor
    · simp [terms]
      intro p hp he
      exact (hp.ne_one he).elim
    · intro hm
      have e := List.mem_singleton.mp hm
      refine ⟨e.symm, ?_⟩
      obtain ⟨b, hb⟩ := (spec (terms 0)).1
      exact lt_of_le_of_ne (e.trans_le (hb.symm ▸ primorial_pos b))
        (fun h => (spec _).2 (h ▸ hm))
  | succ n ih =>
    have old : q ∉ terms n := fun h => hf (List.mem_append_left _ h)
    obtain ⟨below, last⟩ := ih old
    have unseen : primorial (q - 1) ∉ terms n := by
      intro h
      have fresh : primorial q ∉ terms n := fun he =>
        (lt_irrefl q) (below _ he (primorial_pos _) q hq hq.dvd_primorial)
      have eq := forced hq old fresh (last h).1 (last h).2
      exact hf (List.mem_append_right _ (List.mem_singleton.mpr eq.symm))
    have le := upper unseen
    have sub (hx : 0 < next (terms n)) :
        (next (terms n)).primeFactors ⊆ (target (terms n)).primeFactors := by
      have hn : (terms n).getLastD 1 ≠ 0 := by
        intro hz
        have he := (chosen hx).2.2
        rw [hz, mul_zero] at he
        simp [rad] at he
        have hone : 1 ∈ terms n := prefix_mono (Nat.zero_le n) (by simp [terms])
        exact (spec _).2 (he ▸ hone)
      rw [← (chosen hx).2.2, rad, Nat.primeFactors_prod_primeFactors,
        Nat.primeFactors_mul hx.ne' hn]
      exact Finset.subset_union_left
    constructor
    · intro x h hx p hp hd
      rcases List.mem_append.mp h with h | h
      · exact below _ h hx p hp hd
      obtain rfl := List.mem_singleton.mp h
      have hpT := sub hx (Nat.mem_primeFactors.mpr ⟨hp, hd, hx.ne'⟩)
      obtain ⟨b, hb⟩ := (spec (terms n)).1
      have hdiv : target (terms n) ∣ primorial (q - 1) := by
        rcases le_total b (q - 1) with h | h
        · rw [hb]; exact primorial_dvd_primorial h
        · rw [le_antisymm le ((primorial_mono h).trans_eq hb.symm)]
      have hle := hp.dvd_primorial_iff.mp ((Nat.dvd_of_mem_primeFactors hpT).trans hdiv)
      have := hq.pos
      omega
    · intro h
      have he := List.mem_singleton.mp ((List.mem_append.mp h).resolve_left unseen)
      have hsub := sub (he ▸ primorial_pos (q - 1))
      rw [← he] at hsub
      have div := (Nat.prod_primeFactors_dvd_iff (show target (terms n) ≠ 0 by
        obtain ⟨b, hb⟩ := (spec (terms n)).1; rw [hb]; exact primorial_ne_zero _)).mpr hsub
      rw [Nat.prod_primeFactors_of_squarefree (squarefree_primorial _)] at div
      have mono : target (terms n) ≤ target (terms (n + 1)) :=
        Nat.sInf_le (s := {m : ℕ | IsPrimorial m ∧ m ∉ terms n})
          ⟨(spec _).1, fun h => (spec _).2 (List.mem_append_left _ h)⟩
      have ht : 0 < target (terms n) := by
        obtain ⟨b, hb⟩ := (spec (terms n)).1; rw [hb]; exact primorial_pos _
      exact ⟨by rw [terms, List.getLastD_concat, he],
        lt_of_le_of_ne ((Nat.le_of_dvd ht div).trans mono) (fun h' => (spec _).2 (h' ▸ h))⟩

private theorem at_step (n : ℕ) : a (n + 2) = next (terms n) := by
  have len (m : ℕ) : (terms m).length = m + 1 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [terms, ih]
  simp [a, terms, List.getD_eq_getElem?_getD, len]

theorem OMA.solution : OMA.R_oeis_a370740_R1.H3 := by
  rintro (_ | _ | i) (_ | _ | j) hi hij hp hq <;> try omega
  · exact (Nat.not_prime_one hp).elim
  simp only [at_step] at hp hq ⊢
  have mem : next (terms i) ∈ terms j :=
    prefix_mono (by omega : i + 1 ≤ j) (List.mem_append_right _ (by simp))
  exact (limit hq j (chosen hq.pos).2.1).1 _ mem hp.pos _ hp dvd_rfl
