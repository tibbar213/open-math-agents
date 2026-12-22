import OMAStatements.S_oeis_a296346
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0c16813a6527cdba92c0750339e91367240dd89/proofs/oeis-a296344.lean

namespace OMA.S_oeis_a296346

private theorem moves_succ (k : ℕ) : moves (k + 1) = moves k ++ ringMoves (k + 1) := by
  simp [moves, List.range_succ, List.flatMap_append]

private theorem len_ge (k : ℕ) : k + 1 ≤ (moves k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [moves_succ]
    simp [ringMoves]
    omega

private theorem take_moves (i k : ℕ) (h : i ≤ (moves k).length) :
    (moves i).take i = (moves k).take i := by
  have stab : ∀ d l : ℕ, i ≤ (moves l).length →
      (moves (l + d)).take i = (moves l).take i := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro l hl
      rw [Nat.add_succ, moves_succ, List.take_append_of_le_length]
      · exact ih l hl
      · have hp : (moves (l + d)).take i = (moves l).take i := ih l hl
        have := congrArg List.length hp
        simp only [List.length_take] at this
        omega
  rcases le_total i k with hi | hk
  · simpa [Nat.add_sub_of_le hi] using (stab (k-i) i (by have := len_ge i; omega)).symm
  · simpa [Nat.add_sub_of_le hk] using stab (i-k) k h

private theorem moves_sum (k : ℕ) : (moves k).sum = ((k : ℤ) + 1, -(k : ℤ)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [moves_succ]
    simp [ringMoves, List.sum_append, ih]; omega

private theorem ring_eq (k : ℕ) : ringMoves (k+1) =
    List.replicate k (0,1) ++ List.replicate (k+1) (-1,1) ++
    List.replicate (k+1) (-1,0) ++ List.replicate (k+1) (0,-1) ++
    List.replicate (k+1) (1,-1) ++ List.replicate (k+2) (1,0) := by
  simp only [ringMoves, Nat.add_sub_cancel]
  simp only [show k + 2 = (k+1) + 1 by omega, List.replicate_add]
  simp only [List.append_assoc]
  rfl

-- Each capped length counts the steps taken along one side of the ring.
private theorem ring_take (k t : ℕ) :
    let u := min t k
    let v := min (t-k) (k+1)
    let w := min (t-k-(k+1)) (k+1)
    let x := min (t-k-(k+1)-(k+1)) (k+1)
    let y := min (t-k-(k+1)-(k+1)-(k+1)) (k+1)
    let z := min (t-k-(k+1)-(k+1)-(k+1)-(k+1)) (k+2)
    ((ringMoves (k+1)).take t).sum =
      (-(v : ℤ) - (w : ℤ) + (y : ℤ) + (z : ℤ),
        (u : ℤ) + (v : ℤ) - (x : ℤ) - (y : ℤ)) := by
  simp [ring_eq, List.take_append, List.sum_append]
  constructor <;> ring

private def vertex (k : ℕ) := (moves k).length + k

private theorem pos_ring (k j : ℕ) (hj : j ≤ (moves (k+1)).length)
    (hl : (moves k).length ≤ j) :
    pos j = ((k : ℤ)+1, -(k : ℤ)) + ((ringMoves (k+1)).take (j-(moves k).length)).sum := by
  unfold pos
  rw [take_moves j (k+1) hj, moves_succ, List.take_append,
    List.take_of_length_le hl, List.sum_append, moves_sum]

private theorem vert_le (k : ℕ) : vertex k ≤ (moves (k+1)).length := by
  rw [moves_succ, ring_eq]
  simp [vertex]

private theorem vert_pos (k : ℕ) : pos (vertex k) = ((k : ℤ)+1, 0) := by
  rw [pos_ring k _ (vert_le k) (by simp [vertex]), ring_take]
  simp only [vertex, Nat.add_sub_cancel_left, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> omega

private theorem earlier_bound (k : ℕ) {j : ℕ} (hj : j < (moves k).length) :
    (pos j).1 ≤ (k : ℤ) ∧ (pos j).1 + (pos j).2 ≤ (k : ℤ) := by
  induction k with
  | zero =>
    have : j = 0 := by change j < 1 at hj; omega
    subst j
    decide
  | succ k ih =>
    by_cases h : j < (moves k).length
    · have := ih h
      omega
    · rw [pos_ring k j (by omega) (by omega), ring_take]
      simp only [Prod.mk_add_mk]
      have upper : j - (moves k).length ≤ 6*k+5 := by
        rw [moves_succ, ring_eq] at hj
        simp at hj
        omega
      generalize j - (moves k).length = t at upper ⊢
      constructor
      · by_cases ht : t ≤ k + 4*(k+1)
        · have hz : t-k-(k+1)-(k+1)-(k+1)-(k+1) = 0 := by omega
          simp only [hz, Nat.zero_min, Nat.cast_zero, add_zero]
          omega
        · have hv : min (t-k) (k+1) = k+1 := by omega
          have hw : min (t-k-(k+1)) (k+1) = k+1 := by omega
          rw [hv, hw]
          omega
      · by_cases ht : t ≤ k + 4*(k+1)
        · have hz : t-k-(k+1)-(k+1)-(k+1)-(k+1) = 0 := by omega
          simp only [hz, Nat.zero_min, Nat.cast_zero, add_zero]
          omega
        · have hw : min (t-k-(k+1)) (k+1) = k+1 := by omega
          have hx : min (t-k-(k+1)-(k+1)) (k+1) = k+1 := by omega
          rw [hw, hx]
          omega

-- Earlier rings cannot meet either transverse line through the vertex.
private theorem blocker_geom {k j : ℕ} (hj : j < vertex k)
    (hc : Collinear (pos j) (pos (vertex k))) (hq : (pos j).2 ≠ 0) :
    (pos j).1 = (k : ℤ)+1 ∧ (pos j).2 ≤ 0 ∧ 0 ≤ (pos j).1 + (pos j).2 := by
  unfold Collinear at hc
  rw [vert_pos] at hc
  simp only [add_zero] at hc
  by_cases hl : j < (moves k).length
  · have := earlier_bound k hl
    rcases hc with h | h | h <;> omega
  · have hp := pos_ring k j (by have := vert_le k; omega) (by omega)
    rw [ring_take] at hp
    have ht : j - (moves k).length < k := by unfold vertex at hj; omega
    simp only [Nat.sub_eq_zero_of_le ht.le, Nat.zero_sub, Nat.zero_min, Nat.cast_zero,
      Prod.mk_add_mk, min_eq_left ht.le] at hp
    rw [hp]
    dsimp only
    omega

private theorem tab_len (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

private theorem tab_get {j n : ℕ} (hj : j < n) : (tab n).getD j 0 = a j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j < n
    · rw [tab, List.getD_append _ _ _ _ (by simpa [tab_len] using h)]
      exact ih h
    · have : j = n := by omega
      subst j
      rfl

private theorem a_eq (n : ℕ) :
    a n = sInf {m : ℕ | ∀ j < n, Collinear (pos j) (pos n) → a j ≠ m} := by
  change (tab (n+1)).getD n 0 = _
  rw [tab, List.getD_append_right _ _ _ _ (by simp [tab_len])]
  simp only [tab_len, Nat.sub_self, List.getD_cons_zero]
  congr 1
  ext m
  exact ⟨fun h j hj hc => tab_get hj ▸ h j hj hc,
    fun h j hj hc => (tab_get hj).symm ▸ h j hj hc⟩

open Finset BigOperators

private theorem same {i j : ℕ} (hc : Collinear (pos i) (pos j)) (he : a i = a j) : i = j := by
  have forward (k l : ℕ) (hkl : k < l) (h : Collinear (pos k) (pos l)) : a k ≠ a l := by
    rw [a_eq l]
    refine Nat.sInf_mem (s := {m : ℕ | ∀ t < l, Collinear (pos t) (pos l) → a t ≠ m})
      ⟨(∑ t ∈ range l, a t) + 1, ?_⟩ k hkl h
    intro t ht _
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
    omega
  rcases lt_trichotomy i j with h | h | h
  · exact (forward i j h hc he).elim
  · exact h
  · exact (forward j i h (by unfold Collinear at *; omega) he.symm).elim

-- The least possible sum of n distinct naturals is 0 + ... + (n-1).
private theorem initial_sum (s : Finset ℕ) : (∑ i ∈ range s.card, i) ≤ ∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h => (hs a h).false
    have h : s.card ≤ a := (card_le_card (show s ⊆ range a from
      fun i hi => mem_range.mpr (hs i hi))).trans_eq (card_range a)
    rw [card_insert_of_notMem ha, sum_insert ha, sum_range_succ]
    omega

-- Each coordinate needs a full triangular sum, but together they only
-- have one triangular sum plus a fixed linear allowance.
private theorem no_blockers (B : ℕ) (f g : ℕ → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i, f i + g i = B+i+1) : False := by
  let T := 2*B+4
  have bound (u : ℕ → ℕ) (hu : Function.Injective u) :
      (∑ i ∈ range T, i) ≤ ∑ i ∈ range T, u i := by
    have h := initial_sum ((range T).image u)
    rw [card_image_of_injective _ hu, card_range, sum_image hu.injOn] at h
    exact h
  have h := Nat.add_le_add (bound f hf) (bound g hg)
  rw [← sum_add_distrib (f := f) (g := g)] at h
  simp_rw [hfg, show ∀ i, B+i+1 = B+1+i by omega] at h
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
  have ht := sum_range_id_mul_two T
  rw [show T-1 = 2*B+3 from rfl] at ht
  have hp : 0 < T := by unfold T; omega
  nlinarith only [ht, hp, h]

private theorem on_axis {i j : ℕ} (hi : (pos i).2 = 0) (hj : (pos j).2 = 0)
    (he : a i = a j) : i = j := same (Or.inl (hi.trans hj.symm)) he

private theorem spoke_permutation (m : ℕ) : ∃! i, (pos i).2 = 0 ∧ a i = m := by
  classical
  suffices h : ∃ i, (pos i).2 = 0 ∧ a i = m by
    obtain ⟨i, hi, he⟩ := h
    exact ⟨i, ⟨hi, he⟩, fun _ ⟨hj, hx⟩ => on_axis hj hi (hx.trans he.symm)⟩
  by_contra hm
  let S := {i | (pos i).2 = 0 ∧ a i ≤ m}
  have hin : Set.InjOn a S := fun _ hi _ hj => on_axis hi.1 hj.1
  have sub : a '' S ⊆ Set.Iic m := Set.image_subset_iff.2 fun _ hi => hi.2
  obtain ⟨B, hB⟩ := (Set.Finite.of_finite_image ((Set.finite_Iic m).subset sub) hin).bddAbove
  have block (i : ℕ) : ∃ j < vertex (B+i),
      Collinear (pos j) (pos (vertex (B+i))) ∧ a j = m := by
    by_contra! h
    have hv : vertex (B+i) ≤ B := hB (a := vertex (B+i))
      ⟨by rw [vert_pos], by rw [a_eq]; exact Nat.sInf_le h⟩
    have := len_ge (B+i)
    unfold vertex at hv
    omega
  choose j hj hc using block
  have geom (i : ℕ) := blocker_geom (hj i) (hc i).1 (fun h => hm ⟨j i, h, (hc i).2⟩)
  have inj {x y : ℕ} (h : Collinear (pos (j x)) (pos (j y))) : x = y := by
    have eq := same h ((hc x).2.trans (hc y).2.symm)
    have hx := geom x
    rw [eq] at hx
    have := geom y
    omega
  apply no_blockers B (fun i => (-(pos (j i)).2).toNat)
    (fun i => ((pos (j i)).1 + (pos (j i)).2).toNat)
  · intro x y h
    dsimp only at h
    have := geom x
    have := geom y
    exact inj (Or.inl (by omega))
  · intro x y h
    dsimp only at h
    have := geom x
    have := geom y
    exact inj (Or.inr (Or.inr (by omega)))
  · intro i
    have := geom i
    omega

end OMA.S_oeis_a296346

theorem OMA.solution : type_of% @OMA.S_oeis_a296346.main :=
  OMA.S_oeis_a296346.spoke_permutation
