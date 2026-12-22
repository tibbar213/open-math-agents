import OMAStatements.S_oeis_a296348
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0c16813a6527cdba92c0750339e91367240dd89/proofs/oeis-a296348.lean

open OMA.S_oeis_a296348
open scoped BigOperators

private theorem shell_mono : Monotone shellStart := by
  intro a b hab
  unfold shellStart
  gcongr

private theorem shell_next (r : ℕ) (hr : 0 < r) :
    shellStart (r + 1) = shellStart r + 6 * r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp [shellStart, Nat.succ_eq_add_one]
  ring

private theorem shell_ge (r : ℕ) : r ≤ shellStart r := by
  cases r with
  | zero => omega
  | succ k =>
    simp [shellStart]
    nlinarith

private theorem shell_radius {i r : ℕ} (hl : shellStart r ≤ i)
    (hu : i < shellStart (r + 1)) :
    Nat.findGreatest (fun s => shellStart s ≤ i) i = r := by
  apply le_antisymm _ (Nat.le_findGreatest ((shell_ge r).trans hl) hl)
  have hp := Nat.findGreatest_spec (P := fun s => shellStart s ≤ i) ((shell_ge r).trans hl) hl
  by_contra! h
  exact (not_le_of_gt hu) ((shell_mono (by omega : r + 1 ≤ _)).trans hp)

private theorem at_corner {r : ℕ} (hr : 0 < r) :
    spiral (shellStart r + (3 * r - 1)) = (-(r : ℤ), (r : ℤ)) := by
  have hq : (3 * r - 1) / r = 2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have ht := Nat.mod_add_div (3 * r - 1) r
  rw [hq] at ht
  have ht' : (((3 * r - 1) % r : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  have hi : shellStart r + (3 * r - 1) ≠ 0 := by have := shell_ge r; omega
  rw [spiral, if_neg hi, shell_radius (r := r) (by omega) (by rw [shell_next r hr]; omega)]
  simp only [Nat.add_sub_cancel_left, hq, ht']
  congr 1
  omega

private theorem shell_coords {i r : ℕ} (hi : i ≠ 0)
    (hr : Nat.findGreatest (fun s => shellStart s ≤ i) i = r) (hp : 0 < r) :
    -(r : ℤ) ≤ (spiral i).1 ∧ (spiral i).2 ≤ r := by
  have ht := Nat.mod_lt (i - shellStart r) hp
  rw [spiral, if_neg hi, hr]
  dsimp only
  split <;> omega

-- At the first corner on the axis, an earlier aligned point off the axis
-- must lie on the same horizontal line, between the corner and the vertical axis.
private theorem before_corner {r j : ℕ} (hr : 0 < r)
    (hj : j < shellStart r + (3 * r - 1))
    (ha : Aligned (spiral (shellStart r + (3 * r - 1))) (spiral j))
    (hz : ¬ OnAxis (spiral j)) :
    (spiral j).2 = r ∧ -(r : ℤ) < (spiral j).1 ∧ (spiral j).1 ≤ 0 := by
  rw [at_corner hr] at ha
  simp only [Aligned] at ha
  unfold OnAxis at hz
  by_cases hj0 : j = 0
  · simp [hj0, spiral] at hz
  let s := Nat.findGreatest (fun s => shellStart s ≤ j) j
  have h1 : shellStart 1 ≤ j := by simp [shellStart]; omega
  have hs : shellStart s ≤ j := Nat.findGreatest_spec (P := fun s => shellStart s ≤ j) (by omega : 1 ≤ j) h1
  have hspos : 0 < s := Nat.le_findGreatest (P := fun s => shellStart s ≤ j) (by omega : 1 ≤ j) h1
  have hsr : s ≤ r := by
    by_contra! h
    have := (shell_mono (show r + 1 ≤ s by omega)).trans hs
    rw [shell_next r hr] at this
    omega
  by_cases h : s = r
  · rw [h] at hs
    have hq : (j - shellStart r) / r < 3 := (Nat.div_lt_iff_lt_mul hr).2 (by omega)
    have ht := Nat.mod_lt (j - shellStart r) hr
    have hd := Nat.mod_add_div (j - shellStart r) r
    rw [spiral, if_neg hj0, show Nat.findGreatest (fun s => shellStart s ≤ j) j = r from h] at ha hz ⊢
    dsimp only at ha hz ⊢
    generalize (j - shellStart r) / r = q at hq hd ha hz ⊢
    interval_cases q <;> simp at ha hz hd ⊢ <;> omega
  · obtain ⟨hx, hy⟩ := shell_coords hj0 (rfl : _ = s) hspos
    have hlt : s < r := lt_of_le_of_ne hsr h
    omega

private noncomputable def greedy (i : ℕ) : ℕ := by
  classical
  exact Nat.strongRecOn i fun n prev =>
    sInf {m | ∀ j (hj : j < n), Aligned (spiral n) (spiral j) → prev j hj ≠ m}

private theorem greedy_least (i : ℕ) :
    IsLeast {m | Eligible greedy i m} (greedy i) := by
  classical
  have hn : {m | Eligible greedy i m}.Nonempty := by
    refine ⟨(∑ j ∈ Finset.range i, greedy j) + 1, ?_⟩
    intro j hj _ he
    have := Finset.single_le_sum (f := greedy) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hj)
    omega
  have he : greedy i = sInf {m | Eligible greedy i m} := by
    unfold greedy
    rw [Nat.strongRecOn_eq]
    rfl
  exact he.symm ▸ isLeast_csInf hn

private theorem same_color {i j : ℕ} (h : greedy i = greedy j)
    (ha : Aligned (spiral i) (spiral j)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((greedy_least j).1 i hij (by
      unfold Aligned at *; omega) h)
  · exact hij
  · exact False.elim ((greedy_least i).1 j hij ha h.symm)

private theorem axis_same {i j : ℕ} (hi : OnAxis (spiral i)) (hj : OnAxis (spiral j))
    (h : greedy i = greedy j) : i = j :=
  same_color h (Or.inr (Or.inr (hi.trans hj.symm)))

open Finset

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

theorem OMA.solution : type_of% @OMA.S_oeis_a296348.main := by
  classical
  refine ⟨greedy, greedy_least, fun m => ?_⟩
  suffices h : ∃ i, OnAxis (spiral i) ∧ greedy i = m by
    obtain ⟨i, hi, hm⟩ := h
    exact ⟨i, ⟨hi, hm⟩, fun j ⟨hj, he⟩ => axis_same hj hi (he.trans hm.symm)⟩
  by_contra hm
  let S := {j | OnAxis (spiral j) ∧ greedy j ≤ m}
  have hin : Set.InjOn greedy S := fun _ hi _ hj => axis_same hi.1 hj.1
  have sub : greedy '' S ⊆ Set.Iic m := Set.image_subset_iff.2 fun _ hi => hi.2
  obtain ⟨B, hB⟩ := (Set.Finite.of_finite_image ((Set.finite_Iic m).subset sub) hin).bddAbove
  have block (i : ℕ) : ∃ j, greedy j = m ∧ (spiral j).2 = ((B+i+1 : ℕ) : ℤ) ∧
      -((B+i+1 : ℕ) : ℤ) < (spiral j).1 ∧ (spiral j).1 ≤ 0 := by
    let r := B+i+1
    have hr : 0 < r := Nat.succ_pos _
    let v := shellStart r + (3*r-1)
    have he : ¬ Eligible greedy v m := by
      intro h
      have hv : v ≤ B := hB (a := v) ⟨by simp [v, at_corner hr, OnAxis], (greedy_least v).2 h⟩
      have := shell_ge r
      dsimp [v] at hv
      omega
    unfold Eligible at he
    push Not at he
    obtain ⟨j, hj, ha, hc⟩ := he
    exact ⟨j, hc, before_corner hr hj ha (fun hz => hm ⟨j, hz, hc⟩)⟩
  choose j hj using block
  have inj {x y : ℕ} (h : Aligned (spiral (j x)) (spiral (j y))) : x = y := by
    have eq := same_color ((hj x).1.trans (hj y).1.symm) h
    have hx := (hj x).2
    rw [eq] at hx
    have := (hj y).2
    omega
  apply no_blockers B (fun i => (-(spiral (j i)).1).toNat)
    (fun i => ((spiral (j i)).1 + (spiral (j i)).2).toNat)
  · intro x y h
    dsimp only at h
    have := (hj x).2
    have := (hj y).2
    exact inj (Or.inl (by omega))
  · intro x y h
    dsimp only at h
    have := (hj x).2
    have := (hj y).2
    exact inj (Or.inr (Or.inr (by omega)))
  · intro i
    have := (hj i).2
    omega
