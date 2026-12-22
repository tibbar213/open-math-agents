import OMAStatements.S_oeis_a269631
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0c16813a6527cdba92c0750339e91367240dd89/proofs/oeis-a269631.lean
import Mathlib

namespace OMA.A269631

open OMA.S_oeis_a269631

private abbrev width (n : ℕ) : ℕ := (digits n).length

private theorem width_pos (n : ℕ) : 0 < width n := by
  by_cases hn : n = 0
  · simp [width, digits, hn]
  · simpa [width, digits, hn] using List.length_pos_iff.mpr
      (Nat.digits_ne_nil_iff_ne_zero.mpr hn : Nat.digits 10 n ≠ [])

private theorem width_le_iff (n L : ℕ) (hL : 0 < L) : width n ≤ L ↔ n < 10 ^ L := by
  by_cases hn : n = 0
  · simp [width, digits, hn, show 1 ≤ L by omega, Nat.pow_pos (by decide : 0 < 10)]
  · simpa [width, digits, hn] using (Nat.digits_length_le_iff (by decide : 1 < 10) n)

private theorem width_mono {x y : ℕ} (h : x ≤ y) : width x ≤ width y :=
  (width_le_iff x (width y) (width_pos y)).mpr
    (h.trans_lt ((width_le_iff y (width y) (width_pos y)).mp le_rfl))

private theorem width_le_self {n : ℕ} (hn : 0 < n) : width n ≤ n :=
  (width_le_iff n n hn).mpr (n.lt_pow_self (by decide : 1 < 10))

/-- Appending zeroes in decimal extends any positive pattern to a prescribed width. -/
private theorem extend_pattern {b L : ℕ} (hb : 0 < b) (hL : width b ≤ L) :
    ∃ x, width x = L ∧ (digits b).IsInfix (digits x) := by
  let k := L - width b
  let x := 10 ^ k * b
  have hx : 0 < x := by dsimp [x]; positivity
  have hd : digits x = List.replicate k 0 ++ digits b := by
    simpa [digits, hb.ne', hx.ne', x] using
      (Nat.digits_base_pow_mul (b := 10) (k := k) (m := b) (by decide) hb)
  refine ⟨x, ?_, ⟨List.replicate k 0, [], ?_⟩⟩
  · change (digits x).length = L
    rw [hd, List.length_append, List.length_replicate]
    exact Nat.sub_add_cancel hL
  · simpa using hd.symm

private theorem least (n : ℕ) :
    IsLeast {x | eligible (state n).2 (a n) x} (a (n+1)) := by
  classical
  let M := (state n).2.sup width
  have ex : ∃ x, eligible (state n).2 (a n) x := by
    obtain ⟨x,hx,hs⟩ := extend_pattern (width_pos (a n)) (L := M + width (width (a n)) + 1) (by omega)
    refine ⟨x,fun h => ?_,hs⟩
    have : width x ≤ M := Finset.le_sup (f := width) h
    omega
  change IsLeast _ (next (state n).2 (a n))
  simp only [next, dif_pos ex]
  exact ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩

private theorem seen (n x : ℕ) : x ∈ (state n).2 ↔ ∃ j < n+1, a j = x := by
  induction n with
  | zero => simp [state, a, eq_comm]
  | succ n ih =>
    change x ∈ insert (a (n + 1)) (state n).2 ↔ _
    rw [Nat.exists_lt_succ_right, Finset.mem_insert, ih, show x = a (n+1) ↔ a (n+1) = x by exact eq_comm, or_comm]

private theorem inj : Function.Injective a := by
  apply Function.Injective.of_lt_imp_ne
  rintro i (_ | j) h e
  · omega
  exact (least j).1.1 ((seen j _).mpr ⟨i,h,e⟩)

-- A first crossing cannot skip a positive width, since a zero-padded
-- extension of the last width is still available there.
private theorem visits_width {L : ℕ} (hL : 0 < L) : ∃ n, width (a n) = L := by
  have h : ∃ n, L ≤ width (a n) := by
    obtain ⟨N,hN⟩ := ((Set.finite_Iio (10^L)).preimage inj.injOn).bddAbove
    exact ⟨N+1,le_of_not_gt fun e => (Nat.lt_succ_self N).not_ge
      (hN ((width_le_iff _ _ hL).mp e.le))⟩
  let n := Nat.find h
  refine ⟨n,le_antisymm ?_ (Nat.find_spec h)⟩
  cases he : n with
  | zero => exact hL
  | succ k =>
    have prev (j : ℕ) (hj : j < k+1) : width (a j) < L :=
      lt_of_not_ge (Nat.find_min h (show j < n by omega))
    obtain ⟨x,hx,hp⟩ := extend_pattern (width_pos (a k)) (L := L)
      ((width_le_self (width_pos (a k))).trans (prev k (by omega)).le)
    refine (width_mono ((least k).2 ⟨fun hm => ?_,hp⟩)).trans_eq hx
    obtain ⟨j,hj,rfl⟩ := (seen k x).mp hm
    exact (prev j hj).ne hx

private theorem digits_injective : Function.Injective digits := by
  intro x y h
  have he : ∀ z, Nat.ofDigits 10 (digits z) = z := by
    intro z
    by_cases hz : z = 0
    · simp [digits, hz]
    · simpa [digits, hz] using Nat.ofDigits_digits 10 z
  rw [← he x, ← he y, h]

theorem surj : Function.Surjective a := by
  intro m
  by_cases hm : m = 0
  · exact ⟨0,hm.symm⟩
  obtain ⟨n,hn⟩ := visits_width (Nat.pos_of_ne_zero hm)
  by_cases old : m ∈ (state n).2
  · obtain ⟨i,_,e⟩ := (seen n m).mp old
    exact ⟨i,e⟩
  have h := least n
  have le : a (n+1) ≤ m := h.2 ⟨old,by
    change (digits (width (a n))).IsInfix (digits m)
    rw [hn]⟩
  have inf : (digits m).IsInfix (digits (a (n+1))) := by rw [← hn]; exact h.1.2
  exact ⟨n+1,digits_injective (inf.eq_of_length (inf.length_le.antisymm (width_mono le))).symm⟩

end OMA.A269631

theorem OMA.solution : type_of% @OMA.S_oeis_a269631.main :=
  ⟨OMA.A269631.inj, OMA.A269631.surj⟩
