import OMAStatements.S_oeis_a318698
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0c16813a6527cdba92c0750339e91367240dd89/proofs/oeis-a318698.lean
import Mathlib

/-!
The greedy sequences are from OEIS A318698 and A318699 (OEIS Foundation,
CC BY-SA 4.0). The first starts at zero and follows the parity of the index.
The second starts at one and follows the opposite parity.
https://oeis.org/A318698/internal
https://oeis.org/A318699/internal

Credit: @grp06
-/

namespace OMA.S_oeis_a318698
open Filter

theorem some_digit (v : ℕ) : ∃ d, d ∈ digits v := by
  unfold digits; split_ifs with hv
  · simp
  · exact List.exists_mem_of_ne_nil _ (Nat.digits_ne_nil_iff_ne_zero.2 hv)

theorem digit_lt {v d : ℕ} (h : d ∈ digits v) : d < 10 := by
  unfold digits at h; split_ifs at h
  · simp_all
  · exact Nat.digits_lt_base (by norm_num) h

-- The nonzero prefix ensures that all three suffix positions are present.
theorem large_suffix {d e r : ℕ} (hd : d < 10) (he : e < 10) (hr : r < 2) (t : ℕ) :
    ∃ x > t, x % 2 = r ∧ d ∈ digits x ∧ e ∈ digits x := by
  refine ⟨r + 10 * (e + 10 * (d + 10 * (t + 1))), by omega, by omega, ?_⟩
  rw [digits, if_neg (by omega), Nat.digits_add 10 (by omega) r _ (by omega) (Or.inr (by omega)),
    Nat.digits_add 10 (by omega) e _ he (Or.inr (by omega)),
    Nat.digits_add 10 (by omega) d _ hd (Or.inr (by omega))]
  simp

theorem seen (seed n : ℕ) : (state seed n).2 = (Finset.range (n + 1)).image (a seed) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.range_add_one, Finset.image_insert, ← ih]; rfl

theorem step (seed n : ℕ) : eligible (state seed n).2 (a seed n) (n + 1 + seed) (a seed (n + 1)) ∧
    ∀ m, eligible (state seed n).2 (a seed n) (n + 1 + seed) m → a seed (n + 1) ≤ m := by
  classical
  obtain ⟨d, hd⟩ := some_digit (a seed n)
  obtain ⟨x, hx, hp, hxd, -⟩ := large_suffix (digit_lt hd) (e := 0) (r := (n + 1 + seed) % 2)
    (by omega) (by omega) ((state seed n).2.sup id)
  have h : ∃ x, eligible (state seed n).2 (a seed n) (n + 1 + seed) x :=
    ⟨x, fun h => (Finset.le_sup (f := id) h).not_gt hx, hp, d, hd, hxd⟩
  change eligible _ _ _ (next _ (a seed n) _) ∧ ∀ m, _ → next _ (a seed n) _ ≤ m
  rw [next, dif_pos h]
  exact ⟨Nat.find_spec h, fun m => Nat.find_min' h⟩

theorem value_parity (seed n : ℕ) : a seed n % 2 = (n + seed) % 2 := by
  cases n with
  | zero => simp [a, state]
  | succ n => exact (step seed n).1.2.1

theorem inj (seed : ℕ) : Function.Injective (a seed) := by
  apply Function.Injective.of_lt_imp_ne
  rintro i (_ | j) h e
  · omega
  exact (step seed j).1.1 (by rw [seen]; exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,e⟩)

-- Choose a recurrent digit on the target parity. A sufficiently large
-- opposite-parity bridge with this and a target digit forces the target.
theorem bij (seed : ℕ) : Function.Bijective (a seed) := by
  refine ⟨inj seed,fun m => ?_⟩
  have after (x : ℕ) (miss : ¬ ∃ i, a seed i = x) : ∃ N, ∀ n ≥ N,
      x%2 = (n+1+seed)%2 → ¬ shares (a seed n) x := by
    obtain ⟨N,hN⟩ := ((Set.finite_Iic x).preimage (inj seed).injOn).bddAbove
    refine ⟨N,fun n hn hp hs => (Nat.lt_succ_of_le hn).not_ge (hN ((step seed n).2 x ⟨?_,hp,hs⟩))⟩
    rw [seen]
    exact fun h => by obtain ⟨i,_,e⟩ := Finset.mem_image.mp h; exact miss ⟨i,e⟩
  by_contra miss
  obtain ⟨B,hB⟩ := after m miss
  obtain ⟨d,hd⟩ : ∃ d : Fin 10, ∃ᶠ n in atTop, (n+seed)%2 = m%2 ∧ d.val ∈ digits (a seed n) :=
    frequently_exists.1 (frequently_atTop.2 fun N => by
      obtain ⟨d,h⟩ := some_digit (a seed (2*N+seed+m))
      exact ⟨2*N+seed+m,by omega,⟨d,digit_lt h⟩,by omega,h⟩)
  obtain ⟨e,he⟩ := some_digit m
  obtain ⟨x,hx,hp,hxd,hxe⟩ := large_suffix d.isLt (digit_lt he) (r := 1-m%2) (by omega)
    ((state seed B).2.sup id)
  by_cases old : ∃ i, a seed i = x
  · obtain ⟨i,rfl⟩ := old
    have hi : B ≤ i := by
      by_contra! h
      exact hx.not_ge (Finset.le_sup (f := id) (by simp [seen];exact ⟨i, by omega, rfl⟩))
    have := value_parity seed i
    exact hB i hi (by omega) ⟨e,hxe,he⟩
  obtain ⟨N,hN⟩ := after x old
  obtain ⟨i,hi,par,h⟩ := frequently_atTop.1 hd N
  exact hN i hi (by omega) ⟨d,h,hxd⟩

end OMA.S_oeis_a318698

theorem OMA.solution : type_of% @OMA.S_oeis_a318698.main :=
  ⟨OMA.S_oeis_a318698.bij 0, OMA.S_oeis_a318698.bij 1⟩
