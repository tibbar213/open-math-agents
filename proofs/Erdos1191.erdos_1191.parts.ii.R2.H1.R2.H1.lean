import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2
import Mathlib

/-! Erdős–Turán parabola as in the previous solution and Erdos44.sidon_set_lower_bound.
Using Bertrand at the integer square root gives the factor eight of note #1241918
uniformly for all intervals [t,2t) with t ≥ 32. -/

open Finset

private lemma parabola (t : ℕ) : ∃ S : Finset ℕ, S ⊆ Ico t (2*t) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d → a=c ∧ b=d ∨ a=d ∧ b=c) ∧
    (32 ≤ t → t < S.card^2 * 8) := by
  by_cases ht : 32 ≤ t
  · let n := (t/8).sqrt
    have hn : 2 ≤ n := Nat.le_sqrt'.mpr (by norm_num; omega)
    obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    have : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have : (2 : ℕ) = 0 := CharP.natCast_injOn_Iio (ZMod p) p
        (show 2 < p by omega) hp.pos (by simpa using h)
      omega
    let f (a : ZMod p) := t + (2*p*a.val + (a^2).val)
    have decode (a b : ZMod p) : (f a + f b - 2*t) / (2*p) = a.val+b.val := by
      have h : (a^2).val + (b^2).val < 2*p := by have := (a^2).val_lt; have := (b^2).val_lt; omega
      rw [show f a + f b = 2*t + (2*p*(a.val+b.val) + ((a^2).val+(b^2).val)) by unfold f; ring,
        Nat.add_sub_cancel_left, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
    have recover {a b c d} (h : f a + f b = f c + f d) : a+b=c+d := by
      have e := (decode a b).symm.trans ((congrArg (fun m => (m-2*t)/(2*p)) h).trans (decode c d))
      simpa using congrArg (Nat.cast : ℕ → ZMod p) e
    refine ⟨univ.image f, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      have hsq : n^2 ≤ t/8 := Nat.sqrt_le' _
      have fit : 2*p*p ≤ t := by nlinarith [Nat.pow_le_pow_left hi 2, Nat.div_mul_le_self t 8]
      have m := Nat.mul_le_mul_left (2*p) a.val_lt
      rw [Nat.mul_succ] at m
      have := (a^2).val_lt
      rw [mem_Ico]; unfold f; omega
    · simp only [mem_image, mem_univ, true_and]
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ h
      have hs := recover h
      have hq := congrArg (Nat.cast : ℕ → ZMod p) h
      simp [f, add_assoc] at hq
      have hz : 2*((a-c)*(a-d)) = 0 := by linear_combination (a-b-c-d)*hs + hq
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h2) with e|e <;>
        rw [sub_eq_zero] at e <;> grind
    · intro _
      have hinj : Function.Injective f := fun a b h => add_right_cancel (recover (congrArg (· + f 0) h))
      rw [card_image_of_injective _ hinj, card_univ, ZMod.card]
      have hl : t/8 < p^2 := (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left lo 2)
      omega
  · exact ⟨∅, empty_subset _, by simp, fun h => (ht h).elim⟩

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2.H1 := by
  choose A ha hs hd using fun j : ℕ => parabola (2^j)
  refine ⟨0,5,A, fun j => by simpa [pow_succ'] using ha j,hs,?_⟩
  intro j hj
  have h : 32 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  exact (hd j h).le.trans (Nat.mul_le_mul_left _ (by norm_num; nlinarith))
