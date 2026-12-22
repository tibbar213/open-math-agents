import OMAStatements.S_oeis_a380756
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0c16813a6527cdba92c0750339e91367240dd89/proofs/oeis-a380756.lean

namespace ZerosProof

open OMA.S_oeis_a380756

theorem zeros_bit1 (n : ℕ) : zeros (2 * n + 1) = zeros n := by
  unfold zeros
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have e1 : (2 * n + 1) % 2 = 1 := by omega
  have e2 : (2 * n + 1) / 2 = n := by omega
  rw [e1, e2, List.count_cons_of_ne (by norm_num)]

theorem zeros_bit0 (n : ℕ) (hn : 0 < n) : zeros (2 * n) = zeros n + 1 := by
  unfold zeros
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have e1 : (2 * n) % 2 = 0 := by omega
  have e2 : (2 * n) / 2 = n := by omega
  rw [e1, e2, List.count_cons_self]

theorem zeros_ones (t : ℕ) : zeros (2 ^ t - 1) = 0 := by
  induction t with
  | zero => simp [zeros]
  | succ t ih =>
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have e : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by omega
    rw [e, zeros_bit1, ih]

theorem zeros_shift (c : ℕ) (hc : 0 < c) (z : ℕ) : zeros (c * 2 ^ z) = zeros c + z := by
  induction z with
  | zero => simp
  | succ z ih =>
    have e : c * 2 ^ (z + 1) = 2 * (c * 2 ^ z) := by grind
    rw [e, zeros_bit0 _ (by positivity), ih]
    ring

-- One block of ones, then z zeroes and a final one. Choosing the block
-- length as a large multiple of φ(u) makes the number 1 modulo the odd part.
theorem above (n B : ℕ) (hn : 0 < n) : ∃ m > B, m.Coprime n ∧ zeros m = zeros n := by
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  let t := u.totient * (B+1)
  let z := zeros (2^e*u)
  let c := (2^t-1)*2^z
  have hphi : 0 < u.totient := Nat.totient_pos.mpr hu.pos
  have ht : B+1 ≤ t := Nat.le_mul_of_pos_left _ hphi
  have hpow : t < 2^t := Nat.lt_two_pow_self
  have hle : 2^t-1 ≤ c := Nat.le_mul_of_pos_right _ (by positivity)
  have mod : 2^t ≡ 1 [MOD u] := by
    rw [show t = u.totient * (B+1) from rfl,pow_mul]
    simpa using (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hu)).pow (B+1)
  have dv : u ∣ 2^t-1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp mod.symm
  refine ⟨2*c+1,by omega, (Nat.Coprime.pow_right e (Nat.coprime_two_right.mpr ⟨c,rfl⟩)).mul_right ?_,?_⟩
  · obtain ⟨k,hk⟩ : u ∣ 2*c := (dv.trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
    rw [hk]; simp
  · rw [zeros_bit1, show c = (2^t-1)*2^z from rfl,zeros_shift _ (by omega),zeros_ones,zero_add]

theorem spec {n : ℕ} (hn : 0 < n) : IsLeast {x : ℕ | 0 < x ∧
    (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧ Nat.Coprime n x ∧ zeros n = zeros x} (a n) := by
  obtain ⟨m,hm,hc,hz⟩ := above n ((Finset.range n).sup a) hn
  conv_rhs => rw [a]
  apply isLeast_csInf
  refine ⟨m,by omega,fun i _ h => hm.not_ge ?_,hc.symm,hz.symm⟩
  exact h ▸ Finset.le_sup (f := a) (Finset.mem_range.mpr i.isLt)

theorem inj : Set.InjOn a (Set.Ioi 0) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with h | h | h
  · exact ((spec hj).1.2.1 ⟨i,h⟩ hi e).elim
  · exact h
  · exact ((spec hi).1.2.1 ⟨j,h⟩ hj e.symm).elim

theorem sol : type_of% @OMA.S_oeis_a380756.main := by
  refine ⟨fun m hm => ?_, fun _ _ hi hj => inj hi hj⟩
  by_contra miss
  let S := {n | 0 < n ∧ a n ≤ m}
  have sub : a '' S ⊆ Set.Iic m := Set.image_subset_iff.2 fun _ h => h.2
  obtain ⟨B,hB⟩ := (Set.Finite.of_finite_image ((Set.finite_Iic m).subset sub)
    (inj.mono (show S ⊆ Set.Ioi 0 from fun _ h => h.1))).bddAbove
  obtain ⟨n,hn,hc,hz⟩ := above m B hm
  have hp : 0 < n := by omega
  exact hn.not_ge (hB (a := n) ⟨hp,(spec hp).2 ⟨hm,fun i hi h => miss ⟨i,hi,h⟩,hc,hz⟩⟩)

end ZerosProof

theorem OMA.solution : type_of% @OMA.S_oeis_a380756.main := ZerosProof.sol
