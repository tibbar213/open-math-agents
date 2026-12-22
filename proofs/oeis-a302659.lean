import OMAStatements.S_oeis_a302659
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0c16813a6527cdba92c0750339e91367240dd89/proofs/oeis-a302659.lean

namespace OMA.A302659

open OMA.S_oeis_a302659

private def alt (ds : List ℕ) (z : ℤ) : ℤ :=
  ds.foldr (fun d acc => (d : ℤ) - acc) z

private theorem alt_addend (ds : List ℕ) (z : ℤ) :
    alt ds z = alt ds 0 + (-1) ^ ds.length * z := by
  induction ds with
  | nil => simp [alt]
  | cons d ds ih =>
    change (d : ℤ) - alt ds z = (d : ℤ) - alt ds 0 + (-1) ^ (ds.length + 1) * z
    rw [ih, pow_succ]
    ring

private theorem alt_append (ds es : List ℕ) (z : ℤ) :
    alt (ds ++ es) z = alt ds (alt es z) := by simp [alt]

private theorem alt_zeroes (k : ℕ) : alt (List.replicate k 0) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change (0 : ℤ) - alt (List.replicate k 0) 0 = 0
    rw [ih, sub_zero]

private theorem mirror_small {b k x : ℕ} (hb : 1 < b) (hk : Odd k)
    (hx : 0 < x) (hlt : x < b^k) :
    alternatingDigitSum b (x * (1 + b^k)) = 0 := by
  let ds := Nat.digits b x
  have hl : ds.length ≤ k := (Nat.digits_length_le_iff hb x).mpr hlt
  have hd := Nat.digits_append_zeroes_append_digits (k := k-ds.length) hb hx (n := x)
  change ds ++ List.replicate (k-ds.length) 0 ++ ds =
    Nat.digits b (x + b^(ds.length+(k-ds.length))*x) at hd
  rw [show ds.length+(k-ds.length) = k by omega] at hd
  rw [show x*(1+b^k) = x+b^k*x by ring]
  unfold alternatingDigitSum
  rw [← hd]
  change alt (ds ++ List.replicate (k-ds.length) 0 ++ ds) 0 = 0
  rw [alt_append, alt_addend]
  have hlen : (ds ++ List.replicate (k-ds.length) 0).length = k := by simp; omega
  rw [hlen, alt_append ds, alt_zeroes, hk.neg_one_pow]
  ring

private theorem mirror_neighbor {b k x : ℕ} (hb : 1 < b) (hk : Odd k)
    (hx : 0 < x) (hle : x ≤ b^k) :
    alternatingDigitSum b (x * (1 + b^k)) = 0 := by
  rcases lt_or_eq_of_le hle with h | rfl
  · exact mirror_small hb hk hx h
  · have hz : 1 < b^k := by
      obtain ⟨j, hj⟩ := hk
      have hh := Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ k by omega)
      rw [pow_one] at hh
      exact hb.trans_le hh
    have h := mirror_small hb hk Nat.zero_lt_one hz
    simp only [one_mul] at h
    change alt (Nat.digits b (1+b^k)) 0 = 0 at h
    unfold alternatingDigitSum
    rw [Nat.digits_base_pow_mul hb (by positivity)]
    change alt (List.replicate k 0 ++ Nat.digits b (1+b^k)) 0 = 0
    rw [alt_append,alt_addend,alt_zeroes]
    rw [h,mul_zero,add_zero]

private theorem large_pow {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    ∃ k : ℕ, Odd k ∧ N < b^k := by
  refine ⟨2*N+1,⟨N,rfl⟩,?_⟩
  have hpow := Nat.pow_le_pow_left hb (2*N+1)
  have hlarge := Nat.lt_two_pow_self (n := 2*N+1)
  omega

-- The recursion sees exactly the part of the prefix needed by Eligible.
private noncomputable def seq (b n : ℕ) : ℕ := by
  classical
  exact Nat.strongRecOn n fun k prev => if k = 0 then 1 else
    sInf {m | Eligible b (fun j => if h : j < k then prev j h else 0) (k-1) m}

private theorem least {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    IsLeast {m | Eligible b (seq b) n m} (seq b (n+1)) := by
  have eq : seq b (n+1) = sInf {m | Eligible b (seq b) n m} := by
    unfold seq
    rw [Nat.strongRecOn_eq]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    congr 1
    ext m
    simp only [Set.mem_ofPred_eq, Eligible, Nat.lt_succ_self, dif_pos]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    exact forall_congr' fun j => forall_congr' fun hj => by simp [show j < n+1 by omega]
  rw [eq]
  apply isLeast_csInf
  let M := (Finset.range (n+1)).sup (seq b)
  have bound (i) (hi : i ≤ n) : seq b i ≤ M := Finset.le_sup (f := seq b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  obtain ⟨k,hk,hpow⟩ := large_pow hb M
  refine ⟨1+b^k,by omega,fun j hj => by have := bound j hj; omega,?_⟩
  by_cases hx : seq b n = 0
  · simp [hx, alternatingDigitSum]
  exact mirror_small hb hk (Nat.pos_of_ne_zero hx) ((bound n le_rfl).trans_lt hpow)

open Finset

theorem all_visited : type_of% @OMA.S_oeis_a302659.main := by
  intro b hb
  let a := seq b
  have ha : a 0 = 1 := by unfold a seq; rw [Nat.strongRecOn_eq]; simp
  have greedy (n) : IsLeast {m | Eligible b a n m} (a (n+1)) := least hb n
  have pos : ∀ i, 0 < a i := by
    rintro (_ | i)
    · simp [ha]
    exact (greedy i).1.1
  have inj : Function.Injective a := by
    apply Function.Injective.of_lt_imp_ne
    rintro i (_ | j) e
    · omega
    exact (greedy j).1.2.1 i (Nat.le_of_lt_succ e)
  refine ⟨a,ha,greedy,fun m hm => ?_⟩
  suffices h : ∃ i, a i = m by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,hi,fun _ hj => inj (hj.trans hi.symm)⟩
  by_contra! miss
  obtain ⟨N,hN⟩ := ((Set.finite_Iic m).preimage inj.injOn).bddAbove
  obtain ⟨k,hk,hpow⟩ := large_pow hb (max m ((range (N+1)).sup a))
  -- Cross a large mirrored value for the first time. The previous term
  -- fits in one block, so the greedy rule must hit the mirror exactly.
  have ex : ∃ j, 1+b^k ≤ a j := by
    obtain ⟨T,hT⟩ := ((Set.finite_Iic (b^k)).preimage inj.injOn).bddAbove
    exact ⟨T+1,by by_contra! h; exact (Nat.lt_succ_self T).not_ge (hT (by omega : a (T+1) ≤ b^k))⟩
  let j := Nat.find ex
  have lower : 1+b^k ≤ a j := Nat.find_spec ex
  have late : N < j := by
    by_contra! h
    have := le_sup (f := a) (mem_range.mpr (by omega : j < N+1))
    omega
  have eq : a j = 1+b^k := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have prev (t : ℕ) (ht : t ≤ i) : a t < 1+b^k :=
      lt_of_not_ge (Nat.find_min ex (show t < j by omega))
    refine le_antisymm ?_ lower
    rw [hi]
    exact (greedy i).2 ⟨by omega,fun t ht => (prev t ht).ne,
      mirror_neighbor hb hk (pos i) (by have := prev i le_rfl; omega)⟩
  have small : a (j+1) ≤ m := (greedy j).2 ⟨hm,fun i _ => miss i,by
    rw [eq,mul_comm]
    exact mirror_small hb hk hm (by omega)⟩
  exact (Nat.lt_succ_of_lt late).not_ge (hN small)

end OMA.A302659

theorem OMA.solution : type_of% @OMA.S_oeis_a302659.main := OMA.A302659.all_visited
