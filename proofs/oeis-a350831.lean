import OMAStatements.S_oeis_a350831
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0c16813a6527cdba92c0750339e91367240dd89/proofs/oeis-a350831.lean
import Mathlib

namespace OMA.P_oeis_a350831

open OMA.S_oeis_a350831

private lemma exists_paired {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    ∃ f : ℕ, 1 ≤ f ∧ f ≤ 9 ∧ paired d f := by
  have chk : ∀ i : Fin 9, ∃ j : Fin 9, paired (i.val + 1) (j.val + 1) := by unfold paired; decide +kernel
  obtain ⟨j, hj⟩ := chk ⟨d - 1, by omega⟩
  rw [show d - 1 + 1 = d by omega] at hj
  exact ⟨j.val + 1, by omega, by have := j.isLt; omega, hj⟩

private lemma getLastD_mul_pow_add {f e k : ℕ} (hf1 : 1 ≤ f) (hf9 : f ≤ 9)
    (he1 : 1 ≤ e) (he9 : e ≤ 9) (hk : 1 ≤ k) :
    (Nat.digits 10 (f * 10 ^ k + e)).getLastD 0 = f := by
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := k - 1) (m := f) (n := e) (by decide) (by omega)
  rw [Nat.digits_of_lt 10 e (by omega) (by omega), Nat.digits_of_lt 10 f (by omega) (by omega)] at h
  simp only [List.length_singleton, show 1 + (k - 1) = k by omega] at h
  rw [show f * 10 ^ k + e = e + 10 ^ k * f by ring, ← h, List.getLastD_eq_getLast?, List.getLast?_append]
  rfl

private lemma cand_nonempty (used : List ℕ) (hmod : used.headD 1 % 10 ≠ 0) :
    {y : ℕ | y ∉ used ∧ 0 < y ∧ allowed (used.headD 1) y}.Nonempty := by
  obtain ⟨f, hf1, hf9, hpf⟩ := exists_paired (by omega : 1 ≤ used.headD 1 % 10) (by omega)
  let k := used.sum + 1
  refine ⟨f * 10 ^ k + 1, fun hmem => ?_, by omega, ?_, ?_⟩
  · have hle := List.le_sum_of_mem hmem
    have hpow : k < 10 ^ k := Nat.lt_pow_self (by decide : 1 < 10)
    have : 10 ^ k ≤ f * 10 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [k] at hle hpow this; omega
  · dsimp only [k]; rw [pow_succ 10 used.sum, ← mul_assoc, Nat.mul_add_mod_self_right]; decide
  · rw [getLastD_mul_pow_add hf1 hf9 (by decide) (by decide) (by omega)]; exact hpf

private lemma history_mod (n : ℕ) : (history n).headD 1 % 10 ≠ 0 ∧ 0 < (history n).headD 1 := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    have hmem := Nat.sInf_mem (cand_nonempty (history n) ih.1)
    exact ⟨hmem.2.2.1, hmem.2.1⟩

private lemma mem_history_iff (n x : ℕ) : x ∈ history n ↔ ∃ i < n+1, term i = x := by
  induction n with
  | zero => simp [history,term,eq_comm]
  | succ n ih =>
    change x ∈ term (n+1) :: history n ↔ _
    rw [Nat.exists_lt_succ_right,List.mem_cons,ih,show x = term (n+1) ↔ term (n+1) = x by exact eq_comm,or_comm]

private lemma inj : Function.Injective term := by
  apply Function.Injective.of_lt_imp_ne
  rintro i (_ | j) h e
  · omega
  exact (Nat.sInf_mem (cand_nonempty (history j) (history_mod j).1)).1
    ((mem_history_iff j _).mpr ⟨i,h,e⟩)

open Filter

-- A missing target cannot be allowed after a sufficiently late term.
private lemma force {m : ℕ} (hm : 0 < m) (hmod : m % 10 ≠ 0)
    (h : ∃ᶠ n in atTop, paired (term n % 10) ((Nat.digits 10 m).getLastD 0)) :
    ∃ i, term i = m := by
  by_contra miss
  obtain ⟨N,hN⟩ := ((Set.finite_Iic m).preimage inj.injOn).bddAbove
  obtain ⟨n,hn,hp⟩ := frequently_atTop.1 h N
  have le : term (n+1) ≤ m := Nat.sInf_le ⟨fun he => by
    obtain ⟨j,_,e⟩ := (mem_history_iff n m).mp he
    exact miss ⟨j,e⟩,hm,hmod,hp⟩
  exact (Nat.lt_succ_of_le hn).not_ge (hN le)

theorem main_proof : type_of% @OMA.S_oeis_a350831.main := by
  intro m hm hmod
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have hfb : 1 ≤ (Nat.digits 10 m).getLastD 0 ∧ (Nat.digits 10 m).getLastD 0 ≤ 9 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
    have := Nat.getLast_digit_ne_zero 10 hm.ne'
    have := Nat.digits_lt_base (by decide : 1 < 10) (List.getLast_mem hne)
    omega
  obtain ⟨e, he1, he9, hpe⟩ := exists_paired hfb.1 hfb.2
  obtain ⟨d,hd⟩ : ∃ d : Fin 10, ∃ᶠ n in atTop, term n % 10 = d.val :=
    frequently_exists.1 (frequently_atTop.2 fun N => ⟨N,le_rfl,⟨_,Nat.mod_lt _ (by decide)⟩,rfl⟩)
  obtain ⟨i,_,hi⟩ := frequently_atTop.1 hd 0
  have hne : d.val ≠ 0 := hi ▸ (history_mod i).1
  obtain ⟨f,hf1,hf9,hpf⟩ := exists_paired (Nat.pos_of_ne_zero hne) (by have := d.isLt; omega)
  apply force hm hmod
  refine frequently_atTop.2 fun N => ?_
  let k := (history N).sum+1
  have hk : 1 ≤ k := Nat.succ_pos _
  let x := f * 10^k + e
  have hlast : x % 10 = e := by
    unfold x k
    rw [pow_succ,← mul_assoc,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have hfirst := getLastD_mul_pow_add hf1 hf9 he1 he9 hk
  obtain ⟨n,hn⟩ := force (m := x) (by unfold x;omega) (by omega) (hd.mono fun _ h => by
    rw [h]; unfold x; rw [hfirst]; exact hpf)
  refine ⟨n,?_,by rw [hn,hlast];exact hpe.symm⟩
  by_contra! lt
  have hl := List.le_sum_of_mem ((mem_history_iff N x).mpr ⟨n,by omega,hn⟩)
  have hp : k < 10^k := Nat.lt_pow_self (by decide : 1 < 10)
  have : 10^k ≤ f*10^k := Nat.le_mul_of_pos_left _ hf1
  unfold x at hl
  unfold k at *
  omega

end OMA.P_oeis_a350831

theorem OMA.solution : type_of% @OMA.S_oeis_a350831.main := OMA.P_oeis_a350831.main_proof
