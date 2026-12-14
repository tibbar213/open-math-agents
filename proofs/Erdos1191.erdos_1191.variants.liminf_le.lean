import FormalConjectures.ErdosProblems.«1191»

/-! Dyadic block argument for Sidon sets. The strategy of using disjoint
bins with a prefix recurrence was suggested in LTS note 68988. -/
namespace SidonBins
open Finset

/-- Pairs in the same bin have distinct nonzero signed differences. -/
lemma energy {S : Finset ℕ} (h : IsSidon (S : Set ℕ)) {m : ℕ} (hm : 0 < m)
    (f : ℕ → Finset ℕ) (hf : ∀ i a, a ∈ f i → a ∈ S ∧ (a-1)/m = i ∧ 0 < a) :
    ∑ i ∈ range m, (f i).card ^ 2 ≤ 4*m := by
  let Q := (range m).sigma (fun i => (f i).offDiag)
  have bound : Q.card ≤ 2*m := by
    have hi : Q.card ≤ (Ico (-(m:ℤ)) m).card := by
      apply card_le_card_of_injOn (fun p => (p.2.1 : ℤ) - p.2.2)
      · rintro ⟨i,a,b⟩ hp
        simp only [mem_coe,Q,mem_sigma,mem_offDiag] at hp
        obtain ⟨ha,ha0⟩ := (hf i a hp.2.1).2
        obtain ⟨hb,hb0⟩ := (hf i b hp.2.2.1).2
        have la := Nat.div_mul_le_self (a-1) m
        have lb := Nat.div_mul_le_self (b-1) m
        have ua := Nat.lt_div_mul_add (a:=a-1) hm
        have ub := Nat.lt_div_mul_add (a:=b-1) hm
        rw [ha] at la ua
        rw [hb] at lb ub
        apply mem_Ico.mpr
        change -(m:ℤ) ≤ (a:ℤ)-b ∧ (a:ℤ)-b < m
        omega
      · rintro ⟨i,a,b⟩ hx ⟨j,c,d⟩ hy he
        simp only [mem_coe,Q,mem_sigma,mem_offDiag] at hx hy
        obtain ⟨ha,hi,_⟩ := hf i a hx.2.1
        obtain ⟨hc,hj,_⟩ := hf j c hy.2.1
        change (a:ℤ) - b = (c:ℤ) - d at he
        rcases h a ha c hc d (hf j d hy.2.2.1).1 b (hf i b hx.2.2.1).1 (by omega) with hh|hh
        · obtain ⟨rfl,rfl⟩ := hh
          rw [← hi,← hj]
        · exact (hx.2.2.2 hh.1).elim
    rw [Int.card_Ico] at hi
    omega
  let a (i : ℕ) := (f i).card
  have hn : ∑ i ∈ range m, a i ^ 2 ≤ Q.card + ∑ i ∈ range m, a i := by
    rw [show Q.card = _ from card_sigma _ _, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [offDiag_card,sq]
    unfold a
    omega
  have hcs := sq_sum_le_card_mul_sum_sq (s:=range m) (f:=a)
  rw [card_range, Nat.cast_id] at hcs
  have small : (∑ i ∈ range m, a i) ≤ 2*m := by
    by_contra! H
    nlinarith [Nat.mul_le_mul_left m (hn.trans (Nat.add_le_add_right bound _))]
  exact hn.trans (by omega)

/-- Discrete Hardy estimate. Charge the square of each incoming half to
its own energy, keeping four times the current normalized square in reserve. -/
lemma window (a : ℕ → ℕ) (r : ℕ)
    (he : ∑ i ∈ range (2^r), a i ^ 2 ≤ 4 * 2^r) :
    ∃ j ≤ r, (∑ i ∈ range (2^j), a i)^2 * (r+j) ≤ 36 * 2^(r+j) := by
  let P (j : ℕ) := ∑ i ∈ range (2^j), a i
  let E (j : ℕ) := ∑ i ∈ range (2^j), a i ^ 2
  by_contra! h
  -- The tangent at the midpoint bounds the reciprocal weight from below.
  have big (j : ℕ) (hj : j ≤ r) : 32*r * 2^r * 2^j < r^2 * P j ^ 2 + 16*j * 2^r * 2^j := by
    have H := h j hj
    rw [pow_add] at H
    change _ < P j ^ 2 * (r+j) at H
    have h0 : 0 < r+j := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at H; omega)
    apply Nat.lt_of_mul_lt_mul_left (a := r+j)
    have ht : 32*r*(r+j) ≤ 36*r^2 + 16*j*(r+j) := by
      nlinarith [sq_nonneg ((r : ℤ)-2*j)]
    have hr : 0 < r := by omega
    nlinarith only [Nat.mul_lt_mul_of_pos_left H (show 0 < r^2 by positivity),
      Nat.mul_le_mul_right (2^r*2^j) ht]
  have inv (j : ℕ) (hj : j ≤ r) :
      (32*r+8) * 2^r * 2^j * j + 4*r^2*P j^2 ≤ 6*r^2*2^j * E j + 8*j^2*2^r*2^j := by
    induction j with
    | zero => simp [P,E]; nlinarith [Nat.zero_le (r^2 * a 0 ^ 2)]
    | succ j ih =>
      have le : 2^j ≤ (2:ℕ)^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      let I := Ico (2^j) (2^(j+1))
      let B := ∑ i ∈ I, a i
      let F := ∑ i ∈ I, a i ^ 2
      have hp : P (j+1) = P j + B := (sum_range_add_sum_Ico a le).symm
      have hE : E (j+1) = E j + F := (sum_range_add_sum_Ico (fun i => a i ^ 2) le).symm
      have hb : B^2 ≤ 2^j * F := by
        have hh := sq_sum_le_card_mul_sum_sq (s:=I) (f:=a)
        have hi : I.card = 2^j := by unfold I; rw [Nat.card_Ico,pow_succ]; omega
        rwa [hi, Nat.cast_id] at hh
      have hsq : 4*(P j+B)^2 ≤ 6*P j^2 + 12*B^2 := by
        nlinarith [sq_nonneg ((P j : ℤ)-2*B)]
      rw [hp,hE,pow_succ]
      have ho := ih (by omega)
      have hg := big j (by omega)
      nlinarith only [ho,hg,Nat.mul_le_mul_left (r^2) hsq, Nat.mul_le_mul_left (r^2) hb]
  have hh : E r ≤ 4*2^r := he
  nlinarith only [inv r le_rfl, big r le_rfl, Nat.mul_le_mul_left (6*r^2*2^r) hh,
    Nat.zero_le (r*2^r*2^r)]

/-- The upper cutoff on S is unnecessary. -/
theorem finite_bound (r : ℕ) (S : Finset ℕ) (hpos : ∀ a ∈ S, 0 < a)
    (h : IsSidon (S : Set ℕ)) :
    ∃ k ∈ Set.Icc r (2*r), (S.filter (· ≤ 2^k)).card^2 * k ≤ 36 * 2^k := by
  let f (i : ℕ) := S.filter (fun a => (a-1)/2^r = i)
  have hm : 0 < (2:ℕ)^r := by positivity
  have he := energy h hm f fun i a ha =>
    ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,hpos _ (mem_filter.mp ha).1⟩
  obtain ⟨j,hj,hb⟩ := window (fun i => (f i).card) r he
  refine ⟨r+j, ⟨by omega,by omega⟩, ?_⟩
  have hx : Set.MapsTo (fun a : ℕ => (a-1)/2^r) (↑(S.filter (· ≤ 2^(r+j))) : Set ℕ)
      (↑(range (2^j)) : Set ℕ) := by
    intro a ha
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [mul_comm,← pow_add]
    have := hpos a ha
    omega
  rw [card_eq_sum_card_fiberwise hx]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (sum_le_sum ?_) 2)) hb
  intro i _
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))

end SidonBins
open Finset Filter Real

lemma good_scale {A : Set ℕ} (h : IsSidon A) (r : ℕ) :
    ∃ k ≥ r, (A ∩ Set.Icc 1 (2^k)).ncard^2 * k ≤ 36*2^k := by
  classical
  let S := (Icc 1 (2^(2*r))).filter (· ∈ A)
  have hp : ∀ a ∈ S, 0 < a := fun _ ha => (mem_Icc.mp (mem_filter.mp ha).1).1
  have hs : IsSidon (S : Set ℕ) := by
    intro a ha b hb c hc d hd
    exact h _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _ (mem_filter.mp hc).2 _ (mem_filter.mp hd).2
  obtain ⟨k,⟨hk,hu⟩,hb⟩ := SidonBins.finite_bound r S hp hs
  refine ⟨k,hk,?_⟩
  have he : A ∩ Set.Icc 1 (2^k) = ↑(S.filter (· ≤ 2^k)) := by
    ext x
    simp only [S,mem_coe,mem_filter, mem_Icc, Set.mem_inter_iff,Set.mem_Icc]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    constructor
    · exact fun h => ⟨⟨⟨h.2.1,h.2.2.trans this⟩,h.1⟩,h.2.2⟩
    · exact fun h => ⟨h.1.2,h.1.1.1,h.2⟩
  rwa [he,Set.ncard_coe_finset]
lemma log_bound {m k : ℕ} (h : m^2*k ≤ 36*2^k) :
    (m:ℝ) / √(↑(2^k : ℕ)) * √(log (↑(2^k : ℕ))) ≤ 6 := by
  push_cast
  have hc : (m:ℝ)^2 * k ≤ 36 * (2:ℝ)^k := by exact_mod_cast h
  have hl : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have hu : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [log_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (m:ℝ)^2*k by positivity)]
theorem OMA.solution : type_of% @Erdos1191.erdos_1191.variants.liminf_le := by
  intro A _ h
  refine ⟨6, by norm_num, liminf_le_of_frequently_le' ?_⟩
  rw [frequently_atTop]
  intro r
  obtain ⟨k,hk,hb⟩ := good_scale h r
  refine ⟨2^k, hk.trans (Nat.lt_two_pow_self.le), ENNReal.ofReal_le_ofReal ?_⟩
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow]
  exact log_bound hb
