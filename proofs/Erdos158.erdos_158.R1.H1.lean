import OMAReductions.R_Erdos158_erdos_158_R1

/-! Dyadic block argument for Sidon sets. The strategy of using disjoint
bins with a prefix recurrence was suggested in LTS note 68988. -/
namespace SidonBins
open Finset

/-- Pairs in the same bin have distinct nonzero signed differences. -/
lemma energy {S : Finset ℕ} (h : IsSidon (S : Set ℕ)) {m : ℕ} (hm : 0 < m)
    (f : ℕ → Finset ℕ) (hf : ∀ i a, a ∈ f i → a ∈ S ∧ a/m = i) :
    ∑ i ∈ range m, (f i).card ^ 2 ≤ 4*m := by
  let Q := (range m).sigma (fun i => (f i).offDiag)
  have bound : Q.card ≤ 2*m := by
    have hi : Q.card ≤ (Ico (-(m:ℤ)) m).card := by
      apply card_le_card_of_injOn (fun p => (p.2.1 : ℤ) - p.2.2)
      · rintro ⟨i,a,b⟩ hp
        simp only [mem_coe,Q,mem_sigma,mem_offDiag] at hp
        obtain ha := (hf i a hp.2.1).2
        obtain hb := (hf i b hp.2.2.1).2
        have la := Nat.div_mul_le_self a m
        have lb := Nat.div_mul_le_self b m
        have ua := Nat.lt_div_mul_add (a:=a) hm
        have ub := Nat.lt_div_mul_add (a:=b) hm
        rw [ha] at la ua
        rw [hb] at lb ub
        apply mem_Ico.mpr
        change -(m:ℤ) ≤ (a:ℤ)-b ∧ (a:ℤ)-b < m
        omega
      · rintro ⟨i,a,b⟩ hx ⟨j,c,d⟩ hy he
        simp only [mem_coe,Q,mem_sigma,mem_offDiag] at hx hy
        obtain ⟨ha,hi⟩ := hf i a hx.2.1
        obtain ⟨hc,hj⟩ := hf j c hy.2.1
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
theorem finite_bound (r : ℕ) (S : Finset ℕ)
    (h : IsSidon (S : Set ℕ)) :
    ∃ k ∈ Set.Icc r (2*r), (S.filter (· < 2^k)).card^2 * k ≤ 36 * 2^k := by
  let f (i : ℕ) := S.filter (fun a => a/2^r = i)
  have hm : 0 < (2:ℕ)^r := by positivity
  have he := energy h hm f fun i a ha =>
    mem_filter.mp ha
  obtain ⟨j,hj,hb⟩ := window (fun i => (f i).card) r he
  refine ⟨r+j, ⟨by omega,by omega⟩, ?_⟩
  have hx : Set.MapsTo (fun a : ℕ => a/2^r) (↑(S.filter (· < 2^(r+j))) : Set ℕ)
      (↑(range (2^j)) : Set ℕ) := by
    intro a ha
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [mul_comm,← pow_add]
    exact hu
  rw [card_eq_sum_card_fiberwise hx]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (sum_le_sum ?_) 2)) hb
  intro i _
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))

end SidonBins
open Finset Filter Real

lemma good_scale {A : Set ℕ} (h : IsSidon A) (r : ℕ) :
    ∃ k ≥ r, (A ∩ Set.Iio (2^k)).ncard^2 * k ≤ 36*2^k := by
  classical
  let S := (range (2^(2*r))).filter (· ∈ A)
  have hs : IsSidon (S : Set ℕ) := by
    intro a ha b hb c hc d hd
    exact h _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _ (mem_filter.mp hc).2 _ (mem_filter.mp hd).2
  obtain ⟨k,⟨hk,hu⟩,hb⟩ := SidonBins.finite_bound r S hs
  refine ⟨k,hk,?_⟩
  have he : A ∩ Set.Iio (2^k) = ↑(S.filter (· < 2^k)) := by
    ext x
    simp only [S,mem_coe,mem_filter, mem_range, Set.mem_inter_iff, Set.mem_Iio]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    constructor
    · exact fun h => ⟨⟨h.2.trans_le this,h.1⟩,h.2⟩
    · exact fun h => ⟨h.1.2,h.2⟩
  rwa [he,Set.ncard_coe_finset]
theorem OMA.solution : OMA.R_Erdos158_erdos_158_R1.H1 := by
  intro A _ h
  have aux : ∀ c : ℝ, (∃ N : ℕ, ∀ n ≥ N, c ≤ ↑(A ∩ Set.Iio n).ncard * (n:ℝ)^(-1/2:ℝ)) → c ≤ 0 := by
    rintro c ⟨N,hN⟩
    by_contra! hc
    obtain ⟨r,hr⟩ := exists_nat_gt (36 / c^2)
    obtain ⟨k,hk,hb⟩ := good_scale h (max r N)
    have hl := hN (2^k) ((le_max_right _ _).trans (hk.trans Nat.lt_two_pow_self.le))
    rw [show (-1/2:ℝ) = -(1/2) by ring, rpow_neg (by positivity), ← sqrt_eq_rpow,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hl
    have hs := pow_le_pow_left₀ (by positivity) hl 2
    rw [mul_pow,sq_sqrt (by positivity)] at hs
    have hu : (36:ℝ) < (k:ℝ) * c^2 := (div_lt_iff₀ (by positivity)).mp
      (hr.trans_le (by exact_mod_cast (le_max_left _ _).trans hk))
    have hb' : ((A ∩ Set.Iio (2^k)).ncard:ℝ)^2 * k ≤ 36 * (↑(2^k:ℕ):ℝ) := by exact_mod_cast hb
    nlinarith only [hb',mul_lt_mul_of_pos_right hu (show (0:ℝ) < ↑(2^k:ℕ) by positivity),
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k)]
  simp only [liminf_eq, eventually_atTop]
  exact le_antisymm (csSup_le ⟨0,0,fun n _ => by positivity⟩ aux)
    (le_csSup ⟨0,aux⟩ ⟨0,fun n _ => by positivity⟩)
