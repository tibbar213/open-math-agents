import OMAStatements.S_oeis_a104772

/-!
Goldbach encoding, https://oeis.org/A104772 and https://oeis.org/A104774.
The decoder observation is due to notes 145044, 1656836 and 2349757.
We prove it pointwise in both directions, with the actual zero fallback.
-/
namespace OMA.R_oeis_a104772_R1
open OMA.S_oeis_a104772 Finset

lemma read_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).minFac + p*q / (p*q).minFac = p+q := by
  have h := Nat.mul_le_mul hp.two_le hq.two_le
  have hm := Nat.minFac_prime (show p*q ≠ 1 by omega)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd _) with hd|hd
  · rw [(Nat.prime_dvd_prime_iff_eq hm hp).mp hd, Nat.mul_div_cancel_left _ hp.pos]
  · rw [(Nat.prime_dvd_prime_iff_eq hm hq).mp hd, Nat.mul_div_cancel _ hq.pos, add_comm]

lemma pair_fuel {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q) (s : ℕ) :
    a104774Aux (s+1) (p*q) = p+q := by
  rcases hp.eq_two_or_odd with rfl|hp'
  · have : q = 2 := by have := hq.eq_two_or_odd; omega
    subst q
    rw [a104774Aux]
    rfl
  have hq' : q % 2 = 1 := by omega
  have h : 4 < p*q := by
    have := Nat.mul_le_mul (show 3 ≤ p by have := hp.two_le; omega)
      (show 3 ≤ q by have := hq.two_le; omega)
    omega
  have ho : p*q % 2 = 1 := by rw [Nat.mul_mod, hp', hq']
  have hf : ((p*q).factorization.sum fun _ e => e) = 2 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization,
      Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl),
      Finsupp.sum_single_index (by rfl), Finsupp.sum_single_index (by rfl)]
  rw [a104774Aux, if_neg (by omega), if_neg (by omega), oddSemiprimeSum,
    if_pos ⟨ho,hf⟩, read_pair hp hq]

lemma product_decode {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q) :
    a104774 (p*q) = p+q ∧ a104774 (2*(p*q)) = p+q-1 := by
  have h := Nat.mul_le_mul hp.two_le hq.two_le
  constructor
  · unfold a104774
    exact (congrArg (fun s => a104774Aux s (p*q))
      (show p*q = (p*q-1)+1 by omega)).trans (pair_fuel hp hq he _)
  · unfold a104774
    generalize hs : 2*(p*q) = s
    have h2 : 4 < s := by omega
    have h3 : 2 ∣ s := by omega
    obtain _|s := s
    · omega
    rw [a104774Aux, if_neg (by omega), if_pos (by omega), show (s+1)/2 = p*q by omega]
    obtain _|s := s
    · omega
    rw [pair_fuel hp hq he, evenDecodeStep, if_neg (by have := hp.pos; omega)]

lemma pointwise (n : ℕ) (hn : 2 < n) :
    a104774 (a104772 n) = n ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*((n+1)/2) := by
  let k := (n+1)/2
  have he : a020481 k + a020482 k = 2*k := Nat.sub_add_cancel (Nat.findGreatest_le _)
  have code : a104772 n = if n%2 = 1 then 2*(a020481 k * a020482 k)
      else a020481 k * a020482 k := by
    unfold a104772
    rw [if_neg (by omega)]
    split_ifs with h
    · rfl
    · rw [show n/2 = k by unfold k; omega]
  rw [code]
  constructor
  · intro hd
    by_contra h
    have hz : a020482 k = 0 := by
      apply Nat.findGreatest_eq_zero_iff.mpr
      intro q _ hq hp
      exact h ⟨_, q, hp.2, hp.1, Nat.sub_add_cancel hq⟩
    rw [hz, mul_zero, mul_zero, ite_self] at hd
    have : a104774 0 = 0 := rfl
    omega
  · rintro ⟨p,q,hp,hq,hs⟩
    change p+q = 2*k at hs
    have hw : (a020482 k).Prime ∧ (a020481 k).Prime :=
      Nat.findGreatest_spec (P := fun r => r.Prime ∧ (2*k-r).Prime) (m := q)
        (by omega) ⟨hq, by rwa [show 2*k-q=p by omega]⟩
    have hdec := product_decode hw.2 hw.1 (by rw [he]; exact dvd_mul_right _ _)
    have hk : k = (n+1)/2 := rfl
    split_ifs <;> omega

lemma equivalence : (∀ n : ℕ, 1 ≤ n → a104774 (a104772 n) = n) ↔
    ∀ k : ℕ, 2 ≤ k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*k := by
  constructor
  · intro h k hk
    have w := (pointwise (2*k) (by omega)).mp (h _ (by omega))
    rwa [show (2*k+1)/2 = k by omega] at w
  · intro h n hn
    by_cases hl : n ≤ 2
    · interval_cases n <;> decide
    exact (pointwise n (by omega)).mpr (h _ (by omega))

/-- Above the cubic threshold a composite is a product of precisely two
primes, including possible squares. The smaller one is determined. -/
lemma rough {m x : ℕ} (h : 1 < m) (hx : m ≤ x) (hr : x < m.minFac ^ 3) (hc : ¬ m.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ x < r^3 ∧ m = r*s := by
  let r := m.minFac
  let s := m / r
  have hprod : m = r*s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hp : r.Prime := Nat.minFac_prime (by omega)
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hc
  have hs : 2 ≤ s := hp.two_le.trans hrs
  refine ⟨r,s,hp,?_,hrs,hr,hprod⟩
  by_contra hcomp
  have hsq := Nat.minFac_sq_le_self (show 0 < s by omega) hcomp
  have hd : s ∣ m := ⟨r, hprod.trans (mul_comm _ _)⟩
  have hl : r ≤ s.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show s ≠ 1 by omega)).two_le ((Nat.minFac_dvd s).trans hd)
  apply (not_le_of_gt hr)
  calc
    r^3 = r*r^2 := by ring
    _ ≤ r*s := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hl 2).trans hsq)
    _ = m := hprod.symm
    _ ≤ x := hx

/-- The two sieve counts differ by exactly the count of Goldbach pairs,
with the smaller summand first. This identity requires no conjecture. -/
lemma sieve_exact (k : ℕ) (hk : 2 ≤ k) :
    let P := (Icc 2 k).filter Nat.Prime
    let A := P.filter (fun p => 2*k < (2*k-p).minFac ^ 3)
    let T := P.filter (fun p => ∃ r ∈ Icc 2 (2*k), r.Prime ∧ 2*k < r^3 ∧
      r ≤ (2*k-p)/r ∧ r ∣ 2*k-p ∧ ((2*k-p)/r).Prime)
    A.card = (P.filter fun p => (2*k-p).Prime).card + T.card := by
  intro P A T
  have ha : A.filter (fun p => (2*k-p).Prime) = P.filter (fun p => (2*k-p).Prime) := by
    ext p
    simp only [A,P,mem_filter,mem_Icc]
    refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    rw [h.2.minFac_eq]
    have hq : 2 ≤ 2*k-p := by have := h.1.1.2; omega
    have ht := Nat.pow_le_pow_left hq 2
    have hu := Nat.mul_le_mul_left (2*k-p) ht
    rw [show (2*k-p)^3 = (2*k-p)*(2*k-p)^2 by ring]
    rw [show (2:ℕ)^2 = 4 by rfl] at hu
    have := h.1.1.2
    omega
  have hb : A.filter (fun p => ¬(2*k-p).Prime) = T := by
    ext p
    simp only [A,T,mem_filter]
    constructor
    · rintro ⟨⟨hp,ht⟩,hc⟩
      have hp' := (mem_Icc.mp (mem_filter.mp hp).1).2
      obtain ⟨r,s,hr,hs,hrs,hc',he⟩ := rough (m := 2*k-p) (by omega) (by omega) ht hc
      have hd : r ∣ 2*k-p := ⟨s,he⟩
      have hl := Nat.le_of_dvd (show 0 < 2*k-p by omega) hd
      refine ⟨hp,r,mem_Icc.mpr ⟨hr.two_le,by omega⟩,hr,hc',?_,hd,?_⟩ <;>
        rw [he,Nat.mul_div_cancel_left _ hr.pos] <;> assumption
    · rintro ⟨hp,r,_,hr,ht,hrs,hd,hs⟩
      have he := (Nat.mul_div_cancel' hd).symm
      have hp' := (mem_Icc.mp (mem_filter.mp hp).1).2
      have hm := Nat.minFac_prime (show 2*k-p ≠ 1 by omega)
      have hmin : r ≤ (2*k-p).minFac := by
        have hh := Nat.minFac_dvd (2*k-p)
        rcases hm.dvd_mul.mp (show (2*k-p).minFac ∣ r*((2*k-p)/r) by rwa [← he]) with d|d
        · rw [(Nat.prime_dvd_prime_iff_eq hm hr).mp d]
        · rw [(Nat.prime_dvd_prime_iff_eq hm hs).mp d]
          exact hrs
      refine ⟨⟨hp,lt_of_lt_of_le ht (Nat.pow_le_pow_left hmin _)⟩,fun hq => ?_⟩
      have eq := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
      have h1 : (2*k-p)/r = 1 := by rw [← eq,Nat.div_self hr.pos]
      exact hs.ne_one h1
  rw [← ha, ← hb, card_filter_add_card_filter_not]

set_option maxHeartbeats 1000000 in
lemma small (k : ℕ) (hk : 2 ≤ k) (hu : k < 64) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*k := by
  have test : ∀ i : Fin 64, 2 ≤ i.val →
      ∃ p ∈ [2,3,5,7,11,13,17,19,23], Nat.Prime p ∧ (2*i.val-p).Prime := by decide +kernel
  obtain ⟨p,_,hp,hq⟩ := test ⟨k,hu⟩ hk
  change Nat.Prime (2*k-p) at hq
  exact ⟨p,_,hp,hq, by have := hq.pos; omega⟩

/-- The loss in sieving prime complements further, from fourth root to cube
root, is less than half the initial population. -/
def H1 : Prop :=
  ∀ k : ℕ, 64 ≤ k →
    let P := (Icc 2 k).filter Nat.Prime
    (P.filter (fun p => 2*k < (2*k-p).minFac ^ 4)).card <
      2 * (P.filter (fun p => 2*k < (2*k-p).minFac ^ 3)).card

/-- A separate upper bound for the balanced prime-times-prime term. -/
def H2 : Prop :=
  ∀ k : ℕ, 64 ≤ k →
    let P := (Icc 2 k).filter Nat.Prime
    2 * (P.filter (fun p => ∃ r ∈ Icc 2 (2*k), r.Prime ∧ 2*k < r^3 ∧
      r ≤ (2*k-p)/r ∧ r ∣ 2*k-p ∧ ((2*k-p)/r).Prime)).card <
      (P.filter (fun p => 2*k < (2*k-p).minFac ^ 4)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a104772.main := by
  intro h₁ h₂
  apply equivalence.mpr
  intro k hk
  by_cases hu : k < 64
  · exact small k hk hu
  have hA := h₁ k (by omega)
  have hB := h₂ k (by omega)
  have hE := sieve_exact k hk
  dsimp only at hA hB hE
  have hpos : 0 < (((Icc 2 k).filter Nat.Prime).filter fun p => (2*k-p).Prime).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  simp only [mem_filter,mem_Icc] at hp
  exact ⟨p,_,hp.1.2,hp.2, Nat.add_sub_of_le (by have := hp.1.1.2; omega)⟩

end OMA.R_oeis_a104772_R1
