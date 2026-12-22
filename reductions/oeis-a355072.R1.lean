import OMAStatements.S_oeis_a355072

/-
Each old edge forbids at most four successors. Although terms may repeat,
the products of consecutive terms are distinct. Thus a fixed finite set
of primes cannot account for all terms. To see this, count the smooth
products by writing each as a square times a squarefree factor and applying
the standard smooth-number estimate to the square root again.
-/
namespace OMA.R_oeis_a355072_R1
open OMA.S_oeis_a355072 Finset

/-- At arbitrarily late indices the current term divides no earlier
positive edge product, excluding the edge just used to arrive here. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsSeq a → ∀ B : ℕ, ∃ n > B, 1 < n ∧
  ∀ i : ℕ, 2 ≤ i → i < n → ¬ a n ∣ a i * a (i-1)

/-- A finite obstruction to assigning smaller successors. At a finite set I
of such indices the target passes both additive tests. The possible sums for
all smaller positive candidates passing both tests lie in a set S smaller
than I. With one index this simply says that all smaller candidates fail. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsSeq a →
  (∀ B : ℕ, ∃ n > B, 1 < n ∧ ∀ i : ℕ, 2 ≤ i → i < n → ¬ a n ∣ a i * a (i-1)) →
  ∀ m : ℕ, 1 < m → ∃ I S : Finset ℕ, S.card < I.card ∧ ∀ n ∈ I, 1 < n ∧
    (∀ i : ℕ, 2 ≤ i → i < n → ¬ a n ∣ a i * a (i-1)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ n → m + a n ≠ a i + a (i-1) ∧
      |(m : ℤ) - a n| ≠ |(a i : ℤ) - a (i-1)|) ∧
    ∀ k : ℕ, 0 < k → k < m → (∀ i : ℕ, 1 ≤ i → i ≤ n →
      k + a n ≠ a i + a (i-1) ∧ |(k : ℤ) - a n| ≠ |(a i : ℤ) - a (i-1)|) → k + a n ∈ S

/-- This finite search bound holds for any prefix with positive last entry. -/
theorem candidate (a : ℕ → ℕ) (n : ℕ) (hx : 0 < a n) :
    ∃ m ≤ 4*n+1, Admissible a n m := by
  let bad (i : ℕ) : Finset ℕ := {a i + a (i-1) - a n, (a i * a (i-1)) / a n,
    a n + a i - a (i-1), a n + a (i-1) - a i}
  let old := Icc 1 n
  have bound (i : ℕ) : (bad i).card ≤ 4 := by
    unfold bad
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  have small : (old.biUnion bad).card < (Icc 1 (4*n+1)).card := by
    calc
      _ ≤ ∑ i ∈ old, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ old, 4 := sum_le_sum fun i _ => bound i
      _ < _ := by simp [old, Nat.card_Icc, mul_comm]
  obtain ⟨m, hm, hf⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨hp, hu⟩ := mem_Icc.mp hm
  refine ⟨m, hu, hp, fun i hi he => ?_⟩
  have h : m ∉ bad i := fun e => hf (mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,he⟩,e⟩)
  simp only [bad, mem_insert, mem_singleton] at h
  refine ⟨fun e => h (.inl (by omega)),fun e => h (.inr (.inl ?_)),fun e => ?_⟩
  · rw [← e, Nat.mul_div_cancel _ hx]
  · rcases abs_eq_abs.mp e with e | e <;> omega

lemma locality {a b : ℕ → ℕ} {n : ℕ} (eq : ∀ i ≤ n, a i = b i) (m : ℕ) :
    Admissible a n m ↔ Admissible b n m := by
  unfold Admissible
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  apply forall_congr'
  intro hi
  rw [eq n le_rfl, eq i hi, eq (i-1) (by omega)]

/-- The local finite search bound constructs an infinite greedy sequence. -/
theorem exists_unique : ∃! a : ℕ → ℕ, IsSeq a := by
  classical
  let F (n : ℕ) (f : ℕ → ℕ) := if n = 0 then 0 else if n = 1 then 1 else
    sInf {m | Admissible f (n-1) m}
  let a (n : ℕ) : ℕ := Nat.strongRecOn n fun k prev =>
    F k (fun j => if hj : j < k then prev j hj else 0)
  have eq (n : ℕ) : a n = F n (fun j => if _ : j < n then a j else 0) := by
    unfold a
    rw [Nat.strongRecOn_eq]
  have a0 : a 0 = 0 := by rw [eq]; simp [F]
  have a1 : a 1 = 1 := by rw [eq]; simp [F]
  have spec (n : ℕ) (hn : 1 ≤ n) : a (n+1) = sInf {m | Admissible a n m} := by
    rw [eq]
    simp only [F, Nat.succ_ne_zero, if_false, show n+1 ≠ 1 by omega, Nat.add_sub_cancel]
    congr 1
    ext m
    simp only [Set.mem_ofPred_eq]
    apply locality
    intro i hi
    simp [show i < n+1 by omega]
  have hs : IsSeq a := by
    refine ⟨a0, a1, ?_⟩
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      have pos : 0 < a (n+1) := by
        by_cases h : 1 ≤ n
        · exact (ih h).1.1
        · rw [show n = 0 by omega, a1]; decide
      obtain ⟨m,_,hm⟩ := candidate a (n+1) pos
      rw [spec (n+1) hn]
      exact isLeast_csInf ⟨m,hm⟩
  refine ⟨a,hs,fun b hb => ?_⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hb.1.trans a0.symm
    | succ n =>
      by_cases hn : n = 0
      · subst n; exact hb.2.1.trans a1.symm
      have hh : 1 ≤ n := by omega
      have e := locality (a := b) (b := a) (n := n) (fun i hi => ih i (by omega))
      exact le_antisymm ((hb.2.2 n hh).2 ((e _).mpr (hs.2.2 n hh).1))
        ((hs.2.2 n hh).2 ((e _).mp (hb.2.2 n hh).1))

lemma linear {a : ℕ → ℕ} (ha : IsSeq a) (n : ℕ) : 0 < a (n+1) ∧ a (n+1) ≤ 4*n+1 := by
  induction n with
  | zero => simp [ha.2.1]
  | succ n ih =>
    obtain ⟨m, hm, ok⟩ := candidate a (n+1) ih.1
    have least := ha.2.2 (n+1) (by omega)
    exact ⟨least.1.1, (least.2 ok).trans hm⟩

lemma products {a : ℕ → ℕ} (ha : IsSeq a) :
    Function.Injective (fun i => a (i+2) * a (i+1)) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij e
  exact ((ha.2.2 (j+1) (by omega)).1.2 (i+2) (by omega) (by omega)).2.1 e.symm

/-- Iterating the squarefree decomposition gives a fourth-root estimate. -/
theorem fourth_root (L k : ℕ) :
    (Nat.smoothNumbersUpTo ((L*L)*(L*L)) k).card ≤
      2 ^ k.primesBelow.card * (2 ^ k.primesBelow.card * L) := by
  let U := Nat.smoothNumbersUpTo (L*L) k
  have sub : Nat.smoothNumbersUpTo ((L*L)*(L*L)) k ⊆
      (k.primesBelow.powerset ×ˢ U).image (fun z => z.2 ^ 2 * z.1.prod id) := by
    intro n hn
    obtain ⟨hl, hs⟩ := Nat.mem_smoothNumbersUpTo.mp hn
    obtain ⟨s, hsub, m, he⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers hs
    refine mem_image.mpr ⟨(s,m), mem_product.mpr ⟨hsub, Nat.mem_smoothNumbersUpTo.mpr ⟨?_,?_⟩⟩, he.symm⟩
    · have h : m^2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hs))
        (by rw [he]; exact dvd_mul_right _ _)
      exact (Nat.le_sqrt'.mpr (h.trans hl)).trans_eq (Nat.sqrt_eq _)
    · apply Nat.mem_smoothNumbers_of_dvd hs
      rw [he, pow_two]
      exact (dvd_mul_right m m).trans (dvd_mul_right _ _)
  have c := (card_le_card sub).trans card_image_le
  rw [card_product, card_powerset] at c
  have u := Nat.smoothNumbersUpTo_card_le (L*L) k
  rw [Nat.sqrt_eq] at u
  exact c.trans (Nat.mul_le_mul_left _ u)

/-- No finite set of primes supports the entire positive tail. -/
theorem large_prime {a : ℕ → ℕ} (ha : IsSeq a) (k : ℕ) :
    ∃ i : ℕ, ∃ p : ℕ, p.Prime ∧ k ≤ p ∧ p ∣ a (i+1) := by
  by_contra! h
  have sm (i : ℕ) : a (i+1) ∈ Nat.smoothNumbers k :=
    Nat.mem_smoothNumbers'.mpr fun p hp hd => lt_of_not_ge fun e => h i p hp e hd
  let C := 2 ^ k.primesBelow.card
  let K := 3*C*C+1
  let L := 3*K
  let f := fun i => a (i+2) * a (i+1)
  have sub : (range (K*K)).image f ⊆ Nat.smoothNumbersUpTo ((L*L)*(L*L)) k := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    have hh := mem_range.mp hi
    have big : L*L = 9*(K*K) := by unfold L; ring
    have h1 := (linear ha i).2
    have h2 : a (i+2) ≤ 4*(i+1)+1 := (linear ha (i+1)).2
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨Nat.mul_le_mul (by omega : a (i+2) ≤ L*L)
      (by omega : a (i+1) ≤ L*L), Nat.mul_mem_smoothNumbers (sm (i+1)) (sm i)⟩
  have b := (card_le_card sub).trans (fourth_root L k)
  rw [card_image_of_injective _ (products ha), card_range] at b
  change K*K ≤ C * (C * (3*K)) at b
  have eq : K*K = C * (C * (3*K)) + K := by unfold K; ring
  have hp : 0 < K := Nat.succ_pos _
  omega

theorem introductions : ∀ a : ℕ → ℕ, IsSeq a → ∀ B : ℕ, ∃ n > B,
    ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ ∀ i, 1 ≤ i → i < n → ¬ p ∣ a i := by
  classical
  intro a ha B
  let M := (range (B+1)).sup a
  obtain ⟨i,p,hp,hbig,hd⟩ := large_prime ha (M+1)
  have ex : ∃ j, p ∣ a (j+1) := ⟨i,hd⟩
  let j := Nat.find ex
  have hj : p ∣ a (j+1) := Nat.find_spec ex
  refine ⟨j+1, ?_, p, hp, hj, ?_⟩
  · by_contra! h
    have h1 : a (j+1) ≤ M := le_sup (f := a) (mem_range.mpr (by omega))
    have h2 := Nat.le_of_dvd (linear ha j).1 hj
    omega
  · intro t ht hlt hdiv
    apply Nat.find_min ex (show t-1 < j by omega)
    rwa [Nat.sub_add_cancel ht]

theorem recurrent : H1 := by
  intro a ha B
  obtain ⟨n,hn,p,hp,hd,hf⟩ := introductions a ha (B+1)
  refine ⟨n,by omega,by omega,fun i hi he h => ?_⟩
  rcases hp.dvd_mul.mp (hd.trans h) with h1 | h2
  · exact hf i (by omega) he h1
  · exact hf (i-1) (by omega) (by omega) h2

lemma sums {a : ℕ → ℕ} (ha : IsSeq a) :
    Function.Injective (fun i => a (i+1) + a i) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij e
  exact ((ha.2.2 j (by omega)).1.2 (i+1) (by omega) hij).1 e.symm

/-- The incoming product could repeat only by repeating the incoming sum. -/
theorem additive_test {a : ℕ → ℕ} (ha : IsSeq a) {n m : ℕ} (hn : 1 < n)
    (fresh : ∀ i : ℕ, 2 ≤ i → i < n → ¬ a n ∣ a i * a (i-1)) (hm : 0 < m)
    (ok : ∀ i : ℕ, 1 ≤ i → i ≤ n → m + a n ≠ a i + a (i-1) ∧
      |(m : ℤ) - a n| ≠ |(a i : ℤ) - a (i-1)|) : Admissible a n m := by
  have hpos : 0 < a n := by simpa [Nat.sub_add_cancel hn.le] using (linear ha (n-1)).1
  refine ⟨hm, fun i hi he => ⟨(ok i hi he).1, fun e => ?_, (ok i hi he).2⟩⟩
  by_cases eq : i = n
  · subst i
    rw [mul_comm (a n)] at e
    have h := Nat.eq_of_mul_eq_mul_right hpos e
    exact (ok n hn.le le_rfl).1 (by omega)
  by_cases h : i = 1
  · rw [h, Nat.sub_self, ha.1, mul_zero] at e
    exact (Nat.mul_pos hm hpos).ne' e
  exact fresh i (by omega) (by omega) (e ▸ dvd_mul_left (a n) m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355072.main := by
  intro recurrence obstruction a ha m hm
  by_cases one : m = 1
  · exact ⟨1, ha.2.1.trans one.symm⟩
  obtain ⟨I,S,small,h⟩ := obstruction a ha (recurrence a ha) m (by omega)
  by_contra miss
  have sub : I.image (fun n => a (n+1) + a n) ⊆ S := by
    intro x hx
    obtain ⟨n, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hn, fresh, ok, cover⟩ := h n hi
    have least := ha.2.2 n hn.le
    have upper := least.2 (additive_test ha hn fresh hm ok)
    apply cover _ least.1.1 (lt_of_le_of_ne upper (fun e => miss ⟨n+1,e⟩))
    intro i h1 h2
    have good := least.1.2 i h1 h2
    exact ⟨good.1, good.2.2⟩
  have b := card_le_card sub
  rw [card_image_of_injective _ (sums ha)] at b
  exact small.not_ge b

theorem of_finite_obstructions : H2 → type_of% @OMA.S_oeis_a355072.main := main recurrent

end OMA.R_oeis_a355072_R1
