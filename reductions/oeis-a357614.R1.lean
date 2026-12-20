import OMAStatements.S_oeis_a357614

/-!
# A357614 and the positions of even values

We prove unconditionally that every positive even number occurs, using the
modulo-three obstruction suggested by @zhoubobby in desk note 1597032.
At the positions of the even numbers, compare those numbers with the
corresponding primes modulo an odd prime q. More coincidences of squares
than ordinary coincidences force the missing negative sign.
-/

-- Credit: @tibbar213
namespace OMA.R_oeis_a357614_R1

open OMA.S_oeis_a357614

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/54eb610447ba85eccad1c2750b916d9bff561c3f/proofs/oeis-a356432.lean (via LTS Wiki)
-- Adapt the history and saturation argument to an index-dependent shift,
-- with the additional exclusion of the shift sum itself.
theorem at_head (n : ℕ) : a (n+1) = (terms n).headD 0 := by simp [a]

theorem choose (n : ℕ) :
    let j := a (n+1) + Nat.nth Nat.Prime n
    IsLeast {k : ℕ | 0 < k ∧ k ∉ terms n ∧ k ≠ j ∧ 1 < k.gcd j} (a (n+2)) := by
  rw [at_head n, at_head (n+1)]
  let j := (terms n).headD 0 + Nat.nth Nat.Prime n
  let S := {k : ℕ | 0 < k ∧ k ∉ terms n ∧ k ≠ j ∧ 1 < k.gcd j}
  have hj : 2 ≤ j := (Nat.prime_nth_prime n).two_le.trans (Nat.le_add_left _ _)
  have h : S.Nonempty := by
    let z := (terms n).sum + 2
    have hz : (terms n).sum < z := by unfold z; omega
    have h2 : 2 ≤ z := by unfold z; omega
    have h3 : 2 * j ≤ z * j := Nat.mul_le_mul_right _ h2
    have h4 : z * 2 ≤ z * j := Nat.mul_le_mul_left _ hj
    refine ⟨z*j, by omega, ?_, by omega, ?_⟩
    · intro hx
      have := List.le_sum_of_mem hx
      omega
    · rw [Nat.gcd_eq_right (dvd_mul_left j z)]
      exact hj
  change IsLeast S (sInf S)
  exact ⟨Nat.sInf_mem h, fun _ hx => Nat.sInf_le hx⟩

theorem positive (n : ℕ) : 0 < a (n+1) := by
  cases n with
  | zero => rw [at_head]; exact Nat.one_pos
  | succ n => exact (choose n).1.1

theorem history (n x : ℕ) : x ∈ terms n ↔ ∃ i ≤ n, a (i+1) = x := by
  induction n with
  | zero => simp [terms, at_head, eq_comm]
  | succ n ih =>
    have h : terms (n+1) = a (n+2) :: terms n := by rw [at_head (n+1)]; rfl
    rw [h, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, he⟩)
      · exact ⟨n+1, le_rfl, rfl⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le hi with hl | rfl
      · exact Or.inr ⟨i, by omega, rfl⟩
      · exact Or.inl rfl

theorem distinct : Function.Injective (fun i : ℕ => a (i+1)) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij eq
  cases j with
  | zero => omega
  | succ n => exact (choose n).1.2.1 ((history _ _).mpr ⟨i, by omega, eq⟩)

theorem escape (B : ℕ) : ∃ N, ∀ n ≥ N, B < a (n+1) := by
  have hf : {n : ℕ | a (n+1) ≤ B}.Finite := (Set.finite_le_nat B).preimage distinct.injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine ⟨N+1, fun n hn => ?_⟩
  by_contra! small
  have : n ≤ N := hN small
  omega

theorem saturate {p : ℕ} (hp : 1 < p)
    (recurs : ∀ N : ℕ, ∃ n ≥ N, p ∣ a (n+1) + Nat.nth Nat.Prime n)
    (m : ℕ) (hm : 0 < m) (hd : p ∣ m) : ∃ i : ℕ, a (i+1) = m := by
  by_contra! miss
  obtain ⟨N, hN⟩ := escape m
  obtain ⟨n, hn, h⟩ := recurs (N+m)
  have hb := Nat.add_two_le_nth_prime n
  have small : a (n+2) ≤ m := by
    apply (choose n).2
    refine ⟨hm, ?_, by omega, ?_⟩
    · rw [history]
      rintro ⟨i, _, hi⟩
      exact miss i hi
    · exact hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hd h))
  exact small.not_gt (hN (n+1) (by omega))

/-- If only bounded odd values occur, a large even successor of an odd
sum forces the sum to be prime. Its triple rules out every even multiple
except the double. -/
private theorem forced (B n : ℕ)
    (old : ∀ x ∈ terms n, B < x → 2 ∣ x)
    (oddSum : ¬ 2 ∣ a (n+1) + Nat.nth Nat.Prime n)
    (large : B*(2*B+1) < a (n+2)) (hu : B*(2*B+1) < n)
    (evenNext : 2 ∣ a (n+2)) :
    (a (n+1) + Nat.nth Nat.Prime n).Prime ∧
    a (n+2) = 2 * (a (n+1) + Nat.nth Nat.Prime n) := by
  let j := a (n+1) + Nat.nth Nat.Prime n
  have hj : n + 2 ≤ j := (Nat.add_two_le_nth_prime n).trans (Nat.le_add_left _ _)
  have hb : B ≤ B*(2*B+1) := Nat.le_mul_of_pos_right B (by omega)
  change ¬ 2 ∣ j at oddSum
  have pick := choose n
  change IsLeast {k : ℕ | 0 < k ∧ k ∉ terms n ∧ k ≠ j ∧ 1 < k.gcd j} (a (n+2)) at pick
  obtain ⟨hy, _, hne, hg⟩ := pick.1
  have trial (z : ℕ) (hz : B < z) (ho : ¬ 2 ∣ z) (ne : z ≠ j) (g : 1 < z.gcd j) :
      a (n+2) ≤ z := pick.2 ⟨by omega, fun m => ho (old z m hz), ne, g⟩
  have prime : j.Prime := by
    by_contra bad
    let r := j.minFac
    have hr : 2 ≤ r := (Nat.minFac_prime (show j ≠ 1 by omega)).two_le
    have rd : r ∣ j := Nat.minFac_dvd _
    have ro : ¬ 2 ∣ r := fun h => oddSum (h.trans rd)
    by_cases small : r ≤ B
    · let z := r*(2*B+1)
      have zlo : B < z := by
        have h := Nat.mul_le_mul_right (2*B+1) hr
        unfold z
        omega
      have zhi : z ≤ B*(2*B+1) := Nat.mul_le_mul_right _ small
      have zo : ¬ 2 ∣ z := fun h => (Nat.prime_two.dvd_mul.mp h).elim ro (by omega)
      have g : 1 < z.gcd j := lt_of_lt_of_le (show 1 < r by omega)
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < z))
          (Nat.dvd_gcd (dvd_mul_right _ _) rd))
      have := trial z zlo zo (by omega) g
      omega
    · have rn : r ≠ j := fun e => bad (Nat.prime_def_minFac.mpr ⟨by omega, e⟩)
      have le := trial r (by omega) ro rn (by rw [Nat.gcd_eq_left rd]; exact hr)
      have low : r ≤ a (n+2) := (Nat.minFac_le_of_dvd hg (Nat.gcd_dvd_right _ _)).trans
        (Nat.le_of_dvd hy (Nat.gcd_dvd_left _ _))
      exact ro (le_antisymm le low ▸ evenNext)
  refine ⟨prime, ?_⟩
  have hle := trial (3*j) (by omega) (by omega) (by omega)
    (by rw [Nat.gcd_eq_right (dvd_mul_left _ _)]; omega)
  have gd := (Nat.dvd_prime_two_le prime hg).mp (Nat.gcd_dvd_right (a (n+2)) j)
  have hd : j ∣ a (n+2) := gd ▸ Nat.gcd_dvd_left (a (n+2)) j
  obtain ⟨k, hk⟩ := hd
  have bk : k ≤ 3 := Nat.le_of_mul_le_mul_left (by rw [← hk, mul_comm j]; exact hle) (by omega : 0 < j)
  change a (n+2) = 2*j
  rw [mul_comm j] at hk
  interval_cases k <;> omega

private theorem mod_three {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 3 ≠ 0 := by
  intro e
  have hd := Nat.dvd_of_mod_eq_zero e
  have := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp hd
  omega

/-- With only prime sums and doubled successors, every later prime would
lie in the same residue class modulo three. -/
private theorem no_prime_tail (N : ℕ) (hN : 3 ≤ N)
    (tail : ∀ n ≥ N, (a (n+1) + Nat.nth Nat.Prime n).Prime ∧
      a (n+2) = 2 * (a (n+1) + Nat.nth Nat.Prime n)) : False := by
  let j := fun n => a (n+1) + Nat.nth Nat.Prime n
  have live (n : ℕ) (hn : N ≤ n) : j n % 3 ≠ 0 := by
    have := Nat.add_two_le_nth_prime n
    exact mod_three (tail n hn).1 (by unfold j; omega)
  have transition (n : ℕ) (hn : N ≤ n) :
      j (n+1) % 3 = j n % 3 ∧ Nat.nth Nat.Prime (n+1) % 3 ≠ j n % 3 := by
    have h := live n hn
    have h' := live (n+1) (by omega)
    have hp := Nat.add_two_le_nth_prime (n+1)
    have hp' := mod_three (Nat.prime_nth_prime (n+1)) (by omega)
    have eq : j (n+1) = 2 * j n + Nat.nth Nat.Prime (n+1) := by
      unfold j
      rw [(tail n hn).2]
    have aux (x y z : ℕ) (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) (hz : z % 3 ≠ 0)
        (he : z = 2*x+y) : z % 3 = x % 3 ∧ y % 3 ≠ x % 3 := by
      have rel : z % 3 = (2*(x%3)+y%3)%3 := by rw [he]; simp [Nat.add_mod, Nat.mul_mod]
      rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with h1 | h1 <;>
        rcases (show y % 3 = 1 ∨ y % 3 = 2 by omega) with h2 | h2 <;>
        rw [h1,h2] at rel <;> omega
    exact aux _ _ _ h hp' h' eq
  have fixed (n : ℕ) (hn : N ≤ n) : j n % 3 = j N % 3 := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (transition n hn).1.trans ih
  have cop : (j N).Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    exact fun hd => live N le_rfl (Nat.mod_eq_zero_of_dvd hd)
  obtain ⟨p, hgt, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq
    (Nat.nth Nat.Prime N) (by decide : 3 ≠ 0) cop
  let k := Nat.count Nat.Prime p
  have hk : Nat.nth Nat.Prime k = p := Nat.nth_count hp
  have lt : N < k := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    (hk.symm ▸ hgt : Nat.nth Nat.Prime N < Nat.nth Nat.Prime k)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [hn] at lt hk
  apply (transition n (by omega)).2
  rw [hk, fixed n (by omega)]
  exact he

theorem even_recurs (N : ℕ) : ∃ n ≥ N, 2 ∣ a (n+1) + Nat.nth Nat.Prime n := by
  by_contra! h
  let L := N+3
  have ev (n : ℕ) (hn : L ≤ n) : 2 ∣ a (n+1) := by
    have odd := h n (by unfold L at hn; omega)
    have high := Nat.add_two_le_nth_prime n
    have pr := (Nat.prime_nth_prime n).eq_two_or_odd
    unfold L at hn
    omega
  let B := (terms L).sum
  have old (n : ℕ) : ∀ x ∈ terms n, B < x → 2 ∣ x := by
    intro x hx large
    obtain ⟨i, _, rfl⟩ := (history _ _).mp hx
    apply ev
    by_contra! before
    exact large.not_ge (List.le_sum_of_mem ((history _ _).mpr ⟨i, before.le, rfl⟩))
  obtain ⟨M,hM⟩ := escape (B*(2*B+1))
  apply no_prime_tail (L+M+B*(2*B+1)+1) (by unfold L; omega)
  intro n hn
  exact forced B n (old n) (h n (by unfold L at hn; omega)) (hM (n+1) (by omega))
    (by omega) (ev (n+1) (by omega))

theorem even_coverage (k : ℕ) (hk : 0 < k) : ∃ n : ℕ, a (n+1) = 2*k :=
  saturate (by decide : 1 < 2) even_recurs _ (by omega) (dvd_mul_right _ _)

open Finset

private theorem late {f : ℕ → ℕ} (hf : ∀ k, 0 < k → a (f k + 1) = 2*k)
    {k N : ℕ} (h : (terms N).sum < k) : N < f k := by
  by_contra! early
  have mem := (history N (2*k)).mpr ⟨f k, early, hf k (by omega)⟩
  have := List.le_sum_of_mem mem
  omega

/-- For q = 3, both nonzero classes have the same square. In a block
of 3t consecutive even values, 2t give square coincidences. -/
theorem three_squares (f : ℕ → ℕ) (hf : ∀ k, 0 < k → a (f k + 1) = 2*k)
    (B : ℕ) : ∃ M ≥ B, 2*3*((Ico M (2*M)).filter fun k =>
      (2*k)^2 % 3 = (Nat.nth Nat.Prime (f k))^2 % 3).card > 3*M := by
  let t := B + (terms 2).sum + 1
  let s := Ico t (2*t)
  let A := s.image fun i => 3*i+1
  let D := s.image fun i => 3*i+2
  have ha : A.card = t := by
    unfold A s
    rw [card_image_of_injective _ (by intro x y h; dsimp at h; omega), Nat.card_Ico]
    omega
  have hd : D.card = t := by
    unfold D s
    rw [card_image_of_injective _ (by intro x y h; dsimp at h; omega), Nat.card_Ico]
    omega
  have split : Disjoint A D := by
    rw [disjoint_left]
    intro k h1 h2
    obtain ⟨x, _, hx⟩ := mem_image.mp h1
    obtain ⟨y, _, hy⟩ := mem_image.mp h2
    omega
  let R := (Ico (3*t) (2*(3*t))).filter fun k =>
    (2*k)^2 % 3 = (Nat.nth Nat.Prime (f k))^2 % 3
  have fit : A ∪ D ⊆ R := by
    intro k hk
    have b : 3*t ≤ k ∧ k < 2*(3*t) ∧ k % 3 ≠ 0 := by
      rcases mem_union.mp hk with h | h <;>
        obtain ⟨i, hi, rfl⟩ := mem_image.mp h <;>
        obtain ⟨lo, up⟩ := mem_Ico.mp hi <;> omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨b.1,b.2.1⟩, ?_⟩
    have lf : 2 < f k := late hf (by unfold t at b; omega)
    have ll := Nat.add_two_le_nth_prime (f k)
    have hp := mod_three (Nat.prime_nth_prime (f k)) (by omega)
    have sq (u : ℕ) (hu : u % 3 ≠ 0) : u^2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases (show u%3=1 ∨ u%3=2 by omega) with e | e <;> rw [e]
    exact (sq _ (by omega)).trans (sq _ hp).symm
  have count := card_le_card fit
  rw [card_union_of_disjoint split, ha, hd] at count
  refine ⟨3*t, by unfold t; omega, ?_⟩
  change 2*3*R.card > 3*(3*t)
  have : 0 < t := by unfold t; omega
  omega

/-- At arbitrarily large scales, more than 3/(2q) of the pairs have
equal squares modulo q. The case q = 3 has been discharged above. -/
def H1 : Prop := ∀ f : ℕ → ℕ, (∀ k, 0 < k → a (f k + 1) = 2*k) →
  ∀ q : ℕ, q.Prime → 3 < q → ∀ B : ℕ, ∃ M ≥ B,
    2*q*((Ico M (2*M)).filter fun k =>
      (2*k)^2 % q = (Nat.nth Nat.Prime (f k))^2 % q).card > 3*M

/-- Eventually at most 3/(2q) of the pairs have equal residues modulo q. -/
def H2 : Prop := ∀ f : ℕ → ℕ, (∀ k, 0 < k → a (f k + 1) = 2*k) →
  ∀ q : ℕ, q.Prime → 2 < q → ∃ B : ℕ, ∀ M ≥ B,
    2*q*((Ico M (2*M)).filter fun k =>
      (2*k) % q = Nat.nth Nat.Prime (f k) % q).card ≤ 3*M

theorem odd_recurs (squares : H1) (same : H2) {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (N : ℕ) : ∃ n ≥ N, q ∣ a (n+1) + Nat.nth Nat.Prime n := by
  have cov (k : ℕ) : ∃ n : ℕ, 0 < k → a (n+1) = 2*k := by
    by_cases hk : 0 < k
    · obtain ⟨i, hi⟩ := even_coverage k hk
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose f hf using cov
  obtain ⟨B, bound⟩ := same f hf q hq hq2
  have high : ∀ L : ℕ, ∃ M ≥ L, 2*q*((Ico M (2*M)).filter fun k =>
      (2*k)^2 % q = (Nat.nth Nat.Prime (f k))^2 % q).card > 3*M := by
    rcases eq_or_lt_of_le (show 3 ≤ q by omega) with rfl | hgt
    · exact three_squares f hf
    · exact squares f hf q hq hgt
  obtain ⟨M, hm, many⟩ := high (B + (terms N).sum + 1)
  have few := bound M (by omega)
  obtain ⟨k, hk, ne⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt few many))
  obtain ⟨ki, eq⟩ := mem_filter.mp hk
  have lo := (mem_Ico.mp ki).1
  have pos : 0 < k := by omega
  have diff : 2*k % q ≠ Nat.nth Nat.Prime (f k) % q := fun e => ne (mem_filter.mpr ⟨ki,e⟩)
  refine ⟨f k, (late hf (by omega : (terms N).sum < k)).le, ?_⟩
  let : Fact q.Prime := ⟨hq⟩
  have es := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr eq
  rw [Nat.cast_pow, Nat.cast_pow] at es
  rw [hf k pos, ← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp es with equal | neg
  · exact (diff ((ZMod.natCast_eq_natCast_iff' _ _ _).mp equal)).elim
  · rw [neg, neg_add_cancel]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357614.main := by
  intro squares same
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | n) hn
    · exact (Nat.not_succ_le_zero 0 hn).elim
    · exact positive n
  · intro x hx y hy h
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
    exact congrArg Nat.succ (distinct (a₁ := i) (a₂ := j) h)
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m = 1
    · exact ⟨1, by simp, by rw [h]; exact (at_head 0).trans rfl⟩
    have hp := Nat.minFac_prime h
    have recurs : ∀ N : ℕ, ∃ n ≥ N, m.minFac ∣ a (n+1) + Nat.nth Nat.Prime n := by
      rcases eq_or_lt_of_le hp.two_le with e | hgt
      · rw [← e]; exact even_recurs
      · exact odd_recurs squares same hp hgt
    obtain ⟨i,hi⟩ := saturate hp.one_lt recurs m hm (Nat.minFac_dvd _)
    exact ⟨i+1, Nat.succ_pos _, hi⟩

end OMA.R_oeis_a357614_R1
