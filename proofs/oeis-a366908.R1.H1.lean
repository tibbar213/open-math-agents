import OMAReductions.R_oeis_a366908_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/statements/oeis-a366908.lean (via LTS Wiki)
-- Credit: Sudharsan Rajendiran (sequence and parent statement).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/oeis-a366908.R1.H1.lean (via LTS Wiki, @1-13rm0d)
open OMA.S_oeis_a366908

private def choices (n : ℕ) (l : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ l ∧ m ≠ n ∧ 1 < Nat.gcd m n ∧ Nat.gcd m (l.headD 0) = 1 ∧
    ¬ (n+1).primeFactors ⊆ m.primeFactors}

-- A prime divisor of the index absent from the preceding term is enough.
-- Every unused positive power of this prime, except the index itself, is legal.
private lemma power {n p e : ℕ} {l : List ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : 0 < n)
    (prev : ¬ p ∣ l.headD 0) (he : e ≠ 0) (fresh : p^e ∉ l) (ne : p^e ≠ n) :
    p^e ∈ choices n l := by
  refine ⟨pow_pos hp.pos _, fresh, ne, ?_, (hp.coprime_iff_not_dvd.mpr prev).pow_left e, ?_⟩
  · exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hn)
      (Nat.dvd_gcd (dvd_pow_self p he) hd))
  · intro sub
    obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n+1)
    have h := sub hq
    rw [Nat.primeFactors_prime_pow he hp, Finset.mem_singleton] at h
    subst q
    exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp (Nat.dvd_of_mem_primeFactors hq))

private lemma legal (k : ℕ) : (terms (k+1)).headD 0 ∈ choices (k+2) (terms k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have inv : 0 < (terms k).headD 0 ∧ ¬ (k+2).primeFactors ⊆ ((terms k).headD 0).primeFactors := by
      cases k with
      | zero => simp [terms, Nat.prime_two.primeFactors]
      | succ j =>
        have h := ih j (by omega)
        exact ⟨h.1,h.2.2.2.2.2⟩
    obtain ⟨p,hp,miss⟩ := Finset.not_subset.mp inv.2
    obtain ⟨prime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have absent : ¬ p ∣ (terms k).headD 0 := fun h =>
      miss (Nat.mem_primeFactors.mpr ⟨prime,h,inv.1.ne'⟩)
    let e := (terms k).sum + k + 3
    have big : e < p^e := Nat.lt_pow_self prime.one_lt
    apply Nat.sInf_mem
    refine ⟨p^e, power prime hd (by omega) absent (by unfold e; omega) ?_ (by unfold e at *; omega)⟩
    intro mem
    have := List.le_sum_of_mem mem
    unfold e at *
    omega

private noncomputable def b (k : ℕ) := (terms k).headD 0

private lemma read_b (k : ℕ) : a (k+1) = b k := by simp [a,b]

private lemma history (k m : ℕ) : m ∈ terms k ↔ ∃ i ≤ k, b i = m := by
  induction k with
  | zero => simp [b,terms,eq_comm]
  | succ k ih =>
    change m ∈ b (k+1) :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i,h,e⟩)
      · exact ⟨k+1,le_rfl,rfl⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,h,e⟩
      rcases lt_or_eq_of_le h with hi | rfl
      · exact Or.inr ⟨i,by omega,e⟩
      · exact Or.inl e.symm

private lemma inj : Function.Injective b := by
  apply Function.Injective.of_lt_imp_ne
  intro i j h e
  cases j with
  | zero => omega
  | succ j => exact (legal j).2.1 ((history j _).mpr ⟨i,by omega,e⟩)

theorem OMA.solution : OMA.R_oeis_a366908_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | k) hk
    · omega
    rw [read_b]
    cases k with
    | zero => decide
    | succ k => exact (legal k).1
  · rintro (_ | i) hi (_ | j) hj e <;> simp_all [read_b, inj.eq_iff]
  intro p e hp he
  by_contra miss
  obtain ⟨B,hB⟩ := ((Set.finite_le_nat (p^e)).preimage inj.injOn).bddAbove
  -- At a single sufficiently late index p^j, lookahead forces the missing prime to be p.
  let j := B + p^e + 4
  have big : B+p^e+4 < p^j := Nat.lt_pow_self hp.one_lt
  obtain ⟨k,hk⟩ : ∃ k, k+3 = p^j := ⟨p^j-3,by omega⟩
  have last := legal k
  have sub := last.2.2.2.2.2
  rw [show k+2+1 = p^j from hk, Nat.primeFactors_prime_pow (by unfold j; omega) hp,
    Finset.singleton_subset_iff] at sub
  have prev : ¬ p ∣ (terms (k+1)).headD 0 := fun h =>
    sub (Nat.mem_primeFactors.mpr ⟨hp,h,last.1.ne'⟩)
  have hd : p ∣ k+3 := hk.symm ▸ dvd_pow_self p (by unfold j; omega : j ≠ 0)
  have fresh : p^e ∉ terms (k+1) := by
    intro h
    obtain ⟨i,_,eq⟩ := (history _ _).mp h
    exact miss ⟨i+1,by omega,(read_b i).trans eq⟩
  have bound : b (k+2) ≤ p^e := Nat.sInf_le (power hp hd (by omega) prev (by omega) fresh (by omega))
  have : k+2 ≤ B := hB bound
  omega
