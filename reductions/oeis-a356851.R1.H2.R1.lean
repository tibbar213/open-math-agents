import OMAReductions.R_oeis_a356851_R1

-- Reduction oeis-a356851.R1.H2.R1 of step oeis-a356851.R1.H2
-- Credit: @tibbar213
-- The prime substitution argument is inspired by @Antamansid on the desk board.

namespace OMA.R_oeis_a356851_R1_H2_R1

open OMA.S_oeis_a356851 OMA.R_oeis_a356851_R1 Filter

private theorem head (n : ℕ) : a (n+3) = (terms n).getD 0 0 := by
  unfold a
  rw [if_neg (by omega)]
  obtain ⟨s,hs⟩ := rev_prefix n 3
  rw [hs,List.getD_append _ _ _ _ (by rw [List.length_reverse,(inv n).2.2.2.2]; omega)]
  have len := (inv n).2.2.2.2
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse,len]; omega),
    List.getElem_reverse,List.getD_eq_getElem _ _ (by omega)]
  congr 1
  all_goals omega

private theorem step_eq (n : ℕ) : a (n+4) = next (terms n) := by
  rw [head (n+1),terms_succ,List.getD_cons_zero]

private theorem occurs (n x : ℕ) (hx : x ∈ terms n) : ∃ i, a i = x := by
  induction n with
  | zero =>
    change x ∈ [4,2,1] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨3, by rw [head 0]; rfl⟩
    · exact ⟨2,by rw [a_eq (N := 2) (by decide) le_rfl]; simp [terms]⟩
    · exact ⟨1,by rw [a_eq (N := 1) (by decide) le_rfl]; simp [terms]⟩
  | succ n ih =>
    rw [terms_succ] at hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨_,step_eq n⟩
    · exact ih h

private theorem spec (i : ℕ) : 0 < next (terms i) ∧ next (terms i) ∉ terms i ∧
    ∀ z ∈ (terms i).take (next (terms i)).primeFactorsList.length,
      1 < Nat.gcd (next (terms i)) z := by
  obtain ⟨x,y,l,e,h⟩ := (inv i).1
  rw [e]
  exact Nat.sInf_mem (adm_nonempty _ _ _ h)

private theorem large (B : ℕ) : ∃ N, ∀ i ≥ N, B < next (terms i) := by
  have inj : Function.Injective (fun i => next (terms i)) := by
    intro i j he
    change next (terms i) = next (terms j) at he
    rw [← step_eq,← step_eq] at he
    have := a_inj (by omega) (by omega) he
    omega
  exact tendsto_atTop_atTop.mp inj.nat_tendsto_atTop (B+1)

private theorem force_mem (i m : ℕ) (hp : 0 < m) (lt : m < next (terms i))
    (ok : ∀ z ∈ (terms i).take m.primeFactorsList.length, 1 < Nat.gcd m z) : m ∈ terms i := by
  by_contra fresh
  exact lt.not_ge (Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ terms i ∧
    ∀ z ∈ (terms i).take k.primeFactorsList.length, 1 < Nat.gcd k z}) ⟨hp,fresh,ok⟩)

private theorem common {x y p : ℕ} (hp : p.Prime) (hx : 0 < x) (u : p ∣ x) (v : p ∣ y) :
    1 < Nat.gcd x y := hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd u v))

private theorem two_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).primeFactorsList.length = 2 := by
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq]
  rfl

/-- On the first introduction of q, replacing q by any smaller prime preserves
all witnesses in the old window. The resulting number has already occurred. -/
theorem replace_prime {i p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (fresh : ∀ z ∈ terms i, ¬q ∣ z) (eq : next (terms i) = q*b) : p*b ∈ terms i := by
  obtain ⟨h,_,ok⟩ := spec i
  rw [eq] at h ok
  have hb : 0 < b := Nat.pos_of_mul_pos_left h
  apply force_mem i _ (Nat.mul_pos hp.pos hb) (by rw [eq]; exact Nat.mul_lt_mul_of_pos_right lt hb)
  have len : (p*b).primeFactorsList.length = (q*b).primeFactorsList.length := by
    rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hb.ne').length_eq,
      (Nat.perm_primeFactorsList_mul hq.ne_zero hb.ne').length_eq,
      Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq]
    rfl
  rw [len]
  intro z hz
  have g := ok z hz
  rw [(hq.coprime_iff_not_dvd.mpr (fresh z (List.mem_of_mem_take hz))).gcd_mul_left_cancel] at g
  exact g.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hb))
    (Nat.gcd_dvd_gcd_of_dvd_left z (dvd_mul_left b p)))

private theorem pair_mem (i p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpairs : ∀ x ∈ (terms i).take 2, p ∣ x) (lt : p*q < next (terms i)) :
    p*q ∈ terms i := by
  apply force_mem i _ (Nat.mul_pos hp.pos hq.pos) lt
  rw [two_factors hp hq]
  exact fun x hx => common hp (Nat.mul_pos hp.pos hq.pos) (dvd_mul_right p q) (hpairs x hx)

/-- Every prime enters as a divisor. Otherwise no larger prime could have
entered, and the two most recent terms would offer a candidate at most p². -/
theorem enters {p : ℕ} (hp : p.Prime) : ∃ n, ∃ x ∈ terms n, p ∣ x := by
  by_contra! miss
  have no (i q : ℕ) (hq : q.Prime) (lt : p < q) : ∀ z ∈ terms i, ¬q ∣ z := by
    induction i with
    | zero =>
      have : 2 < q := hp.two_le.trans_lt lt
      intro z hz hzq
      change z ∈ [4,2,1] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      have nd : ¬q ∣ 2 := fun d => this.not_ge (Nat.le_of_dvd (by decide) d)
      rcases hz with rfl|rfl|rfl
      · exact nd (hq.dvd_of_dvd_pow (n := 2) hzq)
      · exact nd hzq
      · have := Nat.le_of_dvd (by decide : 0 < 1) hzq; omega
    | succ i ih =>
      rw [terms_succ]
      intro z hz hzq
      rcases List.mem_cons.mp hz with rfl|h
      · obtain ⟨b,e⟩ := hzq
        exact miss i _ (replace_prime hp hq lt ih e) (dvd_mul_right _ _)
      · exact ih z h hzq
  obtain ⟨n,hn⟩ := large (p*p)
  obtain ⟨x,y,l,e,g⟩ := (inv n).1
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd g.ne'
  have u := d.trans (Nat.gcd_dvd_left x y)
  have v := d.trans (Nat.gcd_dvd_right x y)
  have le : r ≤ p := le_of_not_gt fun h => no n r hr h x (by rw [e]; simp) u
  apply miss n (r*p) _ (dvd_mul_left _ _)
  apply pair_mem n _ _ hr hp _ ((Nat.mul_le_mul_right p le).trans_lt (hn n le_rfl))
  rw [e]
  simp [u,v]

private theorem sum_mono : Monotone (fun i => (terms i).sum) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [terms_succ]

/-- A first introduction can be chosen beyond any given stage. -/
theorem introduction (N P : ℕ) : ∃ i ≥ N, ∃ q b : ℕ, q.Prime ∧ P < q ∧
    (∀ z ∈ terms i, ¬ q ∣ z) ∧ next (terms i) = q*b := by
  classical
  obtain ⟨q,larger,hq⟩ := Nat.exists_infinite_primes ((terms N).sum + P + 1)
  have ex := enters hq
  have hn : N < Nat.find ex := by
    by_contra! h
    obtain ⟨x,hx,d⟩ := Nat.find_spec ex
    have : q ≤ (terms N).sum := (Nat.le_of_dvd ((inv _).2.2.1 _ hx) d).trans
      ((List.le_sum_of_mem hx).trans (sum_mono h))
    omega
  obtain ⟨i,hi⟩ : ∃ i, Nat.find ex = i+1 := ⟨Nat.find ex - 1,by omega⟩
  have fresh : ∀ z ∈ terms i, ¬q ∣ z := fun z hz d =>
    Nat.find_min ex (show i < Nat.find ex by omega) ⟨z,hz,d⟩
  obtain ⟨x,hx,d⟩ := Nat.find_spec ex
  rw [hi,terms_succ] at hx
  rcases List.mem_cons.mp hx with rfl|hx
  · obtain ⟨b,hb⟩ := d
    exact ⟨i,by omega,q,b,hq,by omega,fresh,hb⟩
  · exact (fresh x hx d).elim

/-- Removing the new prime preserves the old gcd witnesses. The cofactor
also covers the newly chosen term, giving one extra position. -/
theorem extra_slot {i q b : ℕ} (hq : q.Prime) (fresh : ∀ z ∈ terms i, ¬q ∣ z)
    (eq : next (terms i) = q*b) : 1 < b ∧
    ∀ z ∈ (terms (i+1)).take (b.primeFactorsList.length+2), 1 < Nat.gcd b z := by
  obtain ⟨pos,_,ok⟩ := spec i
  rw [eq] at pos ok
  have hb : 0 < b := Nat.pos_of_mul_pos_left pos
  rw [(Nat.perm_primeFactorsList_mul hq.ne_zero hb.ne').length_eq,
    List.length_append,Nat.primeFactorsList_prime hq,List.length_singleton,Nat.add_comm] at ok
  have old (z) (hz : z ∈ (terms i).take (b.primeFactorsList.length+1)) : 1 < Nat.gcd b z := by
    have g := ok z hz
    rwa [(hq.coprime_iff_not_dvd.mpr (fresh z (List.mem_of_mem_take hz))).gcd_mul_left_cancel] at g
  have big : 1 < b := by
    obtain ⟨x,y,l,e,_⟩ := (inv i).1
    have g := old x (by rw [e,List.take_succ_cons]; exact List.mem_cons_self)
    exact g.trans_le (Nat.le_of_dvd hb (Nat.gcd_dvd_left _ _))
  refine ⟨big,?_⟩
  rw [terms_succ,List.take_succ_cons,eq]
  intro z hz
  rcases List.mem_cons.mp hz with rfl|h
  · rwa [Nat.gcd_eq_left (dvd_mul_left b q)]
  · exact old z h

/-- Every prime has arbitrarily large multiples in the history. If all
multiples of p were bounded by B then p*b was already used and is small.
The extra position allows a fresh candidate s*(p*b) for a prime s > B. -/
theorem unbounded_multiples {p : ℕ} (hp : p.Prime) (B : ℕ) :
    ∃ i, ∃ x ∈ terms i, p ∣ x ∧ B < x := by
  obtain ⟨s,hs,ps⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨N,hN⟩ := large (s*B)
  obtain ⟨i,hi,q,b,hq,hlt,fresh,eq⟩ := introduction N p
  have seen := replace_prime hp hq hlt fresh eq
  by_cases small : p*b ≤ B
  · obtain ⟨hb,ok⟩ := extra_slot hq fresh eq
    have pos : 0 < p*b := (inv i).2.2.1 _ seen
    have pos' := Nat.mul_pos ps.pos pos
    refine ⟨i+1,s*(p*b),force_mem _ _ pos'
      ((Nat.mul_le_mul_left _ small).trans_lt (hN _ (by omega : N ≤ i+1))) ?_,
      dvd_mul_of_dvd_right (dvd_mul_right p b) s,?_⟩
    · rw [(Nat.perm_primeFactorsList_mul ps.ne_zero pos.ne').length_eq,
        List.length_append,Nat.primeFactorsList_prime ps,List.length_singleton,
        (Nat.perm_primeFactorsList_mul hp.ne_zero (show b ≠ 0 by omega)).length_eq,
        List.length_append,Nat.primeFactorsList_prime hp,List.length_singleton,
        show 1+(1+b.primeFactorsList.length) = b.primeFactorsList.length+2 by omega]
      intro z hz
      exact (ok z hz).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos')
        (Nat.gcd_dvd_gcd_of_dvd_left z (dvd_mul_of_dvd_right (dvd_mul_left b p) s)))
    · exact lt_of_lt_of_le (by omega : B < s) (Nat.le_mul_of_pos_right s pos)
  · exact ⟨i,p*b,seen,dvd_mul_right _ _,by omega⟩

/-- Arbitrarily late singletons for every prime. -/
theorem singletons {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ i ≥ N, ∀ x ∈ (terms i).take 1, p ∣ x := by
  obtain ⟨i,x,hx,d,big⟩ := unbounded_multiples hp (terms N).sum
  induction i with
  | zero => exact (big.not_ge ((List.le_sum_of_mem hx).trans (sum_mono (Nat.zero_le N)))).elim
  | succ i ih =>
    have hi : N ≤ i+1 := le_of_not_gt fun h =>
      big.not_ge ((List.le_sum_of_mem hx).trans (sum_mono h.le))
    rw [terms_succ] at hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨i+1,hi,by simp [terms_succ,d]⟩
    · exact ih h

/-- Every prime occurs as a term, unconditionally. -/
theorem prime_occurs {p : ℕ} (hp : p.Prime) : ∃ i, a i = p := by
  obtain ⟨N,hN⟩ := large p
  obtain ⟨i,hi,all⟩ := singletons hp N
  apply occurs i p
  apply force_mem i p hp.pos (hN i hi)
  rw [Nat.primeFactorsList_prime hp,List.length_singleton]
  exact fun x hx => common hp hp.pos (dvd_refl _) (all x hx)

/-- Every prime also sits between two multiples, since consecutive terms
after the initial 1 share a factor. -/
theorem triple_of_prime {p : ℕ} (hp : p.Prime) (big : 4 < p) :
    ∃ j, ∀ x ∈ (terms j).take 3, p ∣ x := by
  obtain ⟨i,e⟩ := prime_occurs hp
  have hi : 4 ≤ i := by
    by_contra! low
    interval_cases i
    · simp [a] at e; omega
    · rw [a_eq (N := 1) (by decide) le_rfl] at e; simp [terms] at e; omega
    · rw [a_eq (N := 2) (by decide) le_rfl] at e; simp [terms] at e; omega
    · rw [head 0] at e; change 4 = p at e; omega
  obtain ⟨j,rfl⟩ : ∃ j, i = j+4 := ⟨i-4,by omega⟩
  rw [step_eq] at e
  have h₁ := (inv (j+1)).1
  have h₂ := (inv (j+2)).1
  obtain ⟨x,y,l,hxy,_⟩ := (inv j).1
  rw [terms_succ,e,hxy] at h₁
  rw [terms_succ,terms_succ j,e,hxy] at h₂
  simp only [List.cons.injEq] at h₁ h₂
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,g⟩ := h₁
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,g'⟩ := h₂
  have dvd (z : ℕ) (hz : 1 < Nat.gcd p z) : p ∣ z := by
    by_contra bad
    exact hz.ne' (hp.coprime_iff_not_dvd.mpr bad).gcd_eq_one
  refine ⟨j+2,?_⟩
  have a₁ := dvd x g
  have a₂ := dvd (next (p :: x :: y :: l)) (by rwa [Nat.gcd_comm])
  rw [terms_succ,terms_succ j,e,hxy]
  simp [a₁,a₂]

/-- The first remaining step asks for recurrent pairs, starting from the
recurrent singletons and the occurrence of the prime itself. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (∃ i, a i = p) →
  (∀ N : ℕ, ∃ i ≥ N, ∀ x ∈ (terms i).take 1, p ∣ x) →
  ∀ N : ℕ, ∃ i ≥ N, ∀ x ∈ (terms i).take 2, p ∣ x

/-- The extension step only concerns runs of length at least two. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 2 ≤ k →
  (∀ N : ℕ, ∃ i ≥ N, ∀ x ∈ (terms i).take k, p ∣ x) →
  ∀ N : ℕ, ∃ i ≥ N, ∀ x ∈ (terms i).take (k+1), p ∣ x

theorem main : H1 → H2 → OMA.R_oeis_a356851_R1.H2 := by
  intro pairs extend m hm
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have runs (k : ℕ) : ∀ N : ℕ, ∃ i ≥ N, ∀ x ∈ (terms i).take (k+2), p ∣ x := by
    induction k with
    | zero => exact pairs p hp (prime_occurs hp) (singletons hp)
    | succ k ih => exact extend p (k+2) hp (by omega) ih
  obtain ⟨N,hN⟩ := large m
  obtain ⟨i,hi,run⟩ := runs m.primeFactorsList.length N
  apply occurs i m
  apply force_mem i m (by omega) (hN i hi)
  intro z hz
  exact common hp (by omega) d (run z (List.take_subset_take_left _ (by omega) hz))

end OMA.R_oeis_a356851_R1_H2_R1
