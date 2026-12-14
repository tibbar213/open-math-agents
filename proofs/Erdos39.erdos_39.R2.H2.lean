import OMAReductions.R_Erdos39_erdos_39_R2

/-!
An additive encoding with overhead at most (j+2)^6.

Source: https://github.com/lefttosolve2/open-math-agents/blob/604132617e032befc1b9a7001303dba270606fce/proofs/Erdos1191.erdos_1191.parts.ii.R2.H2.lean
Adapted from the mixed-radix proof by @anmolspace (via LTS Wiki).
The index and square idea also appears in #3944 by Nicholas Wierenga.
See notes 41623 and 43538.

Two binary digits add to at most 2 and two quaternary digits to at most 6.
Thus three times seven places suffice for both fields together. Doubling
that for the payload gives 42 per block. A uniform contraction on total
weight handles all four arguments of the sum recovery lemma at once.
In the lowest block the square digit is determined by parity, so its
field can be dropped. The remaining two bits need just nine places.
-/

namespace DyadicCode

structure Digits where
  data : ℕ
  index : ℕ
  square : ℕ

def weight (x : Digits) : ℕ := x.data + x.index + x.square

def base (t : ℕ) : ℕ := 2 ^ (2 ^ t)

lemma one_lt_base (t : ℕ) : 1 < base t := by
  exact one_lt_pow₀ (by decide) (by positivity)

def tail (t : ℕ) (x : Digits) : Digits :=
  ⟨x.data / base t, x.index / 2, x.square / 4⟩

def digit (t : ℕ) (x : Digits) : ℕ :=
  21 * (x.data % base t) + 3 * (x.square % 4) + x.index % 2

lemma half (t : ℕ) (x : Digits) : 2 * weight (tail t x) ≤ weight x := by
  have h := (Nat.mul_le_mul_right (x.data / base t) (one_lt_base t)).trans
    (Nat.mul_div_le x.data (base t))
  simp only [weight,tail]
  omega

def pack (t : ℕ) (x : Digits) : ℕ :=
  if h : weight x = 0 then 0 else digit t x + (42 * base t) * pack (t+1) (tail t x)
termination_by weight x
decreasing_by have := half t x; omega

lemma pack_zero (t : ℕ) : pack t ⟨0,0,0⟩ = 0 := by rw [pack]; rfl

lemma pack_eq (t : ℕ) (x : Digits) :
    pack t x = digit t x + (42 * base t) * pack (t+1) (tail t x) := by
  rw [pack]
  split
  · next h =>
      rcases x with ⟨a,b,c⟩
      change a+b+c=0 at h
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      have hc : c=0 := by omega
      subst_vars
      simp [digit,tail,pack_zero]
  · rfl

lemma sumdigit_lt (t : ℕ) (x y : Digits) : digit t x + digit t y < 42 * base t := by
  have h := one_lt_base t
  have hx := Nat.mod_lt x.data (by omega : 0 < base t)
  have hy := Nat.mod_lt y.data (by omega : 0 < base t)
  unfold digit
  omega

lemma split_sum (r u v u' v' : ℕ) (hr : 0 < r) (hu : u < r) (hu' : u' < r)
    (h : u + r*v = u' + r*v') : u = u' ∧ v = v' := by
  have hmod := congrArg (· % r) h
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] at hmod
  exact ⟨hmod, Nat.eq_of_mul_eq_mul_left hr (by omega)⟩

lemma restore (r a b c d : ℕ)
    (hmod : a % r + b % r = c % r + d % r)
    (hdiv : a / r + b / r = c / r + d / r) : a + b = c + d := by
  have hmul := congrArg (r * ·) hdiv
  simp only [Nat.mul_add] at hmul
  have ha := Nat.mod_add_div a r
  have hb := Nat.mod_add_div b r
  have hc := Nat.mod_add_div c r
  have hd := Nat.mod_add_div d r
  omega

lemma sums_injective (t : ℕ) (x y z w : Digits)
    (h : pack t x + pack t y = pack t z + pack t w) :
    x.data+y.data=z.data+w.data ∧ x.index+y.index=z.index+w.index ∧
    x.square+y.square=z.square+w.square := by
  by_cases small : weight x + weight y + weight z + weight w = 0
  · unfold weight at small
    omega
  have hr : 0 < 42 * base t := Nat.mul_pos (by decide) (lt_trans Nat.zero_lt_one (one_lt_base t))
  rw [pack_eq t x, pack_eq t y, pack_eq t z, pack_eq t w] at h
  let r := 42 * base t
  have h' : (digit t x + digit t y) + r*(pack (t+1) (tail t x) + pack (t+1) (tail t y)) =
      (digit t z + digit t w) + r*(pack (t+1) (tail t z) + pack (t+1) (tail t w)) := by
    dsimp [r]
    simpa only [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  obtain ⟨hmod,hquot⟩ := split_sum r _ _ _ _ hr (sumdigit_lt t x y) (sumdigit_lt t z w) h'
  obtain ⟨ha,hb,hc⟩ := sums_injective (t+1) (tail t x) (tail t y) (tail t z) (tail t w) hquot
  simp only [tail] at ha hb hc
  unfold digit at hmod
  exact ⟨restore (base t) _ _ _ _ (by omega) ha,
    restore 2 _ _ _ _ (by omega) hb, restore 4 _ _ _ _ (by omega) hc⟩
termination_by weight x + weight y + weight z + weight w
decreasing_by
  have hx := half t x
  have hy := half t y
  have hz := half t z
  have hw := half t w
  omega

def capacity (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => base t * capacity (t+1) n

lemma capacity_formula (t n : ℕ) : capacity t n = 2 ^ (2 ^ t * (2 ^ n - 1)) := by
  induction n generalizing t with
  | zero => simp [capacity]
  | succ n ih =>
    rw [capacity, ih, base, ← pow_add]
    congr 1
    have hn : 0 < 2^n := by positivity
    have h : 2^(n+1)-1 = 1+2*(2^n-1) := by rw [pow_succ]; omega
    rw [h, pow_succ (2:ℕ) t]
    ring

lemma bound (t n : ℕ) (x : Digits) (ha : x.data < capacity t (n+1))
    (hb : x.index < 2^(n+1)) (hc : x.square < 4^(n+1)) :
    pack t x < 42^n * (21*x.data + 11*capacity t n) := by
  induction n generalizing t x with
  | zero =>
    simp only [capacity, Nat.mul_one] at ha
    simp only [Nat.zero_add, pow_one] at hb hc
    have htail : tail t x = ⟨0,0,0⟩ := by
      simp [tail, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hc]
    rw [pack_eq, htail, pack_zero]
    simp [digit, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, capacity]
    omega
  | succ n ih =>
    have hv := lt_trans Nat.zero_lt_one (one_lt_base t)
    have ha' : (tail t x).data < capacity (t+1) (n+1) := by
      exact (Nat.div_lt_iff_lt_mul hv).mpr (by simpa [capacity, Nat.mul_comm] using ha)
    have hb' : (tail t x).index < 2^(n+1) :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa only [pow_succ (2:ℕ) (n+1)] using hb)
    have hc' : (tail t x).square < 4^(n+1) :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr (by simpa only [pow_succ (4:ℕ) (n+1)] using hc)
    have ht := ih (t+1) (tail t x) ha' hb' hc'
    have hd : digit t x < 42*base t := by
      have := sumdigit_lt t x ⟨0,0,0⟩
      omega
    have htail : pack (t+1) (tail t x) + 1 ≤ 42^n*(21*(x.data / base t) + 11*capacity (t+1) n) := ht
    rw [pack_eq]
    calc
      _ < 42 * base t * (pack (t+1) (tail t x) + 1) := by rw [Nat.mul_add]; omega
      _ ≤ 42 * base t * (42^n*(21*(x.data / base t) + 11*capacity (t+1) n)) :=
        Nat.mul_le_mul_left _ htail
      _ = 42^(n+1)*(21*(x.data / base t * base t) + 11*capacity t (n+1)) := by rw [capacity, pow_succ (42:ℕ) n]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 21 (Nat.div_mul_le_self ..)) _)

def E (a : ℕ) : ℕ :=
  let j := Nat.log 2 a
  3*(a%2) + j%2 + 9*pack 1 ⟨a/2,j/2,j^2/4⟩

lemma sq_digit (n : ℕ) : n^2%4 = n%2 := by
  rw [pow_two,Nat.mul_mod]
  have : n%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : n%4 <;> norm_num <;> omega

lemma pair_power_sums {i j k l : ℕ} (h₁ : i+j=k+l) (h₂ : i^2+j^2=k^2+l^2) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have u : (i:ℤ)+j=k+l := by exact_mod_cast h₁
  have v : (i:ℤ)^2+j^2=k^2+l^2 := by exact_mod_cast h₂
  have hz : 2*((i:ℤ)-k)*((i:ℤ)-l) = 0 := by
    linear_combination v + ((i:ℤ)-j-k-l) * u
  rcases mul_eq_zero.mp hz with h|h <;> omega

theorem E_sums (a b u v : ℕ) (h : E a + E b = E u + E v) :
    a+b=u+v ∧ ((Nat.log 2 a=Nat.log 2 u ∧ Nat.log 2 b=Nat.log 2 v) ∨
               (Nat.log 2 a=Nat.log 2 v ∧ Nat.log 2 b=Nat.log 2 u)) := by
  simp only [E] at h
  let T (n : ℕ) : Digits := ⟨n/2,Nat.log 2 n/2,(Nat.log 2 n)^2/4⟩
  have z : pack 1 (T a) + pack 1 (T b) = pack 1 (T u) + pack 1 (T v) := by unfold T; omega
  obtain ⟨ha,hb,hc⟩ := sums_injective 1 _ _ _ _ z
  simp only [T] at ha hb hc
  refine ⟨restore 2 _ _ _ _ (by omega) ha,pair_power_sums (restore 2 _ _ _ _ (by omega) hb) ?_⟩
  apply restore 4 _ _ _ _ _ hc
  simp only [sq_digit]
  omega

lemma E_zero : E 0 = 0 := by norm_num [E,pack_zero]

theorem E_bounds (j a : ℕ) (ha : a ∈ Finset.Ico (2^j) (2^(j+1))) :
    1 ≤ E a ∧ E a ≤ 2^j*(j+2)^6 := by
  obtain ⟨halo,hahi⟩ := Finset.mem_Ico.mp ha
  have hap : 0 < a := (by positivity : 0 < 2^j).trans_le halo
  have hj := Nat.log_eq_of_pow_le_of_lt_pow halo hahi
  constructor
  · by_contra! he
    have hh : E a + E 0 = E 0 + E 0 := by rw [E_zero]; omega
    have hz := (E_sums a 0 0 0 hh).1
    omega
  let k := Nat.log 2 (j+1)
  have hkl : 2^k ≤ j+1 := Nat.pow_log_le_self 2 (by omega)
  have hku : j+1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) (j+1)
  have haja : a < capacity 0 (k+1) := by
    rw [capacity_formula]
    simp only [pow_zero, one_mul]
    exact hahi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hjc : j^2 < 4^(k+1) := by
    calc
      j^2 < (2^(k+1))^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      _ = 4^(k+1) := by rw [← pow_mul, Nat.mul_comm (k+1) 2, pow_mul]; rfl
  have hcap : capacity 0 k ≤ 2^j := by
    rw [capacity_formula]
    simp only [pow_zero, one_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpoly : 6*42^k ≤ (j+2)^6 := by
    apply le_trans (b:=(2^k+1)^6) _ (Nat.pow_le_pow_left (by omega) _)
    by_cases h : k < 5
    · interval_cases k <;> decide
    have ha : 6*42^k ≤ 64^k := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
      rw [hn,pow_add,pow_add,← mul_assoc]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    rw [show (64:ℕ)^k=(2^k)^6 by rw [← pow_mul, mul_comm k 6, pow_mul]; rfl] at ha
    exact ha.trans (Nat.pow_le_pow_left (Nat.le_succ _) 6)
  simp only [E,hj]
  clear_value k
  cases k with
  | zero =>
    simp [capacity,base] at haja
    have j0 : j = 0 := by norm_num at hku; omega
    have a1 : a = 1 := by omega
    rw [a1,j0]
    norm_num [pack_zero]
  | succ k =>
    rw [capacity,show base 0 = 2 by rfl] at haja hcap
    rw [pow_succ] at hku hjc hahi
    have h := bound 1 k ⟨a/2,j/2,j^2/4⟩
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [mul_comm] using haja))
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega))
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr hjc)
    simp only at h
    apply le_trans _ (Nat.mul_le_mul_left (2^j) hpoly)
    change 2 * capacity 1 k ≤ 2^j at hcap
    have hx : 9*(21*(a/2)+11*capacity 1 k) ≤ 252*2^j := by omega
    rw [pow_succ (42:ℕ) k]
    have ht := Nat.mul_le_mul_left (42^k) hx
    have ht' : 9*(42^k*(21*(a/2)+11*capacity 1 k)) ≤ 2^j*(6*(42^k*42)) := by
      nlinarith only [ht]
    omega

end DyadicCode

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R2.H2 := by
  refine ⟨DyadicCode.E, fun j => (j+2)^6, ?_, DyadicCode.E_sums, DyadicCode.E_bounds⟩
  intro r _
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (6*r) (by norm_num : (1:ℝ)<2)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))
  refine ⟨N,fun j hj => ?_⟩
  have h := (div_lt_iff₀ (by positivity : (0:ℝ)<2^(j+2))).mp (hN (j+2) (by omega))
  rw [pow_add] at h
  rw [← pow_mul]
  have hu : ((j:ℝ)+2)^(6*r) ≤ 2^j := by push_cast at h; linarith
  exact_mod_cast hu
