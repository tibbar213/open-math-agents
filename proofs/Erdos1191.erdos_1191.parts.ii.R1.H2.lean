import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1

/-!
A quartic window for the log-label encoding of Erdos 1191(ii).
Adapted from our recursive proof in #294398, based on the mixed radix
construction by @anmolspace and the label and square idea in #3944.
See also the previous solution by @sebastianbachmaier, #13246.

Store digits of the label in base 16 and of its square in base 256.
Two labels use 31 possible digit sums and two squares use 511.
With a carry bit for the data the overhead factor is 31682 < 16^4 / 2.
Fifteen times 16^t payload bits in block t align the payload capacity
with the label capacity. No multiplicative constant is needed in H2.
-/

namespace DyadicCode

structure Digits where
  data : ℕ
  index : ℕ
  square : ℕ

def weight (x : Digits) : ℕ := x.data + x.index + x.square

def base (t : ℕ) : ℕ := 2 ^ (15 * 16 ^ t)

lemma one_lt_base (t : ℕ) : 1 < base t := by
  exact one_lt_pow₀ (by decide) (by positivity)

def tail (t : ℕ) (x : Digits) : Digits :=
  ⟨x.data / base t, x.index / 16, x.square / 256⟩

def digit (t : ℕ) (x : Digits) : ℕ :=
  15841 * (x.data % base t) + 31 * (x.square % 256) + x.index % 16

lemma half (t : ℕ) (x : Digits) : 2 * weight (tail t x) ≤ weight x := by
  have h := (Nat.mul_le_mul_right (x.data / base t) (one_lt_base t)).trans
    (Nat.mul_div_le x.data (base t))
  simp only [weight,tail]
  omega

def pack (t : ℕ) (x : Digits) : ℕ :=
  if h : weight x = 0 then 0 else digit t x + (31682 * base t) * pack (t+1) (tail t x)
termination_by weight x
decreasing_by have := half t x; omega

lemma pack_zero (t : ℕ) : pack t ⟨0,0,0⟩ = 0 := by rw [pack]; rfl

lemma pack_eq (t : ℕ) (x : Digits) :
    pack t x = digit t x + (31682 * base t) * pack (t+1) (tail t x) := by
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

lemma sumdigit_lt (t : ℕ) (x y : Digits) : digit t x + digit t y < 31682 * base t := by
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
  have hr : 0 < 31682 * base t := Nat.mul_pos (by decide) (lt_trans Nat.zero_lt_one (one_lt_base t))
  rw [pack_eq t x, pack_eq t y, pack_eq t z, pack_eq t w] at h
  let r := 31682 * base t
  have h' : (digit t x + digit t y) + r*(pack (t+1) (tail t x) + pack (t+1) (tail t y)) =
      (digit t z + digit t w) + r*(pack (t+1) (tail t z) + pack (t+1) (tail t w)) := by
    dsimp [r]
    simpa only [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  obtain ⟨hmod,hquot⟩ := split_sum r _ _ _ _ hr (sumdigit_lt t x y) (sumdigit_lt t z w) h'
  obtain ⟨ha,hb,hc⟩ := sums_injective (t+1) (tail t x) (tail t y) (tail t z) (tail t w) hquot
  simp only [tail] at ha hb hc
  unfold digit at hmod
  exact ⟨restore (base t) _ _ _ _ (by omega) ha,
    restore 16 _ _ _ _ (by omega) hb, restore 256 _ _ _ _ (by omega) hc⟩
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

lemma capacity_formula (t n : ℕ) : capacity t n = 2 ^ (16 ^ t * (16 ^ n - 1)) := by
  induction n generalizing t with
  | zero => simp [capacity]
  | succ n ih =>
    rw [capacity, ih, base, ← pow_add]
    congr 1
    have hn : 0 < 16^n := by positivity
    have h : 16^(n+1)-1 = 15+16*(16^n-1) := by rw [pow_succ]; omega
    rw [h, pow_succ (16:ℕ) t]
    ring

lemma bound (t n : ℕ) (x : Digits) (ha : x.data < capacity t (n+1))
    (hb : x.index < 16^(n+1)) (hc : x.square < 256^(n+1)) :
    pack t x < 31682^(n+1) * (x.data + capacity t n) := by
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
    have hb' : (tail t x).index < 16^(n+1) :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr (by simpa only [pow_succ (16:ℕ) (n+1)] using hb)
    have hc' : (tail t x).square < 256^(n+1) :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (by simpa only [pow_succ (256:ℕ) (n+1)] using hc)
    have ht := ih (t+1) (tail t x) ha' hb' hc'
    have hd : digit t x < 31682*base t := by
      have := sumdigit_lt t x ⟨0,0,0⟩
      omega
    have htail : pack (t+1) (tail t x) + 1 ≤ 31682^(n+1)*(x.data / base t + capacity (t+1) n) := ht
    rw [pack_eq]
    calc
      _ < 31682 * base t * (pack (t+1) (tail t x) + 1) := by rw [Nat.mul_add]; omega
      _ ≤ 31682 * base t * (31682^(n+1)*(x.data / base t + capacity (t+1) n)) :=
        Nat.mul_le_mul_left _ htail
      _ = 31682^((n+1)+1)*(x.data / base t * base t + capacity t (n+1)) := by rw [capacity, pow_succ (31682:ℕ) (n+1)]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_mul_le_self ..) _)

def E (a : ℕ) : ℕ := pack 0 ⟨a, Nat.log 2 a, (Nat.log 2 a)^2⟩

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
  obtain ⟨ha,hb,hc⟩ := sums_injective 0 _ _ _ _ h
  exact ⟨ha,pair_power_sums hb hc⟩

lemma E_zero : E 0 = 0 := by simpa [E] using pack_zero 0

lemma scale (L : ℕ) (hL : 16^16 ≤ L) :
    31682^(Nat.log 16 (L+1)+1)*2 ≤ (1+L)^4 := by
  let k := Nat.log 16 (L+1)
  have hk : 16 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  calc
    _ = 31682^k*63364 := by rw [pow_succ]; ring
    _ ≤ 31682^k*2^k := Nat.mul_le_mul_left _ ((by decide : 63364 ≤ 2^16).trans
      (Nat.pow_le_pow_right (by decide) hk))
    _ ≤ (16^4)^k := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
    _ = (16^k)^4 := by rw [← pow_mul, ← pow_mul, mul_comm 4]
    _ ≤ _ := Nat.pow_le_pow_left (by rw [add_comm]; exact Nat.pow_log_le_self 16 (by omega)) _

open Filter

lemma log_ge (b : ℕ) : ∀ᶠ x : ℕ in atTop, b ≤ Nat.log 2 x :=
  (eventually_ge_atTop (2^b)).mono fun x hx => Nat.le_log_of_pow_le (by decide) hx

theorem window : ∀ᶠ x : ℕ in atTop, ∀ a ∈ Set.Icc 1 (x / (1+Nat.log 2 x)^4),
    E a ∈ Set.Icc 1 x := by
  filter_upwards [log_ge (16^16)] with x hx a ha
  obtain ⟨hp,hu⟩ := Set.mem_Icc.mp ha
  refine ⟨?_,?_⟩
  · by_contra! he
    have := (E_sums a 0 0 0 (by rw [E_zero]; omega)).1
    omega
  have hax := hu.trans (Nat.div_le_self ..)
  let j := Nat.log 2 a
  let k := Nat.log 16 (j+1)
  have hk : 16^k ≤ j+1 := Nat.pow_log_le_self 16 (by omega)
  have hl : j+1 < 16^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hb : a < capacity 0 (k+1) := by
    rw [capacity_formula, pow_zero, one_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).trans_le
      (Nat.pow_le_pow_right (by decide) (show j+1 ≤ _ by omega))
  have hsq : j^2 < 256^(k+1) := by
    have h := Nat.pow_lt_pow_left (show j < 16^(k+1) by omega) (by decide : 2 ≠ 0)
    rw [← pow_mul, mul_comm (k+1) 2, pow_mul] at h
    exact h
  have hc : capacity 0 k ≤ a := by
    rw [capacity_formula, pow_zero, one_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 16^k-1 ≤ j by omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hm : k ≤ Nat.log 16 (Nat.log 2 x+1) :=
    Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right hax) _)
  calc
    E a ≤ 31682^(k+1)*(a+capacity 0 k) := (bound 0 k ⟨a,j,j^2⟩ hb (by dsimp; omega) hsq).le
    _ ≤ 31682^(k+1)*(a+a) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _)
    _ = a*(31682^(k+1)*2) := by ring
    _ ≤ a*(1+Nat.log 2 x)^4 := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right 2
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hm))).trans
      (scale _ hx))
    _ ≤ x := (Nat.le_div_iff_mul_le (by positivity)).mp hu

end DyadicCode

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R1.H2 :=
  ⟨DyadicCode.E,4,DyadicCode.E_sums,DyadicCode.window⟩

