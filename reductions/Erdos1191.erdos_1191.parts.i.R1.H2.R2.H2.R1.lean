import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2

/-
Erdős 1191(i), spiky branch. Short differences are globally unique.
Discard a point of zero-based rank j if it ends a difference of length
at most j/2. Every initial segment retains at least half its points.
This permits a formulation just in terms of sequences with growing gaps.
The obstacle in note 2271773 motivates keeping a whole range of scales.
-/
namespace OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2_H2_R1
open Finset Filter Topology

/-- The same deletion works simultaneously on every initial segment. -/
theorem thinning (S : Finset ℕ) (hs : IsSidon (S : Set ℕ)) :
    ∃ T ⊆ S, (∀ x : ℕ, (S.filter (· ≤ x)).card ≤ 2 * (T.filter (· ≤ x)).card) ∧
      ∀ a ∈ T, ∀ b ∈ T, b < a → (T.filter (· < a)).card < 2*(a-b) := by
  classical
  let bad (a : ℕ) := ∃ b ∈ S, b < a ∧ 2*(a-b) ≤ (S.filter (· < a)).card
  let T := S.filter fun a => ¬ bad a
  refine ⟨T, filter_subset _ _, ?_, ?_⟩
  · intro x
    let U := S.filter (· ≤ x)
    let B := U.filter bad
    have ex : ∀ a ∈ B, ∃ b ∈ S, b < a ∧ 2*(a-b) ≤ (S.filter (· < a)).card :=
      fun _ ha => (mem_filter.mp ha).2
    choose! w hw using ex
    have hsmall : B.card ≤ (Icc 1 (U.card/2)).card := by
      apply card_le_card_of_injOn (fun a => a-w a)
      · intro a ha
        have hb := hw a ha
        have hx := (mem_filter.mp (mem_filter.mp ha).1).2
        have hl : (S.filter (· < a)).card ≤ U.card := by
          apply card_le_card
          intro b h
          exact mem_filter.mpr ⟨(mem_filter.mp h).1, (le_of_lt (mem_filter.mp h).2).trans hx⟩
        apply mem_Icc.mpr
        change 1 ≤ a - w a ∧ a - w a ≤ U.card / 2
        omega
      · intro a ha b hb he
        have h1 := hw a ha
        have h2 := hw b hb
        exact (hs.eq_of_tsub (mem_filter.mp (mem_filter.mp ha).1).1 h1.1
          (mem_filter.mp (mem_filter.mp hb).1).1 h2.1 h1.2.1 h2.2.1 he).1
    have heq : U.filter (fun a => ¬ bad a) = T.filter (· ≤ x) := by
      ext a
      simp only [T, U, mem_filter]
      tauto
    rw [Nat.card_Icc] at hsmall
    have hsum : B.card + (T.filter (· ≤ x)).card = U.card := by
      rw [← heq]
      exact card_filter_add_card_filter_not bad
    change U.card ≤ _
    omega
  · intro a ha b hb hba
    have hsub : (T.filter (· < a)).card ≤ (S.filter (· < a)).card :=
      card_le_card (filter_subset_filter _ (filter_subset _ S))
    exact lt_of_le_of_lt hsub (lt_of_not_ge fun h =>
      (mem_filter.mp ha).2 ⟨b, (mem_filter.mp hb).1, hba, h⟩)

/-- More generally, excluding a fixed set of forbidden distances costs at
most one deletion per distance, irrespective of the size of the input. -/
lemma cut (S : Finset ℕ) (h : IsSidon (S : Set ℕ)) (D : Finset ℕ) :
    ∃ T ⊆ S, S.card ≤ T.card + D.card ∧ ∀ a ∈ T, ∀ b ∈ T, b < a → a-b ∉ D := by
  classical
  let bad (a : ℕ) := ∃ b ∈ S, b < a ∧ a-b ∈ D
  have ex : ∀ a ∈ S.filter bad, ∃ b ∈ S, b < a ∧ a-b ∈ D := fun _ ha => (mem_filter.mp ha).2
  choose! w hw using ex
  have hl : (S.filter bad).card ≤ D.card := by
    apply card_le_card_of_injOn (fun a => a-w a) (fun a ha => (hw a ha).2.2)
    intro a ha b hb he
    exact (h.eq_of_tsub (mem_filter.mp ha).1 (hw a ha).1 (mem_filter.mp hb).1
      (hw b hb).1 (hw a ha).2.1 (hw b hb).2.1 he).1
  refine ⟨S.filter (fun a => ¬ bad a), filter_subset _ _, ?_, ?_⟩
  · have := card_filter_add_card_filter_not (s := S) bad
    omega
  · exact fun a ha b hb hba hd => (mem_filter.mp ha).2 ⟨b,(mem_filter.mp hb).1,hba,hd⟩

/-- The rank-dependent spacing survives the passage to a pointwise limit. -/
lemma compact_ruler (T : ℕ → Finset ℕ) (hs : ∀ i, IsSidon (T i : Set ℕ))
    (hsep : ∀ i, ∀ a ∈ T i, ∀ b ∈ T i, b < a → ((T i).filter (· < a)).card < 2*(a-b)) :
    ∃ A : ℕ → Bool, IsSidon {a | A a = true} ∧
      (∀ a b, A a = true → A b = true → b < a →
        ((range a).filter (fun x => A x = true)).card < 2*(a-b)) ∧
      ∀ x K : ℕ, ∃ i ≥ K, ((T i).filter (· ≤ x)).card =
        ((range (x+1)).filter (fun n => A n = true)).card := by
  let f (i a : ℕ) : Bool := decide (a ∈ T i)
  obtain ⟨A,φ,hm,hφ⟩ := CompactSpace.tendsto_subseq f
  have he (x : ℕ) : ∀ᶠ i in atTop, x ∈ T (φ i) ↔ A x = true := by
    have hh := (tendsto_pi_nhds.mp hφ x).eventually
      (isOpen_discrete ({A x} : Set Bool) |>.eventually_mem (Set.mem_singleton _))
    filter_upwards [hh] with i hi
    have ht : f (φ i) x = A x := hi
    rw [← ht]
    simp [f]
  have hcut (x : ℕ) : ∀ᶠ i in atTop,
      (T (φ i)).filter (· < x) = (range x).filter (fun n => A n = true) := by
    have he' : ∀ᶠ i in atTop, ∀ n ∈ range x, n ∈ T (φ i) ↔ A n = true :=
      (eventually_all_finset _).mpr fun n _ => he n
    filter_upwards [he'] with i hi
    ext n
    simp only [mem_filter, mem_range]
    by_cases h : n < x
    · rw [hi n (mem_range.mpr h)]
      tauto
    · simp [h]
  refine ⟨A,?_,?_,?_⟩
  · intro a ha b hb c hc d hd h
    obtain ⟨i,hi,hj,hk,hl⟩ := ((he a).and ((he b).and ((he c).and (he d)))).exists
    exact hs (φ i) a (hi.mpr ha) b (hj.mpr hb) c (hk.mpr hc) d (hl.mpr hd) h
  · intro a b ha hb hab
    obtain ⟨i,hi,hj,hk⟩ := ((he a).and ((he b).and (hcut a))).exists
    rw [← hk]
    exact hsep (φ i) a (hi.mpr ha) b (hj.mpr hb) hab
  · intro x K
    obtain ⟨i,hi,hj⟩ := ((hcut (x+1)).and (eventually_ge_atTop K)).exists
    refine ⟨φ i,hj.trans (hm.id_le _),?_⟩
    rw [← hi]
    simp only [Nat.lt_succ_iff]

/-- An upper bound at the dyadic indices of the ordered ruler, derived
from a uniform lower bound on its dyadic counting profile. -/
lemma inversion (p : ℕ → Prop) [DecidablePred p] (d J : ℕ)
    (hl : ∀ r ≥ J, 2^r < d * (Nat.count p (2^r+1))^2 * r) :
    (Set.ofPred p).Infinite ∧ ∃ C j₀ : ℕ, ∀ j ≥ j₀,
      Nat.nth p (2^j) ≤ C * 4^j * j := by
  let c := 8*d + 1
  have hg : ∀ j ≥ J+c, 2^j < Nat.count p (2^(2*j + Nat.log 2 j + c)+1) := by
    intro j hj
    let r := 2*j + Nat.log 2 j + c
    have hu : r ≤ 4*j := by have := Nat.log_le_self 2 j; unfold r; omega
    have hz : 0 < j := by unfold c at *; omega
    have hj2 : j ≤ 2^(Nat.log 2 j) * 2 := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
      rw [pow_succ] at this
      omega
    have hc : 8*d ≤ 2^c := le_trans (by unfold c; omega) (Nat.lt_two_pow_self (n:=c)).le
    have hr := hl r (by unfold r; omega)
    change 2^j < Nat.count p (2^r+1)
    by_contra! h
    apply (not_le_of_gt hr)
    calc
      _ ≤ d * (2^j)^2 * (4*j) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) hu
      _ ≤ d * (2^j)^2 * (4*(2^(Nat.log 2 j)*2)) := by gcongr
      _ = 2^(2*j) * 2^(Nat.log 2 j) * (8*d) := by rw [mul_comm 2 j, pow_mul]; ring
      _ ≤ 2^(2*j) * 2^(Nat.log 2 j) * 2^c := Nat.mul_le_mul_left _ hc
      _ = 2^r := by rw [← pow_add, ← pow_add]
  constructor
  · intro hf
    let j := J+c+hf.toFinset.card
    have h := (hg j (by unfold j; omega)).trans_le (Nat.count_le_card hf _)
    have h' : j < 2^j := Nat.lt_two_pow_self
    unfold j at *
    omega
  · refine ⟨2^c,J+c,?_⟩
    intro j hj
    have h := Nat.nth_lt_of_lt_count (hg j hj)
    have hj0 : j ≠ 0 := by unfold c at *; omega
    apply (Nat.le_of_lt_succ h).trans
    rw [pow_add, pow_add, pow_mul, show (2:ℕ)^2 = 4 by rfl]
    calc
      _ = 2^c * 4^j * 2^(Nat.log 2 j) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hj0)

lemma dense_of_no_window {L J r : ℕ} {S : Finset ℕ} (hJ : J ≤ r-L) (hr : L ≤ r)
    (hno : ∀ R, J ≤ R → R+L ≤ r →
      (S.filter (· ≤ 2 ^ R)).card ^ 2 * R ≤ 512 * 2 ^ R →
      2 ^ (R + L) < 2 ^ L * (S.filter (fun a => 2 ^ R < a ∧ a ≤ 2 ^ (R + L))).card ^ 2 * (R + L)) :
    2^r < 2^L * (S.filter (· ≤ 2^r)).card^2 * r := by
  let R := r-L
  have he : R+L = r := by unfold R; omega
  by_cases h : (S.filter (· ≤ 2 ^ R)).card ^ 2 * R ≤ 512 * 2 ^ R
  · have hh := hno R hJ he.le h
    rw [he] at hh
    apply hh.trans_le
    have hsub : S.filter (fun a => 2^R < a ∧ a ≤ 2^r) ⊆ S.filter (· ≤ 2^r) := by
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card hsub) _))
  · have hR : R ≤ r := by omega
    have hsub : S.filter (· ≤ 2^R) ⊆ S.filter (· ≤ 2^r) := by
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans
        (Nat.pow_le_pow_right (by decide) hR)⟩
    have hu : 2^R < (S.filter (· ≤ 2^r)).card ^ 2 * r :=
      lt_of_lt_of_le (by omega : 2^R < (S.filter (· ≤ 2^R)).card ^ 2 * R)
        (Nat.mul_le_mul (Nat.pow_le_pow_left (card_le_card hsub) _) hR)
    have hp := Nat.mul_lt_mul_of_pos_left hu (show 0 < 2^L by positivity)
    rwa [← pow_add, add_comm L R, he, ← mul_assoc] at hp

/-- A rank-separated ruler gives a word of positive integer gaps. All
sums on two disjoint nonempty consecutive subwords must differ. -/
lemma gap_word (A : ℕ → Bool) (hs : IsSidon {a | A a = true})
    (hsep : ∀ a b, A a = true → A b = true → b < a →
        ((range a).filter (fun x => A x = true)).card < 2*(a-b))
    (d J : ℕ) (hl : ∀ r ≥ J, 2^r < d * ((range (2^r+1)).filter
      (fun n => A n = true)).card^2 * r) :
    ∃ g : ℕ → ℕ, (∀ i, i + 1 < 2*g i) ∧
      (∀ i j k l : ℕ, i < j → j ≤ k → k < l →
        (∑ a ∈ Ico i j, g a) ≠ ∑ a ∈ Ico k l, g a) ∧
      ∃ C j₀ : ℕ, ∀ j ≥ j₀, (∑ a ∈ range (2^j), g a) ≤ C * 4^j * j := by
  obtain ⟨hi,C,j₀,hC⟩ := inversion (fun n => A n = true) d J
    (fun r hr => by rw [Nat.count_eq_card_filter_range]; exact hl r hr)
  let a := Nat.nth (fun n => A n = true)
  have ha : ∀ i, A (a i) = true := Nat.nth_mem_of_infinite hi
  have hm : StrictMono a := Nat.nth_strictMono hi
  let g (i : ℕ) := a (i+1) - a i
  have sumTo (n : ℕ) : a 0 + (∑ t ∈ range n, g t) = a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc, ih]
      exact Nat.add_sub_of_le (hm (Nat.lt_succ_self n)).le
  have piece (i j : ℕ) (h : i ≤ j) : a i + (∑ t ∈ Ico i j, g t) = a j := by
    rw [← sumTo i, add_assoc, sum_range_add_sum_Ico _ h, sumTo]
  refine ⟨g, ?_, ?_, C, j₀, ?_⟩
  · intro i
    have h := hsep _ _ (ha (i+1)) (ha i) (hm (Nat.lt_succ_self _))
    have ht := Nat.count_nth_of_infinite hi (i+1)
    rw [Nat.count_eq_card_filter_range] at ht
    rw [← ht]
    exact h
  · intro i j k l hij hjk hkl he
    have h1 := piece i j hij.le
    have h2 := piece k l hkl.le
    rw [he] at h1
    rcases hs _ (ha i) _ (ha j) _ (ha l) _ (ha k) (by omega) with h | h
    · exact (hm hij).ne h.1
    · exact (hm (hij.trans_le hjk)).ne h.1
  · intro j hj
    have h := sumTo (2^j)
    exact le_trans (by omega : (∑ t ∈ range (2^j), g t) ≤ a (2^j)) (hC j hj)

/-- Collision problem for linearly increasing lower bounds on the letters
and recurrent quadratic prefixes. Only disjoint subwords are tested. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ, (∀ i, i + 1 < 2*g i) →
    (∃ C j₀ : ℕ, ∀ j ≥ j₀, (∑ a ∈ range (2^j), g a) ≤ C * 4^j * j) →
    (∃ B : ℕ, ∀ J : ℕ, ∃ j ≥ J, (∑ a ∈ range (2^j), g a) ≤ B * 4^j) →
    ∃ i j k l : ℕ, i < j ∧ j ≤ k ∧ k < l ∧
      (∑ a ∈ Ico i j, g a) = ∑ a ∈ Ico k l, g a

/-- The complementary collision problem when the quadratic-normalized
prefix totals tend to infinity, with the same logarithmic ceiling. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, (∀ i, i + 1 < 2*g i) →
    (∃ C j₀ : ℕ, ∀ j ≥ j₀, (∑ a ∈ range (2^j), g a) ≤ C * 4^j * j) →
    (∀ B : ℕ, ∃ J : ℕ, ∀ j ≥ J, B * 4^j < (∑ a ∈ range (2^j), g a)) →
    ∃ i j k l : ℕ, i < j ∧ j ≤ k ∧ k < l ∧
      (∑ a ∈ Ico i j, g a) = ∑ a ∈ Ico k l, g a

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H2 := by
  intro h₁ h₂ L _
  refine ⟨512, le_rfl, ?_⟩
  intro J K₀ _ _
  by_contra! h
  have hbad (n : ℕ) := h (K₀+n) (by omega)
  choose S hsub hs hsp hno using hbad
  choose T hT hc hg using fun i => thinning (S i) (hs i)
  obtain ⟨A,ha,he,hl⟩ := compact_ruler T
    (fun i a ha b hb c hc d hd => hs i a (hT i ha) b (hT i hb) c (hT i hc) d (hT i hd)) hg
  have hd : ∀ r ≥ J+L, 2^r < (2^L*4) * ((range (2^r+1)).filter
      (fun n => A n = true)).card^2 * r := by
    intro r hr
    obtain ⟨i,hi,hi'⟩ := hl (2^r) r
    have hu : 2^r < 2^L * ((S i).filter (· ≤ 2^r)).card^2 * r := by
      apply dense_of_no_window (J := J) (by omega) (by omega)
      intro R hj hk
      exact hno i R ⟨hj,by omega⟩
    rw [← hi']
    apply hu.trans_le
    have hle := Nat.pow_le_pow_left (hc i (2^r)) 2
    rw [mul_pow,show (2:ℕ)^2 = 4 by rfl] at hle
    rw [mul_assoc (2^L) 4]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
  obtain ⟨g,hg',hne,hbound⟩ := gap_word A ha he _ _ hd
  by_cases hsmall : ∃ B : ℕ, ∀ j₀ : ℕ, ∃ j ≥ j₀, (∑ a ∈ range (2^j), g a) ≤ B * 4^j
  · obtain ⟨i,j,k,l,hij,hjk,hkl,hg''⟩ := h₁ g hg' hbound hsmall
    exact hne i j k l hij hjk hkl hg''
  · push Not at hsmall
    obtain ⟨i,j,k,l,hij,hjk,hkl,hg''⟩ := h₂ g hg' hbound hsmall
    exact hne i j k l hij hjk hkl hg''

end OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2_H2_R1
