import OMAStatements.S_oeis_a383247

/- All repdigits of eights occur. The terms immediately after them cannot
   all be bounded by the same missing admissible number. -/
open OMA.S_oeis_a383247

private def r (k : ℕ) := Nat.ofDigits 10 (List.replicate (k + 1) 8)

private lemma digits (k : ℕ) : Nat.digits 10 (r k) = List.replicate (k + 1) 8 :=
  Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)

private lemma many : (Set.range r).Infinite :=
  Set.infinite_range_of_injective fun i j e => by
    simpa [digits] using congrArg (fun n => (Nat.digits 10 n).length) e

private lemma valid (k : ℕ) : admissible (r k) := by
  refine ⟨by simp [digits], ?_⟩
  rw [digits, List.reverse_replicate]
  exact List.isChain_replicate_of_rel _ (by simp [digitStep])

private lemma before {x} (h : admissible x) (k) : follows x (r k) := by
  rw [follows, firstDigit, digits, List.reverse_replicate, List.replicate_succ]
  simp only [List.headD_cons, digitStep, lastDigit]
  cases e : Nat.digits 10 x with
  | nil => simp
  | cons d ds =>
    have : d ≠ 9 := fun g => h.1 (by simp [e,g])
    have : d < 10 := Nat.digits_lt_base (m := x) (by decide) (by simp [e])
    simp; omega

private lemma used (n : ℕ) : (state n).1 = (Finset.range n).image a := by
  induction n with
  | zero => rfl
  | succ n ih => change insert (a n) (state n).1 = _; rw [ih, Finset.range_add_one, Finset.image_insert]

private lemma pick (n : ℕ) : admissible (a n) ∧ a n ∉ (state n).1 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  have h : admissible (state n).2 := by
    cases n with
    | zero => simp [state, admissible]
    | succ n => exact (ih n (by omega)).1
  obtain ⟨_, ⟨k, rfl⟩, f⟩ := many.exists_notMem_finset (state n).1
  have w := Nat.sInf_mem (s := {m | admissible m ∧ m ∉ (state n).1 ∧ follows (state n).2 m})
    ⟨r k, valid k, f, before h k⟩
  exact ⟨w.1, w.2.1⟩

private lemma range_rule : Function.Injective a ∧ ∀ m, (∃ n, a n = m) ↔ admissible m := by
  have inj : Function.Injective a := .of_lt_imp_ne fun i j h e =>
    (pick j).2 (by rw [used]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, e⟩)
  have hit (m) (hm : admissible m) (hs : {i | follows (a i) m}.Infinite) : ∃ n, a n = m := by
    by_contra miss
    apply hs
    apply ((Set.finite_Iic m).preimage (inj.comp Nat.succ_injective).injOn).subset
    intro i hi
    exact Nat.sInf_le ⟨hm, fun u => by
      rw [used] at u
      obtain ⟨j, _, e⟩ := Finset.mem_image.mp u
      exact miss ⟨j, e⟩, hi⟩
  refine ⟨inj, fun m => ⟨by rintro ⟨i,rfl⟩; exact (pick i).1, fun hm => hit m hm ?_⟩⟩
  intro finite
  apply many
  apply (finite.image a).subset
  rintro _ ⟨k,rfl⟩
  obtain ⟨i, e⟩ := hit _ (valid k) (Set.infinite_univ.mono fun i _ => before (pick i).1 k)
  exact ⟨i, by simp [e, follows, lastDigit, digits, List.replicate_succ, digitStep], e⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a383247.main := by
  intro m
  rw [range_rule.2]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [admissible, inEntry]
  simp only [admissible, inEntry, hm, true_and,
    List.isChain_iff_forall_rel_of_append_cons_cons, digitStep]
  constructor
  · contrapose!
    rintro ⟨h, g⟩
    exact ⟨h, fun d e s t eq => g d e ⟨s, t, by simp [eq]⟩⟩
  · rintro (h | ⟨d, e, ⟨s, t, hst⟩, hd, he⟩) ⟨hn, hc⟩
    · exact hn h
    · exact he.not_gt (hc (l₁ := s) (l₂ := t) (by rw [← hst]; simp) hd)
