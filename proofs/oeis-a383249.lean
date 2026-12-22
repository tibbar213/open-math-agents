import OMAStatements.S_oeis_a383249

/- All repdigits of twos occur. The terms immediately after them cannot
   all be bounded by the same missing admissible number. -/
open OMA.S_oeis_a383249

private def r (k : ℕ) := Nat.ofDigits 10 (List.replicate (k + 1) 2)

lemma digits (k : ℕ) : Nat.digits 10 (r k) = List.replicate (k + 1) 2 :=
  Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)

lemma many : (Set.range r).Infinite :=
  Set.infinite_range_of_injective fun i j e => by
    simpa [digits] using congrArg (fun n => (Nat.digits 10 n).length) e

private lemma last (n) : lastDigit n = n % 10 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rfl
  · rw [lastDigit, Nat.digits_def' (by decide) h, List.headD_cons]

private lemma valid (k) : 0 < r k ∧ admissible (r k) := by
  refine ⟨Nat.pos_of_ne_zero fun h => by simpa [h] using digits k, ?_, ?_⟩
  · simp [← last, lastDigit, digits, List.replicate_succ]
  · rw [digits, List.reverse_replicate]
    exact List.isChain_replicate_of_rel _ (by simp [digitStep])

private lemma before {x} (h : admissible x) (k) : follows x (r k) := by
  have hx := h.1
  simp [follows, last, firstDigit, digits, List.replicate_succ', digitStep]
  omega

private lemma used {n x : ℕ} : x ∈ (state n).1 ↔ ∃ j ≤ n, a j = x := by
  induction n with
  | zero => simp [state, a, eq_comm]
  | succ n ih =>
    change x ∈ insert (a (n+1)) (state n).1 ↔ _
    rw [Finset.mem_insert, ih]
    simp only [Nat.le_succ_iff, or_imp, exists_or, or_and_right, exists_eq_left]
    grind

private lemma pick (n : ℕ) : 0 < a (n+1) ∧ admissible (a (n+1)) ∧
    a (n+1) ∉ (state n).1 ∧ follows (a n) (a (n+1)) := by
  have h : admissible (a n) := by
    cases n with
    | zero => simp [a, state, admissible]
    | succ n => exact (pick n).2.1
  obtain ⟨_, ⟨k, rfl⟩, f⟩ := many.exists_notMem_finset (state n).1
  exact Nat.sInf_mem (s := {m | 0 < m ∧ admissible m ∧ m ∉ (state n).1 ∧ follows (a n) m})
    ⟨r k, (valid k).1, (valid k).2, f, before h k⟩

private lemma good (i) : admissible (a i) := by
  cases i with
  | zero => simp [a, state, admissible]
  | succ n => exact (pick n).2.1

private lemma range_rule (m) : (∃ n, a n = m) ↔ admissible m := by
  have inj : Function.Injective a := by
    apply Function.Injective.of_lt_imp_ne
    rintro i (_ | j) h e
    · omega
    · exact (pick j).2.2.1 (used.mpr ⟨i, Nat.le_of_lt_succ h, e⟩)
  have hit (v) (hm : admissible v) (hs : {i | follows (a i) v}.Infinite) : ∃ n, a n = v := by
    by_contra miss
    have hv : 0 < v := Nat.pos_of_ne_zero fun h => miss ⟨0, h.symm⟩
    apply hs
    apply ((Set.finite_Iic v).preimage (inj.comp Nat.succ_injective).injOn).subset
    intro i hi
    exact Nat.sInf_le ⟨hv, hm, fun u => by
      obtain ⟨j, _, e⟩ := used.mp u
      exact miss ⟨j, e⟩, hi⟩
  refine ⟨by rintro ⟨i,rfl⟩; exact good i, fun hm => hit m hm ?_⟩
  intro h
  refine many ((h.image a).subset ?_)
  rintro _ ⟨k,rfl⟩
  obtain ⟨i,e⟩ := hit _ (valid k).2 (Set.infinite_univ.mono fun i _ => before (good i) k)
  exact ⟨i, by simp [e, follows, lastDigit, digits, List.replicate_succ, digitStep], e⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a383249.main := by
  intro m
  rw [range_rule]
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
