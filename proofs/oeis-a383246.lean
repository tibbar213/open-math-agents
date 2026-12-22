import OMAStatements.S_oeis_a383246

/- All repunits occur. The terms immediately after them cannot
   all be bounded by the same missing admissible number. -/
open OMA.S_oeis_a383246

private def r (k : ℕ) := Nat.ofDigits 10 (List.replicate (k + 1) 1)

lemma digits (k : ℕ) : Nat.digits 10 (r k) = List.replicate (k + 1) 1 :=
  Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)

lemma many : (Set.range r).Infinite :=
  Set.infinite_range_of_injective fun i j e => by
    simpa [digits] using congrArg (fun n => (Nat.digits 10 n).length) e

lemma valid (k : ℕ) : admissible (r k) := by
  refine ⟨Nat.pos_of_ne_zero fun h => by simpa [h] using digits k, by simp [digits], ?_⟩
  rw [digits, List.reverse_replicate]
  exact List.isChain_replicate_of_rel _ (by simp [digitStep])

lemma before {x} (h : admissible x) (k) : follows x (r k) := by
  have : lastDigit x ≠ 0 := by
    cases e : Nat.digits 10 x <;> simp_all [lastDigit, admissible]
    omega
  simp [follows, firstDigit, digits, List.replicate_succ', digitStep]
  omega

lemma used {n x : ℕ} : x ∈ (state n).1 ↔ ∃ j < n, a j = x := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    change x ∈ insert (a n) (state n).1 ↔ _
    rw [Finset.mem_insert, ih, Nat.exists_lt_succ_right, eq_comm, or_comm]

lemma pick (n : ℕ) : admissible (a n) ∧ a n ∉ (state n).1 ∧ follows (state n).2 (a n) := by
  have h : admissible (state n).2 := by
    cases n with
    | zero => exact valid 0
    | succ n => exact (pick n).1
  obtain ⟨_, ⟨k, rfl⟩, f⟩ := many.exists_notMem_finset (state n).1
  exact Nat.sInf_mem (s := {m | admissible m ∧ m ∉ (state n).1 ∧ follows (state n).2 m})
    ⟨r k, valid k, f, before h k⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a383246.main := by
  have inj : Function.Injective a := .of_lt_imp_ne fun i j h e =>
    (pick j).2.1 (used.mpr ⟨i,h,e⟩)
  have hit (m) (hm : admissible m) (hs : {i | follows (a i) m}.Infinite) : ∃ n, a n = m := by
    by_contra miss
    apply hs
    apply ((Set.finite_Iic m).preimage (inj.comp Nat.succ_injective).injOn).subset
    intro i hi
    exact Nat.sInf_le ⟨hm, fun u => by
      obtain ⟨j, _, e⟩ := used.mp u
      exact miss ⟨j, e⟩, hi⟩
  refine ⟨inj, fun m => ⟨by rintro ⟨i,rfl⟩; exact (pick i).1, fun hm => hit m hm ?_⟩⟩
  intro h
  refine many ((h.image a).subset ?_)
  rintro _ ⟨k,rfl⟩
  obtain ⟨i, e⟩ := hit _ (valid k) (Set.infinite_univ.mono fun i _ => before (pick i).1 k)
  exact ⟨i, by simp [e, follows, lastDigit, digits, List.replicate_succ, digitStep], e⟩
