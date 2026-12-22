import OMAStatements.S_oeis_a268494

/- For a bijection, the minimum on each infinite tail is a late bird.
   Conversely a missing value bounds every least missing value. -/
open OMA.S_oeis_a268494 Finset

private lemma inj : Function.Injective a := by
  have mono : Monotone fun i => (state i).2 := monotone_nat_of_le_succ fun _ => subset_insert _ _
  apply Function.Injective.of_lt_imp_ne
  rintro i (_ | j) h e
  · omega
  have hmem : a i ∈ (state i).2 := by cases i <;> simp [a, state]
  have exist : (candidates (a j) (state j).2).Nonempty := by
    obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes ((state j).2.sup id + a j ^ 2 + 1)
    refine ⟨p - a j ^ 2, fun H => ?_, by rwa [Nat.add_sub_cancel' (by omega)]⟩
    have := le_sup (f := id) H
    simp only [id_eq] at this
    omega
  exact (Nat.sInf_mem exist).1 (e ▸ mono (Nat.le_of_lt_succ h) hmem : a (j+1) ∈ (state j).2)

theorem OMA.solution : type_of% @OMA.S_oeis_a268494.main := by
  have equiv (b : Function.Bijective a) (i) : (∀ j > i, a i < a j) ↔ isMex i := by
    constructor
    · intro h
      refine ⟨fun j hj e => hj.ne (inj e), fun x hx => ?_⟩
      obtain ⟨j,rfl⟩ := b.2 x
      refine ⟨j, lt_of_not_ge fun g => ?_, rfl⟩
      exact hx.not_ge (g.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (h j l).le)
    · rintro ⟨_,hm⟩ j hj
      refine lt_of_not_ge fun g => ?_
      obtain ⟨k,hk,e⟩ := hm _ (g.lt_of_ne fun e => hj.ne (inj e.symm))
      exact (hk.trans hj).ne (inj e)
  refine ⟨equiv, ⟨?_, ?_⟩⟩
  · rintro hf b
    obtain ⟨B,hB⟩ := hf.bddAbove
    have hs : (a '' Set.Ioi B).Nonempty := Set.nonempty_Ioi.image a
    obtain ⟨i, hi, e⟩ := Nat.sInf_mem hs
    have hmin : ∀ y ∈ a '' Set.Ioi B, a i ≤ y := fun y hy => e.trans_le (Nat.sInf_le hy)
    exact hi.not_ge (hB ((equiv b i).mp fun j hj =>
      (hmin _ ⟨j, lt_trans hi hj, rfl⟩).lt_of_ne fun e => hj.ne (inj e)))
  · intro h
    obtain ⟨u,hu⟩ : ∃ u, ∀ i, a i ≠ u := by simpa [Function.Surjective] using fun s => h ⟨inj,s⟩
    apply ((Set.finite_Iic u).preimage inj.injOn).subset
    intro i hi
    exact le_of_not_gt fun g => by
      obtain ⟨j,_,e⟩ := hi.2 u g
      exact hu j e
