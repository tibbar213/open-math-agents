import OMAReductions.R_oeis_a257317_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/oeis-a257317.R1.H1.lean (via LTS Wiki, @faddat)
open OMA.S_oeis_a257317

-- Only the forward implication is needed for a finite certificate.
private def test (n : ℕ) : Bool :=
  2 ≤ n && (List.range (n.sqrt + 1)).all fun d => d < 2 || n % d != 0

private lemma sound {n : ℕ} (h : test n) : n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun d hd hs dv => ?_⟩
  exact ((h.2 d (by omega)).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd dv)

private def member (y : ℕ) : Bool :=
  (List.range 3).any fun i => test (3*(3*y+i)-1) && test (3*(3*y+i)+1)

private lemma valid {y : ℕ} (h : member y) : y ∈ S := by
  simp only [member,List.any_eq_true,List.mem_range,Bool.and_eq_true] at h
  obtain ⟨i,hi,h₁,h₂⟩ := h
  exact ⟨3*y+i,sound h₁,sound h₂,by omega⟩

private def found (n : ℕ) : Bool := (List.range (n+1)).any fun a =>
  a != n-a && (a%2 == 0 || (n-a)%2 == 0) && member a && member (n-a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma all_found : ((List.range 300).all fun i => found (i+1)) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a257317_R1.H1 := by
  rintro (_ | i) hi pos
  · omega
  have h := List.all_eq_true.mp all_found i (List.mem_range.mpr (by omega))
  simp only [found,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨a,ha,⟨⟨hne,hev⟩,h₁⟩,h₂⟩ := h
  exact ⟨a,i+1-a,valid h₁,valid h₂,hne,by simpa only [Nat.even_iff] using hev,by omega⟩
