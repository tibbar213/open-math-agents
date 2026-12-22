import OMAReductions.R_Constant7b_c7b_lower_bound_improved_R1_H2_R1

theorem OMA.solution : OMA.R_Constant7b_c7b_lower_bound_improved_R1_H2_R1.H2 := by
  intro h
  refine ⟨(5 : NNReal) / 2, ?_, h⟩
  norm_num
