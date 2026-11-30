import OMAStatements.S_oeis_a129807

-- Shortens the proof in #116269; original proof by @agchua.
open OMA.S_oeis_a129807 in
theorem OMA.solution : type_of% @OMA.S_oeis_a129807.main := by
  intro p
  by_cases h : p.Prime <;> simp [IsTerm, InA061241, InA061238, h]
  have := h.eq_two_or_odd
  omega
