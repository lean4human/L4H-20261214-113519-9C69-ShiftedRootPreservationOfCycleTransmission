import Target

open SimpleGraph

/-- In Dobrynin's shifted attachment calculation, deleting one cycle vertex
removes one copy of the base distance from the total. -/
theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro p n F u a root gone different _ _ _ _
  dsimp only
  have size : Fintype.card {j : Fin n // j ∉ ({gone} : Finset (Fin n))} = n-1 := by
    simp [Fintype.card_subtype_compl (fun j : Fin n => j ∈ ({gone} : Finset (Fin n)))]
  have positive : 1 ≤ n := by have := gone.isLt; omega
  simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, size, nsmul_eq_mul, Int.natCast_sub positive,
    Nat.cast_one]
  constructor <;> intro h <;> linarith
