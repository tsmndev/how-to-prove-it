import Mathlib.Tactic

/-! # 3.1 Proof Strategies -/

namespace HTPI.Ch3.S1

/-! ## Examples -/

/-! ## Exercises -/

/- **Exercise 3.1.8.** Suppose `A \ B ⊆ C ∩ D` and `x ∈ A`.
Prove that if `x ∉ D` then `x ∈ B`. -/

example {α : Type*} {A B C D : Set α} {hSubset : A \ B ⊆ C ∩ D} {x : α} {hA : x ∈ A} :
  x ∉ D → x ∈ B := by
  contrapose
  intro hNotB
  have hCDiffB : x ∈ A \ B := ⟨hA, hNotB⟩
  have hCAndD : x ∈ C ∩ D := hSubset hCDiffB
  exact hCAndD.2

/- **Exercise 3.1.9.** Suppose `A ∩ B ⊆ C \ D`.
Prove that if `x ∈ A`, then if `x ∈ D` then `x ∉ B`. -/
example {α : Type*} {A B C D : Set α} {hSubset : A ∩ B ⊆ C \ D} {x : α} {hA : x ∈ A} :
  x ∈ D → x ∉ B := by
  contrapose
  intro hB
  have hAAndB : x ∈ A ∩ B := ⟨hA, hB⟩
  have hCDiffD : x ∈ C \ D := hSubset hAAndB
  exact hCDiffD.2

end HTPI.Ch3.S1
