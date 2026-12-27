import Mathlib.Tactic

/-! # 3.1 Proof Strategies -/

namespace HTPI.Ch3.S1

/-! ## Examples -/

/-! ## Exercises -/

/- **Exercise 3.1.8.** Suppose `A \ B ⊆ C ∩ D` and `x ∈ A`.
Prove that if `x ∉ D` then `x ∈ B`. -/
example {α : Type*} {A B C D : Set α} {hADiffB_CInterD : A \ B ⊆ C ∩ D} {x : α} {hxA : x ∈ A} :
  x ∉ D → x ∈ B := by
  contrapose
  intro hxNotB
  have ⟨hxC, hxD⟩ := hADiffB_CInterD ⟨hxA, hxNotB⟩
  exact hxD



/- **Exercise 3.1.9.** Suppose `A ∩ B ⊆ C \ D`.
Prove that if `x ∈ A`, then if `x ∈ D` then `x ∉ B`. -/
example {α : Type*} {A B C D : Set α} {hAInterB_CDiffD : A ∩ B ⊆ C \ D} {x : α} {hxA : x ∈ A} :
  x ∈ D → x ∉ B := by
  contrapose
  intro hxB
  have ⟨hxC, hxNotD⟩ : x ∈ C \ D := hAInterB_CDiffD ⟨hxA, hxB⟩
  exact hxNotD

end HTPI.Ch3.S1
