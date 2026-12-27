import Mathlib.Tactic

/-! # 3.3 Proofs Involving Quantifiers -/

namespace HTPI.Ch3.S3

/-! ## Examples -/

/- **Example 3.3.1.** Suppose `A`, `B`, and `C` are sets, and `A \ B ⊆ C`.
Prove that `A \ C ⊆ B`. -/
example {α : Type*} {A B C : Set α} {hADiffB_C : A \ B ⊆ C} :
  A \ C ⊆ B := by
  intro a ⟨haA, haNotC⟩
  have haNotADiffb := Set.notMem_subset hADiffB_C haNotC
  have haA_B := not_and_not_right.mp haNotADiffb
  exact haA_B haA

-- Lets do it by contradiction
example {α : Type*} {A B C : Set α} {hADiffB_C : A \ B ⊆ C} :
  A \ C ⊆ B := by
  intro a ⟨haA, haNotC⟩
  by_contra haNotB
  have haC := hADiffB_C ⟨haA, haNotB⟩
  exact haNotC haC

/- **Example 3.3.2.** Suppose `A` and `B` are sets. Prove that if `A ∩ B = A` then `A ⊆ B`. -/
example {α : Type*} {A B : Set α} {hAInterB_iff_A : A ∩ B = A} :
  A ⊆ B := by
  intro x hxA
  have hxA_AInterB := (Set.ext_iff.mp       --  a = b ↔ ∀ (x : α), x ∈ a ↔ x ∈ b
    hAInterB_iff_A x).mpr
  have ⟨_, hxB⟩ := hxA_AInterB hxA
  exact hxB

/- **Example 3.3.4.** Suppose `ℱ` and `𝒢` are families of sets and `ℱ ∩ 𝒢 ≠ ∅`.
Prove that `⋂ ℱ ⊆ ⋃ 𝒢`. -/
example {α : Type*} {F G : Set (Set α)} {hFNotDisjG : ∃ (A : Set α), A ∈ F ∩ G} :
  ⋂₀F ⊆ ⋃₀ G := by
  intro x hAF_xA
  have ⟨A', ⟨hAF, hAG⟩⟩ := hFNotDisjG
  exact ⟨A', hAG, hAF_xA A' hAF⟩

/- **Example 3.3.5.** Suppose `B` is a set and `ℱ` is a family of sets.
Prove that if `⋃ ℱ ⊆ B` then `ℱ ⊆ 𝒫(B)`. -/
example {α : Type*} {B : Set α} {F : Set (Set α)} :
  ⋃₀F ⊆ B → F ⊆ 𝒫 B := by
  intro hxInterF_B A hAF
  have hA_B : A ⊆ B := by           -- A ⊆ B ≡ A ∈ 𝒫 B
    intro x hxA
    have hxInterF: x ∈ ⋃₀F := ⟨A, hAF, hxA⟩
    exact hxInterF_B hxInterF
  exact hA_B

/-! ## Exercises -/

/- **Exercise 3.3.12.** Suppose `ℱ` and `𝒢` are families of sets.
Prove that if `ℱ ⊆ 𝒢` then ` ⋃ℱ ⊆ ⋃ 𝒢`. -/
example {α : Type*} {F G : Set (Set α)} {hF_G : F ⊆ G} :
  ⋃₀F ⊆ ⋃₀G := by
  intro x ⟨A', hA'F, hxA'⟩
  have hA'G := hF_G hA'F
  exact ⟨A', hA'G, hxA'⟩

/- **Exercise 3.3.13.** Suppose `ℱ` and `𝒢` are nonempty families of sets.
Prove that if `ℱ ⊆ 𝒢` then `⋂ 𝒢 ⊆ ⋂ ℱ`. -/
example {α : Type*} {F G : Set (Set α)} {hF_G : F ⊆ G} :
  ⋂₀G ⊆ ⋂₀F := by
  intro x hAG_xA A hAF
  have hAG := hF_G hAF
  -- In hAG_xA : x ∈ ⋂₀G argument is explicit (A : Set α) A ∈ G → x ∈ A
  -- so put A or let lean infer it (_) since hAG: A ∈ G already has the info A : Set α
  exact hAG_xA _ hAG

end HTPI.Ch3.S3
