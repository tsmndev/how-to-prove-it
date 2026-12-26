import Mathlib.Tactic

/-! # 3.2 Proofs Involving Negations and Conditionals -/

namespace HTPI.Ch3.S2

/-! ## Examples -/

/- **Example 3.2.1.** Suppose `A ∩ C ⊆ B` and `a ∈ C`.
Prove that `a ∉ A \ B`. -/
example {α : Type*} {A B C : Set α} {hAInterB_C : A ∩ C ⊆ B} {a : α} :
  a ∈ C → a ∉ A \ B := by
  intro haC
  have haA_B : a ∈ A → a ∈ B := fun haA => hAInterB_C ⟨haA, haC⟩
  exact not_and_not_right.mpr haA_B                 -- transforms  a ∈ A → a ∈ B to a ∉ A \ B


/- **Example 3.2.3.** Suppose `A`, `B`, and `C` are sets, `A \ B ⊆ C`, and `x` is anything at all.
Prove that if `x ∈ A \ C` then `x ∈ B`. -/
example {α : Type*} {A B C : Set α} {hADiffB_C : A \ B ⊆ C} {a : α} :
  a ∈ A \ C → a ∈ B := by
  intro ⟨haA, haNotC⟩
  have haA_B : a ∈ A → a ∈ B := not_and_not_right.mp  -- transforms a ∉ A \ B to a ∈ A → a ∈ B
    ((Set.notMem_subset hADiffB_C)                   -- used to reverse the subset direction
      haNotC)
  exact haA_B haA


/- **Example 3.2.5.** Suppose that `A ⊆ B`, `a ∈ A`, and `a ∉ B \ C`.
Prove that `a ∈ C`. -/
example {α : Type*} {A B C : Set α} {hA_B : A ⊆ B} {a : α} {haA : a ∈ A} :
  a ∉ B \ C → a ∈ C := by
  intro (haNotBDiffC : a ∉ B \ C)
  have haB_C := not_and_not_right.mp haNotBDiffC
  exact haB_C (hA_B haA)

/-! ## Exercises -/

/- **Exercise 3.2.1.** This problem could be solved by using truth tables, but don't do it that way.
Instead, use the methods for writing proofs discussed so far in this chapter.
(See Example 3.2.4.) -/

/- **Exercise 3.2.1(a).** Suppose `P → Q` and `Q → R` are both true.
Prove that `P → R` is true. -/
example {P Q R : Prop} {hP_Q : P → Q} {hQ_R : Q → R} : P → R
  := fun hP => hQ_R (hP_Q hP)

/- **Exercise 3.2.1(b).** Suppose `¬R → (P → ¬Q)` is true.
Prove that `P → (Q → R)` is true. -/
example {P Q R : Prop} {hNotR_P_NotQ : ¬R → (P → ¬Q)} : P → (Q → R) := by
  intro hP hQ
  by_contra hNotR
  exact hNotR_P_NotQ hNotR hP hQ

/- **Exercise 3.2.2(a).** Suppose `P → Q` and `R → ¬Q` are both true.
Prove that `P → ¬R` is true. -/
example {P Q R : Prop} {hP_Q : P → Q} {hR_NotQ : R → ¬Q} : P → ¬R := by
  intro hP
  have hQ_NotR : Q → ¬R := fun hQ => (
    (mt hR_NotQ)                                -- Modus tonens (mt) gives us a ¬¬Q → R
    (not_not.mpr hQ))                           -- To use modus tonents we use ¬¬Q ↔ Q (not_not)
  exact hQ_NotR (hP_Q hP)

-- Evolving to functional
example {P Q R : Prop} {hP_Q : P → Q} {hR_NotQ : R → ¬Q} : P → ¬R := by
  intro hP
  have hQ_NotR : Q → ¬R := fun hQ =>
    fun hR => hR_NotQ hR hQ                     -- Here we are trying to get R → False ≡ ¬R
  exact hQ_NotR (hP_Q hP)

-- Lets do it all functional since we have used functions already
example {P Q R : Prop} {hP_Q : P → Q} {hR_NotQ : R → ¬Q} : P → ¬R :=
  fun hP =>
    fun hR => (hR_NotQ hR) (hP_Q hP)

/- **Exercise 3.2.2(b).** Suppose that `P` is true.
Prove that `Q → ¬(Q → ¬P)` is true. -/
example {P Q : Prop} {hP : P} : Q → ¬(Q → ¬P) :=
  fun hQ =>                                     -- We need ¬(Q → ¬P) which is (Q → ¬P) → False
    fun hQ_NotP => hQ_NotP hQ hP                -- (Q → ¬P) → False

/- **Exercise 3.2.3.** Suppose `A ⊆ C`, and `B` and `C` are disjoint.
Prove that if `x ∈ A` then `x ∉ B`. -/
example {α : Type*} {A B C : Set α} {hA_C : A ⊆ C} {hBDisjC : Disjoint B C} {x : α} :
  x ∈ A → x ∉ B := by
  intro hxA
  have hxC := hA_C hxA
  exact hBDisjC.notMem_of_mem_right hxC         -- We want to get x ∉ B so we use mem_right (x ∈ C)

/- **Exercise 3.2.4.** Suppose that `A \ B` is disjoint from `C` and `x ∈ A`.
Prove that if `x ∈ C` then `x ∈ B`. -/
example {α : Type*} {A B C : Set α} {hADiffBDisjC : Disjoint (A \ B) C} {x : α} {hxA : x ∈ A} :
  x ∈ C → x ∈ B := by
  intro hxC
  have hxNotADiffB := hADiffBDisjC.notMem_of_mem_right hxC
  have hxA_B := not_and_not_right.mp hxNotADiffB
  exact hxA_B hxA


/- **Exercise 3.2.5.** Prove that it cannot be the case that `x ∈ A \ B` and `x ∈ B \ C`. -/
example {α : Type*} {A B C : Set α} {x : α} :
  ¬((x ∈ A \ B) ∧  (x ∈ B \ C)) :=
  fun ⟨hxANotB, hxBNotC⟩ => hxANotB.2 hxBNotC.1

-- Or more decomposition
example {α : Type*} {A B C : Set α} {x : α} :
  ¬((x ∈ A \ B) ∧  (x ∈ B \ C)) :=
  fun ⟨⟨_, hxNotB⟩, ⟨hxB, _⟩⟩ => hxNotB hxB

-- Or no decomposition
example {α : Type*} {A B C : Set α} {x : α} :
  ¬((x ∈ A \ B) ∧  (x ∈ B \ C)) :=
  fun h => h.1.2 h.2.1

end HTPI.Ch3.S2
