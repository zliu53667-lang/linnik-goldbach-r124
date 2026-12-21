import Conjectures.Goldbach.LinnikThreeUnconditional

example : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 3 → ℕ, N = p + q + ∑ i : Fin 3, 2 ^ (a i + 1) :=
  Conjectures.Goldbach.LinnikThreeUnconditional

#check Conjectures.Goldbach.LinnikThreeUnconditional
#print axioms Conjectures.Goldbach.LinnikThreeUnconditional
#print axioms R124.Paper.three_powers_ordered
#print axioms R124.Paper.three_powers
