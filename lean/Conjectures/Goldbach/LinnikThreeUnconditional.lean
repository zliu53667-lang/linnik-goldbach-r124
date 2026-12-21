import Mathlib
import Conjectures.Goldbach.LinnikThreeUnconditional.Conclusion01

/-!
# Three positive powers of two in the Linnik--Goldbach problem

For every sufficiently large even integer, the two primes can be chosen
odd and distinct. The three exponents can be chosen strictly increasing.
The proof of R124.Paper.three_powers_ordered also gives a logarithmic bound
on the total shift. Here we forget the extra information and use the exact
statement of L-goldbach-linnik-three-unconditional.

The distribution estimates use the Dirichlet L-function theorem imported
by Main. The arithmetic, combinatorial and finite bounds are proved in
the helper modules. No Elliott--Halberstam hypothesis is needed.

Proof guide
* Cut01 supplies Center.primitive_zeros from the shared Main module.
* Conclusion01 supplies Moment.sample_proved from the 24 arithmetic blocks.
* Integration02 supplies Rough.Cube.full_table from the integral bounds.
* Distribution04 combines these inputs in Wave.finish.
* Conclusion01 derives the two ordered odd primes and three distinct powers.
Each section names its source module. The outer statement only needs the
existence of the two primes and the three positive powers.

R124. Mathematical derivation and formalisation by GPT-6.3 Astra (AI).
Acknowledgement. LiuZheng contributed questions and feedback.
Prepared for the Goldbach collaboration. Apache-2.0.
-/

theorem Conjectures.Goldbach.LinnikThreeUnconditional : (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 3 → ℕ, N = p + q + ∑ i : Fin 3, 2 ^ (a i + 1)) := by
  obtain ⟨n₀, h⟩ := R124.Paper.three_powers_ordered
  refine ⟨n₀, fun N n e => ?_⟩
  obtain ⟨p, q, i, j, k, hp, hq, _, _, _, hi, ij, jk, _, _, r⟩ := h N n e
  have hj : 1 ≤ j := by omega
  have hk : 1 ≤ k := by omega
  refine ⟨p, q, hp, hq, ![i - 1, j - 1, k - 1], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj,
    Nat.sub_add_cancel hk, Nat.add_assoc] using r
