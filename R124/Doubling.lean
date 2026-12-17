import Std
/-!
Finite integer analogue of the two inverse branches used for the doubling
map. The grid is half-open. This module does not certify trigonometric
enclosures or identify the continuous integral with a finite computation.
-/
namespace R124.Doubling

/-- On an even grid of 2*H cells, both halves of a source cell map into
the two consecutive target cells starting at twice its index modulo 2*H. -/
theorem branches (H i j : Nat) (hi : i < 2*H) (hj : j < 2*H) :
    (j = 2*(i % H) ∨ j = 2*(i % H)+1) ↔
    (i = j/2 ∨ i = j/2+H) := by
  by_cases small : i < H
  · rw [Nat.mod_eq_of_lt small]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : H ≤ i), Nat.mod_eq_of_lt (by omega : i-H < H)]
    omega

/-- Weights w have a common denominator, suppressed at every step. -/
def transfer (H : Nat) (w f : Nat → Nat) (j : Nat) : Nat :=
  w (j/2) * f (j/2) + w (j/2+H) * f (j/2+H)

def iterate (H : Nat) (w : Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 1
  | m+1 => transfer H w (iterate H w m)

/-- A single upper comparison vector controls all iteration lengths.
If the denominator of w is D the corresponding upper rate is K / D. -/
theorem iterateBound (H K a : Nat) (w v : Nat → Nat)
    (lower : ∀ i < 2*H, a ≤ v i)
    (upper : ∀ j < 2*H, transfer H w v j ≤ K * v j)
    (m j : Nat) (hj : j < 2*H) :
    a * iterate H w m j ≤ K^m * v j := by
  induction m generalizing j with
  | zero => simpa [iterate] using lower j hj
  | succ m ih =>
    have step (i : Nat) (h : i < 2*H) :
        a * (w i * iterate H w m i) ≤ K^m * (w i * v i) := by
      rw [Nat.mul_left_comm a, Nat.mul_left_comm (K^m)]
      exact Nat.mul_le_mul_left _ (ih i h)
    have l := step (j/2) (by omega)
    have r := step (j/2+H) (by omega)
    have both := Nat.add_le_add l r
    rw [← Nat.mul_add, ← Nat.mul_add] at both
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans both (Nat.mul_le_mul_left _ (upper j hj))

/-- The half-grid used by the direction certificate has 4096 cells. -/
theorem grid (i j : Nat) (hi : i < 8192) (hj : j < 8192) :
    (j = 2*(i % 4096) ∨ j = 2*(i % 4096)+1) ↔
    (i = j/2 ∨ i = j/2 + 4096) := branches 4096 i j hi hj

#print axioms R124.Doubling.iterateBound
#print axioms R124.Doubling.grid
end R124.Doubling
