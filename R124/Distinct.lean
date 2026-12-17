import Std

namespace R124

private theorem powStep {a b : Nat} (h : a < b) : 2 * 2^a ≤ 2^b := by
  rw [Nat.mul_comm, ← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

private theorem powPositive (i : Nat) : 0 < 2^i :=
  Nat.pow_pos (by decide)

private theorem twoBelow {i j : Nat} (h : i < j) :
    2^i + 2^j < 2 * 2^j := by
  have := powStep h
  have := powPositive i
  omega

/-- A sorted triple of distinct exponents is uniquely recovered from its shift. -/
theorem shiftInjective {i j k a b c : Nat}
    (ij : i < j) (jk : j < k) (ab : a < b) (bc : b < c)
    (same : 2^i + 2^j + 2^k = 2^a + 2^b + 2^c) :
    i = a ∧ j = b ∧ k = c := by
  have x := Nat.lt_of_lt_of_le (twoBelow ij) (powStep jk)
  have y := Nat.lt_of_lt_of_le (twoBelow ab) (powStep bc)
  have kc : k = c := by
    rcases Nat.lt_trichotomy k c with h | h | h
    · have bad : 2^i + 2^j + 2^k < 2^c := Nat.lt_of_lt_of_le
        (by omega : 2^i + 2^j + 2^k < 2 * 2^k) (powStep h)
      rw [same] at bad
      exact False.elim (Nat.not_le_of_lt bad (Nat.le_add_left _ _))
    · exact h
    · have bad : 2^a + 2^b + 2^c < 2^k := Nat.lt_of_lt_of_le
        (by omega : 2^a + 2^b + 2^c < 2 * 2^c) (powStep h)
      rw [← same] at bad
      exact False.elim (Nat.not_le_of_lt bad (Nat.le_add_left _ _))
  subst c
  have pairs := Nat.add_right_cancel same
  have jb : j = b := by
    rcases Nat.lt_trichotomy j b with h | h | h
    · have bad := Nat.lt_of_lt_of_le (twoBelow ij) (powStep h)
      rw [pairs] at bad
      exact False.elim (Nat.not_le_of_lt bad (Nat.le_add_left _ _))
    · exact h
    · have bad := Nat.lt_of_lt_of_le (twoBelow ab) (powStep h)
      rw [← pairs] at bad
      exact False.elim (Nat.not_le_of_lt bad (Nat.le_add_left _ _))
  subst b
  have eq := Nat.add_right_cancel pairs
  have pi := powPositive i
  have pa := powPositive a
  refine ⟨?_, rfl, rfl⟩
  rcases Nat.lt_trichotomy i a with h | h | h
  · have hh := powStep h
    omega
  · exact h
  · have hh := powStep h
    omega
end R124
