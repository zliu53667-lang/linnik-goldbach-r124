import R124.Finite

/-!
Integer form of the final moment argument.  A sample is (shift, numerator);
all numerators have a common, arbitrary positive denominator d. The bounds
on the moments are inputs. No analytic theorem is imported or postulated.
-/
namespace R124

abbrev Sample := Nat × Nat
def first (xs : List Sample) := (xs.map Prod.snd).sum
def second (xs : List Sample) := (xs.map (fun x => x.2 * x.2)).sum
def tall (d : Nat) (x : Sample) : Bool := decide (d < 500*x.2)
def hits (d : Nat) (xs : List Sample) := ((xs.filter (tall d)).map Prod.fst)

private theorem twiceProd (x y : Nat) : x*y + x*y ≤ x*x + y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm a x]
    omega
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm a y]
    omega

private theorem stepBig (y d : Nat) :
    400000000000*(d*y) ≤ y*y + 40000000000000000000000*(d*d) := by
  have h := twiceProd (200000000000*d) y
  rw [Nat.mul_assoc 200000000000 d y,
      Nat.mul_mul_mul_comm 200000000000 d 200000000000 d] at h
  omega

private theorem linearBound (xs : List Sample) (d : Nat) :
    400000000000*(d*first xs) ≤ second xs +
      800000000*(d*d*xs.length) + 40000000000000000000000*(d*d*(hits d xs).length) := by
  induction xs with
  | nil => simp [first,second,hits]
  | cons x xs ih =>
    have f : first (x::xs) = x.2 + first xs := by simp [first]
    have g : second (x::xs) = x.2*x.2 + second xs := by simp [second]
    rw [f,g,List.length_cons,Nat.mul_add d, Nat.mul_succ (d*d)]
    by_cases t : d < 500*x.2
    · have hh : hits d (x::xs) = x.1 :: hits d xs := by simp [hits,tall,t]
      rw [hh,List.length_cons,Nat.mul_succ (d*d)]
      have := stepBig x.2 d
      omega
    · have hh : hits d (x::xs) = hits d xs := by simp [hits,tall,t]
      rw [hh]
      have small := Nat.mul_le_mul_left d (Nat.le_of_not_gt t)
      rw [Nat.mul_left_comm d 500] at small
      omega

/-- A mean at least 0.0053 and second moment at most 800000000
    force a fraction at least 13/10^15 of the samples above 0.002.
    The second moment cap has slack above 10 * (2500 * 3.414)^2. -/
theorem manyHits (xs : List Sample) (d : Nat) (hd : 0 < d)
    (mean : 53*(d*xs.length) ≤ 10000*first xs)
    (moment : second xs ≤ 800000000*(d*d*xs.length)) :
    13*xs.length ≤ 10^15*(hits d xs).length := by
  have u := linearBound xs d
  have lo := Nat.mul_le_mul_left d mean
  rw [Nat.mul_left_comm d 53, Nat.mul_left_comm d 10000, ← Nat.mul_assoc d d] at lo
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hd)
  rw [Nat.mul_left_comm (d*d) 13, Nat.mul_left_comm (d*d) (10^15)]
  omega

#print axioms R124.manyHits
end R124
