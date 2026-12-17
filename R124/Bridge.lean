import R124.Extraction

/-! A scaled, finite bridge from the signed budget to many shifts.
The argument is homogeneous in the number of samples and their precision.
The real asymptotic estimates giving these rational inputs remain external.
-/
namespace R124

def unit : Nat := 200000000000000

inductive LayerCaps (z : Nat) : List (Nat × Nat) → List Nat → Prop where
  | nil : LayerCaps z [] []
  | step {w h x : Nat} {rs xs} :
      x ≤ (w*h)*z → LayerCaps z rs xs → LayerCaps z ((w,h)::rs) (x::xs)

theorem sumCaps {z rs xs} (h : LayerCaps z rs xs) : xs.sum ≤ area rs * z := by
  induction h with
  | nil => simp [area]
  | step hx _ ih =>
    rw [area,Nat.add_mul,List.sum_cons]
    exact Nat.add_le_add hx ih

/-- z = precision * sample count. Quantities in a total sum have denominator
unit * precision. loss covers all deletions, analytic remainders and rounding,
in V3 units. The ledger gives the main and error comparison no asymptotic content. -/
theorem meanOfBudget {z m v₂ v₃ loss retained : Nat} {errors : List Nat}
    (main : 49*unit*z ≤ 49*m + (51*934*2000000000)*z)
    (caps : LayerCaps z bands errors)
    (signed : 49*m + v₂ ≤ 50*v₃ + 49*errors.sum)
    (small : loss ≤ 12000000000*z)
    (keep : v₃ ≤ retained + loss) :
    53*(unit*z) ≤ 10000*retained := by
  have e := sumCaps caps
  rw [ledger.2.2.2] at e
  unfold unit at *
  omega

/-- Explicit input interface. Neither existence of such a record nor a formula
for L in terms of N is asserted. The numerator A and denominator B are positive. -/
structure Budget (N L A B : Nat) where
  precision : Nat
  positive : 0 < precision
  numPos : 0 < A
  denPos : 0 < B
  xs : List Sample
  total : xs.length = L^3
  m : Nat
  v₂ : Nat
  v₃ : Nat
  loss : Nat
  errors : List Nat
  main : 49*unit*(precision*xs.length) ≤ 49*m + (51*934*2000000000)*(precision*xs.length)
  caps : LayerCaps (precision*xs.length) bands errors
  signed : 49*m + v₂ ≤ 50*v₃ + 49*errors.sum
  small : loss ≤ 12000000000*(precision*xs.length)
  keep : v₃ ≤ first xs + loss
  moment : second xs ≤ 800000000*((unit*precision)*(unit*precision)*xs.length)
  sound : ∀ x ∈ xs, Supports N L A B (unit*precision) x
  capacity : ∀ h, (hits (unit*precision) xs).count h ≤ 6

/-- From all finite inputs to both quantitative lower bounds. -/
theorem quantitative {N L A B : Nat} (b : Budget N L A B) :
    ∃ hs : List Nat, hs.Nodup ∧ 2*L^3 ≤ 10^15*hs.length ∧
      ∀ h ∈ hs, Rich N L A B h := by
  have hh := meanOfBudget b.main b.caps b.signed b.small b.keep
  rw [← Nat.mul_assoc unit b.precision b.xs.length] at hh
  exact manyShifts b.xs (Nat.mul_pos (by decide : 0 < unit) b.positive)
    b.numPos b.total hh b.moment b.sound b.capacity

theorem representation {N L A B : Nat} (b : Budget N L A B) (hL : 0 < L) :
    Represents N L := by
  obtain ⟨hs,_,n,good⟩ := quantitative b
  have pos : 0 < L^3 := Nat.pow_pos hL
  obtain ⟨h,ok⟩ := List.exists_mem_of_length_pos (by omega : 0 < hs.length)
  exact representsOfRich (good h ok)

/-- The universal target, included only as a definition for clarity.
    The version with L(N) prescribed by the paper is stronger. -/
def ThreePowersTarget : Prop :=
  ∃ N₀ : Nat, ∀ N ≥ N₀, N % 2 = 0 → ∃ L : Nat, Represents N L

/-- The remaining input is quantified over every sufficiently large even N. -/
theorem targetOfBudgets
    (hb : ∃ N₀ : Nat, ∀ N ≥ N₀, N % 2 = 0 →
        ∃ L A B : Nat, 0 < L ∧ Nonempty (Budget N L A B)) :
    ThreePowersTarget := by
  obtain ⟨N₀,provide⟩ := hb
  refine ⟨N₀, ?_⟩
  intro N ge even
  obtain ⟨L,A,B,hL,⟨b⟩⟩ := provide N ge even
  exact ⟨L,representation b hL⟩

#print axioms R124.meanOfBudget
#print axioms R124.quantitative
#print axioms R124.representation
#print axioms R124.targetOfBudgets
end R124
