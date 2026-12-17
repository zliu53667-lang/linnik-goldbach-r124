import R124.Rates
import R124.Distinct
import R124.Bands

/-! Finite consequences of the paper. No analytic error estimate is postulated as an axiom.
The unit is 1 / (20000 * 10^10). Inputs are rational bounds cleared to integers. -/
namespace R124
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def area : List (Nat × Nat) → Nat
  | [] => 0
  | (width, height) :: rest => width * height + area rest

def widthSum : List (Nat × Nat) → Nat
  | [] => 0
  | (width, _) :: rest => width + widthSum rest

def ordered : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | top, (width, height) :: rest =>
    decide (0 < width ∧ height ≤ top) && ordered height rest

theorem ledger :
    bands.length = 150 ∧ widthSum bands = 11320 ∧
    ordered 26652908348 bands = true ∧ area bands = 196960748238200 := by
  decide +kernel

/-- A componentwise upper bound on any list of layer contributions. -/
inductive Dominates : List (Nat × Nat) → List Nat → Prop where
  | nil : Dominates [] []
  | step {w h x : Nat} {rs xs} :
      x ≤ w*h → Dominates rs xs → Dominates ((w,h)::rs) (x::xs)

theorem aggregate {rs xs} (h : Dominates rs xs) : xs.sum ≤ area rs := by
  induction h with
  | nil => exact Nat.le_refl _
  | step hx _ ih => exact Nat.add_le_add hx ih

/-- 1 - 51/49 * 934/100000 minus the ledger exceeds 5475/10^6. -/
theorem margin :
    49 * (area bands + 1095000000000) + 51 * 934 * 2000000000 <
    49 * 200000000000000 := by
  rw [ledger.2.2.2]
  decide

/-- M is a lower main term and V₂,V₃ are nonnegative.
    49 I = 50 V₃ - V₂, I + error ≥ M, written without subtraction.
    This is the limit budget. The asymptotic reduction must be established separately. -/
theorem signedBound (m v₂ v₃ : Nat) (xs : List Nat)
    (main : 49*m + 51*934*2000000000 ≥ 49*200000000000000)
    (layers : Dominates bands xs)
    (signed : 49*m + v₂ ≤ 50*v₃ + 49*xs.sum) :
    1072000000000 < v₃ := by
  have h := aggregate layers
  have hm := margin
  omega

/-- Natural-number primality, with no imported number-theory library. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

structure Row where
  p : Nat
  q : Nat
  i : Nat
  j : Nat
  k : Nat

def Valid (N L : Nat) (r : Row) : Prop :=
  IsPrime r.p ∧ IsPrime r.q ∧ r.p ≠ r.q ∧
  1 ≤ r.i ∧ r.i < r.j ∧ r.j < r.k ∧ r.k ≤ L ∧
  N = r.p + r.q + 2 ^ r.i + 2 ^ r.j + 2 ^ r.k

def Represents (N L : Nat) : Prop := ∃ r : Row, Valid N L r

def mass (weight : Row → Nat) (rows : List Row) : Nat := (rows.map weight).sum

theorem extract (N L : Nat) (weight : Row → Nat) (rows : List Row)
    (sound : ∀ r ∈ rows, 0 < weight r → Valid N L r)
    (pos : 0 < mass weight rows) : Represents N L := by
  induction rows with
  | nil => simp [mass] at pos
  | cons r rs ih =>
    by_cases h : 0 < weight r
    · exact ⟨r, sound r (by simp) h⟩
    · have hz : weight r = 0 := by omega
      apply ih (fun x hx => sound x (List.mem_cons_of_mem _ hx))
      simpa [mass, hz] using pos

/-- Only a finite implication. Loss includes all asymptotic and deletion costs.
    No statement that the hypotheses hold for every large N is imported here. -/
theorem finiteReduction (N L m v₂ v₃ loss : Nat) (xs : List Nat)
    (weight : Row → Nat) (rows : List Row)
    (main : 49*m + 51*934*2000000000 ≥ 49*200000000000000)
    (layers : Dominates bands xs)
    (signed : 49*m + v₂ ≤ 50*v₃ + 49*xs.sum)
    (small : loss ≤ 12000000000)
    (retain : v₃ ≤ mass weight rows + loss)
    (sound : ∀ r ∈ rows, 0 < weight r → Valid N L r) :
    1060000000000 < mass weight rows ∧ Represents N L := by
  have h := signedBound m v₂ v₃ xs main layers signed
  exact ⟨by omega, extract N L weight rows sound (by omega)⟩

#print axioms R124.ledger
#print axioms R124.finiteReduction
end R124

namespace R124
/-- Conversion of the assumed moment bounds to the conservative constants in the draft.
The first inequality clears (0.0033)^2 / (6 * 10 * (2500 * 3.414)^2) > 2/10^15.
The second gives 2 * 0.002 / 2500 = 16/10^7. -/
theorem extractionConstants :
    33^2 * 10^15 * 1000^2 > 2 * 10000^2 * 6 * 10 * (2500 * 3414)^2 ∧
    2 * 2 * 10^7 = 16 * 1000 * 2500 := by
  decide
#print axioms R124.rateMargins
#print axioms R124.shiftInjective
#print axioms R124.extractionConstants
end R124
