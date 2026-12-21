import Conjectures.Goldbach.LinnikThreeUnconditional.Basis
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.Defs

-- R124Analysis.ModelChecks
section
namespace R124.Paper.Model

structure Knot where
  q : ℕ
  f : ℕ
  stop : ℕ
  low : ℤ
  high : ℤ

structure Input where
  pos : ℕ
  M : ℕ
  H : ℕ
  g : List ℤ
  nodes : List Knot

def firstG (r : Input) : ℤ := r.g.headD 0
def firstQ (r : Input) : ℕ := (r.nodes.head?.map Knot.q).getD 0
def totalF (r : Input) := (r.nodes.map Knot.f).sum

def valid (r : Input) : Bool :=
  decide (300 ≤ r.M ∧ r.M ≤ 650 ∧ r.M < 2*r.H ∧ r.H ≤ 360 ∧
    r.g.length = r.H ∧ 0 < r.nodes.length ∧ 0 < totalF r) &&
  r.g.all (fun c => decide (-10000000 ≤ c ∧ c ≤ 10000000)) &&
  r.nodes.all (fun k => decide (0 < k.f ∧ 3*r.M < 50*k.q ∧ 3*k.q < r.M ∧
    3*10^13 < k.stop ∧ k.stop < 11*10^13 ∧ k.low ≤ k.high))

def base (r : Input) : ℚ := 1 - 2 * (firstG r : ℚ) / 10000000
def lower (r : Input) (k : Knot) : ℚ := base r + (k.low:ℚ) / 2^58
def upper (r : Input) (k : Knot) : ℚ := base r + (k.high:ℚ) / 2^58
def increment (r : Input) (k : Knot) : ℚ :=
  (k.f:ℚ) / totalF r / ((k.stop:ℚ)/10^13 * (100934/100000))

def diagCoeff : ℚ := (69315/100000)/2*(132/100)

def steps (r : Input) : List Knot → ℚ → ℚ → List (Knot × ℚ)
  | [], _, _ => []
  | k::ks, acc, prev =>
    let next := acc + increment r k
    (k, 1/next-prev)::steps r ks next (1/next)

def terms (r : Input) := steps r r.nodes 0 (-diagCoeff)

def maxTerm (r : Input) (t : Knot × ℚ) : ℚ :=
  t.2 * (if 0 ≤ t.2 then upper r t.1 else lower r t.1)

def cost (r : Input) : ℚ := ((terms r).map (maxTerm r)).sum

def checkBands : ℕ → List Input → List (ℕ × ℕ) → Bool
  | a, [], [] => decide (a = 11320)
  | a, r::rs, (w,h)::bs =>
    decide (r.pos = a ∧ cost r ≤ (h:ℚ) / 10^10) && checkBands (a+w) rs bs
  | _, _, _ => false
end R124.Paper.Model
end
