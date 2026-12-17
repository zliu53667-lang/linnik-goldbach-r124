from pathlib import Path
from sys import argv
base = Path(__file__).resolve().parent
out = base.parent / 'R124' / 'Rates.lean'
lines = (base/'check.txt').read_text().splitlines()[8:-1]
def entry(line):
    i,s,T,b,J,M,H,q,*rest = line.split()
    return '  ⟨' + ', '.join([T,b,J,M,H,'0' if q=='-' else q]) + '⟩'
src="""-- Exact integer data from the certificate ledger.
import Std
namespace R124
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
structure Rate where
  T : Nat
  b : Nat
  J : Nat
  M : Nat
  H : Nat
  q : Nat

def rates : List Rate := [
""" + ',\n'.join(map(entry,lines)) + """]
def admissible (r : Rate) : Bool :=
  decide (0 < r.b ∧ r.b < r.T ∧ r.T ≤ r.J ∧ 8000000 < r.J ∧ r.T < 34000000)
def ordinary (r : Rate) : Bool :=
  decide (0 < r.q ∧ 3*r.M < 50*r.q ∧ 3*r.q < r.M ∧
          r.M < 2*r.H ∧ r.H < r.M ∧
          100000000*r.q < r.T*r.M ∧
          2*r.H*100000000 < (100000000+r.J)*r.M)
def cutoff (r : Rate) : Bool := decide (100000000 < 3*r.T)

/-- Strict inequalities in the exceptional-set reduction, on the recorded data. -/
theorem rateMargins :
    rates.length = 150 ∧ rates.all admissible = true ∧
    (rates.take 149).all ordinary = true ∧ (rates.drop 149).all cutoff = true := by
  decide +kernel
end R124
"""
if '--check' in argv:
    assert out.read_text()==src
else:
    out.write_text(src)
