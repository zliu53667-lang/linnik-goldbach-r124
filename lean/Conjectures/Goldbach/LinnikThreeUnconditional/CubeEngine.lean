import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int

-- R124Port.CubeCore
section
namespace R124.Paper.Rough.Cube
def precision : ℕ := 1152921504606846976

structure Segment where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  pre : ℤ
  bank : ℤ
deriving DecidableEq

def blank : Segment := ⟨0,0,0,0,0,0,0⟩
def signZ (k : Bool) : ℤ := if k then 1 else -1

def Segment.after (r : Segment) := r.pre + 24*r.a + 8*r.c
def Segment.budget (r : Segment) := r.bank + 24*r.e

def err0 (i : ℕ) (k : Bool) (p r : Segment) :=
  12*(2*(i:ℤ)+1)*r.a - signZ k*(24*(precision:ℤ)+p.pre+12*p.a-6*p.b+4*p.c-3*p.d)
def err1 (i : ℕ) (k : Bool) (p r : Segment) :=
  12*((2*(i:ℤ)+1)*r.b + r.a) - 12*signZ k*p.a
def err2 (i : ℕ) (k : Bool) (p r : Segment) :=
  12*((2*(i:ℤ)+1)*r.c + r.b) - 6*signZ k*p.b
def err3 (i : ℕ) (k : Bool) (p r : Segment) :=
  12*((2*(i:ℤ)+1)*r.d + r.c) - 4*signZ k*p.c
def err4 (k : Bool) (p r : Segment) := 12*r.d - 3*signZ k*p.d
def residue (i : ℕ) (k : Bool) (p r : Segment) :=
  |err0 i k p r| + |err1 i k p r| + |err2 i k p r| + |err3 i k p r| + |err4 k p r|

def patch (i : ℕ) (k : Bool) (z p : Segment) : Segment :=
  let h := 2*(i:ℤ)+1
  let g := signZ k
  let a := g*(24*(precision:ℤ)+p.pre+12*p.a-6*p.b+4*p.c-3*p.d) / (12*h)
  let b := (g*p.a-a)/h
  let c := (g*p.b-2*b)/(2*h)
  let d := (g*p.c-3*c)/(3*h)
  let r : Segment := ⟨a,b,c,d,0,z.after,z.budget⟩
  { r with e := max 0 ((p.budget+residue i k p r)/(24*(i:ℤ))+1) }

def extend (q : ℕ) (k : Bool) (i : ℕ) (xs : List Segment) :=
  if i < q then blank else patch i k (xs.getD 0 blank) (xs.getD (q-1) blank)

def history (q : ℕ) (k : Bool) : ℕ → List Segment
  | 0 => []
  | i+1 =>
    let xs := history q k i
    extend q k i xs :: xs

def trace (q : ℕ) (k : Bool) (M : ℕ) := (history q k (M+1)).reverse

end R124.Paper.Rough.Cube
end

-- R124Port.CubeColumns
section
namespace R124.Paper.Rough.Cube

inductive Ink | ix0 | ix1 | ix2 | ax0 | ax1 | ax2 | tot
deriving DecidableEq, Repr

abbrev Col := Ink → ℤ

def Segment.col (p : Segment) : Col
  | .ix0 => p.a
  | .ix1 => p.b
  | .ix2 => p.c
  | .ax0 => |p.a|
  | .ax1 => |p.b|
  | .ax2 => |p.c|
  | .tot => |p.a|+|p.b|+|p.c|+|p.d|+p.e

def flat : Col := Segment.col ⟨precision,0,0,0,0,0,0⟩

def Segment.atEnd (p : Segment) : Col :=
  Segment.col ⟨p.a-p.b+p.c-p.d,0,0,0,p.e,0,0⟩

inductive Face
  | pair
  | low3
  | high3
  | low4
  | high4
  | left
  | ab
  | ac
  | right
  deriving DecidableEq, Repr

def Face.size : Face → ℤ
  | .pair => 120
  | .low3 | .high3 => 60
  | _ => 20

def mono (p q r s : Col) (a : Ink) := p a*q a*r a*s a

def singles (p q r s : Col) (a b : Ink) :=
  (p b*q a + p a*q b)*(r a*s a) + (p a*q a)*(r b*s a + r a*s b)

def doubles (p q r s : Col) (a b : Ink) :=
  p b*q b*(r a*s a) + (p a*q a)*(r b*s b) +
    (p b*q a + p a*q b)*(r b*s a + r a*s b)

def used (p q r s : Col) := mono p q r s .ax0 + singles p q r s .ax0 .ax1 +
  singles p q r s .ax0 .ax2 + doubles p q r s .ax0 .ax1

def stock (p q r s : Col) := mono p q r s .tot
def debt (f : Face) (p q r s : Col) := f.size * (stock p q r s - used p q r s)

def quart (ε : ℤ) (p q r s : Col) :=
  20*mono p q r s .ix0 + ε*10*singles p q r s .ix0 .ix1 +
    8*singles p q r s .ix0 .ix2 + 4*doubles p q r s .ix0 .ix1

def central (x y : ℤ) (p q r s : Col) :=
  let X := 20*mono p q r s .ix0 + 6*singles p q r s .ix0 .ix2 - 2*doubles p q r s .ix0 .ix1
  let F := (p .ix1*s .ix0-p .ix0*s .ix1) * (q .ix0*r .ix0)
  let G := (p .ix0*s .ix0) * (q .ix1*r .ix0-q .ix0*r .ix1)
  let H := (p .ix2*s .ix0+p .ix0*s .ix2-p .ix1*s .ix1) * (q .ix0*r .ix0) -
    (p .ix0*s .ix0) * (q .ix2*r .ix0+q .ix0*r .ix2-q .ix1*r .ix1)
  X + 5*((x+y)*F+(x-y)*G) + 2*x*y*H

def center (f : Face) (p q r s : Col) :=
  let T := mono p q r s .ix0
  let U := singles p q r s .ix0 .ix1
  let V := singles p q r s .ix0 .ix2
  let W := doubles p q r s .ix0 .ix1
  match f with
  | .pair => 120*T+40*V-40*W
  | .low3 => 60*T-20*U+20*V
  | .high3 => 60*T+20*U+20*V
  | .low4 => quart (-1) p q r s
  | .high4 => quart 1 p q r s
  | .left => central (-1) (-1) p q r s
  | .ab => central 1 (-1) p q r s
  | .ac => central (-1) 1 p q r s
  | .right => central 1 1 p q r s

inductive Mode | main | error | bound
deriving DecidableEq, Repr

def value (m : Mode) (f : Face) (p q r s : Col) :=
  match m with
  | .main => center f p q r s
  | .error => debt f p q r s
  | .bound => f.size * stock p q r s

def stride : ℤ := 2^352

def mulC (v : ℤ) (f : Col) : Col := fun i => v*f i

def plusC (f g : Col) : Col := fun i => f i + g i

def shiftC (x : Col) := mulC stride x

end R124.Paper.Rough.Cube
end

-- R124Port.CubeEncode
section
namespace R124.Paper.Rough.Cube

def shade (i : Ink) (z : ℤ) : List Segment → ℤ
  | [] => 0
  | p::ps => p.col i + z*shade i z ps

def tint (i : Ink) (z : ℤ) : List Segment → List ℤ → ℤ
  | p::ps,g::gs => g*p.col i + z*tint i z ps gs
  | _,_ => 0

def wholeC (z : ℤ) (ps : List Segment) : Col := fun i => shade i z ps
def ribbon (z : ℤ) (ns : List Segment) (gs : List ℤ) : Col := fun i => tint i z ns gs

def noA (m : Mode) (z : ℤ) (G B D : Col) :=
  z*(value m .pair flat B G D +
     value m .pair flat G B D +
     value m .pair flat B B flat +
     value m .low3 flat B B D +
     z*value m .high3 flat B B D)

def hasA (m : Mode) (z : ℤ) (A G B C D : Col) :=
  z*(value m .pair A G G D +
     value m .low3 A B G D +
     value m .low3 A G B D +
     value m .low3 A B B flat +
     value m .low4 A B B D +
     z*(value m .high3 A C G D +
        value m .high3 A G C D +
        value m .high3 A C C flat +
        value m .left A B B D +
        value m .ab A C B D +
        value m .ac A B C D +
        value m .right A C C D +
        z*value m .high4 A C C D))

def spectrum (m : Mode) (z : ℤ) (ns : List Segment) (D : Col) :
    List Segment → List ℤ → ℤ
  | p::ps,g::gs =>
    let t := spectrum m z ns D ps gs
    if p == blank then z*t
    else hasA m z p.col (mulC g flat) (ribbon z ns (g::gs)) (ribbon z ns gs) D + z*t
  | _,_ => 0

def packed (m : Mode) (z : ℤ) (ps ns : List Segment) (gs : List ℤ) :=
  let D := wholeC z ps
  noA m z (mulC (gs.headD 0) flat) (ribbon z ns gs) D + spectrum m z ns D ps gs

def digit (z a : ℤ) (n : ℕ) := ((a+z^n/2) / z^n + z/2) % z - z/2

def estimate (M : ℕ) (m : Mode) (ps ns : List Segment) (gs : List ℤ) :=
  let z := packed m stride ps ns gs
  let t := mulC (gs.headD 0) flat
  digit stride z M + value m .pair flat t t (ps.getD M blank).atEnd

def costs (M : ℕ) (ps ns : List Segment) (gs : List ℤ) : ℤ × ℤ × ℤ :=
  (estimate M .main ps ns gs, estimate M .error ps ns gs, packed .bound 1 ps ns gs)

def computed (M q : ℕ) (gs : List ℤ) := costs M (trace q true M) (trace q false M) gs

end R124.Paper.Rough.Cube
end

-- R124Port.CubeFast
section
namespace R124.Paper.Rough.Cube

def legit (p : Segment) : Bool :=
  decide (p.a ≤ 0 ∧ 0 ≤ p.b ∧ p.c ≤ 0 ∧ 0 ≤ p.e)

def clear (g : ℤ) := decide (0 ≤ g)

def mass (t : Segment) := t.a.natAbs+t.b.natAbs+t.c.natAbs+t.d.natAbs+t.e.natAbs

def roll (z : ℕ) (ix : Segment → ℕ) (ns : List Segment) (gs : List ℤ) :=
  List.rec (motive := fun _ => List ℤ → ℕ) (fun _ => 0) (fun p _ r xs =>
    List.casesOn xs 0 fun g ys => g.natAbs*ix p + z*r ys) ns gs

def dye (z : ℕ) (ns : List Segment) (gs : List ℤ) : Col
  | .ix0 => -(roll z (fun p => p.a.natAbs) ns gs : ℤ)
  | .ix1 => roll z (fun p => p.b.natAbs) ns gs
  | .ix2 => -(roll z (fun p => p.c.natAbs) ns gs : ℤ)
  | .ax0 => roll z (fun p => p.a.natAbs) ns gs
  | .ax1 => roll z (fun p => p.b.natAbs) ns gs
  | .ax2 => roll z (fun p => p.c.natAbs) ns gs
  | .tot => roll z mass ns gs

structure Four where
  u : ℤ
  v : ℤ
  w : ℤ
  t : ℤ

def empty : Four := ⟨0,0,0,0⟩
def Four.add (p q : Four) : Four := ⟨p.u+q.u,p.v+q.v,p.w+q.w,p.t+q.t⟩
def Four.times (x : ℤ) (p : Four) : Four := ⟨x*p.u,x*p.v,x*p.w,x*p.t⟩
def Four.eval (m : Mode) (D : Col) (p : Four) :=
  match m with
  | .main => p.u*D .ix0+p.v*D .ix1+p.w*D .ix2+p.t
  | .error => p.t*D .tot-(p.u*D .ax0+p.v*D .ax1+p.w*D .ax2)
  | .bound => p.t*D .tot

def headM (A : Col) (W : ℤ) : Four :=
  ⟨(120*A .ix0+40*A .ix2)*(W*W),-40*A .ix1*(W*W),40*A .ix0*(W*W),0⟩

def middleM (A B C : Col) : Four :=
  let a := A .ix0
  let b := A .ix1
  let c := A .ix2
  let x := B .ix0
  let y := B .ix1
  let z := B .ix2
  let h := C .ix0
  let i := C .ix1
  let j := C .ix2
  let xx := x*x+h*h
  let xy := x*y+h*i
  let xz := x*z+h*j
  ⟨(20*a+8*c)*xx+10*b*(h*h-x*x)-4*b*xy+8*a*xz+
    2*((20*a+4*c)*(h*x)-2*b*(i*x+h*y)+8*a*(j*x+h*z)-4*a*(i*y)+10*a*(i*x-h*y)),
    10*a*(x*x-h*h)-4*b*xx-4*a*xy-4*a*(i*x+h*y),
    8*a*(xx+h*x),0⟩

def tripleM (o : ℤ) (A B : Col) (W : ℤ) : Four :=
  let a := A .ix0
  let b := A .ix1
  let c := A .ix2
  let x := B .ix0
  let y := B .ix1
  let z := B .ix2
  let k := 60*a + 20*(o*b+c)
  let l := 20*a
  let t := k*x + l*(o*y+z)
  let extra := precision * (k*(x*x) + 2*l*(o*(x*y)+(x*z)))
  ⟨2*W*t,2*W*(o*l*x),2*W*(l*x),extra⟩

def cutM (o : ℤ) (A B : Col) : Four :=
  let a := A .ix0
  let b := A .ix1
  let c := A .ix2
  let x := B .ix0
  let y := B .ix1
  let z := B .ix2
  ⟨(20*a+10*o*b+8*c)*(x*x)+(20*o*a+8*b)*(x*y)+16*a*(x*z)+4*a*(y*y),
   (10*o*a+4*b)*(x*x)+8*a*(x*y),8*a*(x*x),0⟩

def mainRow (z : ℤ) (A B C : Col) (W : ℤ) :=
  Four.times z ((((headM A W).add (tripleM (-1) A B W)).add (cutM (-1) A B)).add
    (Four.times z (((tripleM 1 A C W).add (middleM A B C)).add
      (Four.times z (cutM 1 A C)))))

def debtRow (z : ℤ) (A B C : Col) (W : ℤ) : Four :=
  let a := A .ax0
  let b := A .ax1
  let c := A .ax2
  let x := B .ax0
  let y := B .ax1
  let r := B .ax2
  let h := C .ax0
  let i := C .ax1
  let j := C .ax2
  let s := B .tot
  let t := C .tot
  let v := 120*W
  let p := v*(W+x+z*h)+20*(x*x+z*((x+h)*(x+h)+z*(h*h)))
  let q := v*(y+z*i)+40*(x*y+z*((x+h)*(y+i)+z*(h*i)))
  let m := v*(r+z*j)+40*(x*r+z*((x+h)*(r+j)+z*(h*j)))+
                        20*(y*y+z*((y+i)*(y+i)+z*(i*i)))
  let P := z*p
  ⟨(a+b+c)*P+(a+b)*(z*q)+a*(z*m), (a+b)*P+a*(z*q), a*P,
   z*A .tot*(v*(W+s+z*t)+20*(s*s+z*((s+t)*(s+t)+z*(t*t))))⟩

def supplementE (z : ℤ) (A B C : Col) :=
  let a := A .ax0
  let b := A .ax1
  let c := A .ax2
  let x := B .ax0
  let y := B .ax1
  let r := B .ax2
  let h := C .ax0
  let i := C .ax1
  let j := C .ax2
  let s := B .tot
  let t := C .tot
  z*60*precision * (A .tot*(s*s+z*(t*t)) -
    ((a+b+c)*(x*x+z*(h*h))+(a+b)*2*(x*y+z*(h*i))+
       a*(2*(x*r+z*(h*j))+(y*y+z*(i*i)))))

def massRow (z : ℤ) (A B C : Col) (W : ℤ) : Four :=
  let s := B .tot
  let t := C .tot
  ⟨0,0,0,z*A .tot*(120*W*(W+s+z*t)+20*(s*s+z*((s+t)*(s+t)+z*(t*t))))⟩

def supplementB (z : ℤ) (A B C : Col) :=
  z*60*precision*A .tot*(B .tot*B .tot+z*(C .tot*C .tot))

abbrev InkSum := Four × ℤ

def inkTerm (m : Mode) (z : ℤ) (A B C : Col) (W : ℤ) : InkSum :=
  match m with
  | .main => (mainRow z A B C W,0)
  | .error => (debtRow z A B C W,supplementE z A B C)
  | .bound => (massRow z A B C W,supplementB z A B C)

def merge (z : ℤ) (p q : InkSum) : InkSum :=
  (p.1.add (Four.times z q.1),p.2+z*q.2)

def close (m : Mode) (D : Col) (p : InkSum) := p.1.eval m D+p.2

def spool (m : Mode) (z : ℕ) (ns ps : List Segment) (gs : List ℤ) :=
  List.rec (motive := fun _ => List ℤ → InkSum) (fun _ => (empty,0))
   (fun p _ r xs => List.casesOn xs (empty,0) fun g ys =>
    let k := if p == blank then (empty,0)
       else inkTerm m z p.col (dye z ns (g::ys)) (dye z ns ys) (g*precision)
    merge z k (r ys)) ps gs

def squeeze (m : Mode) (z : ℕ) (ps ns : List Segment) (gs : List ℤ) :=
  let D := wholeC z ps
  noA m z (mulC (gs.headD 0) flat) (dye z ns gs) D +
    close m D (spool m z ns ps gs)

def measure (M : ℕ) (m : Mode) (ps ns : List Segment) (gs : List ℤ) :=
  let z := squeeze m stride.toNat ps ns gs
  let t := mulC (gs.headD 0) flat
  digit stride z M + value m .pair flat t t (ps.getD M blank).atEnd

def examine (M q : ℕ) (gs : List ℤ) (m : Mode) :=
  let ps := trace q true M
  let ns := trace q false M
  match m with
  | .main => measure M .main ps ns gs
  | .error => measure M .error ps ns gs
  | .bound => squeeze .bound 1 ps ns gs

def acceptable (M q : ℕ) (gs : List ℤ) := (trace q false M).all legit && gs.all clear

end R124.Paper.Rough.Cube
end

-- R124Port.CubeTicket
section
namespace R124.Paper.Rough.Cube

def normalizer : ℤ := 120 * (10:ℤ)^14 * (precision:ℤ)^4

def passes (M : ℕ) (lo hi a e b : ℤ) : Bool :=
  decide (8*b < stride ∧ lo * normalizer ≤ M*(a-e)*(2:ℤ)^58 ∧
    M*(a+e)*(2:ℤ)^58 ≤ hi * normalizer)

def Ticket (M q : ℕ) (gs : List ℤ) (lo hi : ℤ) : Prop :=
  acceptable M q gs = true ∧ ∃ a e b : ℤ, examine M q gs .main = a ∧
  examine M q gs .error = e ∧ examine M q gs .bound = b ∧ passes M lo hi a e b = true

end R124.Paper.Rough.Cube
end
