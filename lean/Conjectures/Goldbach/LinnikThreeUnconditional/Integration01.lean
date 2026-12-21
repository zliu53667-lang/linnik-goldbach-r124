import Conjectures.Goldbach.LinnikThreeUnconditional.CubeEngine
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves11
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- R124Port.CubeScale
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def shapeOf (T : Param) (k : Bool) (x : ℝ) := curve T k (x / T.M) / T.M
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def cumOf (T : Param) (k : Bool) (x : ℝ) := start T k (x / T.M)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def area (T : Param) (k : Bool) (x : ℝ) := (precision:ℝ) * cumOf T k x
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def localF (T : Param) (k : Bool) (i : ℕ) (u : ℝ) :=
  if i < T.q then 0 else (precision:ℝ) * shapeOf T k (i+u)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem shape_cont (T k) : Continuous (shapeOf T k) :=
  ((curve_cont T k).comp (continuous_id.div_const _)).div_const _

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem localF_cont (T k i) : Continuous (localF T k i) := by
  unfold localF
  split_ifs
  · exact continuous_const
  exact continuous_const.mul ((shape_cont T k).comp (continuous_const.add continuous_id))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem chain (T : Param) (k : Bool) (v : 0 ≤ x) (b : x ≤ 1) :
    flow T k T.M x = 1+start T k x := by
  apply sub_eq_zero.mp
  by_contra u
  have p : 0 < |flow T k T.M x - (1+start T k x)| := abs_pos.mpr u
  obtain ⟨N,w,d,e⟩ := ((uniform_flow T T.M _ (show
    0 < |flow T k T.M x - (1+start T k x)|/3 by positivity)).and
    ((mass_uniform T (show 0 < |flow T k T.M x - (1+start T k x)|/3 by positivity)).and
      (eventually_gt_atTop 1))).exists
  have h := w k x v (b.trans (horizon T))
  rw [mass_eq T k e v] at h
  linarith only [p,h,d k x b,abs_sub_le (flow T k T.M x) (1+R124.Paper.Rough.mass T k N x)
    (1+start T k x),abs_sub_comm (flow T k T.M x) (1+R124.Paper.Rough.mass T k N x),
    show |(1+R124.Paper.Rough.mass T k N x)-(1+start T k x)| = |R124.Paper.Rough.mass T k N x-start T k x| by
      rw [add_sub_add_left_eq_sub] ]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem size_pos (T : Param) : 0 < (T.M:ℝ) := Nat.cast_pos.mpr T.mp

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem renewal (T : Param) (k : Bool) (l : (T.q:ℝ) ≤ x) (u : x ≤ (T.M:ℝ)+1) :
    x * shapeOf T k x = sgn k * (1+cumOf T k (x-T.q)) := by
  have p := size_pos T
  have a : (1:ℝ) ≤ T.q := by exact_mod_cast T.qp
  have v : T.s ≤ x/T.M := div_le_div_of_nonneg_right l p.le
  have h := chain T k (div_nonneg (sub_nonneg.mpr l) p.le)
    ((div_le_iff₀ p).mpr (by linarith : x-T.q ≤ 1*T.M))
  rw [shapeOf,curve,dens,max_eq_right v,Param.s,←sub_div,h,cumOf]
  have t : 0 < x := by linarith
  field_simp

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem flat_area (T : Param) (k : Bool) (i : ℕ) (v : (i:ℝ)+x ≤ T.q) :
    area T k (i+x) = 0 := by
  have h : (i+x)/(T.M:ℝ) ≤ T.s := div_le_div_of_nonneg_right v (size_pos T).le
  rw [area,cumOf,start,max_eq_left h,intervalIntegral.integral_same,mul_zero]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem area_shift (T : Param) (k : Bool) (i : ℕ) (p : 0 ≤ x) (t : x ≤ 1) :
    area T k (i+x) = area T k i + ∫ v in (0:ℝ)..x, localF T k i v := by
  by_cases e : i < T.q
  · have z : (i:ℝ)+1 ≤ T.q := by exact_mod_cast e
    have a := flat_area T k i (x:=0) (by linarith)
    rw [add_zero] at a
    simp only [localF,ite_eq_left e,a,flat_area T k i (x:=x) (by linarith),intervalIntegral.integral_zero,add_zero]
  have v : (T.q:ℝ) ≤ i := Nat.cast_le.mpr (not_lt.mp e)
  have w := size_pos T
  have q : T.s ≤ i / (T.M:ℝ) := div_le_div_of_nonneg_right v w.le
  have q' : T.s ≤ ((i:ℝ)+x)/T.M := div_le_div_of_nonneg_right (by linarith : (T.q:ℝ) ≤ i+x) w.le
  simp only [localF,ite_eq_right e,area,cumOf,start,max_eq_right q,max_eq_right q',shapeOf]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_add_left (fun x => curve T k (x/T.M)),
    intervalIntegral.integral_comp_div (curve T k) w.ne',smul_eq_mul,
    mul_div_cancel_left₀ _ w.ne',add_zero,← mul_add,
    intervalIntegral.integral_add_adjacent_intervals
      ((curve_cont T k).intervalIntegrable _ _) ((curve_cont T k).intervalIntegrable _ _)]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem local_eq (T : Param) (k : Bool) (v : T.q ≤ i) (n : i ≤ T.M) (r : 0 ≤ x) (t : x ≤ 1) :
    ((i:ℝ)+x)*localF T k i x = sgn k * ((precision:ℝ) +
      (area T k (↑(i-T.q:ℕ)) + ∫ u in (0:ℝ)..x, localF T k (i-T.q) u)) := by
  have a : (T.q:ℝ) ≤ i := Nat.cast_le.mpr v
  have b : (i:ℝ) ≤ T.M := Nat.cast_le.mpr n
  rw [←area_shift _ _ _ r t,Nat.cast_sub v,show (i:ℝ)-T.q+x=i+x-T.q by ring,
    area,localF,ite_eq_right (not_lt.mpr v),mul_left_comm,
    renewal T k (by linarith) (by linarith)]
  ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeJet
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def coord (x : ℝ) := 2*x-1
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def cubic (r : Segment) (z : ℝ) := (r.a:ℝ) + r.b*z + r.c*z^2 + r.d*z^3

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Segment.fn (r : Segment) (x : ℝ) := cubic r (coord x)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Segment.primitive (r : Segment) (x : ℝ) :=
  let z := coord x
  (r.pre:ℝ)+12*r.a*(z+1)+6*r.b*(z^2-1)+4*r.c*(z^3+1)+3*r.d*(z^4-1)
variable {p r₀ : Segment}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Segment.cont (r : Segment) : Continuous r.fn := by
  unfold Segment.fn cubic coord
  fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem coord_abs (h : 0 ≤ x) (b : x ≤ 1) : |coord x| ≤ 1 := by
  rw [coord,abs_le]
  constructor <;> linarith

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem power_cost (u : |x| ≤ 1) (y : ℝ) (m : ℕ) : |y*x^m| ≤ |y| := by
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) u)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem signed (k : Bool) : (signZ k:ℝ) = sgn k := by cases k <;> simp [signZ,sgn]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem point_coeff (i : ℕ) (k : Bool) (p r : Segment) (x : ℝ) :
    24*(i+x)*r.fn x - sgn k*(24*(precision:ℝ)+p.primitive x) =
      (err0 i k p r:ℝ) + err1 i k p r * coord x +
      err2 i k p r * coord x^2 + err3 i k p r * coord x^3 + err4 k p r * coord x^4 := by
  unfold Segment.fn Segment.primitive cubic err0 err1 err2 err3 err4 coord
  simp only [Int.cast_sub,Int.cast_add,Int.cast_ofNat,Int.cast_one,Int.cast_mul,
    Int.cast_natCast,signed]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem small4 (h : |x| ≤ 1) (a b c d e : ℝ) :
    |a+b*x+c*x^2+d*x^3+e*x^4| ≤ |a|+|b|+|c|+|d|+|e| := by
  have w : |b*x| ≤ |b| := by simpa using power_cost h b 1
  refine (abs_add_le _ _).trans (add_le_add ?_ (power_cost h e 4))
  refine (abs_add_le _ _).trans (add_le_add ?_ (power_cost h d 3))
  refine (abs_add_le _ _).trans (add_le_add ?_ (power_cost h c 2))
  exact (abs_add_le _ _).trans (add_le_add le_rfl w)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem residual (i : ℕ) (k : Bool) (p r : Segment) (h : 0 ≤ x) (b : x ≤ 1) :
    |24*(i+x)*r.fn x - sgn k*(24*(precision:ℝ)+p.primitive x)| ≤ (residue i k p r:ℝ) := by
  rw [point_coeff]
  simp only [residue,Int.cast_add,Int.cast_abs]
  exact small4 (coord_abs h b) _ _ _ _ _

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem cubic_int (r : Segment) (a b : ℝ) :
    (∫ z in a..b, cubic r z) =
      r.a*(b-a) + (r.b:ℝ)*(b^2-a^2)/2 + (r.c:ℝ)*(b^3-a^3)/3 + (r.d:ℝ)*(b^4-a^4)/4 := by
  have pa : Continuous (fun z : ℝ => (r.a:ℝ)+r.b*z) := by fun_prop
  have pb : Continuous (fun z : ℝ => (r.a:ℝ)+r.b*z+r.c*z^2) := by fun_prop
  have t (w : ℤ) (n : ℕ) : IntervalIntegrable (fun z : ℝ => (w:ℝ)*z^n) volume a b :=
    (by fun_prop : Continuous (fun z : ℝ => (w:ℝ)*z^n)).intervalIntegrable _ _
  unfold cubic
  rw [intervalIntegral.integral_add (pb.intervalIntegrable _ _) (t _ _),
    intervalIntegral.integral_add (pa.intervalIntegrable _ _) (t _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous (fun z : ℝ => (r.b:ℝ)*z)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul (r.b:ℝ) (fun x : ℝ => x),
    show (∫ z in a..b, z) = (b^2-a^2)/2 by simp]
  simp only [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul,
    integral_pow]
  norm_num
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem prim_eq (r : Segment) (x : ℝ) :
    (r.pre:ℝ) + 24*(∫ v in (0:ℝ)..x, r.fn v) = r.primitive x := by
  simp only [Segment.fn,coord,sub_eq_add_neg (2*_ : ℝ) 1]
  rw [intervalIntegral.integral_comp_mul_add (c:=2) (cubic r) (by norm_num) (-1),
    smul_eq_mul,cubic_int,Segment.primitive,coord]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem prim_end (r : Segment) : r.primitive 1 = (r.after:ℝ) := by
  simp only [Segment.primitive,Segment.after,coord,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
  ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeTruth
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def blockAt (T : Param) (k : Bool) (i : ℕ) (x : ℝ) :=
  area T k i + ∫ z in (0:ℝ)..x, localF T k i z

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
structure Sound (T : Param) (k : Bool) (i : ℕ) (p : Segment) : Prop where
  start : |24*area T k i - (p.pre:ℝ)| ≤ p.bank
  values : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |localF T k i x - p.fn x| ≤ p.e

variable {p r₀ : Segment}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Sound.error_nonneg (g : Sound T k i p) : 0 ≤ p.e :=
  by exact_mod_cast ((abs_nonneg _).trans (g.values 0 le_rfl zero_le_one))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Sound.area_bound (g : Sound T k i p) (z : 0 ≤ x) (u : x ≤ 1) :
    |24*blockAt T k i x - p.primitive x| ≤ (p.budget:ℝ) := by
  have c := g.error_nonneg
  have w := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun y => localF T k i y - p.fn y) (a:=0) (b:=x) (C:=(p.e:ℝ))
    (fun y v => by
      rw [Set.uIoc_of_le z] at v
      rw [Real.norm_eq_abs]
      exact g.values y v.1.le (v.2.trans u))
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub ((localF_cont _ _ _).intervalIntegrable _ _)
    (p.cont.intervalIntegrable _ _),sub_zero,abs_of_nonneg z] at w
  have b := w.trans (mul_le_of_le_one_right (by exact_mod_cast c : (0:ℝ) ≤ p.e) u)
  rw [blockAt,←prim_eq,Segment.budget,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  rw [mul_add,add_sub_add_comm,←mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 24)]
  exact add_le_add g.start (mul_le_mul_of_nonneg_left b (by norm_num))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Sound.end_bound (g : Sound T k i p) :
    |24*area T k ((i:ℝ)+1) - (p.after:ℝ)| ≤ (p.budget:ℝ) := by
  rw [←prim_end,area_shift T k i zero_le_one le_rfl]
  exact g.area_bound zero_le_one le_rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem inactive (T k) (h : i < T.q) : Sound T k i blank := by
  have b : (i:ℝ) < T.q := Nat.cast_lt.mpr h
  have e := flat_area T k i (x:=0) (by linarith)
  rw [add_zero] at e
  constructor <;> simp [localF,h,e,blank,Segment.fn,cubic]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem transfer_abs (d : 0 < A) (h : A ≤ B) (z : 0 ≤ E)
    (f : |B*x-t| ≤ C) (g : |B*y-t| ≤ D) (e : C+D ≤ A*E) : |x-y| ≤ E := by
  apply le_of_mul_le_mul_left _ (d.trans_le h)
  rw [←abs_of_pos (d.trans_le h),←abs_mul,mul_sub,abs_of_pos (d.trans_le h)]
  exact (abs_sub_le _ t _).trans ((add_le_add f ((abs_sub_comm _ _).le.trans g)).trans
    (e.trans (mul_le_mul_of_nonneg_right h z)))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem validate (v : T.q ≤ i) (n : i ≤ T.M) (h : Sound T k (i-T.q) p)
    (w : |24*area T k i - (r₀.pre:ℝ)| ≤ r₀.bank)
    (z : 0 ≤ r₀.e) (g : p.budget + residue i k p r₀ ≤ 24*(i:ℤ)*r₀.e) :
    Sound T k i r₀ := by
  refine ⟨w,?_⟩
  intro x b c
  have u : (0:ℝ) < i := Nat.cast_pos.mpr (T.qp.trans_le v)
  have z₀ : (0:ℝ) < 24*i := by positivity
  have e : |24*(i+x)*localF T k i x - sgn k*(24*(precision:ℝ)+p.primitive x)| ≤
      (p.budget:ℝ) := by
    have t := local_eq T k v n b c
    change ((i:ℝ)+x)*_ = sgn k*((precision:ℝ) + blockAt T k (i-T.q) x) at t
    rw [mul_assoc,t,show (24:ℝ)*(sgn k*((precision:ℝ)+blockAt T k (i-T.q) x)) -
        sgn k*(24*(precision:ℝ)+p.primitive x) =
      sgn k*(24*blockAt T k (i-T.q) x-p.primitive x) by ring,abs_mul,sgn_abs,one_mul]
    exact h.area_bound b c
  exact transfer_abs z₀ (by linarith) (by exact_mod_cast z : (0:ℝ) ≤ r₀.e) e (residual i k p r₀ b c)
    (by exact_mod_cast g)

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeGenerate
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem round_bound (z : ℤ) {v : ℤ} (h : 0 < v) :
    z ≤ v * max 0 (z/v+1) := by
  rw [mul_comm]
  exact ((Int.ediv_lt_iff_lt_mul h).mp
    ((show z/v < z/v+1 by omega).trans_le (le_max_right _ _))).le

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem patch_sound {z p : Segment} (i₀ : T.q ≤ i) (b : i ≤ T.M)
    (e : Sound T k (i-T.q) p)
    (u : |24*area T k i - (z.after:ℝ)| ≤ z.budget) :
    Sound T k i (patch i k z p) := by
  have j : 0 < i := T.qp.trans_le i₀
  refine validate i₀ b e u (le_max_left _ _) ?_
  exact round_bound _ (by positivity : 0 < 24*(i:ℤ))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem hist_length (q k i) : (history q k i).length = i := by
  induction i with
  | zero => rfl
  | succ n ih => simp only [history,List.length_cons,ih]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem history_sound (T : Param) (k : Bool) (v : n ≤ T.M+1) :
    ∀ i < n, Sound T k i ((history T.q k n).getD (n-1-i) blank) := by
  induction n with
  | zero => intro i e; omega
  | succ n ih =>
    have r := ih (by omega)
    intro i u
    rw [history]
    rcases lt_or_eq_of_le (show i ≤ n by omega) with s|s
    · rw [show n+1-1-i = n-1-i+1 by omega,List.getD_cons_succ]
      exact r _ s
    subst i
    rw [show n+1-1-n=0 by omega,List.getD_cons_zero,extend]
    split
    next a => exact inactive _ _ a
    next h =>
      have c := T.qp
      have e := r (n-T.q) (by omega)
      rw [show n-1-(n-T.q) = T.q-1 by omega] at e
      refine patch_sound (le_of_not_gt h) (by omega) e ?_
      have z := (r (n-1) (by omega)).end_bound
      rw [show n-1-(n-1) = 0 by omega,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,
        sub_add_cancel] at z
      exact z

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem trace_length (q k m) : (trace q k m).length = m+1 := by
  rw [trace,List.length_reverse,hist_length]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem trace_sound (T : Param) (k : Bool) (c : i ≤ T.M) :
    Sound T k i ((trace T.q k T.M).getD i blank) := by
  rw [trace,List.getD_reverse i (by rw [hist_length];omega),hist_length]
  exact history_sound T k le_rfl _ (by omega)

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeSpeed
section
namespace R124.Paper.Rough.Cube
open scoped Classical
variable {ns ps : List Segment} {gs : List ℤ} {M q z : ℕ}

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem step_roll (p : Segment) (g : ℤ) (z ix ns gs) :
    roll z ix (p::ns) (g::gs) = g.natAbs*ix p+z*roll z ix ns gs := rfl

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem dye_eq (h : ns.all legit = true) (e : gs.all clear = true) (z : ℕ) :
    dye z ns gs = ribbon (z:ℤ) ns gs := by
  funext i
  induction ns generalizing gs with
  | nil => cases i <;> simp [ribbon,tint,dye,roll]
  | cons p ns ih =>
    cases gs with
    | nil => cases i <;> simp [ribbon,tint,dye,roll]
    | cons g gs =>
      simp only [List.all_cons,Bool.and_eq_true,legit,clear,decide_eq_true_eq] at h e
      obtain ⟨⟨ha,hb,hc,he⟩,hs⟩ := h
      obtain ⟨hg,ht⟩ := e
      have t := ih hs ht
      simp only [ribbon] at t ⊢
      rw [tint,← t]
      cases i <;> simp only [dye,step_roll,Segment.col,mass,Nat.cast_add,Nat.cast_mul,
        Int.natCast_natAbs,abs_of_nonneg hb,abs_of_nonpos ha,abs_of_nonpos hc,
        abs_of_nonneg he,abs_of_nonneg hg] <;> ring

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem close_merge (m D p q z) :
    close m D (merge z p q) = close m D p+z*close m D q := by
  cases m <;> simp only [close,merge,Four.eval,Four.add,Four.times] <;> ring

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem close_empty (m D) : close m D (empty,0) = 0 := by
  cases m <;> simp [empty,close,Four.eval]

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
def membrane (w : ℤ) : Col
  | .ix0 | .ax0 | .tot => w
  | _ => 0

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem membrane_eq (g : ℤ) : mulC g flat = membrane (g*precision) := by
  funext i
  cases i <;> simp [mulC,flat,Segment.col,membrane]

end R124.Paper.Rough.Cube
end

-- R124Port.CubeInk
section
namespace R124.Paper.Rough.Cube
open scoped Classical
variable {ns ps : List Segment} {gs : List ℤ} {M q z : ℕ}

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem flat_eq : flat = membrane precision := by
  rw [← one_mul (precision:ℤ),← membrane_eq]
  funext i; simp [mulC]

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem mainRow_eq (z : ℤ) (A B C D : Col) (W : ℤ) :
    close .main D (inkTerm .main z A B C W) =
      hasA .main z A (membrane W) B C D := by
  simp only [close,inkTerm,Four.eval,mainRow,Four.times,Four.add,headM,tripleM,cutM,middleM,
    hasA,value,center,quart,central,mono,singles,doubles,flat_eq,membrane]
  ring

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem debtRow_eq (z : ℤ) (A B C D : Col) (W : ℤ) :
    close .error D (inkTerm .error z A B C W) =
      hasA .error z A (membrane W) B C D := by
  simp only [close,inkTerm,Four.eval,debtRow,supplementE,
    hasA,value,debt,Face.size,stock,used,mono,singles,doubles,flat_eq,membrane]
  ring

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem massRow_eq (z : ℤ) (A B C D : Col) (W : ℤ) :
    close .bound D (inkTerm .bound z A B C W) =
      hasA .bound z A (membrane W) B C D := by
  simp only [close,inkTerm,Four.eval,massRow,supplementB,
    hasA,value,Face.size,stock,mono,flat_eq,membrane]
  ring

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem inkTerm_eq (m z A B C D g) :
    close m D (inkTerm m z A B C (g*precision)) =
      hasA m z A (mulC g flat) B C D := by
  rw [membrane_eq]
  cases m
  · exact mainRow_eq ..
  · exact debtRow_eq ..
  · exact massRow_eq ..

end R124.Paper.Rough.Cube
end

-- R124Port.CubeEngine
section
namespace R124.Paper.Rough.Cube
open scoped Classical
variable {ns ps : List Segment} {gs : List ℤ} {M q z : ℕ}

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem spool_cons (m z ns p ps g gs) :
    spool m z ns (p::ps) (g::gs) =
     merge z (if p == blank then (empty,0)
       else inkTerm m z p.col (dye z ns (g::gs)) (dye z ns gs) (g*precision))
       (spool m z ns ps gs) := rfl

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem spool_eq (h : ns.all legit = true) (e : gs.all clear = true) (m z ps D) :
    close m D (spool m z ns ps gs) = spectrum m z ns D ps gs := by
  induction ps generalizing gs with
  | nil => cases gs <;> exact close_empty m D
  | cons p ps ih =>
    cases gs with
    | nil => exact close_empty m D
    | cons g gs =>
      have t : gs.all clear = true := (Bool.and_eq_true _ _ |>.mp (show (clear g && gs.all clear) = true from e)).2
      rw [spool_cons,close_merge,ih t,spectrum]
      split
      · rw [close_empty,zero_add]
      · rw [inkTerm_eq,dye_eq h e,dye_eq h t]

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem squeeze_eq (h : ns.all legit = true) (e : gs.all clear = true) (m z ps) :
    squeeze m z ps ns gs = packed m z ps ns gs := by
  rw [squeeze,packed,dye_eq h e,spool_eq h e]

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem measure_eq (h : ns.all legit = true) (e : gs.all clear = true) (M m ps) :
    measure M m ps ns gs = estimate M m ps ns gs := by
  have r : 0 ≤ stride := by unfold stride; exact pow_nonneg (by decide) _
  simp only [measure,estimate,squeeze_eq h e,Int.toNat_of_nonneg r]

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 20000 in
theorem ticket_data (lo hi : ℤ) (e : Ticket M q gs lo hi) :
    gs.all clear = true ∧
    let p := computed M q gs
    8*p.2.2 < stride ∧ lo * normalizer ≤ M*(p.1-p.2.1)*(2:ℤ)^58 ∧
    M*(p.1+p.2.1)*(2:ℤ)^58 ≤ hi * normalizer := by
  rcases e with ⟨u,a,c,b,h,i,j,v⟩
  obtain ⟨l,w⟩ := Bool.and_eq_true _ _ |>.mp u
  refine ⟨w,?_⟩
  simp only [examine,measure_eq l w,squeeze_eq l w,Nat.cast_one] at h i j
  simpa only [computed,costs,h,i,j] using (of_decide_eq_true v :
    8*b < stride ∧ lo * normalizer ≤ M*(a-c)*(2:ℤ)^58 ∧
    M*(a+c)*(2:ℤ)^58 ≤ hi * normalizer)

end R124.Paper.Rough.Cube
end

-- R124Port.CubeDigit
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

variable {A₀ B₀ C₀ X₀ Y₀ Z₀ u₀ v₀ : ℤ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def At (n : ℕ) (a b t : ℤ) :=
  |a| ≤ b ∧ ∃ w r : ℤ, t = (a+stride*w)*stride^n+r ∧ |r| * stride ≤ b*stride^n

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem str_pos : 0 < stride := by unfold stride; exact pow_pos (by decide) _

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem At.add (h : At n A₀ B₀ X₀) (e : At n C₀ Z₀ Y₀) :
    At n (A₀+C₀) (B₀+Z₀) (X₀+Y₀) := by
  obtain ⟨a,w,r,c,j⟩ := h
  obtain ⟨b,t,s,d,k⟩ := e
  refine ⟨(abs_add_le _ _).trans (add_le_add a b),w+t,r+s,by rw [c,d];ring,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) str_pos.le)
  rw [add_mul,add_mul]
  exact add_le_add j k

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem At.single (h : |A₀| ≤ B₀) (i n : ℕ) :
    At n (if i = n then A₀ else 0) B₀ (stride^i*A₀) := by
  have b := (abs_nonneg _).trans h
  have p := str_pos
  have d := mul_nonneg b (pow_nonneg p.le n)
  rcases lt_trichotomy i n with a|a|a
  · rw [ite_eq_right a.ne]
    refine ⟨by simpa using b,0,stride^i*A₀,by ring,?_⟩
    rw [abs_mul,abs_of_pos (pow_pos p i),mul_comm _ |A₀|,mul_assoc,← pow_succ]
    exact mul_le_mul h (pow_le_pow_right₀ (show 1 ≤ stride by omega) a)
      (pow_nonneg p.le _) b
  · rw [ite_eq_left a,a]
    exact ⟨h,0,0,by ring,by simpa using d⟩
  · rw [ite_eq_right a.ne']
    refine ⟨by simpa using b,stride^(i-(n+1))*A₀,0,?_,by simpa using d⟩
    conv_lhs => rw [← Nat.add_sub_of_le (Nat.succ_le_of_lt a),pow_add,pow_succ]
    ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem At.read (h : At n A₀ B₀ X₀) (u : 8*B₀ < stride) :
    digit stride X₀ n = A₀ := by
  obtain ⟨b,w,r,e,v⟩ := h
  have p := str_pos
  have q := pow_pos p n
  have t := mul_lt_mul_of_pos_right u q
  have a : 2*|r| < stride^n := by
    apply lt_of_mul_lt_mul_right _ p.le
    have z := mul_nonneg (abs_nonneg r) p.le
    linarith only [v,z,t]
  have c := abs_le.mp b
  have f := le_abs_self r
  have g := neg_le_abs r
  have d : (r+stride^n/2)/stride^n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [digit,e,add_comm _ r,add_right_comm,Int.add_mul_ediv_right _ _ q.ne',d,zero_add, add_right_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega), add_sub_cancel_right]

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeSeries
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
abbrev Palette := Mode → ℤ
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def basis : Mode → ℤ
  | .bound => 1
  | _ => stride

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
structure Close (x : ℝ) (p : Palette) : Prop where
  cost : |x - (p .main:ℝ)| ≤ (p .error:ℝ)
  h : |p .main| ≤ p .bound
  r : |p .error| ≤ p .bound

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Covers (n : ℕ) (x : ℝ) (p : Palette) :=
  ∃ a e : ℤ, |x-(a:ℝ)| ≤ (e:ℝ) ∧ At n a (p .bound) (p .main) ∧ At n e (p .bound) (p .error)

variable {p q₀ : Palette} {d₀ : ℤ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Close.scale (u : Close x p) (e : 0 ≤ d₀) :
    Close (d₀*x) (fun m => d₀*p m) := by
  constructor
  · have h : (0:ℝ) ≤ d₀ := by exact_mod_cast e
    rw [Int.cast_mul,Int.cast_mul,← mul_sub,abs_mul,abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left u.cost h
  · rw [abs_mul,abs_of_nonneg e]
    exact mul_le_mul_of_nonneg_left u.h e
  · rw [abs_mul,abs_of_nonneg e]
    exact mul_le_mul_of_nonneg_left u.r e

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Close.single (u : Close x p) (i n : ℕ) :
    Covers n (if i = n then x else 0) (fun m => basis m ^ i * p m) := by
  refine ⟨if i = n then p .main else 0,if i = n then p .error else 0,?_,?_,?_⟩
  case refine_2 => simpa only [basis,one_pow,one_mul] using At.single u.h i n
  case refine_3 => simpa only [basis,one_pow,one_mul] using At.single u.r i n
  split <;> simp [u.cost]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Covers.add (u : Covers n x p) (v : Covers n y q₀) :
    Covers n (x+y) (fun m => p m + q₀ m) := by
  obtain ⟨a,e,t,s,b⟩ := u
  obtain ⟨a',e',t',s',b'⟩ := v
  refine ⟨a+a',e+e',?_,s.add s',b.add b'⟩
  rw [Int.cast_add,Int.cast_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add t t')

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Covers.zero : Covers n 0 (fun _ => 0) := by
  have z : At n 0 0 0 := ⟨by simp,0,0,by simp,by simp⟩
  exact ⟨0,0,by simp,z,z⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Covers.sum {ι : Type} (s : Finset ι) {f : ι → ℝ} {g : ι → Palette}
    (u : ∀ i ∈ s, Covers n (f i) (g i)) :
    Covers n (∑ i ∈ s, f i) (fun m => ∑ i ∈ s, g i m) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Covers.zero (n:=n))
  | @insert a s h ih =>
    simp only [sum_insert h]
    exact (u a (mem_insert_self ..)).add (ih fun i e => u i (mem_insert_of_mem e))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Covers.read (u : Covers n x p) (h : 8*p .bound < stride) :
    |x - (digit stride (p .main) n:ℝ)| ≤ (digit stride (p .error) n:ℝ) := by
  obtain ⟨a,e,t,s,b⟩ := u
  rw [s.read h,b.read h]; exact t

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeBand
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
structure Band where
  a : ℝ
  b : ℝ
  c : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  E : ℝ

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Band.head (u : Band) := u.a+u.b+u.c
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Band.cash (u : Band) := u.A+u.B+u.C

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
structure Band.Fits (u : Band) (x : ℝ) : Prop where
  const : |u.a| ≤ u.A
  lin : |u.b| ≤ u.B
  quad : |u.c| ≤ u.C
  rem : |x - u.head| ≤ u.E-u.cash

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Band.mul (u v : Band) : Band :=
  ⟨u.a*v.a, u.b*v.a+u.a*v.b, u.c*v.a+u.b*v.b+u.a*v.c,
   u.A*v.A, u.B*v.A+u.A*v.B, u.C*v.A+u.B*v.B+u.A*v.C, u.E*v.E⟩

variable {U V : Band}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Band.Fits.head (h : U.Fits x) : |U.head| ≤ U.cash := by
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h.const h.lin)) h.quad)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Band.Fits.eval (h : U.Fits x) : |x| ≤ U.E := by
  have c := add_le_add h.rem h.head
  rw [sub_add_cancel] at c
  exact (by simpa using ((abs_add_le (x-U.head) U.head).trans c))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem band_pair (a : |x| ≤ A) (b : |y| ≤ B) : |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul a b (abs_nonneg y) ((abs_nonneg x).trans a)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem band_three (a : |x| ≤ A) (b : |y| ≤ B) (c : |z| ≤ C) : |x+y+z| ≤ A+B+C :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a b)) c)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Band.Fits.prod (h : U.Fits x) (k : V.Fits y) : (U.mul V).Fits (x*y) := by
  refine ⟨band_pair h.const k.const,
    (abs_add_le _ _).trans (add_le_add (band_pair h.lin k.const) (band_pair h.const k.lin)),
    band_three (band_pair h.quad k.const) (band_pair h.lin k.lin) (band_pair h.const k.quad),?_⟩
  have r := band_three (band_pair h.rem k.eval) (band_pair h.head k.rem)
    (band_three (band_pair h.lin k.quad) (band_pair h.quad k.lin) (band_pair h.quad k.quad))
  unfold Band.mul Band.cash Band.head at *
  dsimp only
  convert r using 1 <;> congr 1 <;> ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def tag (p : Col) (x : ℝ) : Band :=
  ⟨p .ix0, p .ix1 * coord x, p .ix2 * coord x ^ 2, p .ax0, p .ax1, p .ax2, p .tot⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
structure Strip (f : ℝ → ℝ) (p : Col) : Prop where
  cont : Continuous f
  fits : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (tag p u).Fits (f u)

variable {p : Segment}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem segment_strip (g : Sound T k i p) : Strip (localF T k i) p.col := by
  refine ⟨localF_cont T k i,?_⟩
  intro x h b
  have e := coord_abs h b
  have t := power_cost e (p.b:ℝ) 1
  rw [pow_one] at t
  simp only [tag,Segment.col,Int.cast_abs]
  refine ⟨le_rfl,t,power_cost e (p.c:ℝ) 2,?_⟩
  have v := (abs_add_le _ _).trans (add_le_add (g.values x h b) (power_cost e (p.d:ℝ) 3))
  simp only [Band.head,Band.cash,Segment.fn,cubic,Int.cast_add,Int.cast_abs] at *
  convert v using 1
  · congr 1; ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def fixed (x : ℝ) (_ : ℝ) := x

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem flat_strip : Strip (fixed precision) flat := by
  refine ⟨continuous_const,fun x _ _ => ?_⟩
  constructor <;> simp [tag,flat,Segment.col,fixed,Band.head,Band.cash]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem end_strip (g : Sound T k i p) : Strip (fixed (localF T k i 0)) p.atEnd := by
  have h := g.values 0 le_rfl zero_le_one
  simp only [Segment.fn,cubic,coord] at h
  refine ⟨continuous_const,fun x _ _ => ?_⟩
  constructor <;> simp [tag,Segment.atEnd,Segment.col,fixed,Band.head,Band.cash]
  convert h using 1
  congr 1
  ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeBox
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
abbrev Spot := ℝ × ℝ × ℝ × ℝ

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def In (u : Spot) : Prop :=
  u.1 ∈ Set.Icc (0:ℝ) 1 ∧ u.2.1 ∈ Set.Icc (0:ℝ) 1 ∧
    u.2.2.1 ∈ Set.Icc (0:ℝ) 1 ∧ u.2.2.2 ∈ Set.Icc (0:ℝ) 1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def run (a b : ℝ) (f : ℝ → ℝ) := ∫ t in a..b, f t

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_cont {Z : Type} [TopologicalSpace Z] {a b : Z → ℝ} {F : Z → ℝ → ℝ}
    (ca : Continuous a) (cb : Continuous b) (cf : Continuous (Function.uncurry F)) :
    Continuous (fun x => run (a x) (b x) (F x)) := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) cf cb
  have k := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) cf ca
  refine (h.sub k).congr fun x => ?_
  have r := (cf.uncurry_left x).intervalIntegrable (μ:=volume)
  exact sub_eq_of_eq_add ((intervalIntegral.integral_add_adjacent_intervals
    (r 0 (a x)) (r (a x) (b x))).symm.trans (add_comm _ _))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_mono (e : x ≤ y) (a : Continuous f) (b : Continuous g)
    (t : ∀ z ∈ Set.Icc x y, f z ≤ g z) : run x y f ≤ run x y g :=
  intervalIntegral.integral_mono_on e (a.intervalIntegrable ..) (b.intervalIntegrable ..) t

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_add (a : Continuous f) (b : Continuous g) :
    run x y (fun t => f t + g t) = run x y f + run x y g :=
  intervalIntegral.integral_add (a.intervalIntegrable ..) (b.intervalIntegrable ..)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_const (x y c) : run x y (fun _ => c) = (y-x)*c := by
  rw [run, intervalIntegral.integral_const,smul_eq_mul]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_ext {f g : ℝ → ℝ} (e : x ≤ y) (u : ∀ z ∈ Set.Icc x y, f z = g z) :
    run x y f = run x y g :=
  intervalIntegral.integral_congr (by rw [Set.uIcc_of_le e]; exact u)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Face.l (f : Face) (x : ℝ) : ℝ :=
  match f with
  | .high3 | .ab | .right | .high4 => 1-x
  | _ => 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Face.h (f : Face) (x : ℝ) : ℝ :=
  match f with
  | .low3 | .low4 | .left | .ac => 1-x
  | _ => 1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Face.l' (f : Face) (x y : ℝ) : ℝ :=
  match f with
  | .left => 1-x-y
  | .ac | .right => 1-x
  | .high4 => 2-x-y
  | _ => 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Face.h' (f : Face) (x y : ℝ) : ℝ :=
  match f with
  | .low4 => 1-x-y
  | .left | .ab => 1-x
  | .right => 2-x-y
  | _ => 1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Face.carry : Face → ℕ
  | .pair | .low3 | .low4 => 1
  | .high4 => 3
  | _ => 2

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Face.spot (f : Face) (x y z : ℝ) : Spot :=
  match f with
  | .pair => (x,1-x,0,0)
  | .low3 | .high3 => (x,y,f.carry-x-y,0)
  | _ => (x,y,z,f.carry-x-y-z)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Face.region (f : Face) (F : ℝ → ℝ → ℝ → ℝ) :=
  run 0 1 fun x => run (f.l x) (f.h x) fun y =>
    run (f.l' x y) (f.h' x y) fun z => F x y z

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Face.test (f : Face) (F : Spot → ℝ) :=
  f.region fun x y z => F (f.spot x y z)

namespace Face
variable (d : Face) (x y z : ℝ)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem vvalid (s : x ∈ Set.Icc (0:ℝ) 1) : d.l x ≤ d.h x := by
  cases d <;> simp [l,h] <;> linarith [s.1,s.2]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem wvalid (s : x ∈ Set.Icc (0:ℝ) 1) (t : y ∈ Set.Icc (d.l x) (d.h x)) :
    d.l' x y ≤ d.h' x y := by
  cases d <;> simp [l,h,l',h'] at t ⊢ <;> linarith [s.1,s.2,t.1,t.2]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem valid (s : x ∈ Set.Icc (0:ℝ) 1) (t : y ∈ Set.Icc (d.l x) (d.h x))
    (r : z ∈ Set.Icc (d.l' x y) (d.h' x y)) : In (d.spot x y z) := by
  cases d <;> simp [In,spot,carry,l,h,l',h'] at s t r ⊢ <;>
    repeat' apply And.intro
  all_goals linarith only [s.1,s.2,t.1,t.2,r.1,r.2]

variable {Z : Type} [TopologicalSpace Z] {a b c : Z → ℝ}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem lcont (e : Continuous a) : Continuous (fun x => d.l (a x)) := by
  cases d <;> simp only [l] <;> fun_prop
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem hcont (e : Continuous a) : Continuous (fun x => d.h (a x)) := by
  cases d <;> simp only [h] <;> fun_prop
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem l'cont (e : Continuous a) (g : Continuous b) :
    Continuous (fun x => d.l' (a x) (b x)) := by
  cases d <;> simp only [l'] <;> fun_prop
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem h'cont (e : Continuous a) (g : Continuous b) :
    Continuous (fun x => d.h' (a x) (b x)) := by
  cases d <;> simp only [h'] <;> fun_prop
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem scont (e : Continuous a) (g : Continuous b) (j : Continuous c) :
    Continuous (fun x => d.spot (a x) (b x) (c x)) := by
  cases d <;> simp only [spot] <;> fun_prop
end Face

namespace Face
variable {F G : Spot → ℝ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem mono_test (d : Face) (a : Continuous F) (b : Continuous G)
    (e : ∀ u, In u → F u ≤ G u) : d.test F ≤ d.test G := by
  unfold test region
  refine run_mono zero_le_one (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop) (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop) fun x h => ?_
  refine run_mono (d.vvalid x h) (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop) (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop) fun y k => ?_
  refine run_mono (d.wvalid x y h k) (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop) (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop) fun z t => ?_
  exact e _ (d.valid x y z h k t)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem add_test (d : Face) (a : Continuous F) (b : Continuous G) :
    d.test (fun u => F u + G u) = d.test F + d.test G := by
  unfold test region
  rw [← run_add (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop) (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop)]
  refine run_ext zero_le_one fun x h => ?_
  rw [← run_add (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop) (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop)]
  refine run_ext (d.vvalid x h) fun y _ => ?_
  exact run_add (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop) (by have r124Fact0 := @run_cont; have r124Fact1 := @lcont; have r124Fact2 := @hcont; have r124Fact3 := @l'cont; have r124Fact4 := @h'cont; have r124Fact5 := @scont; fun_prop)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem limit_test (d : Face) (a : Continuous F) (b : Continuous G)
    (e : ∀ u, In u → |F u - G u| ≤ C) :
    |d.test F - d.test G| ≤ d.test (fun _ => C) := by
  have f := d.mono_test a (b.add (continuous_const (y:=C))) (fun u w =>
    sub_le_iff_le_add'.mp (abs_le.mp (e u w)).2)
  have g := d.mono_test b (a.add (continuous_const (y:=C))) (fun u w =>
    sub_le_iff_le_add'.mp (by linarith only [(abs_le.mp (e u w)).1]))
  change d.test F ≤ d.test (fun u => G u+C) at f
  change d.test G ≤ d.test (fun u => F u+C) at g
  rw [add_test _ b continuous_const] at f
  rw [add_test _ a continuous_const] at g
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Face

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeUnit
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Q : ℝ := precision
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def sz (T : Param) : ℝ := T.M

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def localCurve (T : Param) (k : Bool) (x : ℝ) := Q * shapeOf T k x

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def stripe (T : Param) (k : Bool) (l h : ℝ) (f : ℝ → ℝ) :=
  run (max T.q l) (max (max T.q l) h) fun u => localCurve T k u * f u

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def duo (T : Param) (k r : Bool) (l h z : ℝ) :=
  stripe T k l (min h (z-T.q)) fun t => localCurve T r (z-t)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem lc_cont (T k) : Continuous (localCurve T k) := by
  unfold localCurve; have r124Fact0 := @shape_cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem stripe_cont (T k) {Z : Type} [TopologicalSpace Z]
    {a b : Z → ℝ} {F : Z → ℝ → ℝ} (e : Continuous a) (h : Continuous b)
    (t : Continuous (Function.uncurry F)) :
    Continuous (fun z => stripe T k (a z) (b z) (F z)) := by
  unfold stripe
  refine run_cont (by fun_prop) (by fun_prop) ?_
  exact ((lc_cont T k).comp continuous_snd).mul t

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem duo_cont (T k r) {Z : Type} [TopologicalSpace Z]
    {a b c : Z → ℝ} (j : Continuous a) (e : Continuous b) (h : Continuous c) :
    Continuous (fun z => duo T k r (a z) (b z) (c z)) := by
  unfold duo;have r124Fact0 := @stripe_cont; have r124Fact1 := @lc_cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem sz_pos (T) : 0 < sz T := size_pos T

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem stripe_change (T : Param) (k : Bool) (l h : ℝ) {f g : ℝ → ℝ}
    (u : ∀ x, f (sz T * x) = C*g x) :
    stripe T k l h f = Q*C * line T k (l/sz T) (h/sz T) g := by
  have p := sz_pos T
  let F (x : ℝ) := curve T k x * g x
  have e : (fun t => localCurve T k t * f t) =
      fun t => (Q*C/sz T)*F (t/sz T) := by
    funext t
    have a := u (t/sz T)
    rw [mul_div_cancel₀ _ p.ne'] at a
    rw [a]
    unfold localCurve shapeOf F sz; ring
  unfold stripe run line base
  rw [e,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div F p.ne',
    smul_eq_mul]
  have r : T.s = T.q / sz T := rfl
  rw [r,max_div_div_right p.le,max_div_div_right p.le,← mul_assoc,div_mul_cancel₀ _ p.ne']

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem duo_change (T : Param) (k r : Bool) (l h z : ℝ) :
    duo T k r l h z = Q^2/sz T * way T k r (l/sz T) (h/sz T) (z/sz T) := by
  have p := sz_pos T
  let f := fun t => localCurve T r (z-t)
  let g := fun x => curve T r (z/sz T-x)
  have e (x) : f (sz T*x) = Q/sz T * g x := by
    unfold f localCurve shapeOf g
    change Q*(curve T r ((z-sz T*x)/sz T)/sz T) = _
    rw [sub_div,mul_div_cancel_left₀ _ p.ne']
    ring
  rw [duo,stripe_change _ _ _ _ e,way]
  have s : T.s = T.q / sz T := rfl
  rw [s,← sub_div,min_div_div_right p.le,show Q*(Q/sz T) = Q^2/sz T by ring]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_join (a b c : ℝ) (h : Continuous f) :
    run a b f + run b c f = run a c f :=
  intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable ..) (h.intervalIntegrable ..)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_times (a b x : ℝ) (f : ℝ → ℝ) :
    run a b (fun u => x * f u) = x * run a b f :=
  intervalIntegral.integral_const_mul _ _

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_sum {ι : Type} {a b : ℝ} {s : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Continuous (F i)) :
    run a b (fun u => ∑ i ∈ s, F i u) = ∑ i ∈ s, run a b (F i) :=
  intervalIntegral.integral_finsetSum (fun i e => (h i e).intervalIntegrable ..)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_self (a : ℝ) (f) : run a a f = 0 := by simp [run]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_shift (a b c : ℝ) (f : ℝ → ℝ) :
    run a b (fun u => f (c+u)) = run (c+a) (c+b) f :=
  intervalIntegral.integral_comp_add_left _ _

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem stripe_split (T k a b) (u : Continuous f) (v : Continuous g) :
    stripe T k a b (fun t => f t+g t) = stripe T k a b f + stripe T k a b g := by
  unfold stripe
  simp only [mul_add]
  exact run_add (by have r124Fact0 := @lc_cont; fun_prop) (by have r124Fact0 := @lc_cont; fun_prop)

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeSlices
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def clip (x t : ℝ) := min (max 0 x) t

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def slab (T : Param) (k : Bool) (L : ℕ) (H : ℝ) (F : ℝ → ℝ)
    (i : ℕ) (a b : ℝ) :=
  if L ≤ i then
    run (clip (H-i) a) (clip (H-i) b) fun x => localF T k i x * F (i+x)
  else 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def barrier (T : Param) (L : ℕ) (H t : ℝ) :=
  max (max (T.q:ℝ) L) (min H t)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem slab_join (T k L H i a b c) (u : Continuous f) :
    slab T k L H f i a b + slab T k L H f i b c = slab T k L H f i a c := by
  unfold slab
  split
  · exact run_join _ _ _ (by have r124Fact0 := @localF_cont; fun_prop)
  · exact add_zero _

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem clip_none (h : 0 ≤ x) (b : x ≤ y) (e : z ≤ x) :
    clip z x = clip z y := by
  have a := max_le h e
  rw [clip,clip,min_eq_left a,min_eq_left (a.trans b)]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem clip_all (e : y ≤ z) : clip z y = y :=
  min_eq_right (e.trans (le_max_right _ _))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem slab_zero {L : ℕ} {H : ℝ} (i : ℕ) (l : 0 ≤ x) (c : x ≤ y)
    (u : H ≤ i + x) :
    slab T k L H f i x y = 0 := by
  rw [slab]
  split
  · rw [clip_none l c (by linarith),run_self]
  · rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem slab_whole {L : ℕ} {H : ℝ} (a : L ≤ i) (c : x ≤ y) (u : i+y ≤ H) :
    slab T k L H f i x y = run x y (fun x => localF T k i x * f (i+x)) := by
  rw [slab,ite_eq_left a,clip_all (by linarith),clip_all (by linarith)]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem lowered {L : ℕ} (T : Param) (H t : ℝ) (v : t ≤ max (T.q:ℝ) L) :
    barrier T L H t = max (T.q:ℝ) L :=
  max_eq_left ((min_le_right _ _).trans v)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem slab_rep (T : Param) (k : Bool) (L i : ℕ) (H : ℝ) (f : ℝ → ℝ) :
    slab T k L H f i 0 1 =
    run (barrier T L H i) (barrier T L H (i+1)) (fun x => localCurve T k x * f x) := by
  by_cases e : L ≤ i
  · by_cases u : T.q ≤ i
    · have a : max (T.q:ℝ) L ≤ i := max_le (by exact_mod_cast u) (by exact_mod_cast e)
      by_cases t : H ≤ i
      · rw [slab_zero _ le_rfl zero_le_one (by simpa using t),barrier,barrier,min_eq_left t,
          min_eq_left (t.trans (by linarith)),run_self]
      have c := le_of_not_ge t
      have eq : i + clip (H-i) 1 = min H (i+1) := by
        rw [clip,max_eq_right (by linarith),← min_add_add_left,add_sub_cancel]
      rw [slab,ite_eq_left e,clip_all (show (0:ℝ) ≤ H-i by linarith)]
      have h : (fun x => localF T k i x * f (i+x)) =
          fun x => localCurve T k (i+x) * f (i+x) := by
        funext x
        simp only [localF,ite_eq_right (not_lt.mpr u),localCurve,Q]
      rw [h,run_shift (f:=fun x => localCurve T k x * f x),eq,add_zero,barrier,
        min_eq_right c,max_eq_right a,barrier,max_eq_right (le_min (a.trans c) (by linarith))]
    · have a : (i:ℝ)+1 ≤ max (T.q:ℝ) L :=
        (show (i:ℝ)+1 ≤ T.q by exact_mod_cast (show i+1 ≤ T.q by omega)).trans (le_max_left _ _)
      rw [lowered T H i (by linarith),lowered T H _ a,run_self,slab,ite_eq_left e]
      simp [localF,lt_of_not_ge u,run]
  · have a : (i:ℝ)+1 ≤ max (T.q:ℝ) L :=
      (show (i:ℝ)+1 ≤ L by exact_mod_cast (show i+1 ≤ L by omega)).trans (le_max_right _ _)
    rw [lowered T H i (by linarith),lowered T H _ a,run_self,slab,ite_eq_right e]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem stripe_cells (T : Param) (k : Bool) (L : ℕ) {H : ℝ} (b : H ≤ (T.M:ℝ)+1) (u : Continuous f) :
    stripe T k L H f =
      ∑ i ∈ range (T.M+1), slab T k L H f i 0 1 := by
  let F := fun x => localCurve T k x * f x
  let B := max (T.q:ℝ) L
  let G := fun n : ℕ => run B (barrier T L H n) F
  have h : Continuous F := (lc_cont T k).mul u
  have a (i : ℕ) : slab T k L H f i 0 1 = G (i+1)-G i := by
    rw [slab_rep,eq_sub_iff_add_eq,add_comm]
    unfold G
    rw [Nat.cast_add,Nat.cast_one]
    exact run_join _ _ _ h
  simp only [a,sum_range_sub]
  unfold G
  rw [Nat.cast_zero,lowered T H 0 ((Nat.cast_nonneg _).trans (le_max_left _ _)),
    show run B (max (T.q:ℝ) L) F = 0 from run_self _ _,sub_zero]
  unfold barrier
  rw [Nat.cast_add,Nat.cast_one,min_eq_left b]
  rfl

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeGate
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

variable {o p ι f₀ s L u₀ v₀ : ℕ} {H : ℝ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
structure Zone (x y : ℝ) (z : ℝ) (d : ℕ) : Prop where
  lo : (d:ℝ) ≤ x+z
  hi : y+z ≤ (d:ℝ)+1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def gate (u v : ℕ) (x : ℝ) : ℝ := (u:ℝ)+1-v-x

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Zone.included (h : Zone A B X d) (t : a+i+d ≤ b) : i+B ≤ gate b a X := by
  have g : (a:ℝ)+i+d ≤ b := by exact_mod_cast t
  unfold gate; linarith only [g,h.hi]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Zone.excluded (h : Zone A B X d) (t : ¬ a+i+d ≤ b) : gate b a X ≤ i+A := by
  have g : (b:ℝ)+1 ≤ (a:ℝ)+i+d := by exact_mod_cast (show b+1 ≤ a+i+d by omega)
  unfold gate;linarith only [g,h.lo]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem slab_gate (l : 0 ≤ A) (c : A ≤ B) (z : Zone A B X d)
    (T : Param) (k : Bool) (i L a b : ℕ) (f : ℝ → ℝ) :
    slab T k L (gate b a X) f i A B =
      if L ≤ i ∧ a+i+d ≤ b then run A B (fun t => localF T k i t * f (i+t)) else 0 := by
  by_cases t : L ≤ i
  · by_cases v : a+i+d ≤ b
    · rw [ite_eq_left ⟨t,v⟩,slab_whole t c (z.included v)]
    · rw [ite_eq_right (by tauto),slab_zero i l c (z.excluded v)]
  rw [ite_eq_right (by tauto),slab,ite_eq_right t]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def event (T : Param) (n : ℕ) (w : ℝ) : ℝ := sz T - n - w

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def remCurve (T : Param) (r : Bool) (n : ℕ) (w : ℝ) (t : ℝ) :=
  localCurve T r (event T n w-t)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def boundAt (T : Param) (u a n : ℕ) (x w : ℝ) :=
  min (gate u a x) (event T n w-T.q)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def sliceAt (T : Param) (k r : Bool) (j l s : ℕ) (w A B : ℝ) :=
  run A B fun t => localF T k j t * localF T r l (s-w-t)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
structure Last (A B w : ℝ) (s : ℕ) : Prop where
  lo : (s:ℝ)-1 ≤ A+w
  hi : B+w ≤ s

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Last.included (h : Last A B Y s) (t : n+j+T.q+s ≤ T.M) :
    j+B ≤ event T n Y-T.q := by
  have v : (n:ℝ)+j+T.q+s ≤ T.M := by exact_mod_cast t
  unfold event sz;linarith only [v,h.hi]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Last.excluded (h : Last A B Y s) (t : ¬ n+j+T.q+s ≤ T.M) :
    event T n Y-T.q ≤ j+A := by
  have v : (T.M:ℝ)+1 ≤ (n:ℝ)+j+T.q+s := by exact_mod_cast
    (show T.M+1 ≤ n+j+T.q+s by omega)
  unfold event sz;linarith only [v,h.lo]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem slice_zero {r₀ : Bool} {l : ℕ} (h : l < T.q) : sliceAt T k r₀ j l s Y A B = 0 := by
  simp [sliceAt,localF,h,run]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem slab_pair (l₀ : 0 ≤ A) (c : A ≤ B) (g : Zone A B X d) (e : Last A B Y s)
    (T : Param) (k r : Bool) (L u a n j : ℕ) :
    slab T k L (boundAt T u a n X Y) (remCurve T r n Y) j A B =
      ∑ l ∈ range (T.M+1), if L ≤ j ∧ a+j+d ≤ u ∧ n+j+l+s = T.M then
         sliceAt T k r j l s Y A B else 0 := by
  by_cases t : L ≤ j ∧ a+j+d ≤ u ∧ n+j+T.q+s ≤ T.M
  · obtain ⟨l,v,h⟩ := t
    let m := T.M-(n+j+s)
    have u₀ : n+j+m+s = T.M := by unfold m;omega
    have q₀ : T.q ≤ m := by unfold m;omega
    rw [sum_eq_single_of_mem m (mem_range.mpr (by omega)),ite_eq_left ⟨l,v,u₀⟩,
      boundAt,slab_whole l c (le_min (g.included v) (e.included h))]
    · unfold sliceAt
      congr 1
      funext x
      have h₀ : (n:ℝ)+j+m+s = T.M := by exact_mod_cast u₀
      have w : event T n Y - (j+x) = (m:ℝ)+(s-Y-x) := by
        unfold event sz; linarith
      rw [remCurve,w,localCurve]
      simp only [localF,ite_eq_right (not_lt.mpr q₀),Q]
    intro y _ ne
    rw [ite_eq_right (by omega)]
  · rw [sum_eq_zero]
    · by_cases u' : L ≤ j
      · by_cases r' : a+j+d ≤ u
        · exact slab_zero j l₀ c ((min_le_right _ _).trans (e.excluded (by tauto)))
        · exact slab_zero j l₀ c ((min_le_left _ _).trans (g.excluded r'))
      rw [slab,ite_eq_right u']
    intro m _
    split
    · exact slice_zero (by omega)
    · rfl

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeQuad
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_pow (l r c : ℝ) (n : ℕ) :
    run l r (fun t => c*t^n) = c*((r^(n+1)-l^(n+1))/((n:ℝ)+1)) := by
  rw [run,intervalIntegral.integral_const_mul,integral_pow]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_four (e₀ e₁ e₂ e₃ e₄ : ℝ) {l r w : ℝ} {f : ℝ → ℝ}
    (h : ∀ t, f t = e₀+e₁*t^1+e₂*t^2+e₃*t^3+e₄*t^4)
    (v : (r-l)*e₀+e₁*((r^2-l^2)/2)+e₂*((r^3-l^3)/3)+e₃*((r^4-l^4)/4)+
        e₄*((r^5-l^5)/5) = w) :
    run l r f = w := by
  rw [funext h]
  rw [run_add (by fun_prop) (by fun_prop),run_add (by fun_prop) (by fun_prop),
      run_add (by fun_prop) (by fun_prop),run_add (by fun_prop) (by fun_prop),run_const]
  simp only [run_pow]
  norm_num
  exact v

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def quadratic (a b c d e f g h i j x y z : ℝ) :=
    a+b*x+c*y+d*z+e*x^2+f*y^2+g*z^2+h*x*y+i*x*z+j*y*z

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem region_start (a b c d e f g h i j l r x y : ℝ) :
    run l r (quadratic a b c d e f g h i j x y) =
      (r-l)*(a+b*x+c*y+e*x^2+f*y^2+h*x*y)+
      (d+i*x+j*y)*((r^2-l^2)/2)+g*((r^3-l^3)/3) := by
  apply run_four (a+b*x+c*y+e*x^2+f*y^2+h*x*y) (d+i*x+j*y) g 0 0
  · intro t; unfold quadratic; ring
  · ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeRegions
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem quad_pair (a b c d e f g h i j : ℝ) :
    Face.region .pair (quadratic a b c d e f g h i j) =
    (a + b/2 + c/2 + d/2 + e/3 + f/3 + g/3 + h/4 + i/4 + j/4) := by
  simp only [Face.region,Face.l,Face.h,Face.l',Face.h',region_start]
  have step (x : ℝ) :
      run (0) (1) (fun y => (a + b*x + c*y + d/2 + e*x^2 + f*y^2 + g/3 + h*x*y + i*x/2 + j*y/2)) = (a + b*x + c/2 + d/2 + e*x^2 + f/3 + g/3 + h*x/2 + i*x/2 + j/4) := by
    apply run_four (a + b*x + d/2 + e*x^2 + g/3 + i*x/2) (c + h*x + j/2) (f) (0) (0)
    · intro t; ring
    · ring
  apply run_four (a + c/2 + d/2 + f/3 + g/3 + j/4) (b + h/2 + i/2) (e) (0) (0)
  · intro x
    refine Eq.trans ?_ ((step x).trans ?_)
    · apply congrArg (run _ _); funext y; ring
    · ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem quad_low3 (a b c d e f g h i j : ℝ) :
    Face.region .low3 (quadratic a b c d e f g h i j) =
    (a/2 + b/6 + c/6 + d/4 + e/12 + f/12 + g/6 + h/24 + i/12 + j/12) := by
  simp only [Face.region,Face.l,Face.h,Face.l',Face.h',region_start]
  have step (x : ℝ) :
      run (0) (1 - x) (fun y => (a + b*x + c*y + d/2 + e*x^2 + f*y^2 + g/3 + h*x*y + i*x/2 + j*y/2)) = (-a*x + a - b*x^2 + b*x + c*x^2/2 - c*x + c/2 - d*x/2 + d/2 - e*x^3 + e*x^2 - f*x^3/3 + f*x^2 - f*x + f/3 - g*x/3 + g/3 + h*x^3/2 - h*x^2 + h*x/2 - i*x^2/2 + i*x/2 + j*x^2/4 - j*x/2 + j/4) := by
    apply run_four (a + b*x + d/2 + e*x^2 + g/3 + i*x/2) (c + h*x + j/2) (f) (0) (0)
    · intro t; ring
    · ring
  apply run_four (a + c/2 + d/2 + f/3 + g/3 + j/4) (-a + b - c - d/2 - f - g/3 + h/2 + i/2 - j/2) (-b + c/2 + e + f - h - i/2 + j/4) (-e - f/3 + h/2) (0)
  · intro x
    refine Eq.trans ?_ ((step x).trans ?_)
    · apply congrArg (run _ _); funext y; ring
    · ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem quad_high3 (a b c d e f g h i j : ℝ) :
    Face.region .high3 (quadratic a b c d e f g h i j) =
    (a/2 + b/3 + c/3 + d/4 + e/4 + f/4 + g/6 + 5*h/24 + i/6 + j/6) := by
  simp only [Face.region,Face.l,Face.h,Face.l',Face.h',region_start]
  have step (x : ℝ) :
      run (1 - x) (1) (fun y => (a + b*x + c*y + d/2 + e*x^2 + f*y^2 + g/3 + h*x*y + i*x/2 + j*y/2)) = (a*x + b*x^2 - c*x^2/2 + c*x + d*x/2 + e*x^3 + f*x^3/3 - f*x^2 + f*x + g*x/3 - h*x^3/2 + h*x^2 + i*x^2/2 - j*x^2/4 + j*x/2) := by
    apply run_four (a + b*x + d/2 + e*x^2 + g/3 + i*x/2) (c + h*x + j/2) (f) (0) (0)
    · intro t; ring
    · ring
  apply run_four (0) (a + c + d/2 + f + g/3 + j/2) (b - c/2 - f + h + i/2 - j/4) (e + f/3 - h/2) (0)
  · intro x
    refine Eq.trans ?_ ((step x).trans ?_)
    · apply congrArg (run _ _); funext y; ring
    · ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem quad_low4 (a b c d e f g h i j : ℝ) :
    Face.region .low4 (quadratic a b c d e f g h i j) =
    (a/6 + b/24 + c/24 + d/24 + e/60 + f/60 + g/60 + h/120 + i/120 + j/120) := by
  simp only [Face.region,Face.l,Face.h,Face.l',Face.h',region_start]
  have step (x : ℝ) :
      run (0) (1 - x) (fun y => (-a*x - a*y + a - b*x^2 - b*x*y + b*x - c*x*y - c*y^2 + c*y + d*x^2/2 + d*x*y - d*x + d*y^2/2 - d*y + d/2 - e*x^3 - e*x^2*y + e*x^2 - f*x*y^2 - f*y^3 + f*y^2 - g*x^3/3 - g*x^2*y + g*x^2 - g*x*y^2 + 2*g*x*y - g*x - g*y^3/3 + g*y^2 - g*y + g/3 - h*x^2*y - h*x*y^2 + h*x*y + i*x^3/2 + i*x^2*y - i*x^2 + i*x*y^2/2 - i*x*y + i*x/2 + j*x^2*y/2 + j*x*y^2 - j*x*y + j*y^3/2 - j*y^2 + j*y/2)) = (a*x^2/2 - a*x + a/2 + b*x^3/2 - b*x^2 + b*x/2 - c*x^3/6 + c*x^2/2 - c*x/2 + c/6 - d*x^3/6 + d*x^2/2 - d*x/2 + d/6 + e*x^4/2 - e*x^3 + e*x^2/2 + f*x^4/12 - f*x^3/3 + f*x^2/2 - f*x/3 + f/12 + g*x^4/12 - g*x^3/3 + g*x^2/2 - g*x/3 + g/12 - h*x^4/6 + h*x^3/2 - h*x^2/2 + h*x/6 - i*x^4/6 + i*x^3/2 - i*x^2/2 + i*x/6 + j*x^4/24 - j*x^3/6 + j*x^2/4 - j*x/6 + j/24) := by
    apply run_four (-a*x + a - b*x^2 + b*x + d*x^2/2 - d*x + d/2 - e*x^3 + e*x^2 - g*x^3/3 + g*x^2 - g*x + g/3 + i*x^3/2 - i*x^2 + i*x/2) (-a - b*x - c*x + c + d*x - d - e*x^2 - g*x^2 + 2*g*x - g - h*x^2 + h*x + i*x^2 - i*x + j*x^2/2 - j*x + j/2) (-c + d/2 - f*x + f - g*x + g - h*x + i*x/2 + j*x - j) (-f - g/3 + j/2) (0)
    · intro t; ring
    · ring
  apply run_four (a/2 + c/6 + d/6 + f/12 + g/12 + j/24) (-a + b/2 - c/2 - d/2 - f/3 - g/3 + h/6 + i/6 - j/6) (a/2 - b + c/2 + d/2 + e/2 + f/2 + g/2 - h/2 - i/2 + j/4) (b/2 - c/6 - d/6 - e - f/3 - g/3 + h/2 + i/2 - j/6) (e/2 + f/12 + g/12 - h/6 - i/6 + j/24)
  · intro x
    refine Eq.trans ?_ ((step x).trans ?_)
    · apply congrArg (run _ _); funext y; ring
    · ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem quad_left (a b c d e f g h i j : ℝ) :
    Face.region .left (quadratic a b c d e f g h i j) =
    (a/6 + b/24 + c/12 + d/12 + e/60 + f/20 + g/20 + h/60 + i/60 + j/24) := by
  simp only [Face.region,Face.l,Face.h,Face.l',Face.h',region_start]
  have step (x : ℝ) :
      run (0) (1 - x) (fun y => (a*y + b*x*y + c*y^2 - d*x*y - d*y^2/2 + d*y + e*x^2*y + f*y^3 + g*x^2*y + g*x*y^2 - 2*g*x*y + g*y^3/3 - g*y^2 + g*y + h*x*y^2 - i*x^2*y - i*x*y^2/2 + i*x*y - j*x*y^2 - j*y^3/2 + j*y^2)) = (a*x^2/2 - a*x + a/2 + b*x^3/2 - b*x^2 + b*x/2 - c*x^3/3 + c*x^2 - c*x + c/3 - d*x^3/3 + d*x^2 - d*x + d/3 + e*x^4/2 - e*x^3 + e*x^2/2 + f*x^4/4 - f*x^3 + 3*f*x^2/2 - f*x + f/4 + g*x^4/4 - g*x^3 + 3*g*x^2/2 - g*x + g/4 - h*x^4/3 + h*x^3 - h*x^2 + h*x/3 - i*x^4/3 + i*x^3 - i*x^2 + i*x/3 + 5*j*x^4/24 - 5*j*x^3/6 + 5*j*x^2/4 - 5*j*x/6 + 5*j/24) := by
    apply run_four (0) (a + b*x - d*x + d + e*x^2 + g*x^2 - 2*g*x + g - i*x^2 + i*x) (c - d/2 + g*x - g + h*x - i*x/2 - j*x + j) (f + g/3 - j/2) (0)
    · intro t; ring
    · ring
  apply run_four (a/2 + c/3 + d/3 + f/4 + g/4 + 5*j/24) (-a + b/2 - c - d - f - g + h/3 + i/3 - 5*j/6) (a/2 - b + c + d + e/2 + 3*f/2 + 3*g/2 - h - i + 5*j/4) (b/2 - c/3 - d/3 - e - f - g + h + i - 5*j/6) (e/2 + f/4 + g/4 - h/3 - i/3 + 5*j/24)
  · intro x
    refine Eq.trans ?_ ((step x).trans ?_)
    · apply congrArg (run _ _); funext y; ring
    · ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem quad_ac (a b c d e f g h i j : ℝ) :
    Face.region .ac (quadratic a b c d e f g h i j) =
    (a/6 + b/12 + c/24 + d/8 + e/20 + f/60 + g/10 + h/60 + 7*i/120 + j/30) := by
  simp only [Face.region,Face.l,Face.h,Face.l',Face.h',region_start]
  have step (x : ℝ) :
      run (0) (1 - x) (fun y => (a*x + b*x^2 + c*x*y - d*x^2/2 + d*x + e*x^3 + f*x*y^2 + g*x^3/3 - g*x^2 + g*x + h*x^2*y - i*x^3/2 + i*x^2 - j*x^2*y/2 + j*x*y)) = (-a*x^2 + a*x - b*x^3 + b*x^2 + c*x^3/2 - c*x^2 + c*x/2 + d*x^3/2 - 3*d*x^2/2 + d*x - e*x^4 + e*x^3 - f*x^4/3 + f*x^3 - f*x^2 + f*x/3 - g*x^4/3 + 4*g*x^3/3 - 2*g*x^2 + g*x + h*x^4/2 - h*x^3 + h*x^2/2 + i*x^4/2 - 3*i*x^3/2 + i*x^2 - j*x^4/4 + j*x^3 - 5*j*x^2/4 + j*x/2) := by
    apply run_four (a*x + b*x^2 - d*x^2/2 + d*x + e*x^3 + g*x^3/3 - g*x^2 + g*x - i*x^3/2 + i*x^2) (c*x + h*x^2 - j*x^2/2 + j*x) (f*x) (0) (0)
    · intro t; ring
    · ring
  apply run_four (0) (a + c/2 + d + f/3 + g + j/2) (-a + b - c - 3*d/2 - f - 2*g + h/2 + i - 5*j/4) (-b + c/2 + d/2 + e + f + 4*g/3 - h - 3*i/2 + j) (-e - f/3 - g/3 + h/2 + i/2 - j/4)
  · intro x
    refine Eq.trans ?_ ((step x).trans ?_)
    · apply congrArg (run _ _); funext y; ring
    · ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem quad_ab (a b c d e f g h i j : ℝ) :
    Face.region .ab (quadratic a b c d e f g h i j) =
    (a/6 + b/12 + c/8 + d/24 + e/20 + f/10 + g/60 + 7*h/120 + i/60 + j/30) := by
  simp only [Face.region,Face.l,Face.h,Face.l',Face.h',region_start]
  have step (x : ℝ) :
      run (1 - x) (1) (fun y => (-a*x + a - b*x^2 + b*x - c*x*y + c*y + d*x^2/2 - d*x + d/2 - e*x^3 + e*x^2 - f*x*y^2 + f*y^2 - g*x^3/3 + g*x^2 - g*x + g/3 - h*x^2*y + h*x*y + i*x^3/2 - i*x^2 + i*x/2 + j*x^2*y/2 - j*x*y + j*y/2)) = (-a*x^2 + a*x - b*x^3 + b*x^2 + c*x^3/2 - 3*c*x^2/2 + c*x + d*x^3/2 - d*x^2 + d*x/2 - e*x^4 + e*x^3 - f*x^4/3 + 4*f*x^3/3 - 2*f*x^2 + f*x - g*x^4/3 + g*x^3 - g*x^2 + g*x/3 + h*x^4/2 - 3*h*x^3/2 + h*x^2 + i*x^4/2 - i*x^3 + i*x^2/2 - j*x^4/4 + j*x^3 - 5*j*x^2/4 + j*x/2) := by
    apply run_four (-a*x + a - b*x^2 + b*x + d*x^2/2 - d*x + d/2 - e*x^3 + e*x^2 - g*x^3/3 + g*x^2 - g*x + g/3 + i*x^3/2 - i*x^2 + i*x/2) (-c*x + c - h*x^2 + h*x + j*x^2/2 - j*x + j/2) (-f*x + f) (0) (0)
    · intro t; ring
    · ring
  apply run_four (0) (a + c + d/2 + f + g/3 + j/2) (-a + b - 3*c/2 - d - 2*f - g + h + i/2 - 5*j/4) (-b + c/2 + d/2 + e + 4*f/3 + g - 3*h/2 - i + j) (-e - f/3 - g/3 + h/2 + i/2 - j/4)
  · intro x
    refine Eq.trans ?_ ((step x).trans ?_)
    · apply congrArg (run _ _); funext y; ring
    · ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem quad_right (a b c d e f g h i j : ℝ) :
    Face.region .right (quadratic a b c d e f g h i j) =
    (a/6 + b/8 + c/12 + d/12 + e/10 + f/20 + g/20 + 7*h/120 + 7*i/120 + j/24) := by
  simp only [Face.region,Face.l,Face.h,Face.l',Face.h',region_start]
  have step (x : ℝ) :
      run (1 - x) (1) (fun y => (-a*y + a - b*x*y + b*x - c*y^2 + c*y + d*x*y - d*x + d*y^2/2 - 2*d*y + 3*d/2 - e*x^2*y + e*x^2 - f*y^3 + f*y^2 - g*x^2*y + g*x^2 - g*x*y^2 + 4*g*x*y - 3*g*x - g*y^3/3 + 2*g*y^2 - 4*g*y + 7*g/3 - h*x*y^2 + h*x*y + i*x^2*y - i*x^2 + i*x*y^2/2 - 2*i*x*y + 3*i*x/2 + j*x*y^2 - j*x*y + j*y^3/2 - 2*j*y^2 + 3*j*y/2)) = (a*x^2/2 + b*x^3/2 - c*x^3/3 + c*x^2/2 - d*x^3/3 + d*x^2/2 + e*x^4/2 + f*x^4/4 - 2*f*x^3/3 + f*x^2/2 + g*x^4/4 - 2*g*x^3/3 + g*x^2/2 - h*x^4/3 + h*x^3/2 - i*x^4/3 + i*x^3/2 + 5*j*x^4/24 - 2*j*x^3/3 + j*x^2/2) := by
    apply run_four (a + b*x - d*x + 3*d/2 + e*x^2 + g*x^2 - 3*g*x + 7*g/3 - i*x^2 + 3*i*x/2) (-a - b*x + c + d*x - 2*d - e*x^2 - g*x^2 + 4*g*x - 4*g + h*x + i*x^2 - 2*i*x - j*x + 3*j/2) (-c + d/2 + f - g*x + 2*g - h*x + i*x/2 + j*x - 2*j) (-f - g/3 + j/2) (0)
    · intro t; ring
    · ring
  apply run_four (0) (0) (a/2 + c/2 + d/2 + f/2 + g/2 + j/2) (b/2 - c/3 - d/3 - 2*f/3 - 2*g/3 + h/2 + i/2 - 2*j/3) (e/2 + f/4 + g/4 - h/3 - i/3 + 5*j/24)
  · intro x
    refine Eq.trans ?_ ((step x).trans ?_)
    · apply congrArg (run _ _); funext y; ring
    · ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem quad_high4 (a b c d e f g h i j : ℝ) :
    Face.region .high4 (quadratic a b c d e f g h i j) =
    (a/6 + b/8 + c/8 + d/8 + e/10 + f/10 + g/10 + 11*h/120 + 11*i/120 + 11*j/120) := by
  simp only [Face.region,Face.l,Face.h,Face.l',Face.h',region_start]
  have step (x : ℝ) :
      run (1 - x) (1) (fun y => (a*x + a*y - a + b*x^2 + b*x*y - b*x + c*x*y + c*y^2 - c*y - d*x^2/2 - d*x*y + 2*d*x - d*y^2/2 + 2*d*y - 3*d/2 + e*x^3 + e*x^2*y - e*x^2 + f*x*y^2 + f*y^3 - f*y^2 + g*x^3/3 + g*x^2*y - 2*g*x^2 + g*x*y^2 - 4*g*x*y + 4*g*x + g*y^3/3 - 2*g*y^2 + 4*g*y - 7*g/3 + h*x^2*y + h*x*y^2 - h*x*y - i*x^3/2 - i*x^2*y + 2*i*x^2 - i*x*y^2/2 + 2*i*x*y - 3*i*x/2 - j*x^2*y/2 - j*x*y^2 + 2*j*x*y - j*y^3/2 + 2*j*y^2 - 3*j*y/2)) = (a*x^2/2 + b*x^3/2 - c*x^3/6 + c*x^2/2 - d*x^3/6 + d*x^2/2 + e*x^4/2 + f*x^4/12 - f*x^3/3 + f*x^2/2 + g*x^4/12 - g*x^3/3 + g*x^2/2 - h*x^4/6 + h*x^3/2 - i*x^4/6 + i*x^3/2 + j*x^4/24 - j*x^3/3 + j*x^2/2) := by
    apply run_four (a*x - a + b*x^2 - b*x - d*x^2/2 + 2*d*x - 3*d/2 + e*x^3 - e*x^2 + g*x^3/3 - 2*g*x^2 + 4*g*x - 7*g/3 - i*x^3/2 + 2*i*x^2 - 3*i*x/2) (a + b*x + c*x - c - d*x + 2*d + e*x^2 + g*x^2 - 4*g*x + 4*g + h*x^2 - h*x - i*x^2 + 2*i*x - j*x^2/2 + 2*j*x - 3*j/2) (c - d/2 + f*x - f + g*x - 2*g + h*x - i*x/2 - j*x + 2*j) (f + g/3 - j/2) (0)
    · intro t; ring
    · ring
  apply run_four (0) (0) (a/2 + c/2 + d/2 + f/2 + g/2 + j/2) (b/2 - c/6 - d/6 - f/3 - g/3 + h/2 + i/2 - j/3) (e/2 + f/12 + g/12 - h/6 - i/6 + j/24)
  · intro x
    refine Eq.trans ?_ ((step x).trans ?_)
    · apply congrArg (run _ _); funext y; ring
    · ring
  · ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeFoil
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def foil (a b c d e f g h i j k l m n p : ℝ) (u : Spot) :=
  let x := coord u.1
  let y := coord u.2.1
  let z := coord u.2.2.1
  let w := coord u.2.2.2
  a+b*x+c*y+d*z+e*w+f*x^2+g*y^2+h*z^2+i*w^2+j*x*y+k*x*z+l*x*w+m*y*z+n*y*w+p*z*w

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem foil_pair (a b c d e f g h i j k l m n p : ℝ) :
    120 * Face.test .pair (foil a b c d e f g h i j k l m n p) = (120*a - 120*d - 120*e + 40*f + 40*g + 120*h + 120*i - 40*j + 120*p) := by
  have g₀ : (fun x y z => foil a b c d e f g h i j k l m n p (Face.spot .pair x y z)) =
      quadratic (a - b + c - d - e + f + g + h + i - j + k + l - m - n + p) (2*b - 2*c - 4*f - 4*g + 4*j - 2*k - 2*l + 2*m + 2*n) (0) (0) (4*f + 4*g - 4*j) (0) (0) (0) (0) (0) := by
    funext x y z
    simp only [Face.spot,foil,coord,quadratic]
    ring
  rw [Face.test,g₀,quad_pair]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem foil_low3 (a b c d e f g h i j k l m n p : ℝ) :
    120 * Face.test .low3 (foil a b c d e f g h i j k l m n p) = (60*a - 20*b - 20*c - 20*d - 60*e + 20*f + 20*g + 20*h + 60*i + 20*l + 20*n + 20*p) := by
  have g₀ : (fun x y z => foil a b c d e f g h i j k l m n p (Face.spot .low3 x y z)) =
      quadratic (a - b - c + d - e + f + g + h + i + j - k + l - m + n - p) (2*b - 2*d - 4*f - 4*h - 2*j + 4*k - 2*l + 2*m + 2*p) (2*c - 2*d - 4*g - 4*h - 2*j + 2*k + 4*m - 2*n + 2*p) (0) (4*f + 4*h - 4*k) (4*g + 4*h - 4*m) (0) (8*h + 4*j - 4*k - 4*m) (0) (0) := by
    funext x y z
    simp only [Face.spot,foil,coord,quadratic,Face.carry,Nat.cast_one]
    ring
  rw [Face.test,g₀,quad_low3]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem foil_high3 (a b c d e f g h i j k l m n p : ℝ) :
    120 * Face.test .high3 (foil a b c d e f g h i j k l m n p) = (60*a + 20*b + 20*c + 20*d - 60*e + 20*f + 20*g + 20*h + 60*i - 20*l - 20*n - 20*p) := by
  have g₀ : (fun x y z => foil a b c d e f g h i j k l m n p (Face.spot .high3 x y z)) =
      quadratic (a - b - c + 3*d - e + f + g + 9*h + i + j - 3*k + l - 3*m + n - 3*p) (2*b - 2*d - 4*f - 12*h - 2*j + 8*k - 2*l + 2*m + 2*p) (2*c - 2*d - 4*g - 12*h - 2*j + 2*k + 8*m - 2*n + 2*p) (0) (4*f + 4*h - 4*k) (4*g + 4*h - 4*m) (0) (8*h + 4*j - 4*k - 4*m) (0) (0) := by
    funext x y z
    simp only [Face.spot,foil,coord,quadratic,Face.carry,Nat.cast_ofNat]
    ring
  rw [Face.test,g₀,quad_high3]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem foil_low4 (a b c d e f g h i j k l m n p : ℝ) :
    120 * Face.test .low4 (foil a b c d e f g h i j k l m n p) = (20*a - 10*b - 10*c - 10*d - 10*e + 8*f + 8*g + 8*h + 8*i + 4*j + 4*k + 4*l + 4*m + 4*n + 4*p) := by
  have g₀ : (fun x y z => foil a b c d e f g h i j k l m n p (Face.spot .low4 x y z)) =
      quadratic (a - b - c - d + e + f + g + h + i + j + k - l + m - n - p) (2*b - 2*e - 4*f - 4*i - 2*j - 2*k + 4*l + 2*n + 2*p) (2*c - 2*e - 4*g - 4*i - 2*j + 2*l - 2*m + 4*n + 2*p) (2*d - 2*e - 4*h - 4*i - 2*k + 2*l - 2*m + 2*n + 4*p) (4*f + 4*i - 4*l) (4*g + 4*i - 4*n) (4*h + 4*i - 4*p) (8*i + 4*j - 4*l - 4*n) (8*i + 4*k - 4*l - 4*p) (8*i + 4*m - 4*n - 4*p) := by
    funext x y z
    simp only [Face.spot,foil,coord,quadratic,Face.carry,Nat.cast_one]
    ring
  rw [Face.test,g₀,quad_low4]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem foil_left (a b c d e f g h i j k l m n p : ℝ) :
    120 * Face.test .left (foil a b c d e f g h i j k l m n p) = (20*a - 10*b + 10*e + 8*f + 4*g + 4*h + 8*i - 2*j - 2*k - 4*l - 2*n - 2*p) := by
  have g₀ : (fun x y z => foil a b c d e f g h i j k l m n p (Face.spot .left x y z)) =
      quadratic (a - b - c - d + 3*e + f + g + h + 9*i + j + k - 3*l + m - 3*n - 3*p) (2*b - 2*e - 4*f - 12*i - 2*j - 2*k + 8*l + 2*n + 2*p) (2*c - 2*e - 4*g - 12*i - 2*j + 2*l - 2*m + 8*n + 2*p) (2*d - 2*e - 4*h - 12*i - 2*k + 2*l - 2*m + 2*n + 8*p) (4*f + 4*i - 4*l) (4*g + 4*i - 4*n) (4*h + 4*i - 4*p) (8*i + 4*j - 4*l - 4*n) (8*i + 4*k - 4*l - 4*p) (8*i + 4*m - 4*n - 4*p) := by
    funext x y z
    simp only [Face.spot,foil,coord,quadratic,Face.carry,Nat.cast_ofNat]
    ring
  rw [Face.test,g₀,quad_left]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem foil_ac (a b c d e f g h i j k l m n p : ℝ) :
    120 * Face.test .ac (foil a b c d e f g h i j k l m n p) = (20*a - 10*c + 10*d + 4*f + 8*g + 8*h + 4*i - 2*j - 2*k - 4*m - 2*n - 2*p) := by
  have g₀ : (fun x y z => foil a b c d e f g h i j k l m n p (Face.spot .ac x y z)) =
      quadratic (a - b - c - d + 3*e + f + g + h + 9*i + j + k - 3*l + m - 3*n - 3*p) (2*b - 2*e - 4*f - 12*i - 2*j - 2*k + 8*l + 2*n + 2*p) (2*c - 2*e - 4*g - 12*i - 2*j + 2*l - 2*m + 8*n + 2*p) (2*d - 2*e - 4*h - 12*i - 2*k + 2*l - 2*m + 2*n + 8*p) (4*f + 4*i - 4*l) (4*g + 4*i - 4*n) (4*h + 4*i - 4*p) (8*i + 4*j - 4*l - 4*n) (8*i + 4*k - 4*l - 4*p) (8*i + 4*m - 4*n - 4*p) := by
    funext x y z
    simp only [Face.spot,foil,coord,quadratic,Face.carry,Nat.cast_ofNat]
    ring
  rw [Face.test,g₀,quad_ac]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem foil_ab (a b c d e f g h i j k l m n p : ℝ) :
    120 * Face.test .ab (foil a b c d e f g h i j k l m n p) = (20*a + 10*c - 10*d + 4*f + 8*g + 8*h + 4*i - 2*j - 2*k - 4*m - 2*n - 2*p) := by
  have g₀ : (fun x y z => foil a b c d e f g h i j k l m n p (Face.spot .ab x y z)) =
      quadratic (a - b - c - d + 3*e + f + g + h + 9*i + j + k - 3*l + m - 3*n - 3*p) (2*b - 2*e - 4*f - 12*i - 2*j - 2*k + 8*l + 2*n + 2*p) (2*c - 2*e - 4*g - 12*i - 2*j + 2*l - 2*m + 8*n + 2*p) (2*d - 2*e - 4*h - 12*i - 2*k + 2*l - 2*m + 2*n + 8*p) (4*f + 4*i - 4*l) (4*g + 4*i - 4*n) (4*h + 4*i - 4*p) (8*i + 4*j - 4*l - 4*n) (8*i + 4*k - 4*l - 4*p) (8*i + 4*m - 4*n - 4*p) := by
    funext x y z
    simp only [Face.spot,foil,coord,quadratic,Face.carry,Nat.cast_ofNat]
    ring
  rw [Face.test,g₀,quad_ab]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem foil_right (a b c d e f g h i j k l m n p : ℝ) :
    120 * Face.test .right (foil a b c d e f g h i j k l m n p) = (20*a + 10*b - 10*e + 8*f + 4*g + 4*h + 8*i - 2*j - 2*k - 4*l - 2*n - 2*p) := by
  have g₀ : (fun x y z => foil a b c d e f g h i j k l m n p (Face.spot .right x y z)) =
      quadratic (a - b - c - d + 3*e + f + g + h + 9*i + j + k - 3*l + m - 3*n - 3*p) (2*b - 2*e - 4*f - 12*i - 2*j - 2*k + 8*l + 2*n + 2*p) (2*c - 2*e - 4*g - 12*i - 2*j + 2*l - 2*m + 8*n + 2*p) (2*d - 2*e - 4*h - 12*i - 2*k + 2*l - 2*m + 2*n + 8*p) (4*f + 4*i - 4*l) (4*g + 4*i - 4*n) (4*h + 4*i - 4*p) (8*i + 4*j - 4*l - 4*n) (8*i + 4*k - 4*l - 4*p) (8*i + 4*m - 4*n - 4*p) := by
    funext x y z
    simp only [Face.spot,foil,coord,quadratic,Face.carry,Nat.cast_ofNat]
    ring
  rw [Face.test,g₀,quad_right]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem foil_high4 (a b c d e f g h i j k l m n p : ℝ) :
    120 * Face.test .high4 (foil a b c d e f g h i j k l m n p) = (20*a + 10*b + 10*c + 10*d + 10*e + 8*f + 8*g + 8*h + 8*i + 4*j + 4*k + 4*l + 4*m + 4*n + 4*p) := by
  have g₀ : (fun x y z => foil a b c d e f g h i j k l m n p (Face.spot .high4 x y z)) =
      quadratic (a - b - c - d + 5*e + f + g + h + 25*i + j + k - 5*l + m - 5*n - 5*p) (2*b - 2*e - 4*f - 20*i - 2*j - 2*k + 12*l + 2*n + 2*p) (2*c - 2*e - 4*g - 20*i - 2*j + 2*l - 2*m + 12*n + 2*p) (2*d - 2*e - 4*h - 20*i - 2*k + 2*l - 2*m + 2*n + 12*p) (4*f + 4*i - 4*l) (4*g + 4*i - 4*n) (4*h + 4*i - 4*p) (8*i + 4*j - 4*l - 4*n) (8*i + 4*k - 4*l - 4*p) (8*i + 4*m - 4*n - 4*p) := by
    funext x y z
    simp only [Face.spot,foil,coord,quadratic,Face.carry,Nat.cast_ofNat]
    ring
  rw [Face.test,g₀,quad_high4]
  ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeSurface
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def table (p q r s : Col) (u : Spot) :=
  ((tag p u.1).mul (tag q u.2.1)).mul ((tag r u.2.2.1).mul (tag s u.2.2.2))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def proxy (p q r s : Col) (u : Spot) := (table p q r s u).head

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def tile (f g h k : ℝ → ℝ) (u : Spot) :=
  (f u.1*g u.2.1)*(h u.2.2.1*k u.2.2.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def formula (p q r s : Col) : Spot → ℝ :=
  foil
    ((p .ix0:ℝ)*(q .ix0:ℝ)*(r .ix0:ℝ)*(s .ix0:ℝ))
    ((p .ix1:ℝ)*(q .ix0:ℝ)*(r .ix0:ℝ)*(s .ix0:ℝ))
    ((p .ix0:ℝ)*(q .ix1:ℝ)*(r .ix0:ℝ)*(s .ix0:ℝ))
    ((p .ix0:ℝ)*(q .ix0:ℝ)*(r .ix1:ℝ)*(s .ix0:ℝ))
    ((p .ix0:ℝ)*(q .ix0:ℝ)*(r .ix0:ℝ)*(s .ix1:ℝ))
    ((p .ix2:ℝ)*(q .ix0:ℝ)*(r .ix0:ℝ)*(s .ix0:ℝ))
    ((p .ix0:ℝ)*(q .ix2:ℝ)*(r .ix0:ℝ)*(s .ix0:ℝ))
    ((p .ix0:ℝ)*(q .ix0:ℝ)*(r .ix2:ℝ)*(s .ix0:ℝ))
    ((p .ix0:ℝ)*(q .ix0:ℝ)*(r .ix0:ℝ)*(s .ix2:ℝ))
    ((p .ix1:ℝ)*(q .ix1:ℝ)*(r .ix0:ℝ)*(s .ix0:ℝ))
    ((p .ix1:ℝ)*(q .ix0:ℝ)*(r .ix1:ℝ)*(s .ix0:ℝ))
    ((p .ix1:ℝ)*(q .ix0:ℝ)*(r .ix0:ℝ)*(s .ix1:ℝ))
    ((p .ix0:ℝ)*(q .ix1:ℝ)*(r .ix1:ℝ)*(s .ix0:ℝ))
    ((p .ix0:ℝ)*(q .ix1:ℝ)*(r .ix0:ℝ)*(s .ix1:ℝ))
    ((p .ix0:ℝ)*(q .ix0:ℝ)*(r .ix1:ℝ)*(s .ix1:ℝ))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Face.admissible (d : Face) (r s : Col) : Prop :=
  match d with
  | .pair => r = flat ∧ s = flat
  | .low3 | .high3 => s = flat
  | _ => True

variable {p q₀ r₀ s : Col}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem proxy_eq (p q r s) : proxy p q r s = formula p q r s := by
  funext u
  simp only [proxy,table,Band.head,Band.mul,tag,formula,foil]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem table_used (p q r s u) : (table p q r s u).cash = (used p q r s:ℝ) := by
  simp only [table,Band.cash,Band.mul,tag,used,mono,singles,doubles,Int.cast_add,Int.cast_mul]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem table_stock (p q r s u) : (table p q r s u).E = (stock p q r s:ℝ) := by
  simp only [table,Band.mul,tag,stock,mono,Int.cast_mul]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem test_const (d : Face) (c : ℝ) : 120 * d.test (fun _ => c) = d.size*c := by
  have e : (fun _ : Spot => c) = foil c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by funext; simp [foil]
  rw [e]
  cases d <;> simp [foil_pair,foil_low3,foil_high3,foil_low4,foil_high4,foil_left,foil_ab,foil_ac,foil_right,Face.size]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem test_proxy {q r : Col} (d : Face) (e : d.admissible r s) :
    120 * d.test (proxy p q r s) = (center d p q r s:ℝ) := by
  rw [proxy_eq,formula]
  cases d <;> simp only [Face.admissible] at e
  · obtain ⟨rfl,rfl⟩ := e
    rw [foil_pair]
    simp [center,mono,singles,doubles,flat,Segment.col]; ring
  · subst s
    rw [foil_low3]
    simp [center,mono,singles,flat,Segment.col]; ring
  · subst s
    rw [foil_high3]
    simp [center,mono,singles,flat,Segment.col]; ring
  all_goals
    simp only [foil_low4,foil_high4,foil_left,foil_ac,foil_ab,foil_right]
    simp [center,quart,central,mono,singles,doubles]
    ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem proxy_cont (p q r s) : Continuous (proxy p q r s) := by
  unfold proxy table Band.head Band.mul tag coord
  dsimp only
  fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem face_close {q r : Col} {h k : ℝ → ℝ}
    (u : Strip f p) (v : Strip g q) (w : Strip h r) (t : Strip k s)
    (d : Face) (a : d.admissible r s) :
    Close (120*d.test (tile f g h k)) (fun m => value m d p q r s) := by
  have b (z : Spot) (e : In z) : (table p q r s z).Fits (tile f g h k z) :=
    ((u.fits z.1 e.1.1 e.1.2).prod (v.fits z.2.1 e.2.1.1 e.2.1.2)).prod
      ((w.fits z.2.2.1 e.2.2.1.1 e.2.2.1.2).prod (t.fits z.2.2.2 e.2.2.2.1 e.2.2.2.2))
  have cont : Continuous (tile f g h k) := by
    have hu := u.cont
    have hv := v.cont
    have hw := w.cont
    have ht := t.cont
    unfold tile
    fun_prop
  have r₁ := d.limit_test (C:=(stock p q r s:ℝ)-(used p q r s:ℝ)) cont
    (proxy_cont p q r s) (fun z e => by
      rw [← table_stock p q r s z,← table_used p q r s z];exact (b z e).rem)
  have r₂ := d.limit_test (C:=(used p q r s:ℝ)) (proxy_cont p q r s)
    (continuous_const (y:=(0:ℝ))) (fun z e => by
      rw [sub_zero,← table_used p q r s z];exact (b z e).head)
  have r₃ := (b (0,0,0,0) (by simp [In])).head
  rw [table_used] at r₃
  have p₀ := (abs_nonneg _).trans r₃
  have g₀ := mul_le_mul_of_nonneg_left p₀ (show (0:ℝ) ≤ d.size by cases d <;> norm_num [Face.size])
  replace r₁ := mul_le_mul_of_nonneg_left r₁ (by norm_num : (0:ℝ) ≤ 120)
  replace r₂ := mul_le_mul_of_nonneg_left r₂ (by norm_num : (0:ℝ) ≤ 120)
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 120 by norm_num),← abs_mul,mul_sub,test_proxy d a,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 120),test_const] at r₁
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 120 by norm_num),← abs_mul,mul_sub,test_proxy d a,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 120),test_const,test_const,mul_zero,sub_zero] at r₂
  have c : 0 ≤ (d.size:ℝ)*((stock p q r s:ℝ)-(used p q r s:ℝ)) := (abs_nonneg _).trans r₁
  constructor
  · simpa only [value,debt,Int.cast_mul,Int.cast_sub] using r₁
  · simp only [value]
    have e := r₂.trans (show (d.size:ℝ)*(used p q r s:ℝ) ≤ d.size*(stock p q r s:ℝ)
       by linarith only [c])
    exact_mod_cast e
  · simp only [value,debt]
    have e : |(d.size:ℝ)*((stock p q r s:ℝ)-(used p q r s:ℝ))| ≤ d.size*(stock p q r s:ℝ) := by
      rw [abs_of_nonneg c];linarith only [g₀]
    exact_mod_cast e

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeSites
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
inductive Site | ad | bd | cd | bc | abd | acd | bcd | abc | abcd
deriving DecidableEq, Repr

namespace Site
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def useA : Site → Bool
  | .ad | .abd | .acd | .abc | .abcd => true
  | _ => false

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def useB : Site → Bool
  | .bd | .bc | .abd | .bcd | .abc | .abcd => true
  | _ => false

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def useC : Site → Bool
  | .cd | .bc | .acd | .bcd | .abc | .abcd => true
  | _ => false

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def useD : Site → Bool
  | .ad | .bd | .cd | .abd | .acd | .bcd | .abcd => true
  | _ => false

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def allowed : Site → Face → Prop
  | .ad,  .pair => True
  | .bd,  .pair => True
  | .cd,  .pair => True
  | .bc,  .pair => True
  | .abd,  .low3 | .abd, .high3 => True
  | .acd,  .low3 | .acd, .high3 => True
  | .bcd,  .low3 | .bcd, .high3 => True
  | .abc,  .low3 | .abc, .high3 => True
  | .abcd,  .low4 | .abcd, .high4 | .abcd, .left | .abcd, .ab | .abcd, .ac | .abcd, .right => True
  | _,_ => False

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def select (j : Site) (A B C D : ℝ → ℝ) : Spot → ℝ :=
  let O := fixed precision
  match j with
  | .ad => tile A D O O
  | .bd => tile B D O O
  | .cd => tile C D O O
  | .bc => tile B C O O
  | .abd => tile A B D O
  | .acd => tile A C D O
  | .bcd => tile B C D O
  | .abc => tile A B C O
  | .abcd => tile A B C D

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def leftShift (j : Site) (f : Face) : ℕ :=
  if j.useA && j.useB then
    match f with
    | .high3 | .high4 | .ab | .right => 1
    | _ => 0
  else 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def rightShift (j : Site) (f : Face) : ℕ :=
  if j.useA && j.useC then
    match f with
    | .high3 | .high4 | .ac | .right => 1
    | _ => 0
  else 0

end Site

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
abbrev Rail := ℕ → ℕ → ℝ

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def scope (M : ℕ) (u : Bool) : Finset ℕ := if u then range (M+1) else {0}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem scope_le {e} (h : i ∈ scope m e) : i ≤ m := by
  cases e <;> simp [scope] at h <;> omega

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def page (T : Param) (s : Site) (f : Face) (i j k l : ℕ) :=
  f.test (s.select (localF T true i) (localF T false j)
    (localF T false k) (localF T true l))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def piece (T : Param) (X : Rail) (s : Site) (f : Face) (i j k l : ℕ) :=
  if i+j+k+l+f.carry = T.M then
    X (i+j+s.leftShift f) (i+k+s.rightShift f) * page T s f i j k l else 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def panel (T : Param) (X : Rail) (s : Site) (f : Face) (i : ℕ) :=
  ∑ j ∈ scope T.M s.useB, ∑ k ∈ scope T.M s.useC, ∑ l ∈ scope T.M s.useD,
    piece T X s f i j k l

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def sheets (T : Param) (X : Rail) (s : Site) (f : Face) :=
  ∑ i ∈ scope T.M s.useA, panel T X s f i

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def bottomRows {α : Type} [Add α] (F : Site → Face → α) :=
  F .bd .pair + F .cd .pair + F .bc .pair + F .bcd .low3 + F .bcd .high3

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def topRows {α : Type} [Add α] (F : Site → Face → α) :=
  (F .ad .pair + F .abd .low3 + F .acd .low3 + F .abc .low3 + F .abcd .low4) +
  (F .abd .high3 + F .acd .high3 + F .abc .high3 +
   F .abcd .left + F .abcd .ab + F .abcd .ac + F .abcd .right + F .abcd .high4)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def pages {α : Type} [Add α] (F : Site → Face → α) := bottomRows F + topRows F

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def catalogue (T : Param) (X : Rail) := pages (sheets T X)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def atZero (T : Param) := (precision:ℝ)^3 * localF T true T.M 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def total (T : Param) (X : Rail) := X 0 0 * atZero T + catalogue T X

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def plug (active : Bool) (p : Col) : Col := if active then p else flat

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def sample (T : Param) (k : Bool) (i : ℕ) := (trace T.q k T.M).getD i blank

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def baseValue (T : Param) (s : Site) (f : Face) (i j k l : ℕ) : Palette :=
  fun m => value m f (plug s.useA (sample T true i).col)
      (plug s.useB (sample T false j).col) (plug s.useC (sample T false k).col)
      (plug s.useD (sample T true l).col)

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeMask
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def mask (P : Prop) (x : ℝ) : ℝ := if P then x else 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem mask_eq (P : Prop) [Decidable P] (x : ℝ) :
    (if P then x else 0) = mask P x := by unfold mask; split <;> simp_all

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem mask_add (P : Prop) (x y : ℝ) :
    mask P (x+y) = mask P x + mask P y := by by_cases h : P <;> simp [mask,h]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem scale_mask (P : Prop) (k x : ℝ) :
    k * mask P x = mask P (k*x) := by by_cases h : P <;> simp [mask,h]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem mask_mask (P R : Prop) (x : ℝ) :
    mask P (mask R x) = mask (P ∧ R) x := by by_cases h : P <;> simp [mask,h]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem mask_sum {ι : Type} (P : Prop) (s : Finset ι) (f : ι → ℝ) :
    mask P (∑ i ∈ s, f i) = ∑ i ∈ s, mask P (f i) := by
  by_cases h : P <;> simp [mask,h]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_mask (P : Prop) (f : ℝ → ℝ) (x y) :
    run x y (fun t => mask P (f t)) = mask P (run x y f) := by
  by_cases h : P <;> simp [mask,h,run]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem mask_cont {Z : Type} [TopologicalSpace Z] {f : Z → ℝ} (P : Prop)
    (e : Continuous f) : Continuous (fun z => mask P (f z)) := by
  by_cases h : P <;> simp [mask,h,e,continuous_const]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem mask_ext (P R : Prop) (e : P ↔ R) (v : P → x=y) : mask P x = mask R y := by
  by_cases h : P
  · simp [mask,h,e.mp h,v h]
  · simp [mask,h,mt e.mpr h]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def rect (u v : ℕ) : Rail := fun a b => if a ≤ u ∧ b ≤ v then 1 else 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem piece_rect (T : Param) (u v : ℕ) (s : Site) (f : Face) (i j k l : ℕ) :
    piece T (rect u v) s f i j k l =
      mask (i+j+k+l+f.carry = T.M ∧ i+j+s.leftShift f ≤ u ∧ i+k+s.rightShift f ≤ v)
        (page T s f i j k l) := by
  simp only [piece,rect,mask]
  split_ifs <;> simp_all

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def row (T : Param) (k r : Bool) (L u a n j : ℕ) (X Y A B : ℝ) :=
  slab T k L (boundAt T u a n X Y) (remCurve T r n Y) j A B

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem row_join (T k r L u a n j X Y A B C) :
    row T k r L u a n j X Y A B + row T k r L u a n j X Y B C =
      row T k r L u a n j X Y A C := by
  apply slab_join
  unfold remCurve
  have r124Fact0 := @lc_cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem row_eq {s : ℕ} (l₀ : 0 ≤ A) (c : A ≤ B) (g : Zone A B X d) (e : Last A B Y s)
    (T : Param) (k r : Bool) (L u a n j : ℕ) :
    row T k r L u a n j X Y A B =
      ∑ l ∈ range (T.M+1), mask (L ≤ j ∧ a+j+d ≤ u ∧ n+j+l+s = T.M)
        (sliceAt T k r j l s Y A B) := by
  rw [row,slab_pair l₀ c g e]
  exact sum_congr rfl (fun _ _ => mask_eq _ _)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem duo_cells (T : Param) (k r : Bool) (L u a n : ℕ) (hu : u ≤ T.M) (e : 0 ≤ X) (Y : ℝ) :
    duo T k r L (gate u a X) (event T n Y) =
      ∑ j ∈ range (T.M+1), row T k r L u a n j X Y 0 1 := by
  have p : gate u a X ≤ (T.M:ℝ)+1 := by
    unfold gate
    linarith only [e,Nat.cast_nonneg (α:=ℝ) a,(show (u:ℝ) ≤ T.M by exact_mod_cast hu)]
  exact stripe_cells _ _ _ ((min_le_left _ _).trans p)
      (show Continuous (remCurve T r n Y) from by unfold remCurve;have r124Fact0 := @lc_cont; fun_prop)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem sliceAt_cont {Z : Type} [TopologicalSpace Z]
    {a b c : Z → ℝ} (T k r j l s) (u : Continuous a) (v : Continuous b) (w : Continuous c) :
    Continuous (fun z => sliceAt T k r j l s (a z) (b z) (c z)) := by
  unfold sliceAt;have r124Fact0 := @run_cont; have r124Fact1 := @localF_cont; fun_prop

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubePair
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem pair_formula (T : Param) (k r : Bool) (L u : ℕ) (e : u ≤ T.M) :
    Q^2 * duo T k r L ((u:ℝ)+1) (sz T) =
      ∑ j ∈ range (T.M+1), ∑ l ∈ range (T.M+1),
        mask (L ≤ j ∧ j ≤ u ∧ j+l+1 = T.M) (Q^2 * sliceAt T k r j l 1 0 0 1) := by
  have a : Zone 0 1 0 0 := by constructor <;> norm_num
  have b : Last 0 1 0 1 := by constructor <;> norm_num
  rw [show (u:ℝ)+1 = gate u 0 0 by simp [gate],show sz T = event T 0 0 by simp [event],
    duo_cells _ _ _ _ _ _ _ e le_rfl]
  simp only [row_eq le_rfl zero_le_one a b,zero_add,add_zero,mul_sum,scale_mask]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem pair_ad (T : Param) (u v : ℕ) (hu : u ≤ T.M) :
    Q^2 * duo T true true (0:ℕ) (((min u v:ℕ):ℝ)+1) (sz T) =
      sheets T (rect u v) .ad .pair := by
  rw [pair_formula _ _ _ _ _ (le_trans (min_le_left ..) hu)]
  simp [sheets,panel,scope,Site.useA,Site.useB,Site.useC,Site.useD,piece_rect,
    Site.leftShift,Site.rightShift,Face.carry]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => mask_ext _ _ (by omega) fun _ => ?_
  simp [page,Face.test,Face.region,Face.l,Face.h,Face.l',Face.h',Face.spot,Site.select,tile,
    fixed,run_const,sliceAt,Q]
  rw [← run_times]
  apply congrArg (run _ _);funext x; ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem pair_bd (T : Param) (u v : ℕ) (hu : u ≤ T.M) :
    Q^2 * duo T false true (0:ℕ) ((u:ℝ)+1) (sz T) =
      sheets T (rect u v) .bd .pair := by
  rw [pair_formula _ _ _ _ _ hu]
  simp [sheets,panel,scope,Site.useA,Site.useB,Site.useC,Site.useD,piece_rect,
    Site.leftShift,Site.rightShift,Face.carry]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => mask_ext _ _ (by omega) fun _ => ?_
  simp [page,Face.test,Face.region,Face.l,Face.h,Face.l',Face.h',Face.spot,Site.select,tile,
    fixed,run_const,sliceAt,Q]
  rw [← run_times]
  apply congrArg (run _ _);funext x; ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem pair_cd (T : Param) (u v : ℕ) (hv : v ≤ T.M) :
    Q^2 * duo T false true (0:ℕ) ((v:ℝ)+1) (sz T) =
      sheets T (rect u v) .cd .pair := by
  rw [pair_formula _ _ _ _ _ hv]
  simp [sheets,panel,scope,Site.useA,Site.useB,Site.useC,Site.useD,piece_rect,
    Site.leftShift,Site.rightShift,Face.carry]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => mask_ext _ _ (by omega) fun _ => ?_
  simp [page,Face.test,Face.region,Face.l,Face.h,Face.l',Face.h',Face.spot,Site.select,tile,
    fixed,run_const,sliceAt,Q]
  rw [← run_times]
  apply congrArg (run _ _);funext x; ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem pair_bc (T : Param) (u v : ℕ) (hu : u ≤ T.M) :
    Q^2 * duo T false false (T.M - (v+1) : ℕ) ((u:ℝ)+1) (sz T) =
      sheets T (rect u v) .bc .pair := by
  rw [pair_formula _ _ _ _ _ hu]
  simp [sheets,panel,scope,Site.useA,Site.useB,Site.useC,Site.useD,piece_rect,
    Site.leftShift,Site.rightShift,Face.carry]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => mask_ext _ _ (by omega) fun _ => ?_
  simp [page,Face.test,Face.region,Face.l,Face.h,Face.l',Face.h',Face.spot,Site.select,tile,
    fixed,run_const,sliceAt,Q]
  rw [← run_times]
  apply congrArg (run _ _);funext x; ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeSweep
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem sum_two {H : ℝ → ℝ}
    {a b : ℝ} {S U : Finset ℕ} {P : ℕ → ℕ → Prop} {G : ℕ → ℕ → ℝ → ℝ}
    (w : a ≤ b) (e : Continuous f)
    (g : ∀ j l, Continuous (G j l))
    (q : ∀ x ∈ Set.Icc a b, H x = ∑ j ∈ S, ∑ l ∈ U, mask (P j l) (G j l x)) :
    run a b (fun x => f x * H x) =
      ∑ j ∈ S, ∑ l ∈ U, mask (P j l) (run a b fun x => f x*G j l x) := by
  rw [run_ext (g:=fun x => ∑ j ∈ S, ∑ l ∈ U, mask (P j l) (f x*G j l x)) w
    (fun x h => by rw [q x h];simp only [mul_sum,scale_mask])]
  rw [run_sum (F:=fun j x => ∑ l ∈ U, mask (P j l) (f x*G j l x)) (by intros;have r124Fact0 := @mask_cont; fun_prop)]
  apply sum_congr rfl
  intro j _
  rw [run_sum (F:=fun l x => mask (P j l) (f x*G j l x)) (by intros;have r124Fact0 := @mask_cont; fun_prop)]
  simp only [run_mask]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem stripe_start (T k) (u : ℕ) (e : u ≤ T.M) (w : Continuous f) :
    stripe T k 0 ((u:ℝ)+1) f =
      ∑ i ∈ range (T.M+1), mask (i ≤ u) (run 0 1 fun x => localF T k i x * f (i+x)) := by
  have a : Zone 0 1 0 0 := by constructor <;> norm_num
  have r : (u:ℝ)+1 ≤ (T.M:ℝ)+1 := by exact_mod_cast (show u+1 ≤ T.M+1 by omega)
  have h := stripe_cells T k 0 r w
  rw [Nat.cast_zero] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [show (u:ℝ)+1 = gate u 0 0 by simp [gate],slab_gate le_rfl zero_le_one a]
  simp only [Nat.zero_le,zero_add,add_zero,true_and]
  exact mask_eq _ _

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def partialDuo (T : Param) (k r : Bool) (L u a n d s : ℕ) (_X Y A B : ℝ) :=
  ∑ j ∈ range (T.M+1), ∑ l ∈ range (T.M+1),
    mask (L ≤ j ∧ a+j+d ≤ u ∧ n+j+l+s = T.M) (sliceAt T k r j l s Y A B)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem half_duo (T k r L u a n) {s : ℕ} (p : 0 ≤ A) (w : A ≤ B) (g : Zone A B X d)
    (v : Last A B Y s) :
    (∑ j ∈ range (T.M+1), row T k r L u a n j X Y A B) =
      partialDuo T k r L u a n d s X Y A B := by
  exact sum_congr rfl fun _ _ => row_eq p w g v ..

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def branch {α : Type} [Zero α] (t : Bool) (x : α) : α := if t then x else 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem triangular_duo (T : Param) (k r : Bool) (L u a n : ℕ)
    (hu : u ≤ T.M) (t : Bool) (h : x ∈ Set.Icc (0:ℝ) 1) :
    duo T k r L (gate u a (branch t x)) (event T n x) =
      partialDuo T k r L u a n 0 1 (branch t x) x 0 (1-x) +
      partialDuo T k r L u a n (branch t 1) 2 (branch t x) x (1-x) 1 := by
  have px : 0 ≤ branch t x := by cases t <;> simp [branch,h.1]
  rw [duo_cells T k r L u a n hu px]
  have a₀ : Zone 0 (1-x) (branch t x) 0 := by
    cases t <;> constructor <;> simp [branch] <;> linarith [h.1,h.2]
  have a₁ : Zone (1-x) 1 (branch t x) (branch t 1) := by
    cases t <;> constructor <;> simp [branch] <;> linarith [h.1,h.2]
  have l₀ : Last 0 (1-x) x 1 := by constructor <;> norm_num; linarith [h.1,h.2]
  have l₁ : Last (1-x) 1 x 2 := by constructor <;> norm_num; linarith [h.1,h.2]
  have lo : 0 ≤ 1-x := sub_nonneg.mpr h.2
  have hi : 1-x ≤ 1 := sub_le_self _ h.1
  rw [← half_duo _ _ _ _ _ _ _ le_rfl lo a₀ l₀,← half_duo _ _ _ _ _ _ _ lo hi a₁ l₁,
     ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (row_join ..).symm

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeTriangle
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def triAt (T : Param) (k l r : Bool) (i j n s : ℕ) (a b : ℝ → ℝ) :=
  run 0 1 fun x => localF T k i x * sliceAt T l r j n s x (a x) (b x)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def segmentSum (T : Param) (k l r : Bool) (L u a i d s : ℕ) (A B : ℝ → ℝ) :=
  ∑ j ∈ range (T.M+1), ∑ n ∈ range (T.M+1), mask (L ≤ j ∧ a+j+d ≤ u ∧ i+j+n+s = T.M)
    (triAt T k l r i j n s A B)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_partial (T k l r L u a i d s) (c : Continuous f) (e : Continuous g)
    (R : ℝ → ℝ) :
    run 0 1 (fun x => localF T k i x * partialDuo T l r L u a i d s (R x) x (f x) (g x)) =
      segmentSum T k l r L u a i d s f g := by
  exact sum_two (G:=fun j n x => sliceAt T l r j n s x (f x) (g x))
    (P:=fun j n => L ≤ j ∧ a+j+d ≤ u ∧ i+j+n+s = T.M)
    zero_le_one (localF_cont T k i) (fun _ _ => by have r124Fact0 := @sliceAt_cont; fun_prop) (fun _ _ => rfl)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem partial_cont (T k r L u a i d s) {X A B : ℝ → ℝ}
    (v : Continuous A) (w : Continuous B) :
    Continuous (fun x => partialDuo T k r L u a i d s (X x) x (A x) (B x)) := by
  unfold partialDuo
  have r124Fact0 := @sliceAt_cont; have r124Fact1 := @mask_cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_tri (T : Param) (k l r : Bool) (L u a i : ℕ) (e : u ≤ T.M) (t : Bool) :
    run 0 1 (fun x => localF T k i x *
        duo T l r L (gate u a (branch t x)) (event T i x)) =
      segmentSum T k l r L u a i 0 1 (fun _ => 0) (fun x => 1-x) +
      segmentSum T k l r L u a i (branch t 1) 2 (fun x => 1-x) (fun _ => 1) := by
  let F (x : ℝ) := partialDuo T l r L u a i 0 1 (branch t x) x 0 (1-x)
  let G (x : ℝ) := partialDuo T l r L u a i (branch t 1) 2 (branch t x) x (1-x) 1
  have h : Continuous F := partial_cont _ _ _ _ _ _ _ _ _ (X:=branch t)
    (A:=fun _ => 0) (B:=fun x => 1-x) continuous_const (by fun_prop)
  have g : Continuous G := partial_cont _ _ _ _ _ _ _ _ _ (X:=branch t)
    (A:=fun x => 1-x) (B:=fun _ => 1) (by fun_prop) continuous_const
  rw [run_ext (g:=fun x => localF T k i x * F x + localF T k i x * G x)
    zero_le_one (fun x hx => by rw [triangular_duo T l r L u a i e t hx,mul_add]),
    run_add (f:=fun x => localF T k i x * F x) (g:=fun x => localF T k i x * G x)
      (by have r124Fact0 := @localF_cont; fun_prop) (by have r124Fact0 := @localF_cont; fun_prop)]
  exact congrArg₂ (·+·)
    (run_partial _ _ _ _ _ _ _ _ _ _ (f:=fun _ => 0) (g:=fun x => 1-x)
      continuous_const (by fun_prop) (branch t))
    (run_partial _ _ _ _ _ _ _ _ _ _ (f:=fun x => 1-x) (g:=fun _ => 1)
      (by fun_prop) continuous_const (branch t))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def triangle (T : Param) (k l r : Bool) (U L u : ℕ) (t : Bool) :=
  stripe T k 0 ((U:ℝ)+1) fun x => duo T l r L ((u:ℝ)+1-branch t x) (sz T-x)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def triSum (T : Param) (k l r : Bool) (U L u : ℕ) (t : Bool) (d s : ℕ) (A B : ℝ → ℝ) :=
  ∑ i ∈ range (T.M+1), ∑ j ∈ range (T.M+1), ∑ n ∈ range (T.M+1),
    mask (i ≤ U ∧ L ≤ j ∧ branch t i+j+d ≤ u ∧ i+j+n+s = T.M)
      (Q*triAt T k l r i j n s A B)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem triangle_sum (T : Param) (k l r : Bool) (U L u : ℕ) (t : Bool)
    (w : U ≤ T.M) (e : u ≤ T.M) :
    Q * triangle T k l r U L u t =
       triSum T k l r U L u t 0 1 (fun _ => 0) (fun x => 1-x) +
       triSum T k l r U L u t (branch t 1) 2 (fun x => 1-x) (fun _ => 1) := by
  unfold triangle
  have c : Continuous (fun x : ℝ => duo T l r L ((u:ℝ)+1-branch t x) (sz T-x)) := by
    cases t <;> simp [branch] <;> (have r124Fact0 := @duo_cont; fun_prop)
  rw [stripe_start _ _ _ w c]
  unfold triSum
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have g (x : ℝ) : (u:ℝ)+1-branch t (i+x) = gate u (branch t i) (branch t x) := by
    cases t <;> simp [branch,gate]; ring
  have z (x : ℝ) : sz T-(i+x) = event T i x := by unfold event;ring
  simp only [g,z,run_tri _ _ _ _ _ _ _ _ e t,segmentSum,mask_add,mask_sum,
    mask_mask,mul_add,mul_sum,scale_mask]

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeThrees
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem tri_abd (T : Param) (u v : ℕ) (hu : u ≤ T.M) :
    Q * triangle T true false true (min u v) 0 u true =
       sheets T (rect u v) .abd .low3 + sheets T (rect u v) .abd .high3 := by
  rw [triangle_sum _ _ _ _ _ _ _ _ (le_trans (min_le_left ..) hu) hu]
  refine congrArg₂ (·+·) ?_ ?_
  all_goals
    simp [triSum,sheets,panel,scope,Site.useA,Site.useB,Site.useC,Site.useD,piece_rect,
      Site.leftShift,Site.rightShift,Face.carry,branch]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ =>
      mask_ext _ _ (by omega) fun _ => ?_
    simp [page,Face.test,Face.region,Face.l,Face.h,Face.l',Face.h',Face.spot,Face.carry,
      Site.select,tile,fixed,run_const,sliceAt,triAt,Q]
    rw [← run_times]
    apply congrArg (run _ _)
    funext x
    rw [← mul_assoc,← run_times]
    apply congrArg (run _ _)
    funext y
    ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem tri_acd (T : Param) (u v : ℕ) (hv : v ≤ T.M) :
    Q * triangle T true false true (min u v) 0 v true =
       sheets T (rect u v) .acd .low3 + sheets T (rect u v) .acd .high3 := by
  rw [triangle_sum _ _ _ _ _ _ _ _ (le_trans (min_le_right ..) hv) hv]
  refine congrArg₂ (·+·) ?_ ?_
  all_goals
    simp [triSum,sheets,panel,scope,Site.useA,Site.useB,Site.useC,Site.useD,piece_rect,
      Site.leftShift,Site.rightShift,Face.carry,branch]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ =>
      mask_ext _ _ (by omega) fun _ => ?_
    simp [page,Face.test,Face.region,Face.l,Face.h,Face.l',Face.h',Face.spot,Face.carry,
      Site.select,tile,fixed,run_const,sliceAt,triAt,Q]
    rw [← run_times]
    apply congrArg (run _ _)
    funext x
    rw [← mul_assoc,← run_times]
    apply congrArg (run _ _)
    funext y
    ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem tri_bcd (T : Param) (u v : ℕ) (hu : u ≤ T.M) (hv : v ≤ T.M) :
    Q * triangle T false false true u 0 v false =
       sheets T (rect u v) .bcd .low3 + sheets T (rect u v) .bcd .high3 := by
  rw [triangle_sum _ _ _ _ _ _ _ _ hu hv]
  refine congrArg₂ (·+·) ?_ ?_
  all_goals
    simp [triSum,sheets,panel,scope,Site.useA,Site.useB,Site.useC,Site.useD,piece_rect,
      Site.leftShift,Site.rightShift,Face.carry,branch]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ =>
      mask_ext _ _ (by omega) fun _ => ?_
    simp [page,Face.test,Face.region,Face.l,Face.h,Face.l',Face.h',Face.spot,Face.carry,
      Site.select,tile,fixed,run_const,sliceAt,triAt,Q]
    rw [← run_times]
    apply congrArg (run _ _)
    funext x
    rw [← mul_assoc,← run_times]
    apply congrArg (run _ _)
    funext y
    ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem tri_abc (T : Param) (u v : ℕ) (hu : u ≤ T.M) :
    Q * triangle T true false false (min u v) (T.M-(v+1)) u true =
       sheets T (rect u v) .abc .low3 + sheets T (rect u v) .abc .high3 := by
  rw [triangle_sum _ _ _ _ _ _ _ _ (le_trans (min_le_left ..) hu) hu]
  refine congrArg₂ (·+·) ?_ ?_
  all_goals
    simp [triSum,sheets,panel,scope,Site.useA,Site.useB,Site.useC,Site.useD,piece_rect,
      Site.leftShift,Site.rightShift,Face.carry,branch]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ =>
      mask_ext _ _ (by omega) fun _ => ?_
    simp [page,Face.test,Face.region,Face.l,Face.h,Face.l',Face.h',Face.spot,Face.carry,
      Site.select,tile,fixed,run_const,sliceAt,triAt,Q]
    rw [← run_times]
    apply congrArg (run _ _)
    funext x
    rw [← mul_assoc,← run_times]
    apply congrArg (run _ _)
    funext y
    ring

end
end R124.Paper.Rough.Cube
end
