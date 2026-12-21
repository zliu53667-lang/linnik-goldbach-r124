import Conjectures.Goldbach.LinnikThreeUnconditional.Waves10

-- R124Port.RoughCap
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
def tiny (N : ℕ) (x : ℝ) := Real.log N / powN N x

set_option maxHeartbeats 1400000 in
theorem tiny_limit (p : 0 < x) : Tendsto (fun N => tiny N x) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop p).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

set_option maxHeartbeats 1400000 in
theorem tiny_pos (h : 1 < N) (x : ℝ) : 0 < tiny N x := div_pos (lp h) (powp h _)

set_option maxHeartbeats 1400000 in
theorem tiny_le (h : 1 < N) (e : x ≤ y) : tiny N y ≤ tiny N x :=
  div_le_div_of_nonneg_left (lp h).le (powp h _) (powmono h e)

set_option maxHeartbeats 1400000 in
def plug (T : Param) (N : ℕ) (x y : ℝ) :=
  tiny N x * ∑ n ∈ ids (powN N x) with loc N n < y, val T false N n

set_option maxHeartbeats 1400000 in
theorem plug_bound (T : Param) (h : 1 < N) (x y : ℝ) :
    |plug T N x y| ≤ tiny N (x-y) := by
  let S := (ids (powN N x)).filter fun n => loc N n < y
  have b : S ⊆ ids (powN N y) := by
    intro n hn
    obtain ⟨u,d⟩ := mem_filter.mp hn
    have a := ((mem_ids (powp h x).le).mp u).1
    exact (mem_ids (powp h y).le).mpr ⟨a,((loc_lt h a).mp d).le⟩
  have g : |∑ n ∈ S, val T false N n| ≤ powN N y := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
      b (f:=fun n => |val T false N n|) (fun n _ _ => abs_nonneg _)).trans ?_)
    refine le_trans (b:=∑ _n ∈ ids (powN N y),(1:ℝ)) (sum_le_sum fun n _ =>
      (val_abs T N n false).trans (by unfold val atom;split <;> simp)) ?_
    simpa [ids] using Nat.floor_le (powp h y).le
  rw [plug,abs_mul,abs_of_pos (tiny_pos h _)]
  refine (mul_le_mul_of_nonneg_left g (tiny_pos h x).le).trans_eq ?_
  rw [tiny,tiny,powdiff h]
  field_simp [(powp h x).ne',(powp h y).ne']

set_option maxHeartbeats 1400000 in
theorem plug_max (T : Param) (h : 1 < N) (z : 0 ≤ x) (y : ℝ) :
    |plug T N x y| ≤ tiny N x + rate T true N x := by
  have g := (abs_sum_le_sum_abs (s:=(ids (powN N x)).filter fun n => loc N n < y)
    (val T false N)).trans ((sum_le_sum fun n _ => val_abs T N n false).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => val_nn _ _ _)))
  rw [counted T true N (pow1 h z)] at g
  rw [plug,abs_mul,abs_of_pos (tiny_pos h _)]
  refine (mul_le_mul_of_nonneg_left g (tiny_pos h x).le).trans_eq ?_
  rw [tiny,rate];ring

set_option maxHeartbeats 1400000 in
theorem plug_eq (T : Param) (h : 1 < N) (z : 0 ≤ x) (l : x < y) :
    plug T N x y = tiny N x + rate T false N x := by
  have b : ((ids (powN N x)).filter fun n => loc N n < y) = ids (powN N x) := by
    refine filter_true_of_mem fun n hn => ?_
    obtain ⟨a,d⟩ := (mem_ids (powp h _).le).mp hn
    exact ((loc_le h a).mpr d).trans_lt l
  rw [plug,b,counted T false N (pow1 h z),tiny,rate];ring

set_option maxHeartbeats 1400000 in
theorem take_lower (T : Param) (k : Bool) (N : ℕ) (v w : ℝ) (f : ℝ → ℝ) :
    block T k N 0 v (fun t => if w < t then f t else 0) =
    block T k N (max 0 w) v f := by
  simp only [block,takePay,strictWin,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases a : w < loc N n <;>simp [a,max_lt_iff]

end
end R124.Paper.Rough
end

-- R124Port.RoughC
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
def cLeft (T : Param) (N : ℕ) (u v x : ℝ) :=
  whole T false N (u-x) (fun t => plug T N (1-x-t) (v-x))
set_option maxHeartbeats 1400000 in
def cRaw (T : Param) (N : ℕ) (u v : ℝ) :=
  whole T true N (min u v) (cLeft T N u v)
set_option maxHeartbeats 1400000 in
def cWay (T : Param) (u v x : ℝ) :=
  way T false false (1-v) (u-x) (1-x)
set_option maxHeartbeats 1400000 in
def cInt (T : Param) (u v : ℝ) := full T true (min u v) (cWay T u v)

set_option maxHeartbeats 1400000 in
theorem c_tail (T : Param) (a : u < 1) (b : v < 1) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ cell,
    |block T false N 0 (u-x) (fun t => plug T N (1-x-t) (v-x)) -
      leg T false false N (1-v) (u-x) (1-x)| ≤ ε := by
  obtain ⟨C,c,B⟩ := bounds T 1
  obtain ⟨e,δ,E,d,M⟩ := strip T p (show 0 < 1+C+C by positivity)
  have o := tiny_limit (sub_pos.mpr a)
  filter_upwards [eventually_gt_atTop 1,B,M,o.eventually (gt_mem_nhds one_pos),
      o.eventually (gt_mem_nhds E),(tiny_limit d).eventually (gt_mem_nhds E)]
    with N h j s O I W x q
  have O' : tiny N (1-u) < 1 := O
  have I' : tiny N (1-u) < e := I
  have W' : tiny N δ < e := W
  have hx := q.1
  have l := sub_pos.mpr b
  let K : ℝ → ℝ := fun t => if 1-v < t then rate T false N (1-x-t) else 0
  have y : block T false N 0 (u-x) K = leg T false false N (1-v) (u-x) (1-x) := by
    unfold K leg
    rw [take_lower,max_eq_right l.le]
  rw [← y]
  refine s false _ _ (1-v) _ K (le_max_left _ _) ((sub_le_self u hx).trans a.le) ?_ ?_
  · intro t i r
    have z := (le_max_right T.s 0).trans i.le
    have k : 1-u ≤ 1-x-t := by linarith
    have R := (sub_pos.mpr a).le.trans k
    have V := (j _ R (by linarith)).1
    have g := (tiny_le h k).trans O'.le
    refine (abs_sub _ _).trans (add_le_add ((plug_max T h R _).trans (add_le_add g V)) ?_)
    unfold K;split
    · exact (rate_abs T h _ false).trans V
    rw [abs_zero];exact c.le
  intro t i r m
  rcases m with m|m
  · have n : t ≤ 1-v := by linarith
    simp only [K,ite_eq_right (not_lt.mpr n),sub_zero]
    exact (plug_bound T h _ _).trans ((tiny_le h (by linarith : δ ≤ 1-x-t-(v-x))).trans W'.le)
  have k : 1-u ≤ 1-x-t := by linarith
  rw [plug_eq T h ((sub_pos.mpr a).le.trans k) (by linarith : 1-x-t < v-x)]
  simp only [K,ite_eq_left m,add_sub_cancel_right,abs_of_pos (tiny_pos h _)]
  exact (tiny_le h k).trans I'.le

set_option maxHeartbeats 1400000 in
theorem cLeft_limit (T : Param) (a : u < 1) (b : v < 1) :
    Approaches cell (fun N => cLeft T N u v) (cWay T u v) := by
  intro ε p
  have e : 0 < ε/3 := by positivity
  filter_upwards [c_tail T a b e,leg_limit T false false e,eventually_gt_atTop 1,
    (tiny_limit (sub_pos.mpr b)).eventually (gt_mem_nhds e)] with N h w g r x z
  have y : tiny N (1-v) < ε/3 := r
  have s := plug_bound T g (1-x) (v-x)
  rw [show 1-x-(v-x)=1-v by ring] at s
  rw [cLeft,whole,sub_zero,add_sub_assoc,cWay]
  have l := w (1-v) _ _ ((sub_le_self u z.1).trans a.le) (sub_le_self 1 z.1)
  exact (abs_add_le _ _).trans ((add_le_add (s.trans y.le)
    ((abs_sub_le _ _ _).trans (add_le_add (h x z) l))).trans (by linarith))

set_option maxHeartbeats 1400000 in
theorem c_limit (T : Param) (a : u < 1) (b : v < 1) :
    Tendsto (fun N => cRaw T N u v) atTop (𝓝 (cInt T u v)) :=
  whole_point T true (by unfold cWay;have r124Fact0 := @way_cont; fun_prop) (cLeft_limit T a b) ((min_le_left u v).trans a.le)

set_option maxHeartbeats 1400000 in
def gram (T : Param) (u v : ℝ) := dInt T u v + cInt T u v
set_option maxHeartbeats 1400000 in
theorem gram_limit (T : Param) (s : T.s < 1) (a : u < 1) (b : v < 1) :
    Tendsto (fun N => dRaw T N u v + cRaw T N u v) atTop (𝓝 (gram T u v)) :=
  (d_limit T s a.le b.le).add (c_limit T a b)

end
end R124.Paper.Rough
end

-- R124Port.RoughPairs
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
theorem coprime_pair {A B : ℕ} (a : A ≠ 0) (b : B ≠ 0) (h : A.Coprime B)
    (g : ℕ → ℝ) : (∑ e ∈ (A*B).divisors, g e) =
      ∑ i ∈ A.divisors, ∑ j ∈ B.divisors, g (i*j) := by
  rw [← sum_product' _ _ (fun i j => g (i*j))]
  refine sum_bij' (fun e _ => (e.gcd A, e.gcd B)) (fun p _ => p.1*p.2) ?_ ?_ ?_ ?_ ?_
  · exact fun e _ => mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,a⟩,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,b⟩⟩
  · rintro ⟨i,j⟩ m
    obtain ⟨l,r⟩ := mem_product.mp m
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp l).1 (Nat.mem_divisors.mp r).1,
      Nat.mul_ne_zero a b⟩
  · exact fun e m => (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).mpr (Nat.mem_divisors.mp m).1
  · rintro ⟨i,j⟩ m
    obtain ⟨l,r⟩ := mem_product.mp m
    have p : i ∣ A := (Nat.mem_divisors.mp l).1
    have q : j ∣ B := (Nat.mem_divisors.mp r).1
    exact Prod.ext (by
      change Nat.gcd (i*j) A = i
      rw [mul_comm,Nat.gcd_mul_of_coprime_of_dvd (h.symm.of_dvd_left q) p])
      (Nat.gcd_mul_of_coprime_of_dvd (h.of_dvd_left p) q)
  exact fun e m => (congrArg g ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).mpr
    (Nat.mem_divisors.mp m).1)).symm

set_option maxHeartbeats 1400000 in
theorem atom_mul {i j : ℕ} (a : i.Coprime j) :
    atom false (i*j) = atom false i * atom false j := by
  simp [atom,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime a.gcd_eq_one]

set_option maxHeartbeats 1400000 in
theorem atom_sq {i : ℕ} (a : Squarefree i) : atom false i ^ 2 = 1 := by
  have e := ArithmeticFunction.moebius_sq (n:=i)
  rw [ite_eq_left a] at e
  change ((ArithmeticFunction.moebius i : ℤ) : ℝ)^2 = 1
  exact_mod_cast e

set_option maxHeartbeats 1400000 in
theorem val_mul (T : Param) (N : ℕ) (a : 0 < m) (b : 0 < n) :
    val T true N (m*n) = val T true N m * val T true N n := by
  have w := Wedge.split_factors (N:=N) (M:=T.M) (q:=T.q) (Nat.mul_pos a b)
    (Nat.mem_divisors.mpr ⟨dvd_mul_right m n,(Nat.mul_pos a b).ne'⟩)
  rw [Nat.mul_div_cancel_left _ a] at w
  simp only [val,atom,w]
  by_cases r : rough N T.M T.q m <;>simp [r]

set_option maxHeartbeats 1400000 in
theorem val_with (T : Param) (N n : ℕ) : val T true N n * atom false n = val T false N n := by
  simp only [val];split <;> simp [atom]

set_option maxHeartbeats 1400000 in
def slice (N : ℕ) (u : ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors with loc N d < u, atom false d
set_option maxHeartbeats 1400000 in
def pair (T : Param) (N : ℕ) (u v : ℝ) (n : ℕ) :=
  val T true N n * (slice N u n * slice N v n)

set_option maxHeartbeats 1400000 in
def boxes (f : ℕ → ℕ → ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, ∑ a ∈ d.divisors, ∑ c ∈ (n/d).divisors, f a (d/a) c ((n/d)/c)

set_option maxHeartbeats 1400000 in
def four (T : Param) (N : ℕ) (u v : ℝ) (a b c d : ℕ) :=
  if loc N (a*b) < u ∧ loc N (a*c) < v then
    val T true N a * (val T false N b * (val T false N c * val T true N d))
  else 0

set_option maxHeartbeats 1400000 in
theorem left_div (h : d ∈ n.divisors) : 0 < n/d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)
    (Nat.mem_divisors.mp h).1) (Nat.pos_of_mem_divisors h)

set_option maxHeartbeats 1400000 in
theorem val_four (T : Param) (N : ℕ) {a c : ℕ}
    (h : d ∈ n.divisors) (l : a ∈ d.divisors) (r : c ∈ (n/d).divisors) :
    four T N u v a (d/a) c (n/d/c) =
      val T true N n * (if loc N d < u ∧ loc N (a*c) < v then
        atom false (d/a) * atom false c else 0) := by
  have g (n m : ℕ) (e : m ∈ n.divisors) :
      val T true N n = val T true N m * val T true N (n/m) := by
    rw [← val_mul T N (Nat.pos_of_mem_divisors e) (left_div e),Nat.mul_div_cancel' (Nat.mem_divisors.mp e).1]
  rw [four,Nat.mul_div_cancel' (Nat.mem_divisors.mp l).1]
  split
  · rw [g _ _ h,g _ _ l,g _ _ r,← val_with,← val_with];ring
  rw [mul_zero]

set_option maxHeartbeats 1400000 in
theorem pair_equal (T : Param) (N : ℕ) (u v : ℝ) (s : Squarefree n) :
    pair T N u v n = boxes (four T N u v) n := by
  unfold pair boxes slice
  rw [sum_filter,sum_filter,sum_mul,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have z := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have h : Squarefree (d*(n/d)) := z.symm ▸ s
  have r := Nat.coprime_of_squarefree_mul h
  have q := coprime_pair (Nat.pos_of_mem_divisors hd).ne' (left_div hd).ne' r
    (fun e => if loc N e < v then atom false e else 0)
  rw [z] at q
  rw [q,mul_sum,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have i := (Nat.mem_divisors.mp ha).1
  have j := (Nat.mem_divisors.mp hc).1
  have g := s.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
  have m : Squarefree (a*(d/a)) := by rwa [Nat.mul_div_cancel' i]
  have e := atom_mul (Nat.coprime_of_squarefree_mul m)
  rw [Nat.mul_div_cancel' i] at e
  have l := atom_mul ((r.of_dvd_left i).of_dvd_right j)
  rw [val_four T N hd ha hc]
  by_cases p : loc N d < u
  · by_cases t : loc N (a*c) < v
    · simp only [p,t,ite_true,and_self,e,l]
      have a2 := atom_sq (g.squarefree_of_dvd i)
      rw [show atom false a * atom false (d / a) * (atom false a * atom false c) =
        atom false a ^ 2 * (atom false (d/a) * atom false c) by ring,a2,one_mul]
    simp [p,t]
  simp [p]

end
end R124.Paper.Rough
end

-- R124Port.RoughBoxes
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
theorem rectangle_left (h : 0 ≤ X) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ ids X, ∑ d ∈ n.divisors, f d (n/d)) =
    ∑ m ∈ ids X, ∑ d ∈ ids (X/m), f m d := by
  refine Eq.trans (sum_congr rfl fun n hn => ?_) (rectangle h (fun m d => f d m))
  rw [← Nat.sum_divisorsAntidiagonal,← Nat.sum_divisorsAntidiagonal' (fun i j => f i j)]

set_option maxHeartbeats 1400000 in
theorem boxes_expand (h : 0 ≤ X) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ n ∈ ids X, boxes f n) =
    ∑ a ∈ ids X, ∑ b ∈ ids (X/a), ∑ c ∈ ids (X/a/b), ∑ d ∈ ids (X/a/b/c), f a b c d := by
  have a := rectangle_left h (fun d m =>
    ∑ i ∈ d.divisors, ∑ j ∈ m.divisors, f i (d/i) j (m/j))
  have b := rectangle_left h (fun i k =>
    ∑ m ∈ ids (X/(↑(i*k):ℝ)), ∑ j ∈ m.divisors, f i k j (m/j))
  unfold boxes
  refine a.trans (Eq.trans ?_ (b.trans ?_))
  · refine sum_congr rfl fun d hd => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul,← div_div]
  exact rectangle_left (by positivity) (f i k)

set_option maxHeartbeats 1400000 in
theorem exponent_mul (a : 0 < n) (b : 0 < m) :
    loc N (n*m) = loc N n + loc N m := by
  unfold loc
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_pos.mpr a).ne' (Nat.cast_pos.mpr b).ne',add_div]

set_option maxHeartbeats 1400000 in
theorem divpow (h : 1 < N) (p : 0 < n) (x : ℝ) :
    powN N x / n = powN N (x-loc N n) := by rw [powdiff h,locpow h p]

set_option maxHeartbeats 1400000 in
theorem top (N : ℕ) : powN N 1 = N := Real.rpow_one _
set_option maxHeartbeats 1400000 in
theorem top_ids (N : ℕ) : ids (powN N 1) = Ioc 0 N := by rw [top,ids,Nat.floor_natCast]
set_option maxHeartbeats 1400000 in
theorem top_rest (N : ℕ) : rest (powN N 1) = Ioc 1 N := by rw [top,rest,Nat.floor_natCast]

set_option maxHeartbeats 1400000 in
theorem boxes_lift (h : 1 < N) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N, boxes f n) =
    ∑ a ∈ Ioc 0 N, ∑ b ∈ ids (powN N (1-loc N a)),
      ∑ c ∈ ids (powN N (1-loc N a-loc N b)),
        ∑ d ∈ ids (powN N (1-loc N a-loc N b-loc N c)), f a b c d := by
  conv_lhs => rw [← top_ids,boxes_expand (powp h 1).le]
  rw [top_ids]
  refine sum_congr rfl fun a ha => ?_
  simp only [divpow h (mem_Ioc.mp ha).1]
  refine sum_congr rfl fun b hb => ?_
  simp only [divpow h (mem_Ioc.mp hb).1]
  refine sum_congr rfl fun c hc => ?_
  rw [divpow h (mem_Ioc.mp hc).1]

end
end R124.Paper.Rough
end

-- R124Port.RoughUnits
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
@[simp] theorem loc_unit (N : ℕ) : loc N 1 = 0 := by simp [loc]
set_option maxHeartbeats 1400000 in
@[simp] theorem wt_one (T : Param) (k : Bool) (N : ℕ) : wt T k N 1 = 1 := by simp [wt]

set_option maxHeartbeats 1400000 in
theorem whole_eq (T : Param) (k : Bool) (h : 1 < N) (p : 0 < v) (f : ℝ → ℝ) :
    whole T k N v f =
      ∑ n ∈ Ioc 0 N with loc N n < v, wt T k N n * f (loc N n) := by
  have z : Ioc 0 N = insert 1 (Ioc 1 N) := by
    ext n;simp only [mem_insert,mem_Ioc];omega
  rw [z,filter_insert,ite_eq_left (by simpa using p : loc N 1 < v),sum_insert
    (fun u => by have := (mem_Ioc.mp (mem_filter.mp u).1).1;omega),
    loc_unit,wt_one,one_mul,whole,block,max_eq_left T.sp.le]
  refine congrArg (f 0 + ·) (sum_subset ?_ ?_)
  · exact fun _ t => mem_filter.mpr ⟨mem_Ioc.mpr (strict_iff.mp t).1,(strict_iff.mp t).2.2⟩
  intro n hn e
  obtain ⟨r,y⟩ := mem_filter.mp hn
  have w : wt T k N n = 0 := not_not.mp fun i =>
    e (strict_iff.mpr ⟨mem_Ioc.mp r,val_away h (mem_Ioc.mp r).1 i,y⟩)
  rw [w,zero_mul]

set_option maxHeartbeats 1400000 in
theorem whole_restrict (T : Param) (k : Bool) (h : 1 < N) (p : 0 < v) (r : x ≤ 1)
    (f : ℝ → ℝ) (a : ∀ t, x < t → t < v → f t = 0) :
    whole T k N v f =
      ∑ n ∈ ids (powN N x) with loc N n < v, wt T k N n * f (loc N n) := by
  rw [whole_eq T k h p]
  symm
  refine sum_subset (fun n hn => ?_) fun n hn no => ?_
  · obtain ⟨w,t⟩ := mem_filter.mp hn
    obtain ⟨b,e⟩ := (mem_ids (powp h _).le).mp w
    have m := e.trans (powmono h r)
    rw [top] at m
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨b,Nat.cast_le.mp m⟩,t⟩
  obtain ⟨w,t⟩ := mem_filter.mp hn
  have b := (mem_Ioc.mp w).1
  have y : x < loc N n := lt_of_not_ge fun l => no (mem_filter.mpr
    ⟨(mem_ids (powp h _).le).mpr ⟨b,(loc_le h b).mp l⟩,t⟩)
  rw [a _ y t,mul_zero]

set_option maxHeartbeats 1400000 in
theorem times_wt (T : Param) (k : Bool) (h : 1 < N) (a : 0 < n) (x g : ℝ) :
    wt T k N n * (tiny N (x-loc N n) * g) = tiny N x * (val T k N n * g) := by
  rw [wt,tiny,tiny,powdiff h,locpow h a]
  field_simp [(Nat.cast_pos (α:=ℝ)).mpr a]

set_option maxHeartbeats 1400000 in
theorem c_and_d (T : Param) (h : 1 < N) (r : x ≤ 1) (p : 0 < v) :
    tiny N x * (∑ c ∈ ids (powN N x) with loc N c < v,
      val T false N c * ∑ d ∈ ids (powN N (x-loc N c)), val T true N d) =
    whole T false N v (fun z => rate T true N (x-z)) + plug T N x v := by
  rw [whole_restrict T false h p r _ (fun z w _ => short T true h
    ((sub_nonpos.mpr w.le).trans T.sp.le)),plug,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨a,b⟩ := (mem_ids (powp h _).le).mp (mem_filter.mp hc).1
  have y := (loc_le h a).mpr b
  rw [counted T true N (pow1 h (sub_nonneg.mpr y))]
  have e : rate T true N (x - loc N c) =
      tiny N (x - loc N c) * count T true N (powN N (x - loc N c)) := by
    rw [rate,tiny];ring
  rw [e,times_wt T false h a]
  ring

end
end R124.Paper.Rough
end

-- R124Port.RoughFold
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
def foldSum (T : Param) (N : ℕ) (u v : ℝ) :=
  ∑ a ∈ Ioc 0 N with loc N a < min u v, val T true N a *
    ∑ b ∈ ids (powN N (1-loc N a)) with loc N b < u-loc N a, val T false N b *
      ∑ c ∈ ids (powN N (1-loc N a-loc N b)) with loc N c < v-loc N a, val T false N c *
        ∑ d ∈ ids (powN N (1-loc N a-loc N b-loc N c)), val T true N d

set_option maxHeartbeats 1400000 in
theorem fold_raw (T : Param) (h : 1 < N) (l : 0 < u) (l' : 0 < v) (r : u ≤ 1) :
    dRaw T N u v + cRaw T N u v = tiny N 1 * foldSum T N u v := by
  rw [dRaw,cRaw,←whole_split,whole_eq T true h (lt_min l l'),foldSum,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha',w⟩ := mem_filter.mp ha
  have p := (mem_Ioc.mp ha').1
  obtain ⟨i,j⟩ := lt_min_iff.mp w
  have H := sub_le_self 1 (loc_nn h p)
  rw [cLeft,← whole_split,whole_restrict T false h (sub_pos.mpr i) H _
    (fun t b m => by exfalso;linarith)]
  rw [← times_wt T true h p]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have y := (mem_Ioc.mp (mem_filter.mp hb).1).1
  have z := (sub_le_self _ (loc_nn h y)).trans H
  rw [← c_and_d T h z (sub_pos.mpr j),times_wt T false h y]

set_option maxHeartbeats 1400000 in
theorem fold_boxes (T : Param) (h : 1 < N) (u v : ℝ) :
    foldSum T N u v = ∑ n ∈ Ioc 0 N, boxes (four T N u v) n := by
  rw [boxes_lift h,foldSum]
  simp only [sum_filter,ite_sum_zero,mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb =>
    sum_congr rfl fun c hc => sum_congr rfl fun d _ => ?_
  have p := (mem_Ioc.mp ha).1
  have q := (mem_Ioc.mp hb).1
  have r := (mem_Ioc.mp hc).1
  have i := loc_nn h q
  have j := loc_nn h r
  rw [four,exponent_mul p q,exponent_mul p r]
  by_cases t : loc N a < min u v
  · rw [ite_eq_left t]
    by_cases m : loc N b < u-loc N a
    · have y : loc N a + loc N b < u := by linarith
      by_cases z : loc N c < v-loc N a
      · simp [m,z,y,show loc N a + loc N c < v by linarith]
      simp [m,z,show ¬loc N a + loc N c < v by linarith]
    simp [m,show ¬loc N a + loc N b < u by linarith]
  have y : ¬(loc N a + loc N b < u ∧ loc N a + loc N c < v) :=
    fun k => t (lt_min (by linarith [k.1]) (by linarith [k.2]))
  simp [y,t]

end
end R124.Paper.Rough
end

-- R124Port.RoughSparse
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
def exc (T : Param) (N : ℕ) :=
  (Ioc 0 N).filter fun n => rough N T.M T.q n ∧ ¬ Squarefree n

set_option maxHeartbeats 1400000 in
theorem exc_size (T : Param) (h : 1 < N) (r : T.s ≤ 1) :
    (#(exc T N) : ℝ) ≤ 2*N/powN N T.s := by
  let A := ⌊powN N T.s⌋₊+1
  let F (d : ℕ) := (Ioc 0 (N/(d*d))).image fun a => (d*d)*a
  have P := powp h T.s
  have L : powN N T.s < A := by simpa [A] using Nat.lt_floor_add_one (powN N T.s)
  have m : A ≤ N+1 := by
    have t := powmono h r
    rw [top] at t
    exact Nat.succ_le_succ (Nat.cast_le.mp ((Nat.floor_le P.le).trans t))
  have Y : exc T N ⊆ (Ico A (N+1)).biUnion F := by
    intro n hn
    obtain ⟨w,t,b⟩ := mem_filter.mp hn
    obtain ⟨p,y⟩ := mem_Ioc.mp w
    simp only [Nat.squarefree_iff_prime_squarefree,not_forall,not_not] at b
    obtain ⟨d,g,k⟩ := b
    have e : d ∣ n := dvd_trans (dvd_mul_right _ _) k
    have a := ((Wedge.split_factors p (Nat.mem_divisors.mpr ⟨e,p.ne'⟩)).mp t).1
    have z : powN N T.s < d := (Wedge.powered T.mp).mp (Wedge.rough_big g.ne_one a)
    have i := Nat.div_pos (Nat.le_of_dvd p k) (Nat.mul_pos g.pos g.pos)
    exact mem_biUnion.mpr ⟨d,mem_Ico.mpr ⟨(Nat.floor_lt P.le).mpr z,
      Nat.lt_succ_iff.mpr ((Nat.le_of_dvd p e).trans y)⟩,mem_image.mpr
      ⟨_,mem_Ioc.mpr ⟨i,Nat.div_le_div_right y⟩,Nat.mul_div_cancel' k⟩⟩
  let f (d : ℕ) : ℝ := -(2*N/d)
  refine (Nat.cast_le.mpr ((card_le_card Y).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (le_trans (b:=∑ d ∈ Ico A (N+1), (f (d+1)-f d)) (sum_le_sum ?_) ?_)
  · intro d hd
    have z : 0 < d := (show 0 < A from Nat.succ_pos _).trans_le (mem_Ico.mp hd).1
    have p : (0:ℝ) < d := Nat.cast_pos.mpr z
    have b : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from z)
    have a : # (F d) ≤ N/(d*d) := by
      refine card_image_le.trans ?_;simp
    refine (Nat.cast_le.mpr a).trans (Nat.cast_div_le.trans ?_)
    unfold f;push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) N)]
  rw [sum_Ico_sub f m]
  unfold f
  have e := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*N) P L.le
  linarith [show (0:ℝ) ≤ 2*N/↑(N+1) by positivity]

set_option maxHeartbeats 1400000 in
theorem atom_abs (n : ℕ) : |atom false n| ≤ 1 := by
  change |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

set_option maxHeartbeats 1400000 in
theorem val_one_bound (T : Param) (k : Bool) (N n : ℕ) : |val T k N n| ≤ 1 :=
  (val_abs _ _ _ _).trans (by unfold val atom;split <;> simp)

set_option maxHeartbeats 1400000 in
theorem slice_bound (N n : ℕ) (u : ℝ) : |slice N u n| ≤ (#n.divisors:ℝ) := by
  unfold slice
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 (fun i _ => atom_abs i)).trans ?_)
  simpa only [nsmul_eq_mul,mul_one] using
    (Nat.cast_le (α:=ℝ)).mpr (card_le_card (filter_subset (fun d => loc N d < u) n.divisors))

set_option maxHeartbeats 1400000 in
theorem pair_bound (T : Param) (N n : ℕ) (u v : ℝ) :
    |pair T N u v n| ≤ (#n.divisors:ℝ)^2 := by
  rw [pair,abs_mul,abs_mul,sq]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (val_one_bound T true N n)).trans
    (mul_le_mul (slice_bound _ _ _) (slice_bound _ _ _) (abs_nonneg _) (Nat.cast_nonneg _))

set_option maxHeartbeats 1400000 in
theorem four_bound (T : Param) (N a b c d : ℕ) (u v : ℝ) :
    |four T N u v a b c d| ≤ 1 := by
  unfold four
  split
  · simp only [abs_mul]
    have g {A B : ℝ} (i : A ≤ 1) (j : 0 ≤ B) (m : B ≤ 1) : A*B ≤ 1 :=
      (mul_le_of_le_one_left j i).trans m
    exact g (val_one_bound T true N a) (by positivity)
      (g (val_one_bound T false N b) (by positivity)
        (g (val_one_bound T false N c) (abs_nonneg _) (val_one_bound T true N d)))
  simp

set_option maxHeartbeats 1400000 in
theorem boxes_bound (T : Param) (N n : ℕ) (u v : ℝ) :
    |boxes (four T N u v) n| ≤ (#n.divisors:ℝ)^3 := by
  unfold boxes
  let D := (#n.divisors:ℝ)
  have e : 0 ≤ D := Nat.cast_nonneg _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (D*D) ?_).trans_eq ?_)
  · intro d hd
    obtain ⟨g,i⟩ := Nat.mem_divisors.mp hd
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ D ?_).trans ?_)
    · intro a _
      refine (abs_sum_le_sum_abs _ _).trans
        ((sum_le_card_nsmul _ _ 1 (fun c _ => four_bound _ _ _ _ _ _ _ _)).trans ?_)
      rw [nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd i (Nat.div_dvd_of_dvd g)))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (Nat.divisors_subset_of_dvd i g))) e
  rw [nsmul_eq_mul]
  unfold D
  ring

set_option maxHeartbeats 1400000 in
theorem agree (T : Param) (N : ℕ) (u v : ℝ) (i : n ∈ Ioc 0 N) (b : n ∉ exc T N) :
    pair T N u v n = boxes (four T N u v) n := by
  by_cases h : rough N T.M T.q n
  · exact pair_equal T N u v (not_not.mp fun t => b (mem_filter.mpr ⟨i,h,t⟩))
  have t : val T true N n = 0 := by simp [val,h]
  rw [pair,t,zero_mul]
  symm
  refine sum_eq_zero fun _ w => sum_eq_zero fun _ m => sum_eq_zero fun _ y => ?_
  rw [val_four T N w m y,t,zero_mul]

end
end R124.Paper.Rough
end

-- R124Port.RoughResult
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
def second (T : Param) (N : ℕ) (u v : ℝ) := tiny N 1 * ∑ n ∈ Ioc 0 N, pair T N u v n

set_option maxHeartbeats 1400000 in
theorem error_bound (T : Param) (s : T.s ≤ 1) (p : 0 < u) (q : 0 < v) (a : u ≤ 1)
    (h : 1 < N) (b : ∀ n : ℕ, 0 < n → n ≤ N → (#n.divisors:ℝ) ≤ powN N (T.s/6)) :
    |second T N u v - (dRaw T N u v + cRaw T N u v)| ≤ 4*tiny N (T.s/2) := by
  let D := powN N (T.s/6)
  have o : 1 ≤ D := pow1 h (by have := T.sp;positivity)
  have d := zero_le_one.trans o
  have e : (∑ n ∈ Ioc 0 N, (pair T N u v n - boxes (four T N u v) n)) =
      ∑ n ∈ exc T N, (pair T N u v n - boxes (four T N u v) n) :=
    (sum_subset (filter_subset _ _) (fun n i r => sub_eq_zero.mpr (agree T N u v i r))).symm
  rw [second,fold_raw T h p q a,fold_boxes T h,←mul_sub,←sum_sub_distrib,e,abs_mul,
    abs_of_pos (tiny_pos h _)]
  have g : ∀ n ∈ exc T N, |pair T N u v n - boxes (four T N u v) n| ≤ 2*D^3 := by
    intro n hn
    obtain ⟨z,l⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have t := b n z l
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add ((pair_bound T N n u v).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) t 2).trans (pow_le_pow_right₀ o (by decide : 2 ≤ 3))))
      ((boxes_bound T N n u v).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) t 3)))
  have t := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ g)
  rw [nsmul_eq_mul] at t
  refine (mul_le_mul_of_nonneg_left (t.trans
    (mul_le_mul_of_nonneg_right (exc_size T h s) (by positivity))) (tiny_pos h _).le).trans_eq ?_
  have y : D^3 = powN N (T.s/2) := by
    unfold D powN
    rw [←Real.rpow_mul_natCast (pn h).le]
    push_cast;ring_nf
  have r : powN N T.s = powN N (T.s/2)^2 := by
    unfold powN
    rw [←Real.rpow_mul_natCast (pn h).le]
    push_cast;ring_nf
  rw [y,r,tiny,tiny,top]
  field_simp [(powp h (T.s/2)).ne',(pn h).ne']
  ring

set_option maxHeartbeats 1400000 in
theorem pair_limit (T : Param) (s : T.s < 1) (p : 0 < u) (q : 0 < v)
    (a : u < 1) (b : v < 1) :
    Tendsto (fun N => second T N u v) atTop (𝓝 (gram T u v)) := by
  have t := gram_limit T s a b
  have y := (tiny_limit (half_pos T.sp)).const_mul 4
  rw [mul_zero] at y
  have e : Tendsto (fun N => second T N u v-(dRaw T N u v + cRaw T N u v)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ y
    filter_upwards [Minor.card_d (show 0 < T.s/6 by have := T.sp;positivity),eventually_gt_atTop 1]
      with N w h
    exact error_bound T s.le p q a.le h w
  simpa using e.add t

end
end R124.Paper.Rough
end

-- R124Port.RoughJump
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
variable {R : Input} {K : Knot} {i j : ℕ}
set_option maxHeartbeats 1400000 in
def height (R : Input) (i : ℕ) := ((i:ℝ)+1)/R.M
set_option maxHeartbeats 1400000 in
def coef (R : Input) (i : ℕ) : ℝ :=
  if i < R.H then (R.g.getD i 0 : ℤ) / (10:ℝ)^7 else 0
set_option maxHeartbeats 1400000 in
def jump (R : Input) (i : ℕ) := coef R i - coef R (i+1)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
theorem length_ok : models.all (fun r => decide (0 < r.H ∧ r.H < r.M)) = true := by
  decide +kernel

set_option maxHeartbeats 1400000 in
theorem length_of (h : R ∈ models) : 0 < R.H ∧ R.H < R.M :=
  of_decide_eq_true (List.all_eq_true.mp length_ok R h)

set_option maxHeartbeats 1400000 in
theorem height_ok (h : R ∈ models) (m : i ∈ range R.H) :
    0 < height R i ∧ height R i < 1 := by
  have a : (0:ℝ) < R.M := Nat.cast_pos.mpr (Wedge.row_member h).1
  unfold height
  refine ⟨by positivity, (div_lt_iff₀ a).mpr ?_⟩
  rw [one_mul]
  have b := (length_of h).2
  have c := mem_range.mp m
  exact_mod_cast (show i+1 < R.M by omega)

set_option maxHeartbeats 1400000 in
theorem power_loc (h : 1 < N) (p : 0 < d) (m : 0 < R.M) (i : ℕ) :
    loc N d < (i:ℝ)/R.M ↔ d^R.M < N^i := by
  have y := pn h
  have r : (0:ℝ) < d := Nat.cast_pos.mpr p
  rw [loc,div_lt_div_iff₀ (lp h) (Nat.cast_pos.mpr m),mul_comm (Real.log _),← Real.log_pow,
    ← Real.log_pow,Real.log_lt_log_iff (by positivity) (by positivity)]
  norm_cast

set_option maxHeartbeats 1400000 in
theorem bits (h : 1 < N) (p : 0 < d) (m : 0 < R.M) (i : ℕ) :
    loc N d < height R i ↔ Nat.log N (d^R.M) ≤ i := by
  rw [height,←Nat.cast_succ,power_loc h p m,←Nat.log_lt_iff_lt_pow h (by positivity)]
  omega

set_option maxHeartbeats 1400000 in
theorem telescope_jump (R : Input) (j : ℕ) :
    (∑ i ∈ range R.H, if j ≤ i then jump R i else 0) = coef R j := by
  by_cases t : j ≤ R.H
  · have b : ((range R.H).filter fun i => j ≤ i) = Ico j R.H := by
      ext i;simp [and_comm]
    rw [←sum_filter,b]
    have s := sum_Ico_sub (fun i => -coef R i) t
    rw [show coef R R.H = 0 by simp [coef],neg_zero,zero_sub,neg_neg] at s
    exact (sum_congr rfl fun i _ => show jump R i = -coef R (i+1) - -coef R i by
      unfold jump;ring).trans s
  have e : coef R j = 0 := by simp [coef,not_lt.mpr (not_le.mp t).le]
  rw [e]
  exact sum_eq_zero fun i hi => ite_eq_right (fun w => t (w.trans (mem_range.mp hi).le))

set_option maxHeartbeats 1400000 in
theorem expansion (h : R ∈ models) (p : 1 < N) (n : ℕ) :
    divisorSum R N n = ∑ i ∈ range R.H, jump R i * slice N (height R i) n := by
  simp only [divisorSum,slice,sum_filter,mul_sum]
  rw [sum_comm (s:=range R.H)]
  refine sum_congr rfl fun d hd => ?_
  have b := Nat.pos_of_mem_divisors hd
  have a := (Wedge.row_member h).1
  have m : ∀ i : ℕ, jump R i * (if loc N d < height R i then atom false d else 0) =
      (if Nat.log N (d^R.M) ≤ i then jump R i else 0) * atom false d := by
    intro i;simp only [bits p b a,mul_ite,ite_mul,mul_zero,zero_mul]
  simp_rw [m]
  rw [←sum_mul,telescope_jump,coef]
  simp only [Nat.log_lt_iff_lt_pow p (pow_ne_zero R.M b.ne')]
  split <;> simp [atom]
  ring

set_option maxHeartbeats 1400000 in
def matrix (T : Param) (R : Input) :=
  ∑ i ∈ range R.H, ∑ j ∈ range R.H, jump R i * jump R j * gram T (height R i) (height R j)

set_option maxHeartbeats 1400000 in
def sqSum (T : Param) (R : Input) (N : ℕ) :=
  tiny N 1 * ∑ n ∈ Ioc 0 N, val T true N n * divisorSum R N n ^ 2

set_option maxHeartbeats 1400000 in
theorem sqExpand (T : Param) (h : R ∈ models) (p : 1 < N) :
    sqSum T R N = ∑ i ∈ range R.H, ∑ j ∈ range R.H, jump R i * jump R j *
      second T N (height R i) (height R j) := by
  unfold sqSum second pair
  simp only [mul_sum]
  conv_rhs => arg 2;ext i;rw [sum_comm]
  rw [sum_comm (s:=range R.H) (t:=Ioc 0 N)]
  refine sum_congr rfl fun n _ => ?_
  rw [expansion h p,sq]
  simp only [sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1400000 in
theorem square_limit (T : Param) (s : T.s < 1) (h : R ∈ models) :
    Tendsto (sqSum T R) atTop (𝓝 (matrix T R)) := by
  have w : (sqSum T R) =ᶠ[atTop] (fun N =>
      ∑ i ∈ range R.H, ∑ j ∈ range R.H,
        jump R i * jump R j * second T N (height R i) (height R j)) :=
    (eventually_gt_atTop 1).mono fun _ p => sqExpand T h p
  refine Tendsto.congr' w.symm ?_
  exact tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj =>
    (pair_limit T s (height_ok h hi).1 (height_ok h hj).1
      (height_ok h hi).2 (height_ok h hj).2).const_mul _

end
end R124.Paper.Rough
end

-- R124Port.RoughPrimes
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
variable {R : Input} {K : Knot} {i j : ℕ}
set_option maxHeartbeats 1400000 in
def bound (T : Param) (R : Input) := max T.s ((R.H:ℝ)/R.M)
set_option maxHeartbeats 1400000 in
def width (R : Input) := ∑ i ∈ range R.H, |jump R i|
set_option maxHeartbeats 1400000 in
def shift (T : Param) (R : Input) (N n : ℕ) :=
  val T true N n * (1 - 2*divisorSum R N n)

set_option maxHeartbeats 1400000 in
theorem bound_small (s : T.s < 1) (h : R ∈ models) : bound T R < 1 := by
  refine max_lt s ((div_lt_iff₀ (Nat.cast_pos.mpr (Wedge.row_member h).1)).mpr ?_)
  rw [one_mul]
  exact Nat.cast_lt.mpr (length_of h).2

set_option maxHeartbeats 1400000 in
theorem prime_slice (N : ℕ) (p : n.Prime) (a : 0 < u) :
    slice N u n = if loc N n < u then 0 else 1 := by
  rw [slice,sum_filter,p.divisors,sum_insert (by simp [p.ne_one.symm]),sum_singleton,loc_unit,
    ite_eq_left a]
  split <;> simp [atom,ArithmeticFunction.moebius_apply_prime p]

set_option maxHeartbeats 1400000 in
theorem prime_shift (h : R ∈ models) (w : 1 < N) (p : n.Prime)
    (z : powN N (bound T R) < n) : shift T R N n = (Model.base R:ℝ) := by
  have o : rough N T.M T.q n := by
    refine Or.inr ⟨p.pos,?_⟩
    rw [p.minFac_eq,Wedge.powered T.mp]
    exact (powmono w (le_max_left T.s ((R.H:ℝ)/R.M))).trans_lt z
  have L := (lt_loc w p.pos).mpr z
  have a : ∀ i ∈ range R.H, slice N (height R i) n = 1 := by
    intro i hi
    have g : height R i ≤ (R.H:ℝ)/R.M := by
      rw [height,←Nat.cast_succ]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi)) (Nat.cast_nonneg _)
    rw [prime_slice N p (height_ok h hi).1,ite_eq_right (not_lt.mpr
      ((g.trans (le_max_right _ _)).trans L.le))]
  have e : divisorSum R N n = coef R 0 := by
    rw [expansion h w n]
    refine (sum_congr rfl fun i hi => ?_).trans (telescope_jump R 0)
    rw [a i hi,mul_one,ite_eq_left (Nat.zero_le _)]
  have j : R.g.getD 0 0 = firstG R := by
    unfold firstG;cases R.g <;> rfl
  rw [shift,val,ite_eq_left o,e,coef,ite_eq_left (length_of h).1,j,Model.base]
  simp only [atom,ite_true,one_mul]
  push_cast;ring

set_option maxHeartbeats 1400000 in
theorem prime_err (T : Param) (h : R ∈ models) (w : 1 < N) (p : n.Prime) :
    |shift T R N n - (Model.base R:ℝ)| ≤ 1+2*width R+|(Model.base R:ℝ)| := by
  have a : |divisorSum R N n| ≤ width R := by
    rw [expansion h w n]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [prime_slice N p (height_ok h hi).1]
    split <;> simp
  unfold shift
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (val_one_bound T true N n)).trans ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left a (by norm_num))

set_option maxHeartbeats 1400000 in
def primeBox (N : ℕ) := (Ioc 0 N).filter Nat.Prime
set_option maxHeartbeats 1400000 in
def corrected (T : Param) (R : Input) (N : ℕ) :=
  tiny N 1 * ∑ n ∈ primeBox N, shift T R N n

set_option maxHeartbeats 1400000 in
theorem cardPrime (N : ℕ) : #(primeBox N) = N.primeCounting := by
  rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  congr 1
  ext n
  simp only [primeBox,mem_filter,mem_range,mem_Ioc,Nat.lt_succ_iff]
  exact ⟨fun t => ⟨t.1.2,t.2⟩,fun t => ⟨⟨t.2.pos,t.1⟩,t.2⟩⟩

set_option maxHeartbeats 1400000 in
theorem pnt : Tendsto (fun N => tiny N 1 * #(primeBox N)) atTop (𝓝 1) := by
  have e := Nat.isEquivalent_primeCounting.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with N h
    exact (div_pos (pn h) (lp h)).ne')).mp e
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N h
  simp only [Pi.div_apply,Function.comp_apply,Nat.floor_natCast,tiny,top,cardPrime]
  field_simp [(pn h).ne',(lp h).ne']

end
end R124.Paper.Rough
end

-- R124Port.RoughModel
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
variable {R : Input} {K : Knot} {i j : ℕ}
set_option maxHeartbeats 1400000 in
theorem correct_limit (T : Param) (s : T.s < 1) (h : R ∈ models) :
    Tendsto (corrected T R) atTop (𝓝 (Model.base R:ℝ)) := by
  let A := (Model.base R:ℝ)
  let B := 1+2*width R+|A|
  have c : 0 ≤ B := by unfold B width;positivity
  have L := (tiny_limit (sub_pos.mpr (bound_small s h))).mul_const B
  rw [zero_mul] at L
  have e : Tendsto (fun N => corrected T R N - tiny N 1 * #(primeBox N)*A) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ L
    filter_upwards [eventually_gt_atTop 1] with N w
    let S := (primeBox N).filter fun n : ℕ => (n:ℝ) ≤ powN N (bound T R)
    have m := powp w (bound T R)
    have Y : S ⊆ ids (powN N (bound T R)) := by
      intro n hn
      obtain ⟨y,d⟩ := mem_filter.mp hn
      exact (mem_ids m.le).mpr ⟨(mem_filter.mp y).2.pos,d⟩
    have C : (#S:ℝ) ≤ powN N (bound T R) := by
      refine (Nat.cast_le.mpr (card_le_card Y)).trans ?_
      simpa [ids] using Nat.floor_le m.le
    have z : (∑ n ∈ primeBox N, (shift T R N n-A)) = ∑ n ∈ S, (shift T R N n-A) := by
      symm
      refine sum_subset (filter_subset _ _) fun n hn o => sub_eq_zero.mpr ?_
      exact prime_shift h w (mem_filter.mp hn).2 (lt_of_not_ge fun v => o (mem_filter.mpr ⟨hn,v⟩))
    have a : (∑ _n ∈ primeBox N, A) = #(primeBox N)*A := by simp
    rw [corrected,mul_assoc,←mul_sub,←a,←sum_sub_distrib,z,abs_mul,abs_of_pos (tiny_pos w _)]
    have j := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul S _ B
      (fun _ r => prime_err T h w (mem_filter.mp (mem_filter.mp r).1).2))
    rw [nsmul_eq_mul] at j
    refine (mul_le_mul_of_nonneg_left (j.trans (mul_le_mul_of_nonneg_right C c))
      (tiny_pos w _).le).trans_eq ?_
    rw [tiny,tiny,powdiff w]
    field_simp [m.ne',(powp w 1).ne']
  simpa using e.add (pnt.mul_const A)

set_option maxHeartbeats 1400000 in
theorem shape (h : R ∈ models) (w : K ∈ R.nodes) (T : Param) (m : T.M=R.M) (q : T.q=K.q)
    (a : 1 < N) :
    Roots.full R N K = sqSum T R N + corrected T R N := by
  have e : box N = Ioc 0 N := by ext n;rw [box,mem_Icc,mem_Ioc];omega
  unfold Roots.full sqSum corrected primeBox
  rw [e,sum_div,mul_sum,sum_filter,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  unfold Tree.Companion.component shift
  simp only [tiny,top,val,m,q]
  by_cases t : rough N R.M K.q n
  · have i := Roots.first_rough h w (Nat.zero_lt_of_lt a) t
    simp only [t,ite_true,model,i,atom,one_mul]
    by_cases p : n.Prime <;>simp only [p,ite_true,ite_false] <;>
      field_simp [(pn a).ne',(lp a).ne'] <;>ring
  simp [t]

set_option maxHeartbeats 1400000 in
def tableParam (R : Input) (K : Knot) :=
  { M := max 1 R.M, q := max 1 K.q,
    mp := zero_lt_one.trans_le (le_max_left _ _),
    qp := zero_lt_one.trans_le (le_max_left _ _) : Param }

set_option maxHeartbeats 1400000 in
theorem table_good (h : R ∈ models) (w : K ∈ R.nodes) :
    (tableParam R K).M = R.M ∧ (tableParam R K).q = K.q ∧ (tableParam R K).s < 1 := by
  obtain ⟨a,b,c,_⟩ := Curve.Grid.get R h K w
  have g : (tableParam R K).M = R.M := max_eq_right a
  have j : (tableParam R K).q = K.q := max_eq_right (by omega)
  refine ⟨g,j,?_⟩
  rw [Param.s,g,j,div_lt_iff₀ (Nat.cast_pos.mpr a),one_mul]
  exact Nat.cast_lt.mpr (by omega)

set_option maxHeartbeats 1400000 in
def value (R : Input) (K : Knot) :=
  matrix (tableParam R K) R + (Model.base R:ℝ)

set_option maxHeartbeats 1400000 in
theorem moments (h : R ∈ models) : Roots.Moments R (value R) := by
  intro K w
  obtain ⟨m,q,s⟩ := table_good h w
  apply ((square_limit _ s h).add (correct_limit _ s h)).congr'
  filter_upwards [eventually_gt_atTop 1] with N a
  exact (shape h w _ m q a).symm

set_option maxHeartbeats 1400000 in
theorem reduces (h : R ∈ models) : Tree.Companion.ConstantMoments R ↔ Encloses R (value R) := by
  constructor
  · rintro ⟨v,l,e⟩ k w
    rw [← tendsto_nhds_unique (l k w) (moments h k w)]
    exact e k w
  exact fun e => ⟨value R,moments h,e⟩

end
end R124.Paper.Rough
end

-- R124Port.RoughCertificate
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
variable {R : Input} {K : Knot} {i j : ℕ}
set_option maxHeartbeats 1400000 in
def RangeTest (R : Input) :=
  ∀ K ∈ R.nodes,
    (K.low:ℝ)/2^58 ≤ matrix (tableParam R K) R ∧
    matrix (tableParam R K) R ≤ (K.high:ℝ)/2^58

set_option maxHeartbeats 1400000 in
theorem numerical (h : R ∈ models) : Tree.Companion.ConstantMoments R ↔ RangeTest R := by
  rw [reduces h,Encloses,RangeTest]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  unfold value Model.lower Model.upper
  push_cast
  rw [add_comm _ (Model.base R : ℝ),add_le_add_iff_left,add_le_add_iff_left]

open Tree.Companion Center Local
set_option maxHeartbeats 1400000 in
structure Inputs : Prop where
  localFactors : Center.FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  primes : Available primesOnly
  weights : ∀ u (h : u ∈ models), Subtable.small u.pos = true → LargeSquares h
  numbers : ∀ u ∈ models, Subtable.small u.pos = true → RangeTest u

set_option maxHeartbeats 1400000 in
theorem suffices_for_three (hg : PrimitiveGRH) (h : Inputs) : Existence :=
  large_suffices hg ⟨h.localFactors,h.diagonal,h.differences,h.primes,h.weights,
    fun R a b => (numerical a).mpr (h.numbers R a b)⟩

end
end R124.Paper.Rough
end
