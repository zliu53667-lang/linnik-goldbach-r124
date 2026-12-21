import Conjectures.Goldbach.LinnikThreeUnconditional.Waves03

-- R124Port.GainCoordinates
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1400000 in
def old (a Y Z : ℝ) := (Z-(Y+a))/2-Y-1
set_option maxHeartbeats 1400000 in
def first (a Y Z : ℝ) := (Z-Y-1)/2-(Y+a)
set_option maxHeartbeats 1400000 in
def last (a Y Z : ℝ) := 57*Z/64 - 5*(Y+1)/2-(Y+a)
set_option maxHeartbeats 1400000 in
def alt (a Y Z : ℝ) := min (first a Y Z) (last a Y Z)
set_option maxHeartbeats 1400000 in
def floorZ (r a Y : ℝ) := max (2*r+3*Y+2*a+1) (64/57*(r+(Y+a)+5/2*(Y+1)))
set_option maxHeartbeats 1400000 in
def ceilZ (r a Y : ℝ) := 2*r+3*Y+a+2
set_option maxHeartbeats 1400000 in
def width (r a Y : ℝ) := max 0 (min (1-a) ((50*r-53*Y-7*a-46)/57))
set_option maxHeartbeats 1400000 in
def mu : ℝ := 25/128

set_option maxHeartbeats 1400000 in
structure Domain (a Y : ℝ) : Prop where
  a0 : 0 ≤ a
  a1 : a ≤ 1
  y1 : 1 ≤ Y
  y3 : Y ≤ 3

set_option maxHeartbeats 1400000 in
def Level (r : ℝ) := 21/10 ≤ r ∧ r ≤ 4

variable {a Y Z r s : ℝ}

set_option maxHeartbeats 1400000 in
theorem crosses : old a Y Z < r ∧ s < alt a Y Z ↔ floorZ s a Y < Z ∧ Z < ceilZ r a Y := by
  unfold floorZ ceilZ alt old first last
  rw [max_lt_iff,lt_min_iff]
  constructor
  · rintro ⟨h,g,m⟩;exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  · rintro ⟨⟨h,g⟩,m⟩;exact ⟨by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 1400000 in
theorem span (r a Y : ℝ) : width r a Y = max 0 (ceilZ r a Y - floorZ r a Y) := by
  unfold floorZ ceilZ width
  congr 1
  simp only [min_def,max_def]
  split_ifs <;> linarith

set_option maxHeartbeats 1400000 in
theorem low (d : Domain a Y) (h : Level r) : 5 < floorZ r a Y := by
  exact lt_max_of_lt_left (by linarith only [d.a0,d.y1,h.1])

set_option maxHeartbeats 1400000 in
theorem high (d : Domain a Y) (h : Level r) : ceilZ r a Y < 25 := by
  unfold ceilZ
  linarith only [d.a1,d.y3,h.2]

set_option maxHeartbeats 1400000 in
theorem width_mono (t : r ≤ s) (a Y : ℝ) : width r a Y ≤ width s a Y := by
  unfold width;gcongr

set_option maxHeartbeats 1400000 in
theorem growth (t : r ≤ s) (a Y : ℝ) :
    floorZ s a Y ≤ floorZ r a Y + 2*(s-r) := by
  rw [floorZ,floorZ,←max_add_add_right]
  exact max_le_max (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
def arg (T x y z : ℝ) := (T-x-y-z)/z

set_option maxHeartbeats 1400000 in
theorem to_old (a Y Z : ℝ) (n : 0 < Z) :
    arg ((1+(Y+a)/Z)/2) ((Y+a)/Z) (Y/Z) (1/Z) = old a Y Z := by
  unfold arg old;field_simp;ring

set_option maxHeartbeats 1400000 in
theorem to_alt (a Y Z : ℝ) (n : 0 < Z) :
    arg (Switch.v (Y/Z+1/Z)) ((Y+a)/Z) (Y/Z) (1/Z) = alt a Y Z := by
  rw [arg,Switch.formula]
  split
  next h =>
    have e : 128*(Y+1) ≤ 25*Z := by rw [← add_div] at h;field_simp at h;linarith
    rw [alt,min_eq_left (by unfold first last;linarith)]
    unfold first;field_simp;ring
  next h =>
    have e : 25*Z ≤ 128*(Y+1) := by rw [← add_div] at h;push Not at h;field_simp at h;linarith
    rw [alt,min_eq_right (by unfold first last;linarith)]
    unfold last;field_simp;ring

set_option maxHeartbeats 1400000 in
theorem v_cap (x : ℝ) : Switch.v x ≤ (1+mu)/2 := by
  rw [Switch.formula,mu];split <;> linarith

set_option maxHeartbeats 1400000 in
structure Usable (x y z : ℝ) : Prop where
  small : 1/25 < z
  main : 3/50 < x
  cap : x < mu
  left : 3/50 < y+z
  right : y+z < 2/9
  improve : Switch.v x < Switch.v (y+z)
  allocate : 2*x+y+z < Switch.v (y+z)
  capacity : 2*x+y+z+1/250 < Switch.v (y+z)

set_option maxHeartbeats 1400000 in
theorem usable (d : Domain a Y) (h : Level r) (o : old a Y Z < r) (u : r < alt a Y Z) :
    Usable ((Y+a)/Z) (Y/Z) (1/Z) := by
  obtain ⟨l,m⟩ := crosses.mp (And.intro o u)
  have lz := (low d h).trans l
  have uz := m.trans (high d h)
  have n : 0 < Z := by linarith
  have j := (max_lt_iff.mp l).2
  unfold ceilZ at m
  have z : 53*Y + 7*a + 46 < 50*r := by linarith
  have y : Y+a < r := by linarith only [z,d.a1,h.1]
  have cc : (1+(Y+a)/Z)/2 < Switch.v (Y/Z+1/Z) := by
    rw [← to_old _ _ _ n] at o
    rw [← to_alt _ _ _ n] at u
    unfold arg at o u
    have q := (div_lt_div_iff_of_pos_right (by positivity : 0 < (1:ℝ)/Z)).mp (o.trans u)
    linarith
  have x : 3/50 < (Y+a)/Z := by
    rw [lt_div_iff₀ n];linarith only [m,h.2,d.y1,d.a0]
  have w := (Switch.caps (Y/Z+1/Z)).1
  refine ⟨by rw [lt_div_iff₀ n];linarith,x,?_,by linarith,?_,?_,?_,?_⟩
  · linarith only [cc,v_cap (Y/Z+1/Z)]
  · rw [←add_div,div_lt_iff₀ n]
    linarith only [j,z,h.1,d.a0]
  · exact (Switch.caps _).1.trans_lt cc
  · rw [← to_alt _ _ _ n,arg,lt_div_iff₀ (by positivity)] at u
    have gg := div_lt_div_of_pos_right y n
    rw [mul_one_div] at u
    linarith
  · rw [←to_alt _ _ _ n,arg,lt_div_iff₀ (by positivity), mul_one_div] at u
    have gg : (Y+a)/Z + 1/250 < r/Z := by
      rw [add_comm,← lt_sub_iff_add_lt,←sub_div,lt_div_iff₀ n]
      linarith only [z,d.y1,d.a1,uz]
    linarith

end
end R124.Paper.Gain
end

-- R124Port.GainLog
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1400000 in
def logCap (P Q : ℝ) := (P^2+10*P*Q+Q^2)/(6*P*Q*(P+Q))
set_option maxHeartbeats 1400000 in
def surplus (x : ℝ) := (x-1)*logCap x 1 - Real.log x

set_option maxHeartbeats 1400000 in
theorem surplus_deriv {x : ℝ} (p : 0 < x) :
    HasDerivAt surplus ((x-1)^4/(6*x^2*(x+1)^2)) x := by
  have h := hasDerivAt_id' x
  have a := ((h.pow 2).add (h.const_mul 10)).add_const 1
  have b := (h.const_mul 6).mul (h.add_const 1)
  have s := ((h.sub_const 1).mul (a.div b (by dsimp;positivity))).sub
    (Real.hasDerivAt_log p.ne')
  convert s using 1
  · ext z
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.add_apply,Pi.pow_apply,surplus,logCap]
    ring
  · dsimp;field_simp;ring

set_option maxHeartbeats 1400000 in
theorem upper_log {P Q : ℝ} (q : 0 < Q) (t : Q ≤ P) :
    Real.log (P/Q) ≤ (P-Q)*logCap P Q := by
  have h : MonotoneOn surplus (Set.Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x => (x-1)^4/(6*x^2*(x+1)^2))
      (convex_Ici _)
    · intro x hx
      exact (surplus_deriv (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (surplus_deriv (zero_lt_one.trans_le (interior_subset hx))).hasDerivWithinAt
    · intro x _
      positivity
  have v := h (Set.mem_Ici.mpr (le_refl (1:ℝ))) (Set.mem_Ici.mpr ((one_le_div q).mpr t)) ((one_le_div q).mpr t)
  simp only [surplus,sub_self,zero_mul,Real.log_one,sub_nonneg] at v
  refine v.trans_eq ?_
  have p := q.trans_le t
  unfold logCap
  have : 0 < P/Q+1 := by positivity
  field_simp

set_option maxHeartbeats 1400000 in
def f (x : ℝ) := 2 * Real.log (x-1)/x
set_option maxHeartbeats 1400000 in
def cl (x : ℝ) := min 4 (max (21/10) x)
set_option maxHeartbeats 1400000 in
def fc (x : ℝ) := f (cl x)
set_option maxHeartbeats 1400000 in
def inc (a Y Z : ℝ) := max 0 (fc (alt a Y Z) - fc (old a Y Z))

set_option maxHeartbeats 1400000 in
theorem f_deriv {x : ℝ} (p : 1 < x) :
    HasDerivAt f ((2*(1/(x-1))*x-2*Real.log (x-1))/x^2) x := by
  have h := hasDerivAt_id' x
  have a := ((h.sub_const 1).log (by dsimp;linarith)).const_mul 2
  simpa [Pi.div_def] using! a.div h (by dsimp;linarith)

set_option maxHeartbeats 1400000 in
theorem f_mono : MonotoneOn f (Set.Icc (21/10) 4) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (f':=fun x => (2*(1/(x-1))*x-2*Real.log (x-1))/x^2) (convex_Icc _ _)
  · intro x hx;exact (f_deriv (lt_of_lt_of_le (by norm_num) hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    exact (f_deriv (lt_of_lt_of_le (by norm_num) (interior_subset hx).1)).hasDerivWithinAt
  intro x hx
  obtain ⟨a,b⟩ := interior_subset hx
  have p : 0 < x-1 := by linarith
  have r : 4/3 ≤ x/(x-1) := by rw [le_div_iff₀ p];linarith
  have l := (Real.log_le_log p (show x-1 ≤ 3 by linarith)).trans Real.log_three_lt_d9.le
  apply div_nonneg _ (sq_nonneg _)
  rw [mul_assoc,one_div,inv_mul_eq_div]
  linarith

set_option maxHeartbeats 1400000 in
theorem level_cl (x : ℝ) : Level (cl x) :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

set_option maxHeartbeats 1400000 in
theorem cl_at {x : ℝ} (h : Level x) : cl x = x :=
  (congrArg (min (4:ℝ)) (max_eq_right h.1)).trans (min_eq_right h.2)

set_option maxHeartbeats 1400000 in
theorem cl_mono : Monotone cl := by
  intro x y h
  unfold cl;gcongr

set_option maxHeartbeats 1400000 in
theorem fc_mono : Monotone fc :=
  fun _ _ h => f_mono (level_cl _) (level_cl _) (cl_mono h)

set_option maxHeartbeats 1400000 in
theorem continuous_fc : Continuous fc := by
  have h : Continuous cl := by unfold cl;fun_prop
  exact continuous_iff_continuousAt.mpr (fun x =>
    (f_deriv (x:=cl x) (by linarith [(level_cl x).1])).continuousAt.comp h.continuousAt)

set_option maxHeartbeats 1400000 in
theorem continuous_inc : Continuous (fun p : ℝ × ℝ × ℝ => inc p.1 p.2.1 p.2.2) := by
  unfold inc alt first last old
  have := continuous_fc
  fun_prop

end
end R124.Paper.Gain
end

-- R124Port.GainLayer
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

open MeasureTheory

set_option maxHeartbeats 520000 in
def portion (r a Y Z : ℝ) :=
  max 0 (min (f r) (fc (alt a Y Z)) - fc (old a Y Z))

set_option maxHeartbeats 520000 in
def area (r a Y : ℝ) := ∫ Z in (5:ℝ)..25, portion r a Y Z

variable {r s a Y Z : ℝ}

set_option maxHeartbeats 520000 in
theorem cont_portion (r : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => portion r p.1 p.2.1 p.2.2) := by
  unfold portion alt first last old
  have := continuous_fc
  fun_prop

set_option maxHeartbeats 520000 in
theorem cont_slice (r a Y : ℝ) : Continuous (portion r a Y) := by
  unfold portion alt first last old
  have := continuous_fc
  fun_prop

set_option maxHeartbeats 520000 in
theorem slope (p : Level r) (q : Level s) (h : r ≤ s) : f r ≤ f s :=
  f_mono p q h

set_option maxHeartbeats 520000 in
theorem bar (p : Level r) (q : Level s) (h : r ≤ s) :
    (Set.Ioo (floorZ s a Y) (ceilZ r a Y)).indicator (fun _ => f s - f r) Z ≤
      portion s a Y Z - portion r a Y Z := by
  have rs := slope p q h
  by_cases m : Z ∈ Set.Ioo (floorZ s a Y) (ceilZ r a Y)
  · rw [Set.indicator_of_mem m]
    obtain ⟨l,u⟩ := crosses.mpr m
    have a1 := fc_mono l.le
    have a2 := fc_mono u.le
    simp only [fc,cl_at p] at a1
    simp only [fc,cl_at q] at a2
    change fc (old a Y Z) ≤ f r at a1
    change f s ≤ fc (alt a Y Z) at a2
    rw [portion,portion,min_eq_left a2,min_eq_left (rs.trans a2),
      max_eq_right (sub_nonneg.mpr (a1.trans rs)),max_eq_right (sub_nonneg.mpr a1)]
    linarith
  rw [Set.indicator_of_notMem m,sub_nonneg]
  unfold portion;gcongr

set_option maxHeartbeats 520000 in
theorem bar_integral (d : Domain a Y) (p : Level r) (q : Level s) (h : r ≤ s) :
    (f s - f r) * max 0 (ceilZ r a Y - floorZ s a Y) ≤ area s a Y - area r a Y := by
  let S := Set.Ioo (floorZ s a Y) (ceilZ r a Y)
  have hb : (5:ℝ) ≤ 25 := by norm_num
  have b : S ⊆ Set.Ioc 5 25 := fun _ z =>
    ⟨(low d q).trans z.1,(z.2.trans (high d p)).le⟩
  have im : IntervalIntegrable (S.indicator (fun _ => f s - f r)) volume 5 25 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
      (IntegrableOn.indicator (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)) measurableSet_Ioo)
  have x := (cont_slice s a Y).intervalIntegrable (μ:=volume) 5 25
  have y := (cont_slice r a Y).intervalIntegrable (μ:=volume) 5 25
  have j := intervalIntegral.integral_mono_on hb im (x.sub y) (fun _ _ => bar p q h)
  rw [intervalIntegral.integral_sub x y,
    intervalIntegral.integral_of_le hb,setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right b,setIntegral_const,smul_eq_mul] at j
  change volume.real (Set.Ioo (floorZ s a Y) (ceilZ r a Y)) * (f s - f r) ≤ _ at j
  rwa [Real.volume_real_Ioo,max_comm,mul_comm] at j

set_option maxHeartbeats 520000 in
theorem bar_loss (d : Domain a Y) (p : Level r) (q : Level s) (h : r ≤ s) :
    (f s - f r) * (width r a Y - 2*(s-r)) ≤ area s a Y - area r a Y := by
  refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (slope p q h))).trans
    (bar_integral d p q h)
  rw [span,sub_le_iff_le_add]
  refine max_le (by have e := le_max_left (0:ℝ) (ceilZ r a Y - floorZ s a Y);linarith) ?_
  linarith only [growth h a Y,le_max_right (0:ℝ) (ceilZ r a Y - floorZ s a Y)]

end
end R124.Paper.Gain
end

-- R124Port.GainBars
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 580000 in
theorem bar_refine {a Y r s : ℝ} (d : Domain a Y) (p : Level r) (q : Level s) (h : r ≤ s) (n : ℕ) :
    (f s - f r) * (width r a Y - 2*(s-r)*((1:ℝ)/2)^n) ≤ area s a Y - area r a Y := by
  induction n generalizing r s with
  | zero => simpa using bar_loss d p q h
  | succ n ih =>
    let m := (r+s)/2
    have l : r ≤ m := by unfold m;linarith
    have z : m ≤ s := by unfold m;linarith
    have v : Level m := ⟨p.1.trans l,z.trans q.2⟩
    have a1 := ih p v l
    have a2 := ih v q z
    have b := mul_le_mul_of_nonneg_left (width_mono l a Y) (sub_nonneg.mpr (slope v q z))
    rw [pow_succ]
    unfold m at *
    linarith only [a1,a2,b]

set_option maxHeartbeats 580000 in
theorem bar_full {a Y r s : ℝ} (d : Domain a Y) (p : Level r) (q : Level s) (h : r ≤ s) :
    (f s - f r) * width r a Y ≤ area s a Y - area r a Y := by
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have v := ((z.const_mul (2*(s-r))).const_sub (width r a Y)).const_mul (f s - f r)
  rw [mul_zero,sub_zero] at v
  exact le_of_tendsto v (Eventually.of_forall fun n => bar_refine d p q h n)

set_option maxHeartbeats 580000 in
theorem total_bar {a Y : ℝ} (d : Domain a Y) {n : ℕ} (r : ℕ → ℝ)
    (lo : r 0 = 21/10) (hi : r n = 4) (h : Monotone r) :
    ∑ i ∈ range n, (f (r (i+1))-f (r i)) * width (r i) a Y ≤ ∫ Z in (5:ℝ)..25, inc a Y Z := by
  have lev : ∀ j ≤ n, Level (r j) := fun j hj =>
    ⟨lo ▸ h (Nat.zero_le j),hi ▸ h hj⟩
  have e (i : ℕ) (h' : i ∈ range n) :=
    bar_full d (lev i (mem_range.mp h').le) (lev (i+1) (mem_range.mp h')) (h (Nat.le_succ _))
  have b := sum_le_sum e
  rw [sum_range_sub (fun j => area (r j) a Y),lo,hi] at b
  refine b.trans ?_
  have w : portion (21/10) a Y = fun _ => 0 := by
    ext Z
    have z := f_mono (show Level (21/10) by unfold Level;norm_num) (level_cl (old a Y Z))
      (level_cl _).1
    exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans z))
  have u : portion 4 a Y = inc a Y := by
    ext Z
    have z := f_mono (level_cl (alt a Y Z)) (show Level 4 by unfold Level;norm_num)
      (level_cl _).2
    unfold portion inc
    rw [min_eq_right (show fc (alt a Y Z) ≤ f 4 from z)]
  simp [area,w,u]

end
end R124.Paper.Gain
end

-- R124Port.GainColumns
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

open MeasureTheory

set_option maxHeartbeats 1400000 in
def base (r a : ℝ) := (50*r-46-7*a)/53
set_option maxHeartbeats 1400000 in
def ht (r a : ℝ) := max 0 (min (1-a) ((53/57)*(base r a-1)))
set_option maxHeartbeats 1400000 in
def corner (r a : ℝ) := base r a - 57/53*ht r a
set_option maxHeartbeats 1400000 in
def top (r a : ℝ) := base r a + a/2
set_option maxHeartbeats 1400000 in
def bot (r a : ℝ) := corner r a + a/2
set_option maxHeartbeats 1400000 in
def slice (r a Y : ℝ) := width r a Y / (Y+a/2)^2
set_option maxHeartbeats 1400000 in
def estimate (r a : ℝ) :=
  ht r a * (1 / (1+a/2) - logCap (top r a) (bot r a))

variable {r a Y : ℝ}

set_option maxHeartbeats 1400000 in
theorem base_le (h : Level r) (p : 0 ≤ a) : base r a < 3 := by
  unfold base; linarith only [p,h.2]

set_option maxHeartbeats 1400000 in
theorem base_pos (h : Level r) (p : a ≤ 1) : 0 < base r a := by
  unfold base;linarith only [p,h.1]

set_option maxHeartbeats 1400000 in
theorem ht_plain (p : a ≤ 1) (u : 1 ≤ base r a) :
    ht r a = min (1-a) ((53/57)*(base r a-1)) :=
  max_eq_right (le_min (by linarith) (by linarith))

set_option maxHeartbeats 1400000 in
theorem corn (p : a ≤ 1) (u : 1 ≤ base r a) :
    1 ≤ corner r a ∧ corner r a ≤ base r a := by
  have v : 0 ≤ ht r a := le_max_left _ _
  have e : ht r a ≤ 53/57*(base r a-1) := by rw [ht_plain p u]; exact min_le_right _ _
  unfold corner; constructor <;> linarith

set_option maxHeartbeats 1400000 in
theorem width_eq (r a Y : ℝ) :
    width r a Y = max 0 (min (1-a) ((53/57)*(base r a-Y))) := by
  rw [width,base]
  congr 2;ring

set_option maxHeartbeats 1400000 in
theorem width_beyond (v : base r a ≤ Y) : width r a Y = 0 := by
  rw [width_eq]
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

set_option maxHeartbeats 1400000 in
theorem width_before (p : a ≤ 1) (u : 1 ≤ base r a) (m : Y ∈ Set.Icc 1 (corner r a)) :
    width r a Y = ht r a := by
  obtain ⟨l,h⟩ := m
  rw [width_eq,ht_plain p u]
  have t := h
  rw [corner,ht_plain p u] at t
  simp only [max_def,min_def] at t ⊢
  split_ifs at * <;> linarith

set_option maxHeartbeats 1400000 in
theorem width_between (p : a ≤ 1) (u : 1 ≤ base r a) (m : Y ∈ Set.Icc (corner r a) (base r a)) :
    width r a Y = 53/57*(base r a-Y) := by
  obtain ⟨l,h⟩ := m
  have v : ht r a ≤ 1-a := by rw [ht_plain p u];exact min_le_left _ _
  rw [width_eq,min_eq_right (by unfold corner at l;linarith),max_eq_right (by linarith)]

set_option maxHeartbeats 1400000 in
theorem slice_cont (r : ℝ) (p : 0 ≤ a) :
    ContinuousOn (slice r a) (Set.Ici 1) := by
  have h : Continuous (width r a) := by unfold width;fun_prop
  have l : Continuous (fun Y : ℝ => (Y+a/2)^2) := by fun_prop
  refine h.continuousOn.div l.continuousOn ?_
  intro x hx
  exact (sq_pos_of_pos (show 0 < x+a/2 by have : 1 ≤ x := hx;linarith)).ne'

set_option maxHeartbeats 1400000 in
theorem slice_int (r : ℝ) (p : 0 ≤ a) {u v : ℝ} (x : 1 ≤ u) (m : u ≤ v) :
    IntervalIntegrable (slice r a) volume u v :=
  ContinuousOn.intervalIntegrable_of_Icc m ((slice_cont r p).mono fun _ h => x.trans h.1)

set_option maxHeartbeats 1400000 in
theorem flat_deriv (p : 0 ≤ a) (q : a ≤ 1) (u : 1 ≤ base r a)
    (m : Y ∈ Set.Icc 1 (corner r a)) :
    HasDerivAt (fun y => -ht r a * (y+a/2)⁻¹) (slice r a Y) Y := by
  have t : 0 < Y+a/2 := by linarith only [m.1,p]
  have e := (((hasDerivAt_id' Y).add_const (a/2)).inv t.ne').const_mul (-ht r a)
  rw [slice,width_before q u m]
  convert e using 1
  ring

set_option maxHeartbeats 1400000 in
theorem slant_deriv (p : 0 ≤ a) (q : a ≤ 1) (u : 1 ≤ base r a)
    (m : Y ∈ Set.Icc (corner r a) (base r a)) :
    HasDerivAt (fun y => -(53/57)*(top r a*(y+a/2)⁻¹ + Real.log (y+a/2))) (slice r a Y) Y := by
  have t : 0 < Y+a/2 := by linarith only [m.1,p,(corn q u).1]
  have l := (hasDerivAt_id' Y).add_const (a/2)
  have e := (((l.inv t.ne').const_mul (top r a)).add (l.log t.ne')).const_mul (-(53/57))
  rw [slice,width_between q u m]
  convert e using 1
  dsimp [top];field_simp;ring

end
end R124.Paper.Gain
end

-- R124Port.GainColumnInt
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

open MeasureTheory
variable {r a Y : ℝ}

set_option maxHeartbeats 1400000 in
theorem column_formula (h : Level r) (p : 0 ≤ a) (q : a ≤ 1) (u : 1 ≤ base r a) :
    (∫ Y in (1:ℝ)..3, slice r a Y) =
       ht r a / (1+a/2) - 53/57 * Real.log (top r a / bot r a) := by
  obtain ⟨l,m⟩ := corn q u
  have b := (base_le h p).le
  have i := slice_int r p le_rfl l
  have j := slice_int r p l m
  have k := slice_int r p u b
  have i1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y => -ht r a * (y+a/2)⁻¹)
    (fun Y hy => flat_deriv p q u (by rwa [Set.uIcc_of_le l] at hy)) i
  have j1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y => -(53/57)*(top r a*(y+a/2)⁻¹ + Real.log (y+a/2)))
    (fun Y hy => slant_deriv p q u (by rwa [Set.uIcc_of_le m] at hy)) j
  have k1 : (∫ Y in base r a..3, slice r a Y) = 0 := by
    have z : Set.EqOn (slice r a) (fun _ => 0) (Set.uIcc (base r a) 3) := by
      intro Y hy
      rw [Set.uIcc_of_le b] at hy
      rw [slice,width_beyond hy.1,zero_div]
    rw [intervalIntegral.integral_congr z];simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (slice_int r p le_rfl u) k,
    ← intervalIntegral.integral_add_adjacent_intervals i j,i1,j1,k1]
  have e : top r a = bot r a + 57/53*ht r a := by unfold top bot corner;ring
  have v : 0 < bot r a := by unfold bot;linarith
  have z : 0 < top r a := by unfold top;linarith
  rw [Real.log_div z.ne' v.ne']
  change -ht r a * (bot r a)⁻¹ - -ht r a * (1+a/2)⁻¹ +
    (-(53/57)*(top r a*(top r a)⁻¹+Real.log (top r a)) -
      -(53/57)*(top r a*(bot r a)⁻¹+Real.log (bot r a))) + 0 = _
  rw [mul_inv_cancel₀ z.ne',e,add_mul,mul_inv_cancel₀ v.ne']
  ring

set_option maxHeartbeats 1400000 in
theorem column_lower (h : Level r) (p : 0 ≤ a) (q : a ≤ 1) :
    estimate r a ≤ ∫ Y in (1:ℝ)..3, slice r a Y := by
  by_cases u : 1 ≤ base r a
  · rw [column_formula h p q u,estimate]
    obtain ⟨l,m⟩ := corn q u
    have v : 0 < bot r a := by unfold bot;linarith
    have k : bot r a ≤ top r a := by unfold bot top;linarith
    have e : top r a - bot r a = 57/53*ht r a := by unfold bot top corner;ring
    have r1 := upper_log v k
    rw [e] at r1
    rw [mul_sub,mul_one_div]
    linarith only [r1]
  have w : ht r a = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [estimate,w,zero_mul]
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun Y _ => div_nonneg (le_max_left _ _) (sq_nonneg _))

end
end R124.Paper.Gain
end

-- R124Port.GainIntegral
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

open MeasureTheory
set_option maxHeartbeats 1400000 in
def zcol (a Y : ℝ) := (∫ Z in (5:ℝ)..25, inc a Y Z) / (max 1 (Y*(Y+a)))
set_option maxHeartbeats 1400000 in
def inner (a : ℝ) := ∫ Y in (1:ℝ)..3, zcol a Y
set_option maxHeartbeats 1400000 in
def total := ∫ a in (0:ℝ)..1, inner a

set_option maxHeartbeats 1400000 in
theorem cont_col : Continuous (Function.uncurry zcol) := by
  have v : Continuous (Function.uncurry (fun p : ℝ × ℝ => inc p.1 p.2)) := by
    unfold Function.uncurry inc alt first last old
    have := continuous_fc
    fun_prop
  have y := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) v 5 25
  have u : Continuous (fun p : ℝ × ℝ => max 1 (p.2*(p.2+p.1))) := by fun_prop
  exact y.div u (fun p => (zero_lt_one.trans_le (le_max_left _ _)).ne')

set_option maxHeartbeats 1400000 in
theorem cont_inner : Continuous inner :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cont_col 1 3

set_option maxHeartbeats 1400000 in
theorem zcol_eq {a Y : ℝ} (p : 0 ≤ a) (h : 1 ≤ Y) :
    zcol a Y = (∫ Z in (5:ℝ)..25, inc a Y Z) / (Y*(Y+a)) := by
  rw [zcol,max_eq_right (by nlinarith)]

set_option maxHeartbeats 1400000 in
theorem slice_bound {a b Y : ℝ} (p : 0 ≤ a) (l : a ≤ b) (h : 1 ≤ Y) (r : ℝ) :
    slice r b Y ≤ width r a Y / (Y*(Y+a)) := by
  have z : 0 < Y := by linarith
  refine div_le_div₀ (le_max_left _ _) ?_ (by positivity) ?_
  · unfold width;gcongr
  · nlinarith [sq_nonneg a]

variable {a b : ℝ} {n : ℕ}

set_option maxHeartbeats 1400000 in
theorem integrate_column (p : 0 ≤ a) (l : a ≤ b) (u : b ≤ 1)
    (r : ℕ → ℝ) (lo : r 0 = 21/10) (hi : r n = 4) (h : Monotone r) :
    ∑ i ∈ range n, (f (r (i+1))-f (r i)) * estimate (r i) b ≤ inner a := by
  have pb := p.trans l
  have lev : ∀ i ≤ n, Level (r i) := fun i m => ⟨lo ▸ h (Nat.zero_le i),hi ▸ h m⟩
  let wt i := f (r (i+1))-f (r i)
  have nn (i) (m : i ∈ range n) : 0 ≤ wt i :=
    sub_nonneg.mpr (slope (lev i (mem_range.mp m).le) (lev (i+1) (mem_range.mp m)) (h (Nat.le_succ _)))
  let t (i : ℕ) (Y : ℝ) := wt i * slice (r i) b Y
  have in1 : ∀ i ∈ range n, IntervalIntegrable (t i) volume 1 3 :=
    fun i _ => (slice_int (r i) pb le_rfl (by norm_num : (1:ℝ) ≤ 3)).const_mul _
  calc
    _ ≤ ∑ i ∈ range n, ∫ Y in (1:ℝ)..3, t i Y := by
      refine sum_le_sum fun i m => ?_
      unfold t
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (column_lower (lev _ (mem_range.mp m).le) pb u) (nn i m)
    _ = ∫ Y in (1:ℝ)..3, ∑ i ∈ range n, t i Y :=
      (intervalIntegral.integral_finsetSum in1).symm
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 3)
        (by simpa only [← Finset.sum_apply] using (IntervalIntegrable.sum _ in1)) ((cont_col.uncurry_left a).intervalIntegrable _ _) ?_
      intro Y hY
      have d : Domain a Y := ⟨p,l.trans u,hY.1,hY.2⟩
      rw [zcol_eq p hY.1]
      have z : 0 < Y := by linarith only [hY.1]
      refine le_trans ?_ (div_le_div_of_nonneg_right (total_bar d r lo hi h) (by positivity))
      rw [sum_div]
      exact sum_le_sum fun i m => by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (slice_bound p l hY.1 _) (nn i m)

end
end R124.Paper.Gain
end

-- R124Port.GainGrid
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

open MeasureTheory

set_option maxHeartbeats 1400000 in
theorem cap_le {P Q : ℝ} (p : 0 < Q) (h : Q ≤ P) : logCap P Q ≤ 1/Q := by
  have b := p.trans_le h
  rw [logCap,div_le_div_iff₀ (by positivity) p]
  have v := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5*P+Q by positivity)
  linarith only [mul_nonneg v p.le]

set_option maxHeartbeats 1400000 in
theorem estimate_nn {r a : ℝ} (l : 0 ≤ a) (s : a ≤ 1) : 0 ≤ estimate r a := by
  by_cases u : 1 ≤ base r a
  · obtain ⟨h,t⟩ := corn s u
    have p : 0 < bot r a := by unfold bot; linarith
    have v : 1+a/2 ≤ bot r a := by unfold bot; linarith
    have m : bot r a ≤ top r a := by unfold bot top;linarith
    exact mul_nonneg (le_max_left _ _) (sub_nonneg.mpr ((cap_le p m).trans
      (one_div_le_one_div_of_le (by positivity) v)))
  have w : ht r a = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
  simp only [estimate,w,zero_mul,le_refl]

set_option maxHeartbeats 1400000 in
def rp (i : ℕ) := 21/10 + 19*(i:ℝ)/(10*64)
set_option maxHeartbeats 1400000 in
def ap (j : ℕ) := (j:ℝ) / 48

set_option maxHeartbeats 1400000 in
theorem rp_start : rp 0 = 21/10 := by norm_num [rp]
set_option maxHeartbeats 1400000 in
theorem rp_stop : rp 64 = 4 := by norm_num [rp]
set_option maxHeartbeats 1400000 in
theorem rp_mono : Monotone rp := by intro i j e; unfold rp;gcongr
set_option maxHeartbeats 1400000 in
theorem rp_level {i : ℕ} (hi : i ≤ 64) : Level (rp i) :=
  ⟨rp_start ▸ rp_mono (Nat.zero_le _),rp_stop ▸ rp_mono hi⟩

set_option maxHeartbeats 1400000 in
theorem ap_le {j : ℕ} (h : j ≤ 48) : ap j ≤ 1 := by
  rw [ap, div_le_one (by norm_num : (0:ℝ)<48)];exact_mod_cast h
set_option maxHeartbeats 1400000 in
theorem ap_nonneg (j : ℕ) : 0 ≤ ap j := by unfold ap;positivity
set_option maxHeartbeats 1400000 in
theorem ap_step (j : ℕ) : ap (j+1) - ap j = 1/48 := by unfold ap;push_cast;ring

set_option maxHeartbeats 1400000 in
def widthSum (i : ℕ) := ∑ j ∈ range 48, estimate (rp i) (ap (j+1))
set_option maxHeartbeats 1400000 in
def increment (i : ℕ) := f (rp (i+1)) - f (rp i)

set_option maxHeartbeats 1400000 in
theorem grid :
    (∑ i ∈ range 64, increment i * widthSum i) / 48 ≤ total := by
  have h j : IntervalIntegrable inner volume (ap j) (ap (j+1)) :=
    cont_inner.intervalIntegrable _ _
  have v (j : ℕ) (hj : j ∈ range 48) :
      1/48 * ∑ i ∈ range 64, increment i * estimate (rp i) (ap (j+1)) ≤
        ∫ a in ap j..ap (j+1), inner a := by
    let c := ∑ i ∈ range 64, increment i * estimate (rp i) (ap (j+1))
    have b : ap j ≤ ap (j+1) := sub_nonneg.mp (by rw [ap_step];norm_num)
    have r := intervalIntegral.integral_mono_on (f:=fun _ => c) b
      intervalIntegrable_const (h j) (fun a ha =>
      integrate_column ((ap_nonneg _).trans ha.1) ha.2 (ap_le (mem_range.mp hj))
        rp rp_start rp_stop rp_mono)
    rw [intervalIntegral.integral_const,ap_step,smul_eq_mul] at r
    exact r
  have m := sum_le_sum v
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=ap) (fun j _ => h j),
    show ap 0 = 0 by norm_num [ap],show ap 48 = 1 by norm_num [ap],←mul_sum,sum_comm] at m
  unfold widthSum
  simp_rw [mul_sum]
  rw [one_div,inv_mul_eq_div] at m
  exact m

end
end R124.Paper.Gain
end

-- R124Port.GainInteger
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

set_option maxHeartbeats 1400000 in
def R (i : ℕ) := 4032+57*i
set_option maxHeartbeats 1400000 in
def A (j : ℕ) := 40*j
set_option maxHeartbeats 1400000 in
def B (i j : ℕ) := 50*R i - (46*1920+7*A j)
set_option maxHeartbeats 1400000 in
def W (i j : ℕ) := min (57*(1920-A j)) (B i j - 53*1920)
set_option maxHeartbeats 1400000 in
def P (i j : ℕ) := 2*B i j+53*A j
set_option maxHeartbeats 1400000 in
def Q (i j : ℕ) := P i j - 2*W i j
set_option maxHeartbeats 1400000 in
def S (j : ℕ) := 2*1920+A j
set_option maxHeartbeats 1400000 in
def scale : ℕ := 10000000000
set_option maxHeartbeats 1400000 in
def cube (p q : ℕ) := p*q*(p+q)
set_option maxHeartbeats 1400000 in
def quad (p q : ℕ) := p*p+10*p*q+q*q
set_option maxHeartbeats 1400000 in
def numerator (s p q : ℕ) := 12*cube p q - 106*s*quad p q
set_option maxHeartbeats 1400000 in
def denom (s p q : ℕ) := 57*(6*s*cube p q)

set_option maxHeartbeats 1400000 in
def cell (i j : ℕ) : ℕ :=
  scale * W i j * numerator (S j) (P i j) (Q i j) / denom (S j) (P i j) (Q i j)

set_option maxHeartbeats 1400000 in
def term (i k : ℕ) : ℕ :=
  scale * (4*1920) * ((R i - 2*1920)^(2*k+1)) /
    ((2*k+1) * (R i)^(2*k+2))

set_option maxHeartbeats 1400000 in
def addUp (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp u n + u n

set_option maxHeartbeats 1400000 in
theorem add_eq (u : ℕ → ℕ) (n : ℕ) : addUp u n = ∑ i ∈ range n, u i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,ih,sum_range_succ]

set_option maxHeartbeats 1400000 in
def logpart (i : ℕ) := addUp (term i) 14
set_option maxHeartbeats 1400000 in
def jump (i : ℕ) := logpart (i+1) - (logpart i+65)
set_option maxHeartbeats 1400000 in
def subst (i : ℕ) := addUp (fun j => cell i (j+1)) 48
set_option maxHeartbeats 1400000 in
def totalNat := addUp (fun i => jump i * subst i) 64

end Cert

end
end R124.Paper.Gain
end

-- R124Port.GainScale
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

variable {i j : ℕ}

set_option maxHeartbeats 1400000 in
theorem r_cast (i : ℕ) : rp i = (R i:ℝ) / 1920 := by
  unfold rp R;push_cast;ring

set_option maxHeartbeats 1400000 in
theorem a_cast (j : ℕ) : ap j = (A j:ℝ) / 1920 := by
  unfold ap A;push_cast;ring

set_option maxHeartbeats 1400000 in
theorem a_bound (h : j ≤ 48) : A j ≤ 1920 := by unfold A;omega
set_option maxHeartbeats 1400000 in
theorem b_bound (i : ℕ) (h : j ≤ 48) : 52*1920 ≤ B i j := by
  have := a_bound h;unfold B R;omega

set_option maxHeartbeats 1400000 in
theorem b_cast (i : ℕ) (h : j ≤ 48) :
    base (rp i) (ap j) = (B i j:ℝ)/(53*1920) := by
  have : 46*1920+7*A j ≤ 50*R i := by have k := a_bound h;unfold R;omega
  rw [base,r_cast,a_cast,B,Nat.cast_sub this]
  push_cast;ring

set_option maxHeartbeats 1400000 in
theorem w_signed (i : ℕ) (h : j ≤ 48) (e : 53*1920 ≤ B i j) :
    ht (rp i) (ap j) = (W i j:ℝ)/(57*1920) := by
  have b : 1 ≤ base (rp i) (ap j) := by
    rw [b_cast _ h,le_div_iff₀ (by norm_num)]
    have s : (53:ℝ)*1920 ≤ B i j := by exact_mod_cast e
    simpa using s
  rw [ht_plain (ap_le h) b,b_cast _ h,a_cast,W,Nat.cast_min,Nat.cast_mul,
    Nat.cast_sub (a_bound h),Nat.cast_sub e,←min_div_div_right (by norm_num : (0:ℝ) ≤ 57*1920)]
  push_cast;congr 1 <;> ring

set_option maxHeartbeats 1400000 in
theorem w_cast (i : ℕ) (h : j ≤ 48) :
    ht (rp i) (ap j) = (W i j:ℝ)/(57*1920) := by
  by_cases u : 53*1920 ≤ B i j
  · exact w_signed _ h u
  have b : base (rp i) (ap j) ≤ 1 := by
    rw [b_cast _ h,div_le_iff₀ (by norm_num)]
    have s : (B i j:ℝ) ≤ 53*1920 := by exact_mod_cast le_of_not_ge u
    simpa using s
  rw [ht,max_eq_left (by exact (min_le_right _ _).trans (by linarith)),W,
    Nat.sub_eq_zero_of_le (le_of_not_ge u),Nat.min_zero,Nat.cast_zero,zero_div]

set_option maxHeartbeats 1400000 in
theorem p_cast (i : ℕ) (h : j ≤ 48) :
    top (rp i) (ap j) = (P i j:ℝ)/(106*1920) := by
  rw [top,b_cast _ h,a_cast,P]
  push_cast;ring

set_option maxHeartbeats 1400000 in
theorem q_bound (i : ℕ) (h : j ≤ 48) : 2*W i j < P i j := by
  have b := b_bound i h
  unfold P W;omega

set_option maxHeartbeats 1400000 in
theorem q_cast (i : ℕ) (h : j ≤ 48) :
    bot (rp i) (ap j) = (Q i j:ℝ)/(106*1920) := by
  rw [bot,corner,b_cast _ h,w_cast _ h,a_cast,Q,Nat.cast_sub (q_bound _ h).le,P]
  push_cast;ring

set_option maxHeartbeats 1400000 in
theorem s_cast (j : ℕ) : 1 + ap j / 2 = (S j:ℝ) / (2*1920) := by
  rw [a_cast,S]
  push_cast;ring

end Cert
end
end R124.Paper.Gain
end

-- R124Port.GainSeries
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

set_option maxHeartbeats 1400000 in
def z (i : ℕ) := ((R i:ℝ) - 2*1920)/R i
set_option maxHeartbeats 1400000 in
def approx (i k : ℕ) := z i ^ (2*k+1) / (2*(k:ℝ)+1)
set_option maxHeartbeats 1400000 in
def coeff (i : ℕ) := (scale:ℝ) * 4 / rp i

set_option maxHeartbeats 1400000 in
theorem r_pos (i : ℕ) : 2*1920 ≤ R i := by unfold R;omega

set_option maxHeartbeats 1400000 in
theorem rp_pos (i : ℕ) : 2 ≤ rp i := by unfold rp;linarith [Nat.cast_nonneg (α:=ℝ) i]

set_option maxHeartbeats 1400000 in
theorem z_eq (i : ℕ) : z i = (rp i-2)/rp i := by
  have a : (0:ℝ) < R i := by unfold R;positivity
  rw [z,r_cast];field_simp

set_option maxHeartbeats 1400000 in
theorem z_log (i : ℕ) : (1+z i)/(1-z i) = rp i-1 := by
  have a := rp_pos i
  have p : 0 < rp i := by linarith
  rw [z_eq,div_eq_iff (sub_ne_zero.mpr (ne_of_gt ((div_lt_one p).mpr (by linarith))))]
  field_simp;ring

set_option maxHeartbeats 1400000 in
theorem z_bounds {i : ℕ} (h : i ≤ 64) : 0 ≤ z i ∧ z i ≤ 1/2 := by
  have a := rp_pos i
  have p : 0 < rp i := by linarith
  rw [z_eq]
  exact ⟨div_nonneg (by linarith) p.le,(div_le_iff₀ p).mpr (by linarith [(rp_level h).2])⟩

set_option maxHeartbeats 1400000 in
theorem floor_lem (m n : ℕ) (h : 0 < n) :
    (↑(m/n:ℕ):ℝ) ≤ (m:ℝ)/n ∧ (m:ℝ)/n ≤ (↑(m/n:ℕ):ℝ)+1 := by
  refine ⟨Nat.cast_div_le,(div_le_iff₀ (Nat.cast_pos.mpr h)).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ m h).le

set_option maxHeartbeats 1400000 in
theorem term_err (i k : ℕ) :
    (term i k:ℝ) ≤ coeff i * approx i k ∧ coeff i * approx i k ≤ (term i k:ℝ)+1 := by
  have p : 0 < R i := by unfold R;omega
  have b := floor_lem (scale * (4*1920) * ((R i - 2*1920)^(2*k+1)))
    ((2*k+1) * (R i)^(2*k+2)) (by positivity)
  have e : coeff i * approx i k =
      (↑(scale * (4*1920) * ((R i - 2*1920)^(2*k+1))):ℝ) /
      (↑((2*k+1) * (R i)^(2*k+2)):ℝ) := by
    rw [coeff,approx,z,r_cast]
    push_cast [Nat.cast_sub (r_pos i)]
    rw [div_pow,show 2*k+2=2*k+1+1 by omega,pow_succ _ (2*k+1)]
    simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
    ring
  rw [e]
  exact b

set_option maxHeartbeats 1400000 in
theorem partial_error (i : ℕ) :
    (logpart i:ℝ) ≤ coeff i * ∑ k ∈ range 14, approx i k ∧
    coeff i * ∑ k ∈ range 14, approx i k ≤ (logpart i:ℝ)+14 := by
  rw [logpart,add_eq,Nat.cast_sum,mul_sum]
  refine ⟨sum_le_sum fun k _ => (term_err i k).1,?_⟩
  have b := sum_le_sum (s:=range 14) fun k _ => (term_err i k).2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at b
  norm_num only [Nat.cast_ofNat,mul_one] at b;exact b

end Cert
end
end R124.Paper.Gain
end

-- R124Port.GainLogBound
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

variable {i : ℕ}

set_option maxHeartbeats 1400000 in
theorem coeff_bounds (i : ℕ) : 0 ≤ coeff i ∧ coeff i ≤ (20000000000:ℝ) := by
  have a := rp_pos i
  have p : 0 < rp i := by linarith
  rw [coeff,div_le_iff₀ p]
  constructor
  · positivity
  · norm_num [scale]; linarith

set_option maxHeartbeats 1400000 in
theorem tail_bound (h : i ≤ 64) :
    coeff i * (z i ^ (2*14+1) / (1-z i^2)) ≤ 51 := by
  obtain ⟨l,u⟩ := z_bounds h
  have v : 1-(1/2:ℝ)^2 ≤ 1-z i^2 := sub_le_sub_left (pow_le_pow_left₀ l u 2) _
  refine (mul_le_mul (coeff_bounds i).2
    (div_le_div₀ (by positivity) (pow_le_pow_left₀ l u (2*14+1))
      (by norm_num : (0:ℝ) < 1-(1/2:ℝ)^2) v)
      (div_nonneg (by positivity) (by linarith)) (by norm_num)).trans ?_
  norm_num

set_option maxHeartbeats 1400000 in
theorem logpart_spec (h : i ≤ 64) :
    (logpart i:ℝ) ≤ scale * f (rp i) ∧ scale * f (rp i) ≤ (logpart i:ℝ) + 65 := by
  obtain ⟨l,u⟩ := z_bounds h
  have a := Real.sum_range_le_log_div l (show z i < 1 by linarith) 14
  have b := Real.log_div_le_sum_range_add l (show z i < 1 by linarith) 14
  rw [z_log i] at a b
  have e : (scale:ℝ)*f (rp i) = coeff i * (1/2*Real.log (rp i-1)) := by
    rw [f,coeff];ring
  rw [e]
  refine ⟨(partial_error i).1.trans (mul_le_mul_of_nonneg_left a (coeff_bounds i).1),?_⟩
  apply (mul_le_mul_of_nonneg_left b (coeff_bounds i).1).trans
  rw [mul_add]
  have y := add_le_add (partial_error i).2 (tail_bound h)
  exact y.trans_eq (by ring)

end Cert
end
end R124.Paper.Gain
end

-- R124Port.GainCell
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

variable {i j : ℕ}

set_option maxHeartbeats 1400000 in
theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

set_option maxHeartbeats 1400000 in
theorem shape (p q s w : ℝ) (x : 0 < p) (y : 0 < q) (z : 0 < s) :
    w / (57*1920) * (1 / (s / (2*1920)) - logCap (p/(106*1920)) (q/(106*1920))) =
    w * (12*(p*q*(p+q))-106*s*(p*p+10*p*q+q*q)) / (57*(6*s*(p*q*(p+q)))) := by
  unfold logCap
  rw [← add_div]
  field_simp;ring

set_option maxHeartbeats 1400000 in
theorem cell_lower (i : ℕ) (h : j ≤ 48) :
    (cell i j:ℝ) ≤ scale * estimate (rp i) (ap j) := by
  have nn := estimate_nn (r:=rp i) (ap_nonneg j) (ap_le h)
  by_cases t : 106*S j*quad (P i j) (Q i j) ≤ 12*cube (P i j) (Q i j)
  · have hp : (0:ℝ) < P i j := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (q_bound _ h))
    have hq : (0:ℝ) < Q i j := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (q_bound _ h))
    have hs : (0:ℝ) < S j := by unfold S;positivity
    rw [cell,estimate,w_cast _ h,s_cast,p_cast _ h,q_cast _ h,shape _ _ _ _ hp hq hs]
    refine (Nat.cast_div_le (α:=ℝ)).trans_eq ?_
    rw [Nat.cast_mul,numerator,Nat.cast_sub t]
    unfold denom cube quad
    push_cast
    rw [mul_assoc, mul_div_assoc]
  · rw [cell,numerator,Nat.sub_eq_zero_of_le (le_of_not_ge t),mul_zero,Nat.zero_div,Nat.cast_zero]
    exact mul_nonneg scale_pos.le nn

set_option maxHeartbeats 1400000 in
theorem subst_lower (i : ℕ) :
    (subst i:ℝ) ≤ scale * widthSum i := by
  rw [subst,add_eq,Nat.cast_sum,widthSum,mul_sum]
  exact sum_le_sum fun j hj => cell_lower i (mem_range.mp hj)

set_option maxHeartbeats 1400000 in
theorem sum_nn (i : ℕ) : 0 ≤ widthSum i :=
  sum_nonneg fun _ hj => estimate_nn (ap_nonneg _) (ap_le (mem_range.mp hj))

end Cert
end
end R124.Paper.Gain
end

-- R124Port.GainKernel
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem verified : 292*48*scale^2 ≤ 10000*totalNat := by decide +kernel

end Cert

end
end R124.Paper.Gain
end

-- R124Port.GainCertified
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

set_option maxHeartbeats 1400000 in
theorem jump_spec {i : ℕ} (h : i < 64) : (jump i:ℝ) ≤ scale * increment i := by
  have hb : i+1 ≤ 64 := h
  by_cases e : logpart i+65 ≤ logpart (i+1)
  · rw [jump,Nat.cast_sub e,Nat.cast_add,Nat.cast_ofNat,increment,mul_sub]
    exact sub_le_sub (logpart_spec hb).1 (logpart_spec h.le).2
  rw [jump,Nat.sub_eq_zero_of_le (le_of_not_ge e),Nat.cast_zero]
  exact mul_nonneg scale_pos.le
    (sub_nonneg.mpr (slope (rp_level h.le) (rp_level hb) (rp_mono (Nat.le_succ _))))

set_option maxHeartbeats 1400000 in
theorem totalNat_spec : (totalNat:ℝ) ≤ (scale:ℝ)^2 * ∑ i ∈ range 64, increment i * widthSum i := by
  rw [totalNat,add_eq,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Nat.cast_mul,sq,mul_mul_mul_comm (scale:ℝ)]
  exact mul_le_mul (jump_spec (mem_range.mp hi)) (subst_lower i) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (jump_spec (mem_range.mp hi)))

end Cert

set_option maxHeartbeats 1400000 in
theorem certified : (0.0292:ℝ) ≤ total := by
  have c : (292:ℝ)*48*(Cert.scale:ℝ)^2 ≤ 10000*(Cert.totalNat:ℝ) := by
    exact_mod_cast Cert.verified
  refine le_trans ?_ grid
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 48)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos Cert.scale_pos)
  linarith only [c,Cert.totalNat_spec]

end
end R124.Paper.Gain
end

-- R124Port.GainSupport
section
namespace R124.Paper.Gain
open Finset Filter
open scoped Topology Classical
noncomputable section

variable {a Y Z : ℝ}

set_option maxHeartbeats 1400000 in
theorem on_support (d : Domain a Y) (pos : 0 < inc a Y Z) :
    Usable ((Y+a)/Z) (Y/Z) (1/Z) := by
  have h : fc (old a Y Z) < fc (alt a Y Z) := by
    rw [inc,lt_max_iff] at pos
    exact sub_pos.mp (pos.resolve_left (lt_irrefl _))
  have y : cl (old a Y Z) < cl (alt a Y Z) := by
    exact lt_of_not_ge fun e => (not_le_of_gt h) (f_mono (level_cl _) (level_cl _) e)
  let r := (cl (old a Y Z) + cl (alt a Y Z))/2
  have l : cl (old a Y Z) < r := by unfold r;linarith
  have u : r < cl (alt a Y Z) := by unfold r;linarith
  have s : Level r := ⟨(level_cl _).1.trans l.le,u.le.trans (level_cl _).2⟩
  rw [cl,min_lt_iff] at l
  rw [cl,lt_min_iff] at u
  exact usable d s (lt_of_le_of_lt (le_max_right _ _)
    (l.resolve_left (not_lt.mpr s.2))) ((lt_max_iff.mp u.2).resolve_left (not_lt.mpr s.1))

set_option maxHeartbeats 1400000 in
def Covers (g : ℝ → ℝ) := Monotone g ∧ ∀ r, Level r → g r = f r

set_option maxHeartbeats 1400000 in
theorem clipped {g : ℝ → ℝ} (h : Covers g) {x y : ℝ} (u : fc x < fc y) :
    fc y - fc x ≤ g y - g x := by
  have z : cl x < cl y :=
    lt_of_not_ge fun e => (not_le_of_gt u) (f_mono (level_cl _) (level_cl _) e)
  have a : x ≤ cl x := by
    have t : x < 4 := by
      by_contra! v
      have e : cl x = 4 := min_eq_left (v.trans (le_max_right _ _))
      linarith only [z,e,(level_cl y).2]
    exact le_min t.le (le_max_right _ _)
  have b : cl y ≤ y := by
    have t : 21/10 < y := by
      by_contra! v
      have e : cl y = 21/10 := by rw [cl,max_eq_left v,min_eq_right (by norm_num)]
      linarith only [z,e,(level_cl x).1]
    exact (min_le_right _ _).trans (max_le t.le le_rfl)
  unfold fc
  rw [←h.2 _ (level_cl _),←h.2 _ (level_cl _)]
  exact sub_le_sub (h.1 b) (h.1 a)

set_option maxHeartbeats 1400000 in
theorem payable {g : ℝ → ℝ} (h : Covers g) (d : Domain a Y)
    (n : 0 < Z) :
    let x := (Y+a)/Z
    let y := Y/Z
    let z := 1/Z
    0 < inc a Y Z →
      Usable x y z ∧ inc a Y Z ≤
        g (arg (Switch.v (y+z)) x y z) - g (arg (Switch.v x) x y z) := by
  dsimp only
  intro p
  have v := on_support d p
  refine ⟨v,?_⟩
  have t : Switch.v ((Y+a)/Z) = (1+(Y+a)/Z)/2 := by
    rw [Switch.formula,ite_eq_left (show (Y+a)/Z ≤ 25/128 from v.cap.le)]
  rw [t,to_alt _ _ _ n,to_old _ _ _ n]
  rw [inc,lt_max_iff] at p
  have m := p.resolve_left (lt_irrefl _)
  rw [inc,max_eq_right m.le]
  exact clipped h (sub_pos.mp m)

end
end R124.Paper.Gain
end

-- R124Port.MarkIntegral
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

open MeasureTheory

set_option maxHeartbeats 800000 in
theorem swap {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le cd]
  apply integral_integral_swap (f:=f)
  rw [Measure.prod_restrict]
  have v : IntegrableOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact v.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

set_option maxHeartbeats 800000 in
def clamp (z : ℝ) := max (1/25) z
set_option maxHeartbeats 800000 in
def H (s : ℝ × ℝ) (a : ℝ) :=
  Gain.inc a s.2 (1/clamp s.1) / (max 1 (s.2*(s.2+a))) / (clamp s.1)^2

set_option maxHeartbeats 800000 in
theorem clamp_pos (z : ℝ) : 0 < clamp z :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/25) (le_max_left _ _)

set_option maxHeartbeats 800000 in
theorem H_cont : Continuous (Function.uncurry H) := by
  have h : Continuous clamp := by unfold clamp;fun_prop
  have e : Continuous (fun z => 1/clamp z) := continuous_const.div h (fun z => (clamp_pos z).ne')
  have e' : Continuous (fun s : (ℝ × ℝ) × ℝ => 1/clamp s.1.1) :=
    e.comp (continuous_fst.comp continuous_fst)
  have d : Continuous (fun s : (ℝ × ℝ) × ℝ => max 1 (s.1.2*(s.1.2+s.2))) := by fun_prop
  refine Continuous.div (Continuous.div ?_ d fun s =>
    (zero_lt_one.trans_le (le_max_left _ _)).ne') ((h.comp (continuous_fst.comp continuous_fst)).pow 2)
    (fun s => pow_ne_zero 2 (clamp_pos s.1.1).ne')
  change Continuous (fun s : (ℝ × ℝ) × ℝ => Gain.inc s.2 s.1.2 (1/clamp s.1.1))
  unfold Gain.inc Gain.alt Gain.first Gain.old Gain.last
  have := Gain.continuous_fc
  fun_prop

set_option maxHeartbeats 800000 in
theorem H_apply {z : ℝ} (p : 1/25 ≤ z) (Y a : ℝ) :
    H (z,Y) a = Gain.inc a Y (1/z) / (max 1 (Y*(Y+a))) / z^2 := by
  simp only [H,clamp,max_eq_right p]

set_option maxHeartbeats 800000 in
theorem H_int (Y a : ℝ) :
    (∫ z in (1/25:ℝ)..(1/5), H (z,Y) a) = Gain.zcol a Y := by
  let g := fun t => Gain.inc a Y t / (max 1 (Y*(Y+a)))
  have hg : Continuous g := by
    unfold g Gain.inc Gain.alt Gain.first Gain.old Gain.last
    have := Gain.continuous_fc
    fun_prop
  have pos (x : ℝ) (hx : x ∈ Set.uIcc (1/25:ℝ) (1/5)) : 0 < x := by
    rw [Set.uIcc_of_le (by norm_num : (1/25:ℝ) ≤ 1/5)] at hx
    exact lt_of_lt_of_le (by norm_num) hx.1
  have v := intervalIntegral.integral_comp_mul_deriv (a:=(1/25:ℝ)) (b:=1/5)
    (f:=fun z => z⁻¹) (f':=fun z => -1/z^2)
    (fun x hx => (hasDerivAt_id' x).inv (pos x hx).ne')
    (continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (pos x hx).ne')) hg
  rw [show (1/25:ℝ)⁻¹ = 25 by norm_num,show (1/5:ℝ)⁻¹ = 5 by norm_num,
    intervalIntegral.integral_symm 5 25] at v
  apply neg_injective
  rw [← intervalIntegral.integral_neg, Gain.zcol, ←intervalIntegral.integral_div]
  refine Eq.trans (intervalIntegral.integral_congr ?_) v
  intro z hz
  rw [Set.uIcc_of_le (by norm_num : (1/25:ℝ) ≤ 1/5)] at hz
  change -H (z,Y) a = g z⁻¹ * (-1/z^2)
  rw [H_apply hz.1,one_div]
  unfold g
  ring

end
end R124.Paper.Marks
end

-- R124Port.MarkSwap
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

open MeasureTheory
open intervalIntegral (continuous_parametric_intervalIntegral_of_continuous')

set_option maxHeartbeats 800000 in
def HA (z Y : ℝ) := ∫ a in (0:ℝ)..1, H (z,Y) a
set_option maxHeartbeats 800000 in
def HY (z : ℝ) := ∫ Y in (1:ℝ)..3, HA z Y
set_option maxHeartbeats 800000 in
def HJ (z a : ℝ) := ∫ Y in (1:ℝ)..3, H (z,Y) a

set_option maxHeartbeats 800000 in
theorem HA_cont : Continuous (Function.uncurry HA) :=
  continuous_parametric_intervalIntegral_of_continuous' H_cont 0 1

set_option maxHeartbeats 800000 in
theorem HY_cont : Continuous HY :=
  continuous_parametric_intervalIntegral_of_continuous' HA_cont 1 3

set_option maxHeartbeats 800000 in
theorem HJ_cont : Continuous (Function.uncurry HJ) := by
  have t : Continuous (Function.uncurry (fun p : ℝ × ℝ => fun Y => H (p.1,Y) p.2)) :=
    H_cont.comp (f:=fun p : (ℝ × ℝ) × ℝ => ((p.1.1,p.2),p.1.2)) (by fun_prop)
  exact continuous_parametric_intervalIntegral_of_continuous' t 1 3

set_option maxHeartbeats 800000 in
theorem HY_eq (z : ℝ) : HY z = ∫ a in (0:ℝ)..1, HJ z a := by
  have t : Continuous (Function.uncurry (fun Y : ℝ => H (z,Y))) :=
    H_cont.comp (f:=fun p : ℝ × ℝ => ((z,p.1),p.2)) (by fun_prop)
  exact swap (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 1) _ t

set_option maxHeartbeats 800000 in
theorem HJ_eq (a : ℝ) : (∫ z in (1/25:ℝ)..(1/5), HJ z a) = Gain.inner a := by
  have t : Continuous (Function.uncurry (fun z Y => H (z,Y) a)) := H_cont.uncurry_right a
  unfold HJ Gain.inner
  rw [swap (by norm_num : (1/25:ℝ) ≤ 1/5) (by norm_num : (1:ℝ) ≤ 3) _ t]
  simp_rw [H_int]

set_option maxHeartbeats 800000 in
theorem HY_total : (∫ z in (1/25:ℝ)..(1/5), HY z) = Gain.total := by
  simp_rw [HY_eq]
  rw [swap (by norm_num : (1/25:ℝ) ≤ 1/5) (by norm_num : (0:ℝ) ≤ 1) _ HJ_cont]
  simp_rw [HJ_eq]
  rfl

end
end R124.Paper.Marks
end

-- R124Port.MarkLimit
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 800000 in
def η : ℝ := 1/25
set_option maxHeartbeats 800000 in
def Zed := Set.Icc η (1/5)
set_option maxHeartbeats 800000 in
def Yed := Set.Icc (1:ℝ) 3
set_option maxHeartbeats 800000 in
def Aprime (N d : ℕ) (z Y : ℝ) := quad N d (z*Y) z 0 1 (H (z,Y))
set_option maxHeartbeats 800000 in
def Yprime (N d : ℕ) (z : ℝ) := quad N d 0 z 1 3 (Aprime N d z)
set_option maxHeartbeats 800000 in
def Zprime (N d : ℕ) := quad N d 0 1 η (1/5) (Yprime N d)

set_option maxHeartbeats 800000 in
theorem ep : 0 < η := by norm_num [η]
set_option maxHeartbeats 800000 in
theorem zcmp : IsCompact Zed := isCompact_Icc
set_option maxHeartbeats 800000 in
theorem ycmp : IsCompact Yed := isCompact_Icc
set_option maxHeartbeats 800000 in
theorem zp {z : ℝ} (s : z ∈ Zed) : 0 < z := ep.trans_le s.1
set_option maxHeartbeats 800000 in
theorem yp {Y : ℝ} (s : Y ∈ Yed) : 0 < Y := zero_lt_one.trans_le s.1

set_option maxHeartbeats 800000 in
theorem p_frame {z Y : ℝ} (u : z ∈ Zed) (v : Y ∈ Yed) :
    Frame (z*Y) z η 0 1 := by
  have := zp u
  refine ⟨u.1,?_,?_⟩
  · rw [mul_zero,add_zero]
    exact u.1.trans (le_mul_of_one_le_right this.le v.1)
  · nlinarith only [u.2,mul_le_mul_of_nonneg_left v.2 this.le]

set_option maxHeartbeats 800000 in
theorem q_frame {z : ℝ} (u : z ∈ Zed) :
    Frame 0 z η 1 3 :=
  ⟨u.1,by simpa using u.1,by linarith [u.2]⟩
set_option maxHeartbeats 800000 in
theorem l_frame : Frame 0 1 η η (1/5) := by constructor <;> norm_num [η]

set_option maxHeartbeats 800000 in
theorem combine {N d : ℕ} {A B u v ε t : ℝ} {f g : ℝ → ℝ}
    (n : 1 < N) (acc : Accurate N d η 1) (r : Frame A B η u v)
    (a : u ≤ v) (p : 0 < ε) (l : v-u ≤ 2)
    (h : ∀ x ∈ Set.Icc u v, |f x - g x| ≤ ε)
    (k : |quad N d A B u v g - t| ≤ ε) :
    |quad N d A B u v f - t| ≤ 4*ε := by
  have z := stable (d:=d) (A:=A) n (ep.trans_le r.floor) h
  have b : weights N d A B u v ≤ 3 := by linarith [(abs_le.mp (acc _ _ _ _ r a)).2]
  refine (abs_sub_le _ (quad N d A B u v g) _).trans ?_
  exact (add_le_add (z.trans (mul_le_mul_of_nonneg_right b p.le)) k).trans (by linarith)

set_option maxHeartbeats 800000 in
theorem Aprime_limit {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ z ∈ Zed, ∀ Y ∈ Yed, |Aprime N d z Y - HA z Y| ≤ ε := by
  filter_upwards [continuous_quadrature (zcmp.prod ycmp) H H_cont zero_le_one ep p] with N h
  exact fun d hd hn z u Y v => h d hd hn _ _ (p_frame u v) (z,Y) ⟨u,v⟩

set_option maxHeartbeats 800000 in
theorem Yprime_limit {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ z ∈ Zed, |Yprime N d z - HY z| ≤ ε := by
  have q : 0 < ε/4 := by positivity
  have t : (1:ℝ) ≤ 3 := by norm_num
  filter_upwards [continuous_quadrature zcmp HA HA_cont t ep q,
    Aprime_limit q,accurate ep zero_lt_one,eventually_gt_atTop 1] with N h b a n
  intro d hd hn z u
  refine (combine n (a d hd hn) (q_frame u) t q (by norm_num)
    (f:=Aprime N d z) (g:=HA z) (b d hd hn z u) (h d hd hn _ _ (q_frame u) z u)).trans ?_
  linarith

set_option maxHeartbeats 800000 in
theorem Zprime_limit {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      |Zprime N d - Gain.total| ≤ ε := by
  have q : 0 < ε/4 := by positivity
  have t : η ≤ (1/5:ℝ) := by norm_num [η]
  have c : Continuous (Function.uncurry (fun _ : ℝ => HY)) := HY_cont.comp continuous_snd
  filter_upwards [continuous_quadrature (isCompact_singleton (x:=(0:ℝ))) _ c t ep q,
    Yprime_limit q,accurate ep zero_lt_one,eventually_gt_atTop 1] with N h b a n
  intro d hd hn
  rw [←HY_total]
  refine (combine n (a d hd hn) l_frame t q (by norm_num [η])
    (f:=Yprime N d) (g:=HY) (b d hd hn) (h d hd hn _ _ l_frame 0 rfl)).trans ?_
  linarith

end
end R124.Paper.Marks
end

-- R124Port.MarkTriple
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 800000 in
def delta (x y z : ℝ) := Gain.inc ((x-y)/z) (y/z) (1/z)
set_option maxHeartbeats 800000 in
def bonus (N p q l : ℕ) :=
  g p * g q * g l * delta (loc N p) (loc N q) (loc N l) / loc N l
set_option maxHeartbeats 800000 in
def primeBonus (N d : ℕ) :=
  ∑ l ∈ band N d η (1/5), ∑ q ∈ band N d (loc N l) (3*loc N l),
    ∑ p ∈ band N d (loc N q) (loc N q+loc N l), bonus N p q l

set_option maxHeartbeats 800000 in
theorem pt_bonus {x y z : ℝ} (hz : z ∈ Zed)
    (hy : y ∈ Set.Ioc z (3*z)) (hx : x ∈ Set.Ioc y (y+z)) :
    H (z,y/z) ((x-y)/z) = delta x y z / ((y/z)*(x/z)) / z^2 := by
  have j := zp hz
  have h : 1 ≤ y/z := one_le_div j |>.mpr hy.1.le
  have k : 1 ≤ x/z := one_le_div j |>.mpr (hy.1.trans hx.1).le
  rw [H_apply hz.1,show y/z+(x-y)/z = x/z by ring,
    max_eq_right (one_le_mul_of_one_le_of_one_le h k),delta]

set_option maxHeartbeats 800000 in
theorem Z_eq {N : ℕ} (n : 1 < N) (d : ℕ) : Zprime N d = primeBonus N d := by
  unfold Zprime Yprime Aprime quad primeBonus cells node
  simp only [zero_add,one_mul,sub_zero,div_one,mul_one,mul_zero,add_zero]
  refine sum_congr rfl fun l hl => ?_
  have z : loc N l ∈ Zed := Set.Ioc_subset_Icc_self ((mem_band n).mp hl).2.2
  have zl := zp z
  rw [mul_sum,show loc N l*3 = 3*loc N l by ring]
  refine sum_congr rfl fun q hq => ?_
  have y : loc N q ∈ Set.Ioc (loc N l) (3*loc N l) := ((mem_band n).mp hq).2.2
  have yq := zl.trans y.1
  rw [mul_sum,mul_sum, mul_div_cancel₀ _ zl.ne']
  refine sum_congr rfl fun p hp => ?_
  have x : loc N p ∈ Set.Ioc (loc N q) (loc N q+loc N l) := ((mem_band n).mp hp).2.2
  have xp := yq.trans x.1
  rw [pt_bonus z y x]
  unfold bonus wt mass
  field_simp

set_option maxHeartbeats 800000 in
theorem real_gain {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      0.0292 - ε ≤ primeBonus N d := by
  filter_upwards [Zprime_limit e,eventually_gt_atTop 1] with N t n
  intro d hd hn
  rw [←Z_eq n]
  linarith [(abs_le.mp (t d hd hn)).1,Gain.certified]

set_option maxHeartbeats 800000 in
theorem delta_nonneg (x y z : ℝ) : 0 ≤ delta x y z := le_max_left _ _

set_option maxHeartbeats 800000 in
theorem delta_support {f : ℝ → ℝ} (t : Gain.Covers f)
    {x y z : ℝ} (hz : z ∈ Zed) (hy : y ∈ Set.Ioc z (3*z))
    (hx : x ∈ Set.Ioc y (y+z)) (u : 0 < delta x y z) :
    Gain.Usable x y z ∧ delta x y z ≤
    f (Gain.arg (Switch.v (y+z)) x y z) - f (Gain.arg (Switch.v x) x y z) := by
  have j := zp hz
  have v : Gain.Domain ((x-y)/z) (y/z) := by
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1.le) j.le,
      (div_le_one j).mpr (by linarith [hx.2]), (one_le_div j).mpr hy.1.le,
      (div_le_iff₀ j).mpr hy.2⟩
  have w := Gain.payable t v (one_div_pos.mpr j) u
  rw [show (y/z+(x-y)/z)/(1/z) = x by field_simp; ring,
    show y/z/(1/z) = y by field_simp,one_div_one_div] at w
  exact w

end
end R124.Paper.Marks
end

-- R124Port.CurveDef
section
namespace R124.Paper.Curve
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 950000 in
def init (b : Bool) : ℝ := if b then 2 else 0
set_option maxHeartbeats 950000 in
def denom (s : ℝ) := max 1 s
set_option maxHeartbeats 950000 in
def stage : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => init b
  | n+1,b,s => init b + ∫ t in (1:ℝ)..(denom (s-1)), stage n (!b) t / denom t

set_option maxHeartbeats 950000 in
def val (b : Bool) (s : ℝ) := stage ⌈s⌉₊ b s
set_option maxHeartbeats 950000 in
def cost (b : Bool) (s : ℝ) := val b s / denom s
set_option maxHeartbeats 950000 in
abbrev hi := cost true
set_option maxHeartbeats 950000 in
abbrev lo := cost false
set_option maxHeartbeats 950000 in
abbrev H := val true
set_option maxHeartbeats 950000 in
abbrev J := val false

set_option maxHeartbeats 950000 in
theorem den_cont : Continuous denom := by unfold denom;fun_prop
set_option maxHeartbeats 950000 in
theorem den_pos (s : ℝ) : 0 < denom s := zero_lt_one.trans_le (le_max_left _ _)
set_option maxHeartbeats 950000 in
theorem den_eq {s : ℝ} (h : 1 ≤ s) : denom s = s := max_eq_right h

set_option maxHeartbeats 950000 in
theorem primitive {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (fun x => ∫ t in a..x, f t) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

set_option maxHeartbeats 950000 in
theorem stage_cont (n : ℕ) (b : Bool) : Continuous (stage n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have c := (ih (!b)).div den_cont (fun x => (den_pos x).ne')
    have v := continuous_iff_continuousAt.mpr fun x => (primitive c 1 x).continuousAt
    exact continuous_const.add (v.comp (den_cont.comp (continuous_id.sub continuous_const)))

set_option maxHeartbeats 950000 in
theorem step_stable (n : ℕ) (b : Bool) (s : ℝ) (h : s ≤ (n:ℝ)+2) :
    stage (n+1) b s = stage n b s := by
  induction n generalizing b s with
  | zero =>
    rw [stage.eq_2,show denom (s-1)=1 from max_eq_left (by push_cast at h;linarith),
      intervalIntegral.integral_same,add_zero,stage]
  | succ n ih =>
    rw [stage.eq_2,stage.eq_2 (n:=n)]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [denom,Set.uIcc_of_le (le_max_left 1 (s-1))] at hx
    change stage (n+1) (!b) x / _ = stage n (!b) x / _
    rw [ih _ x (hx.2.trans (max_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by push_cast at h;linarith)))]

set_option maxHeartbeats 950000 in
theorem agree {n m : ℕ} (h : n ≤ m) (b : Bool) (s : ℝ) (e : s ≤ (n:ℝ)+2) :
    stage m b s = stage n b s := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih => rw [step_stable m _ _ (e.trans (by gcongr)),ih]

set_option maxHeartbeats 950000 in
theorem val_at (n : ℕ) (b : Bool) (s : ℝ) (h : s ≤ (n:ℝ)+2) :
    val b s = stage n b s := by
  unfold val
  rcases le_total n ⌈s⌉₊ with a|a
  · exact agree a b s h
  exact (agree a b s (by linarith [Nat.le_ceil s])).symm

set_option maxHeartbeats 950000 in
theorem val_cont (b : Bool) : Continuous (val b) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (stage_cont ⌈x⌉₊ b).continuousAt.congr_of_eventuallyEq <|
    (eventually_lt_nhds (by linarith [Nat.le_ceil x] : x < (⌈x⌉₊:ℝ)+2)).mono
      fun y hy => val_at _ _ _ hy.le

set_option maxHeartbeats 950000 in
theorem cost_cont (b : Bool) : Continuous (cost b) :=
  (val_cont b).div den_cont (fun x => (den_pos x).ne')

set_option maxHeartbeats 950000 in
theorem seed (b : Bool) {s : ℝ} (h : s ≤ 2) : val b s = init b :=
  val_at 0 b s (by simpa using h)

set_option maxHeartbeats 950000 in
theorem eqn (b : Bool) {s : ℝ} (h : 2 ≤ s) :
    val b s = init b + ∫ t in (1:ℝ)..(s-1), cost (!b) t := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  rw [val_at (n+1) b _ (by push_cast;linarith),stage,den_eq (by linarith : 1 ≤ s-1)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by linarith : (1:ℝ) ≤ s-1)] at hx
  simp only [cost,val_at n (!b) x (by linarith [hx.2])]

set_option maxHeartbeats 950000 in
theorem cost_eq (b : Bool) {s : ℝ} (h : 1 ≤ s) : cost b s = val b s / s := by
  rw [cost,den_eq h]
set_option maxHeartbeats 950000 in
theorem prod (b : Bool) {s : ℝ} (h : 1 ≤ s) : s * cost b s = val b s := by
  rw [cost_eq b h,mul_div_cancel₀ _ (by linarith : s ≠ 0)]

set_option maxHeartbeats 950000 in
theorem move (b : Bool) {x y : ℝ} (l : 2 ≤ x) (r : 2 ≤ y) :
    val b y - val b x = ∫ t in (x-1)..(y-1), cost (!b) t := by
  rw [eqn b l,eqn b r,←intervalIntegral.integral_add_adjacent_intervals
    ((cost_cont (!b)).intervalIntegrable 1 (x-1)) ((cost_cont (!b)).intervalIntegrable _ (y-1))]
  ring

end
end R124.Paper.Curve
end

-- R124Port.CurveGap
section
namespace R124.Paper.Curve
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 950000 in
def gap (s : ℝ) := val true s - val false s
set_option maxHeartbeats 950000 in
def width (s : ℝ) := cost true s - cost false s
set_option maxHeartbeats 950000 in
def gg (s : ℝ) := 2 - ∫ t in (1:ℝ)..s, width t

set_option maxHeartbeats 950000 in
theorem cont_gap : Continuous gap := (val_cont _).sub (val_cont _)
set_option maxHeartbeats 950000 in
theorem cont_width : Continuous width := (cost_cont _).sub (cost_cont _)

set_option maxHeartbeats 950000 in
theorem gap_seed {s : ℝ} (h : s ≤ 2) : gap s = 2 := by
  simp [gap,seed _ h,init]

set_option maxHeartbeats 950000 in
theorem width_mul {s : ℝ} (h : 1 ≤ s) : s * width s = gap s := by
  rw [width,mul_sub,prod _ h,prod _ h,gap]

set_option maxHeartbeats 950000 in
theorem gg_eq {s : ℝ} (h : 1 ≤ s) : gg s = gap (s+1) := by
  have k : 2 ≤ s+1 := by linarith
  unfold gg gap width
  rw [eqn true k,eqn false k,intervalIntegral.integral_sub
    ((cost_cont _).intervalIntegrable _ _) ((cost_cont _).intervalIntegrable _ _)]
  simp only [Bool.not_false,Bool.not_true,init,ite_true,Bool.false_eq_true,ite_false,add_sub_cancel_right]
  ring

set_option maxHeartbeats 950000 in
theorem gg_deriv {s : ℝ} (h : 1 ≤ s) :
    HasDerivAt (fun t => t * gg t) (gap (s+1)-gap s) s := by
  have e := (hasDerivAt_id' s).mul ((primitive cont_width 1 s).const_sub 2)
  rw [show gap (s+1)-gap s = 1 * gg s + s * (-width s) by
    rw [gg_eq h,one_mul,mul_neg,width_mul h];ring]
  exact e

set_option maxHeartbeats 950000 in
theorem delay {s : ℝ} (h : 2 ≤ s) :
    (s-1)*gap s = ∫ t in (s-1)..s, gap t := by
  have u : 1 ≤ s-1 := by linarith
  have c : Continuous (fun x => gap (x+1)) := cont_gap.comp (continuous_id.add continuous_const)
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => x*gg x)
    (f':=fun x => gap (x+1)-gap x) (a:=1) (b:=s-1)
    (fun x hx => gg_deriv (by rw [Set.uIcc_of_le u] at hx;exact hx.1))
    ((c.sub cont_gap).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (cont_gap.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right gap 1,show (1:ℝ)+1=2 by norm_num,
    sub_add_cancel, gg_eq u, sub_add_cancel, gg, intervalIntegral.integral_same] at z
  have v : (∫ t in (1:ℝ)..2, gap t) = 2 := by
    calc
      _ = ∫ _ in (1:ℝ)..2, (2:ℝ) := intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ht
        exact gap_seed ht.2
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul];ring
  have t := intervalIntegral.integral_add_adjacent_intervals
    (cont_gap.intervalIntegrable 1 2 (μ:=volume)) (cont_gap.intervalIntegrable 2 s)
  have t' := intervalIntegral.integral_add_adjacent_intervals
    (cont_gap.intervalIntegrable 1 (s-1) (μ:=volume)) (cont_gap.intervalIntegrable (s-1) s)
  linarith only [z,v,t,t']

set_option maxHeartbeats 950000 in
theorem gap_nn (s : ℝ) : 0 ≤ gap s := by
  by_cases a : s ≤ 2
  · rw [gap_seed a];norm_num
  have l : (1:ℝ) ≤ s := by linarith
  obtain ⟨x,hx,minx⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr l)
    cont_gap.continuousOn
  refine le_trans ?_ (minx (show s ∈ Set.Icc 1 s from ⟨l,le_rfl⟩))
  by_cases m : x ≤ 2
  · rw [gap_seed m];norm_num
  have b := intervalIntegral.integral_mono_on (f:=fun _ => gap x) (g:=gap) (μ:=volume)
    (by linarith : x-1 ≤ x) intervalIntegrable_const (cont_gap.intervalIntegrable _ _)
    (fun y hy => minx ⟨by linarith [hy.1], hy.2.trans hx.2⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul,←delay (by linarith : 2 ≤ x)] at b
  by_contra! r
  nlinarith

set_option maxHeartbeats 950000 in
theorem bracket (s : ℝ) : lo s ≤ hi s :=
  div_le_div_of_nonneg_right (sub_nonneg.mp (gap_nn s)) (den_pos _).le

end
end R124.Paper.Curve
end

-- R124Port.CurveMono
section
namespace R124.Paper.Curve
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

variable {x y s : ℝ}

set_option maxHeartbeats 950000 in
theorem upper_seed (h : x ≤ y) (r : y ≤ 2) : hi y ≤ hi x := by
  unfold hi cost
  rw [seed _ r, seed _ (h.trans r)]
  exact div_le_div_of_nonneg_left (by norm_num [init]) (den_pos _) (max_le_max_left _ h)

set_option maxHeartbeats 950000 in
theorem lower_seed (r : y ≤ 2) : lo y = 0 := by
  unfold lo cost
  rw [seed _ r]
  simp [init]

set_option maxHeartbeats 950000 in
theorem slope (l : 2 ≤ x) (r : x ≤ y) {a b : ℝ}
    (u : ∀ t ∈ Set.Icc (x-1) (y-1), lo t ≤ a)
    (v : ∀ t ∈ Set.Icc (x-1) (y-1), b ≤ hi t) :
    y * hi y - x * hi x ≤ (y-x)*a ∧
    (y-x)*b ≤ y * lo y - x * lo x := by
  have q := l.trans r
  have k : x-1 ≤ y-1 := by linarith
  have p : 1 ≤ x := by linarith
  have s := intervalIntegral.integral_mono_on (μ:=volume) (f:=lo) (g:=fun _ => a) k
    ((cost_cont _).intervalIntegrable _ _) intervalIntegrable_const u
  have t := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _ => b) (g:=hi) k
    intervalIntegrable_const ((cost_cont _).intervalIntegrable _ _) v
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_sub_cancel_right] at s t
  unfold hi lo
  rw [prod _ (p.trans r),prod _ p,prod _ (p.trans r),prod _ p, move true l q, move false l q]
  exact ⟨s,t⟩

set_option maxHeartbeats 950000 in
def Ordered (s : ℝ) := ∀ x y, x ≤ y → y ≤ s → hi y ≤ hi x ∧ lo x ≤ lo y

set_option maxHeartbeats 950000 in
theorem first_order : Ordered 2 := by
  intro x y l r
  exact ⟨upper_seed l r,by rw [lower_seed (l.trans r),lower_seed r]⟩

set_option maxHeartbeats 950000 in
theorem local_order (u : 2 ≤ s) (ord : Ordered s) (l : 2 ≤ y) (k : y ≤ s+1) :
    hi y ≤ hi (max 2 (y-1)) ∧ lo (max 2 (y-1)) ≤ lo y := by
  let m := max 2 (y-1)
  have h : m ≤ s := max_le u (by linarith)
  have t : m ≤ y := max_le l (by linarith)
  have p : 2 ≤ m := le_max_left _ _
  have q := slope p t (a:=hi m) (b:=lo m)
    (fun i e => (ord _ _ (e.2.trans (le_max_right _ _)) h).2.trans (bracket m))
    (fun i e => (bracket m).trans (ord _ _ (e.2.trans (le_max_right _ _)) h).1)
  constructor
  · exact le_of_mul_le_mul_left (by linarith [q.1]) (by linarith : 0 < y)
  exact le_of_mul_le_mul_left (by linarith [q.2]) (by linarith : 0 < y)

set_option maxHeartbeats 950000 in
theorem step_order (u : 2 ≤ s) (ord : Ordered s) : Ordered (s+1) := by
  intro x y l k
  by_cases b : y ≤ s
  · exact ord x y l b
  have r : 2 ≤ y := by linarith
  let m := max 2 (y-1)
  have h : m ≤ s := max_le u (by linarith)
  obtain ⟨hy,ly⟩ := local_order u ord r k
  let t := max 2 x
  have p : 2 ≤ t := le_max_left _ _
  have e : t ≤ y := max_le r l
  have q := slope p e (a:=hi y) (b:=lo y)
    (fun i w => (ord _ _ (w.2.trans (le_max_right _ _)) h).2.trans (ly.trans (bracket y)))
    (fun i w => (bracket y).trans (hy.trans (ord _ _ (w.2.trans (le_max_right _ _)) h).1))
  have z : hi t ≤ hi x ∧ lo x ≤ lo t := by
    rcases le_total 2 x with j|j
    · simp [t,max_eq_right j]
    simpa only [t,max_eq_left j] using first_order x 2 j le_rfl
  have tp : 0 < t := by linarith
  exact ⟨le_trans (le_of_mul_le_mul_left (by linarith [q.1]) tp) z.1,
    z.2.trans (le_of_mul_le_mul_left (by linarith [q.2]) tp)⟩

set_option maxHeartbeats 950000 in
theorem ordered (x y : ℝ) (l : x ≤ y) : hi y ≤ hi x ∧ lo x ≤ lo y := by
  have t (n : ℕ) : Ordered (2+n) := by
    induction n with
    | zero => simpa using first_order
    | succ n h =>
      rw [Nat.cast_succ, ←add_assoc]
      exact step_order (by linarith [Nat.cast_nonneg (α:=ℝ) n]) h
  obtain ⟨n,hn⟩ := exists_nat_gt y
  exact t n x y l (by linarith)

set_option maxHeartbeats 950000 in
theorem anti : Antitone hi := fun a b h => (ordered a b h).1
set_option maxHeartbeats 950000 in
theorem mono : Monotone lo := fun a b h => (ordered a b h).2
set_option maxHeartbeats 950000 in
theorem sandwich (x y : ℝ) : lo x ≤ hi y := by
  rcases le_total x y with l|l
  · exact (mono l).trans (bracket _)
  exact (bracket _).trans (anti l)

end
end R124.Paper.Curve
end

-- R124Port.CurveExplicit
section
namespace R124.Paper.Curve
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

variable {s : ℝ}

set_option maxHeartbeats 950000 in
theorem upper_start (p : s ≤ 3) : val true s = 2 := by
  rcases le_total s 2 with m|m
  · exact seed true m
  rw [eqn true m]
  have h : (∫ t in (1:ℝ)..(s-1), cost (!true) t) = 0 := by
    rw [←intervalIntegral.integral_zero (a:=1) (b:=s-1) (μ:=volume) (E:=ℝ)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith : (1:ℝ) ≤ s-1)] at ht
    exact lower_seed (by linarith [ht.2] : t ≤ 2)
  rw [h,add_zero]
  rfl

set_option maxHeartbeats 950000 in
theorem lower_start (l : 2 ≤ s) (h : s ≤ 4) :
    val false s = 2 * Real.log (s-1) := by
  rw [eqn false l,show init false = 0 by rfl, zero_add]
  have z : (∫ t in (1:ℝ)..(s-1), cost (!false) t) = ∫ t in (1:ℝ)..(s-1), 2 * (1/t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith : (1:ℝ) ≤ s-1)] at ht
    simp only [Bool.not_false,cost_eq true ht.1,upper_start (by linarith [ht.2] : t ≤ 3)]
    ring
  rw [z,intervalIntegral.integral_const_mul,integral_one_div_of_pos zero_lt_one
    (by linarith : 0 < s-1),div_one]

set_option maxHeartbeats 950000 in
theorem covered : Gain.Covers lo := by
  refine ⟨mono,fun s v => ?_⟩
  have l : 2 ≤ s := by linarith [v.1]
  unfold lo
  rw [cost_eq false (by linarith : 1 ≤ s),lower_start l v.2,Gain.f]

set_option maxHeartbeats 950000 in
theorem hi_nn (s : ℝ) : 0 ≤ hi s := by
  simpa only [lower_seed (le_refl (2:ℝ))] using sandwich 2 s
set_option maxHeartbeats 950000 in
theorem lo_nn (s : ℝ) : 0 ≤ lo s := by
  rcases le_total s 2 with u|u
  · rw [lower_seed u]
  simpa only [lower_seed (le_refl (2:ℝ))] using mono u

set_option maxHeartbeats 950000 in
theorem upper_edge : val true (153/50) ≤ 2.0018 := by
  have h : ∀ x ∈ Set.Icc (2:ℝ) (103/50), cost (!true) x ≤ x-2 := by
    intro x hx
    simp only [Bool.not_true,cost_eq false (by linarith [hx.1] : 1 ≤ x),
      lower_start hx.1 (by linarith [hx.2] : x ≤ 4)]
    rw [div_le_iff₀ (by linarith [hx.1] : 0 < x)]
    nlinarith [Real.log_le_sub_one_of_pos (by linarith [hx.1] : 0 < x-1),
      sq_nonneg (x-2)]
  have p := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (2:ℝ) ≤ 103/50)
    ((cost_cont _).intervalIntegrable _ _) ((continuous_id'.sub continuous_const).intervalIntegrable _ _) h
  change (∫ u in (2:ℝ)..(103/50), cost (!true) u) ≤ ∫ u in (2:ℝ)..(103/50), u - (2:ℝ) at p
  rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,smul_eq_mul] at p
  have r := move true (by norm_num : (2:ℝ) ≤ 3) (by norm_num : (2:ℝ) ≤ 153/50)
  rw [upper_start le_rfl, show (3:ℝ)-1 = 2 by norm_num,
    show (153:ℝ)/50-1 = 103/50 by norm_num] at r
  linarith

set_option maxHeartbeats 950000 in
def L : ℝ := sSup (Set.range lo)
set_option maxHeartbeats 950000 in
theorem below (s : ℝ) : lo s ≤ L := by
  have h : BddAbove (Set.range lo) := ⟨hi 2, by rintro _ ⟨x,rfl⟩; exact sandwich _ _⟩
  exact le_csSup h (Set.mem_range_self s)
set_option maxHeartbeats 950000 in
theorem above (s : ℝ) : L ≤ hi s := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x,rfl⟩
  exact sandwich _ _

end
end R124.Paper.Curve
end

-- R124Port.CurveEuler
section
namespace R124.Paper.Curve
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 950000 in
def adjust (n : ℕ) := (harmonic n:ℝ) - Real.log n - (1/2:ℝ)/n

set_option maxHeartbeats 950000 in
theorem adjust_step (n : ℕ) (p : 0 < n) : adjust n ≤ adjust (n+1) := by
  have x : 0 < (n:ℝ) := by exact_mod_cast p
  have y := Gain.upper_log x (by linarith : (n:ℝ) ≤ n+1)
  rw [Real.log_div (by positivity) x.ne',add_sub_cancel_left,one_mul] at y
  have z : Gain.logCap ((n:ℝ)+1) n ≤ (1/2:ℝ)/n + (1/2:ℝ)/(n+1) := by
    unfold Gain.logCap
    have : 0 < (n:ℝ)+1+n := by positivity
    field_simp
    nlinarith
  unfold adjust
  rw [harmonic_succ]
  push_cast
  rw [←one_div,show 1/((n:ℝ)+1)=2*((1/2:ℝ)/(n+1)) by ring]
  linarith only [y,z]

set_option maxHeartbeats 950000 in
theorem adjust_lower {n : ℕ} (p : 0 < n) : adjust n ≤ Real.eulerMascheroniConstant := by
  have t : Tendsto adjust atTop (𝓝 Real.eulerMascheroniConstant) := by
    have j := Real.tendsto_harmonic_sub_log.sub
      (tendsto_const_nhds (x:=(1/2:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at j
    exact j
  apply ge_of_tendsto t
  filter_upwards [eventually_ge_atTop n] with m h
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (adjust_step _ (p.trans_le hm))

set_option maxHeartbeats 950000 in
def harmon : ℕ → ℕ
  | 0 => 0
  | n+1 => harmon n + 10^14 / (n+1)

set_option maxHeartbeats 950000 in
theorem harmon_le (n : ℕ) : (harmon n:ℝ) ≤ 10^14 * (harmonic n:ℝ) := by
  induction n with
  | zero => simp [harmon]
  | succ n h =>
    rw [harmon,harmonic_succ,Nat.cast_add,Rat.cast_add,mul_add]
    refine add_le_add h ((Nat.cast_div_le (α:=ℝ)).trans_eq ?_)
    push_cast
    ring

set_option maxHeartbeats 950000 in
set_option maxRecDepth 5000 in
theorem harm_check : 750917567227347 ≤ harmon 1024 := by decide +kernel

set_option maxHeartbeats 950000 in
theorem gamma_lower : (0.57721557:ℝ) ≤ Real.eulerMascheroniConstant := by
  have n := (Nat.cast_le (α:=ℝ)).mpr harm_check
  have h := n.trans (harmon_le _)
  norm_num only [Nat.cast_ofNat] at h
  refine le_trans ?_ (adjust_lower (n:=1024) (by decide))
  unfold adjust
  norm_num only [Nat.cast_ofNat]
  rw [show (1024:ℝ)=2^10 by norm_num,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h,Real.log_two_lt_d9]

set_option maxHeartbeats 950000 in
theorem gamma_num : Real.exp (-Real.eulerMascheroniConstant) ≤ 0.56145955 := by
  rw [Real.exp_neg,inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have t := (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721557) 9).trans
    (Real.exp_le_exp.mpr gamma_lower)
  norm_num [sum_range_succ,Nat.factorial] at t
  linarith only [t]

end
end R124.Paper.Curve
end

-- R124Port.CurveSlope
section
namespace R124.Paper.Curve
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 950000 in
def sign (b : Bool) : ℝ := if b then 1 else -1
set_option maxHeartbeats 950000 in
def U (b : Bool) (x : ℝ) := sign b * val b x
set_option maxHeartbeats 950000 in
def V (b : Bool) (x : ℝ) := sign b * cost b x
set_option maxHeartbeats 950000 in
def D (b : Bool) (x : ℝ) := - V (!b) (x-1)

variable {x t y : ℝ} {b : Bool}
set_option maxHeartbeats 950000 in
theorem U_prod (h : 1 ≤ x) : U b x = x*V b x := by
  unfold U V
  rw [mul_left_comm,prod b h]

set_option maxHeartbeats 950000 in
theorem cont_V (b : Bool) : Continuous (V b) :=
   continuous_const.mul (cost_cont b)
set_option maxHeartbeats 950000 in
theorem cont_D (b : Bool) : Continuous (D b) :=
  ((cont_V _).comp (continuous_id'.sub continuous_const)).neg

set_option maxHeartbeats 950000 in
theorem V_down (b : Bool) : Antitone (V b) := by
  intro x y l
  cases b
  · simpa [V,sign,lo] using neg_le_neg (mono l)
  simpa [V,sign,hi] using anti l

set_option maxHeartbeats 950000 in
theorem D_up (b : Bool) : Monotone (D b) := by
  intro x y l
  exact neg_le_neg (V_down _ (by linarith))

set_option maxHeartbeats 950000 in
theorem D_le (b : Bool) (x : ℝ) : D b x ≤ V b x := by
  cases b
  · simpa [D,V,sign,hi,lo] using neg_le_neg (sandwich x (x-1))
  simpa [D,V,sign,hi,lo] using sandwich (x-1) x

set_option maxHeartbeats 950000 in
theorem U_inc (b : Bool) (p : 2 ≤ x) (q : 2 ≤ y) :
    U b y - U b x = ∫ t in x..y, D b t := by
  unfold D V U
  rw [←mul_sub,move b p q,intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right (cost (!b)) 1]
  cases b <;> simp [sign]

set_option maxHeartbeats 950000 in
theorem U_slope (h : 2 ≤ x ∨ b = true) (l : x ≤ y) :
    (y-x)*D b x ≤ U b y-U b x ∧ U b y-U b x ≤ (y-x)*D b y := by
  have aux (u : ℝ) (e : 2 ≤ u) (m : u ≤ y) :
      (y-u)*D b u ≤ U b y-U b u ∧ U b y-U b u ≤ (y-u)*D b y := by
    have a := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _ => D b u) m
      intervalIntegrable_const ((cont_D b).intervalIntegrable _ _) (fun _ ht => D_up _ ht.1)
    have c := intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => D b y) m
      ((cont_D b).intervalIntegrable _ _) intervalIntegrable_const (fun _ ht => D_up _ ht.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at a c
    rw [U_inc b e (e.trans m)]
    exact ⟨a,c⟩
  rcases h with p|p
  · exact aux x p l
  by_cases k : 2 ≤ x
  · exact aux x k l
  subst b
  have tx : x ≤ 2 := by linarith
  have sx (u : ℝ) (z : u ≤ 2) : D true u = 0 := by
    simpa [D,V,sign,lo] using lower_seed (by linarith : u-1 ≤ 2)
  have j : U true x = U true 2 := by rw [U,U,seed _ tx,seed _ le_rfl]
  rcases le_total y 2 with v|v
  · rw [sx x tx,sx y v,j,U,U,seed _ v,seed _ le_rfl];simp
  have w := aux 2 le_rfl v
  have w' := D_up true v
  rw [sx 2 le_rfl] at w w'
  rw [sx x tx,j]
  exact ⟨by linarith [w.1],w.2.trans (mul_le_mul_of_nonneg_right (by linarith) w')⟩

end
end R124.Paper.Curve
end

-- R124Port.CurveMidpoint
section
namespace R124.Paper.Curve
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

variable {b : Bool} {x y t : ℝ}

set_option maxHeartbeats 950000 in
theorem chord (a : 1 ≤ x) (h : 2 ≤ x ∨ b = true) (l : x ≤ t) (r : t ≤ y) :
    (y-x)*V b t ≤ (y-t)*V b x+(t-x)*V b y := by
  have w : 2 ≤ t ∨ b = true := h.imp_left (fun e => e.trans l)
  have p := (U_slope h l).2
  have q := (U_slope w r).1
  rw [U_prod a,U_prod (a.trans l)] at p
  rw [U_prod (a.trans l),U_prod ((a.trans l).trans r)] at q
  have e := sub_nonneg.mpr l
  have f := sub_nonneg.mpr r
  have g := sub_nonneg.mpr (V_down b (l.trans r))
  apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
  linarith only [mul_le_mul_of_nonneg_left p f, mul_le_mul_of_nonneg_left q e,
    mul_nonneg (mul_nonneg e f) g]

set_option maxHeartbeats 950000 in
theorem midpoint (a : 1 ≤ x) (h : 2 ≤ x ∨ b = true) (l : x ≤ t) (_r : t ≤ y) :
    (x+y)^2*D b x+4*(x+y-t)*(U b x-x*D b x) ≤ (x+y)^2 * V b t := by
  have p := (U_slope h l).1
  rw [U_prod (a.trans l)] at p
  have c : 0 ≤ U b x-x*D b x := by
    rw [U_prod a]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (D_le _ _) (by linarith))
  apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
  linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg (x+y)),mul_nonneg c (sq_nonneg (x+y-2*t))]

set_option maxHeartbeats 950000 in
theorem affine_int (a b x y : ℝ) :
    (∫ t in x..y, a+b*t) = (y-x)*(a+b*((x+y)/2)) := by
  rw [intervalIntegral.integral_add (g:=fun t => b*t) intervalIntegrable_const
      ((show Continuous (fun t : ℝ => b*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,integral_id]
  ring

set_option maxHeartbeats 950000 in
theorem integral_bounds (a : 1 ≤ x) (h : 2 ≤ x ∨ b = true) (p : x < y) :
    (y-x)*(2*U b x+(y-x)*D b x)/(x+y) ≤ (∫ t in x..y, V b t) ∧
    (∫ t in x..y, V b t) ≤ (y-x)*(V b x+V b y)/2 := by
  have g : 0 < x+y := by linarith
  have f (r s : ℝ) : IntervalIntegrable (fun t => r+s*t) volume x y :=
    (show Continuous (fun t => r+s*t) by fun_prop).intervalIntegrable _ _
  have z (d : ℝ) : IntervalIntegrable (fun t => d * V b t) volume x y :=
    (show Continuous (fun t => d * V b t) by have r124Fact0 := @cont_V; fun_prop).intervalIntegrable _ _
  constructor
  · let e := U b x-x*D b x
    have w := intervalIntegral.integral_mono_on p.le
      (f ((x+y)^2*D b x+4*(x+y)*e) (-4*e)) (z ((x+y)^2)) (fun t ht => by
        unfold e
        linarith only [midpoint a h ht.1 ht.2])
    rw [affine_int,intervalIntegral.integral_const_mul] at w
    unfold e at w
    rw [div_le_iff₀ g]
    apply le_of_mul_le_mul_left _ g
    linarith only [w]
  · have w := intervalIntegral.integral_mono_on p.le
      (z (y-x)) (f (y*V b x-x*V b y) (V b y - V b x)) (fun t ht => by
        linarith only [chord a h ht.1 ht.2])
    rw [affine_int,intervalIntegral.integral_const_mul] at w
    apply le_of_mul_le_mul_left _ (sub_pos.mpr p)
    linarith only [w]

end
end R124.Paper.Curve
end
