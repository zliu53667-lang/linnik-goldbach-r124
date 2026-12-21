import Conjectures.Goldbach.LinnikThreeUnconditional.Cut01
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves03
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves05
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves06

-- R124Port.AdjustedLevel
section
namespace R124.Paper.Plan
open Finset
noncomputable section
def scale : ℝ := 4999/5000
def edge : ℝ := 49/250
def v (s : ℝ) := min ((1+s)/2) (4803/5000-37*s/20)

theorem caps (s : ℝ) :
    v s ≤ (1+s)/2 ∧ v s ≤ 4803/5000-37*s/20 :=
  ⟨min_le_left _ _,min_le_right _ _⟩

theorem formula (s : ℝ) :
    v s = if s ≤ 49/250 then (1+s)/2 else 4803/5000-37*s/20 := by
  unfold v
  split
  · exact min_eq_left (by linarith)
  exact min_eq_right (by linarith)

theorem peak (s : ℝ) : v s ≤ 0.598 := by
  rw [formula]; split <;> linarith

theorem room {x : ℝ} (h : x ≤ 49/250) : 3*x + 0.01 ≤ v x := by
  rw [formula,ite_eq_left h]; linarith

theorem margin {s : ℝ} (h : (1:ℝ)/2+s/4 ≤ v s) :
    s ≤ 329/1500 ∧ 0.3355 ≤ v s-s ∧ v s+2*s ≤ 0.9935 := by
  have k := (caps s).2
  exact ⟨by linarith only [k,h],by linarith only [h,k],by linarith only [h,k]⟩

theorem self {x : ℝ} (p : 0 ≤ x) (g : x ≤ edge) : (1:ℝ)/2+x/4 ≤ v x :=
  by unfold edge at g; rw [formula,ite_eq_left g]; linarith

theorem switched {x y z : ℝ} (e : x ≤ edge) (u : y ≤ x) (t : z ≤ y)
    (r : v x < v (y+z)) : (1:ℝ)/2+(y+z)/4 ≤ v (y+z) := by
  unfold edge at e
  rw [formula x,ite_eq_left e] at r
  linarith

theorem possible {s T : ℝ} (h : (1:ℝ)/2+s/4 ≤ v s) (g : v s-0.000001 ≤ T) :
    0.335499 ≤ T-s := by linarith only [g,(margin h).2.1]

theorem scale_pos : 0 < scale := by norm_num [scale]
theorem scale_le_one : scale ≤ 1 := by norm_num [scale]
theorem edge_pos : 0 < edge := by norm_num [edge]
theorem edge_le : edge < 1/5 := by norm_num [edge]
end
end R124.Paper.Plan
end

-- R124Port.AdjustedMark
section
namespace R124.Paper.Gauge
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1200000 in
def loc (N p : ℕ) := Real.log p / (Plan.scale*Real.log N)
set_option maxHeartbeats 1200000 in
def unc (N : ℕ) (u v : ℝ) := Marks.unc N (Plan.scale*u) (Plan.scale*v)
set_option maxHeartbeats 1200000 in
def band (N d : ℕ) (u v : ℝ) := Marks.band N d (Plan.scale*u) (Plan.scale*v)
set_option maxHeartbeats 1200000 in
def mass (N p : ℕ) := g p * loc N p

variable {N d p : ℕ} {u v t : ℝ}

set_option maxHeartbeats 1200000 in
theorem loc_eq (N p : ℕ) : loc N p = Marks.loc N p / Plan.scale := by
  unfold loc Marks.loc;ring

set_option maxHeartbeats 1200000 in
theorem mass_eq (N p : ℕ) : mass N p = Marks.mass N p / Plan.scale := by
  rw [mass,loc_eq,Marks.mass,mul_div_assoc]

set_option maxHeartbeats 1200000 in
theorem low_eq : u < loc N p ↔ Plan.scale*u < Marks.loc N p := by
  rw [loc_eq,lt_div_iff₀ Plan.scale_pos,mul_comm]

set_option maxHeartbeats 1200000 in
theorem high_eq : loc N p ≤ v ↔ Marks.loc N p ≤ Plan.scale*v := by
  rw [loc_eq,div_le_iff₀ Plan.scale_pos,mul_comm]

set_option maxHeartbeats 1200000 in
theorem loc_le (n : 1 < N) (h : p.Prime) (v : ℝ) :
    loc N p ≤ v ↔ (p:ℝ) ≤ (N:ℝ)^(Plan.scale*v) := by
  rw [high_eq,Marks.loc_le n h]

set_option maxHeartbeats 1200000 in
theorem mem_unc (n : 1 < N) :
    p ∈ unc N u v ↔ p.Prime ∧ u < loc N p ∧ loc N p ≤ v := by
  rw [unc,Marks.mem_unc n,low_eq,high_eq]

set_option maxHeartbeats 1200000 in
theorem mem_band (n : 1 < N) :
    p ∈ band N d u v ↔ p.Prime ∧ ¬p ∣ Local.W*d ∧ u < loc N p ∧ loc N p ≤ v := by
  rw [band,Marks.mem_band n,low_eq,high_eq]

set_option maxHeartbeats 1200000 in
theorem eligible_iff (n : 1 < N) (p d : ℕ) (v : ℝ) :
    p ∈ eligible ((N:ℝ)^(Plan.scale*v)) d ↔ p.Prime ∧ ¬p ∣ Local.W*d ∧ loc N p ≤ v := by
  rw [Marks.eligible_iff n,high_eq]

set_option maxHeartbeats 1200000 in
theorem mass_nn (n : 1 < N) (h : p.Prime) : 0 ≤ mass N p := by
  rw [mass_eq];exact div_nonneg (Marks.mass_nn n h) Plan.scale_pos.le

set_option maxHeartbeats 1200000 in
theorem raw_mass (n : 1 < N) (h : v ≤ 1) :
    ∑ p ∈ unc N u v, mass N p ≤ 4 := by
  have r : 1 < (N:ℝ) := by exact_mod_cast n
  have l := Real.log_pos r
  have a := prime_budget (P:=unc N u v) (fun p hp => ((mem_unc n).mp hp).1)
    (Real.one_le_rpow r.le Plan.scale_pos.le) (fun p hp => by
      obtain ⟨g,_,t⟩ := (mem_unc n).mp hp
      simpa using (loc_le n g 1).mp (t.trans h))
  rw [Real.log_rpow (zero_lt_one.trans r)] at a
  simp only [mass,loc,←mul_div_assoc,←sum_div]
  exact (div_le_iff₀ (mul_pos Plan.scale_pos l)).mpr a

set_option maxHeartbeats 1200000 in
theorem band_uniform {η ε : ℝ} (p : 0 < η) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ u v : ℝ, η ≤ u → u ≤ v → v ≤ 1 →
      |∑ p ∈ band N d u v, mass N p - (v-u)| ≤ ε := by
  have h := Plan.scale_pos
  filter_upwards [Marks.band_uniform (mul_pos h p) (mul_pos e h)] with N b
  intro d t l u v a c k
  have g := b d t l _ _ (mul_le_mul_of_nonneg_left a h.le) (mul_le_mul_of_nonneg_left c h.le)
    ((mul_le_of_le_one_right h.le k).trans Plan.scale_le_one)
  simp only [mass_eq,band,←sum_div]
  rwa [div_sub' h.ne',abs_div,abs_of_pos h,div_le_iff₀ h,mul_sub]

set_option maxHeartbeats 1200000 in
theorem band_split (n : 1 < N) (d : ℕ) (a : u ≤ t) (b : t ≤ v)
    (f : ℕ → ℝ) :
    ∑ p ∈ band N d u t, f p + ∑ p ∈ band N d t v, f p =
      ∑ p ∈ band N d u v, f p :=
  Marks.band_split n d (mul_le_mul_of_nonneg_left a Plan.scale_pos.le)
    (mul_le_mul_of_nonneg_left b Plan.scale_pos.le) f

end
end R124.Paper.Gauge
end

-- R124Port.AdjustedMarkAffine
section
namespace R124.Paper.Gauge
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 800000 in
def cells (N d : ℕ) (A B u v : ℝ) := band N d (A+B*u) (A+B*v)
set_option maxHeartbeats 800000 in
def node (N p : ℕ) (A B : ℝ) := (loc N p-A)/B
set_option maxHeartbeats 800000 in
def wt (N p : ℕ) (B : ℝ) := mass N p/B

set_option maxHeartbeats 800000 in
def weights (N d : ℕ) (A B u v : ℝ) := ∑ p ∈ cells N d A B u v, wt N p B
set_option maxHeartbeats 800000 in
def quad (N d : ℕ) (A B u v : ℝ) (f : ℝ → ℝ) :=
  ∑ p ∈ cells N d A B u v, wt N p B * f (node N p A B)

set_option maxHeartbeats 800000 in
structure Frame (A B η u v : ℝ) : Prop where
  floor : η ≤ B
  low : η ≤ A+B*u
  high : A+B*v ≤ 1

variable {N d p : ℕ} {A B η u v a b : ℝ}

set_option maxHeartbeats 800000 in
theorem Frame.sub (z : 0 < η) (t : Frame A B η a b)
    (l : a ≤ u) (h : v ≤ b) : Frame A B η u v :=
  ⟨t.floor,t.low.trans (by have := z.trans_le t.floor;gcongr),
    le_trans (by have := z.trans_le t.floor;gcongr) t.high⟩

set_option maxHeartbeats 800000 in
theorem node_mem (n : 1 < N) (m : 0 < B) (x : p ∈ cells N d A B u v) :
    node N p A B ∈ Set.Ioc u v := by
  obtain ⟨_,_,l,r⟩ := (mem_band n).mp x
  rw [node,Set.mem_Ioc,lt_div_iff₀ m,div_le_iff₀ m]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem wt_nn (n : 1 < N) (m : 0 < B) (x : p ∈ cells N d A B u v) :
    0 ≤ wt N p B :=
  div_nonneg (mass_nn n ((mem_band n).mp x).1) m.le

set_option maxHeartbeats 800000 in
theorem split_quad (n : 1 < N) (m : 0 < B) (d : ℕ) (A : ℝ)
    {s : ℝ} (l : u ≤ s) (r : s ≤ v) (f : ℝ → ℝ) :
    quad N d A B u s f + quad N d A B s v f = quad N d A B u v f :=
  band_split n d (add_le_add_right (mul_le_mul_of_nonneg_left l m.le) A)
    (add_le_add_right (mul_le_mul_of_nonneg_left r m.le) A) _

set_option maxHeartbeats 800000 in
theorem split_wt (n : 1 < N) (m : 0 < B) (d : ℕ) (A : ℝ)
    {s : ℝ} (l : u ≤ s) (r : s ≤ v) :
    weights N d A B u s + weights N d A B s v = weights N d A B u v :=
  band_split n d (add_le_add_right (mul_le_mul_of_nonneg_left l m.le) A)
    (add_le_add_right (mul_le_mul_of_nonneg_left r m.le) A) _

set_option maxHeartbeats 800000 in
def Accurate (N d : ℕ) (η τ : ℝ) :=
  ∀ A B u v, Frame A B η u v → u ≤ v → |weights N d A B u v - (v-u)| ≤ τ

set_option maxHeartbeats 800000 in
theorem accurate {τ : ℝ} (p : 0 < η) (e : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N → Accurate N d η τ := by
  filter_upwards [band_uniform p (mul_pos e p)] with N h
  intro d hd dn A B u v t l
  have x := p.trans_le t.floor
  have z := h _ hd dn _ _ t.low (by gcongr) t.high
  rw [weights,cells]
  simp only [wt,←sum_div]
  rw [div_sub' x.ne',abs_div,abs_of_pos x,div_le_iff₀ x,
    show B*(v-u) = A+B*v-(A+B*u) by ring]
  exact z.trans (mul_le_mul_of_nonneg_left t.floor e.le)

end
end R124.Paper.Gauge
end

-- R124Port.AdjustedMarkQuadrature
section
namespace R124.Paper.Gauge
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

open MeasureTheory

variable {N d : ℕ} {A B η τ u v a b e C δ : ℝ}

set_option maxHeartbeats 800000 in
theorem stable (n : 1 < N) (m : 0 < B) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc u v, |f x - g x| ≤ e) :
    |quad N d A B u v f - quad N d A B u v g| ≤ weights N d A B u v * e := by
  rw [quad,quad,←sum_sub_distrib,weights,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  have w := wt_nn n m hp
  rw [←mul_sub,abs_mul,abs_of_nonneg w]
  exact mul_le_mul_of_nonneg_left (h _ (Set.Ioc_subset_Icc_self (node_mem n m hp))) w

set_option maxHeartbeats 800000 in
theorem quad_const (N d : ℕ) (A B u v c : ℝ) :
    quad N d A B u v (fun _ => c) = weights N d A B u v * c :=
  (sum_mul _ _ _).symm

set_option maxHeartbeats 800000 in
theorem quadrature (n : 1 < N) (p : 0 < η) (t : Accurate N d η τ)
    (f : ℝ → ℝ) (c : Continuous f) (_hc : 0 < C)
    (bounded : ∀ x ∈ Set.Icc a b, |f x| ≤ C)
    (osc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x-y| < δ → |f x - f y| ≤ e)
    (r : Frame A B η a b) (k : ℕ)
    (h₁ : a ≤ u) (h₂ : u ≤ v) (h₃ : v ≤ b)
    (h : (v-u)*(1/2:ℝ)^k < δ) :
    |quad N d A B u v f - ∫ x in u..v, f x| ≤
      (weights N d A B u v + (v-u)) * e + 2^k * (τ*C) := by
  have m := p.trans_le r.floor
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero,mul_one,one_mul] at h ⊢
    have hu : u ∈ Set.Icc a b := ⟨h₁,h₂.trans h₃⟩
    have near : ∀ x ∈ Set.Icc u v, |f x - f u| ≤ e := by
      intro x hx
      refine osc _ ⟨h₁.trans hx.1,hx.2.trans h₃⟩ _ hu ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact lt_of_le_of_lt (by linarith [hx.2]) h
    have s := stable (d:=d) (A:=A) n m (g:=fun _ => f u) near
    rw [quad_const] at s
    have w := mul_le_mul (t _ _ _ _ (r.sub p h₁ h₃) h₂) (bounded _ hu)
      (abs_nonneg _) ((abs_nonneg _).trans (t _ _ _ _ (r.sub p h₁ h₃) h₂))
    rw [←abs_mul,sub_mul] at w
    have bnd := (intervalIntegral.abs_integral_le_integral_abs
      (μ:=volume) (f:=fun x => f x - f u) h₂).trans
      (intervalIntegral.integral_mono_on h₂ ((c.sub continuous_const).abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) near)
    rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,abs_sub_comm] at bnd
    refine (le_trans (le_of_eq ?_) ((abs_add_three _ _ _).trans
        ((add_le_add (add_le_add s w) bnd).trans (le_of_eq ?_))))
    · congr 1
      ring
    · ring
  | succ k ih =>
    let j := (u+v)/2
    have l : u ≤ j := by unfold j; linarith
    have h' : j ≤ v := by unfold j; linarith
    rw [pow_succ] at h
    have lq := ih h₁ l (h'.trans h₃) (by unfold j;linarith)
    have rq := ih (h₁.trans l) h' h₃ (by unfold j;linarith)
    rw [←split_quad n m d A l h', ←intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable u j) (c.intervalIntegrable j v),add_sub_add_comm,←split_wt n m d A l h']
    refine (abs_add_le _ _).trans ((add_le_add lq rq).trans (le_of_eq ?_))
    ring

end
end R124.Paper.Gauge
end

-- R124Port.AdjustedMarkContinuous
section
namespace R124.Paper.Gauge
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

variable {X : Type} [PseudoMetricSpace X] {K : Set X} {a b η ε : ℝ}

set_option maxHeartbeats 800000 in
theorem flexible (k : IsCompact K) (f : X → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hab : a ≤ b)
    (m : 0 < η) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ A B, Frame A B η a b → ∀ x ∈ K,
      ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |quad N d A B u v (f x) - ∫ t in u..v, f x t| ≤ ε := by
  have c := k.prod (isCompact_Icc (a:=a) (b:=b))
  obtain ⟨y,hy⟩ := c.exists_bound_of_continuousOn hf.continuousOn
  let C := max 1 y
  have yC : y ≤ C := le_max_right _ _
  have Cp : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let e := ε/(4*(b-a)+2)
  have g : 0 < 4*(b-a)+2 := by linarith
  have ep : 0 < e := div_pos p g
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    (c.uniformContinuousOn_of_continuous hf.continuousOn) e ep
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).const_mul (b-a)
  rw [mul_zero] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  let τ := min 1 (ε/(2*2^j*C))
  have tp : 0 < τ := by unfold τ;positivity
  have t₀ : τ ≤ 1 := min_le_left _ _
  have te : 2^j * (τ*C) ≤ ε/2 := by
    have v := (le_div_iff₀ (by positivity : (0:ℝ) < 2*2^j*C)).mp (min_le_right 1 (ε/(2*2^j*C)))
    change τ * _ ≤ ε at v
    linarith
  filter_upwards [accurate m tp, eventually_gt_atTop 1] with N ac n
  intro d hd hn A B t x hx u₀ v₀ l₀ l₁ l₂
  have lens := (abs_le.mp (ac d hd hn A B u₀ v₀ (t.sub m l₀ l₂) l₁)).2
  refine (quadrature n m (ac d hd hn) (f x) (hf.uncurry_left x) Cp
    (a:=a) (b:=b) (e:=e) (δ:=δ) ?_ ?_ t j l₀ l₁ l₂
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : v₀-u₀ ≤ b-a) (by positivity)) hj)).trans ?_
  · intro w hw
    simpa only [Function.uncurry,Real.norm_eq_abs] using (hy (x,w) ⟨hx,hw⟩).trans yC
  · intro s hs t ht hst
    have z : dist (x,s) (x,t) < δ := by simp [Prod.dist_eq,Real.dist_eq,hst]
    have w := u (x,s) ⟨hx,hs⟩ (x,t) ⟨hx,ht⟩ z
    simpa only [Real.dist_eq,Function.uncurry] using w.le
  · have h' : (weights N d A B u₀ v₀ + (v₀-u₀))*e ≤ ε/2 := by
      unfold e
      rw [← mul_div_assoc,div_le_iff₀ g]
      linarith only [mul_le_mul_of_nonneg_right (lens.trans t₀) p.le,
        mul_le_mul_of_nonneg_right (by linarith : v₀-u₀ ≤ b-a) p.le]
    exact (add_le_add h' te).trans (by linarith)

set_option maxHeartbeats 800000 in
theorem continuous_quadrature (k : IsCompact K) (f : X → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hab : a ≤ b)
    (m : 0 < η) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ A B, Frame A B η a b → ∀ x ∈ K,
      |quad N d A B a b (f x) - ∫ u in a..b, f x u| ≤ ε := by
  filter_upwards [flexible k f hf hab m p] with N h
  exact fun d hd hn A B t x hx => h d hd hn _ _ t x hx _ _ le_rfl hab le_rfl

end
end R124.Paper.Gauge
end

-- R124Port.AdjustedGainCoordinates
section
namespace R124.Paper.Adapt
open Finset Filter
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1400000 in
def old (a Y Z : ℝ) := (Z-(Y+a))/2-Y-1
set_option maxHeartbeats 1400000 in
def first (a Y Z : ℝ) := (Z-Y-1)/2-(Y+a)
set_option maxHeartbeats 1400000 in
def last (a Y Z : ℝ) := 4803*Z/5000 - 57*(Y+1)/20-(Y+a)
set_option maxHeartbeats 1400000 in
def alt (a Y Z : ℝ) := min (first a Y Z) (last a Y Z)
set_option maxHeartbeats 1400000 in
def floorZ (r a Y : ℝ) := max (2*r+3*Y+2*a+1) (5000/4803*(r+(Y+a)+57/20*(Y+1)))
set_option maxHeartbeats 1400000 in
def ceilZ (r a Y : ℝ) := 2*r+3*Y+a+2
set_option maxHeartbeats 1400000 in
def width (r a Y : ℝ) := max 0 (min (1-a) ((4606*r-4841*Y-197*a-4644)/4803))
set_option maxHeartbeats 1400000 in
def mu : ℝ := 49/250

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
    arg (Plan.v (Y/Z+1/Z)) ((Y+a)/Z) (Y/Z) (1/Z) = alt a Y Z := by
  rw [arg,Plan.formula]
  split
  next h =>
    have e : 250*(Y+1) ≤ 49*Z := by rw [← add_div] at h;field_simp at h;linarith
    rw [alt,min_eq_left (by unfold first last;linarith)]
    unfold first;field_simp;ring
  next h =>
    have e : 49*Z ≤ 250*(Y+1) := by rw [← add_div] at h;push Not at h;field_simp at h;linarith
    rw [alt,min_eq_right (by unfold first last;linarith)]
    unfold last;field_simp;ring

set_option maxHeartbeats 1400000 in
theorem v_cap (x : ℝ) : Plan.v x ≤ (1+mu)/2 := by
  rw [Plan.formula,mu];split <;> linarith

set_option maxHeartbeats 1400000 in
structure Usable (x y z : ℝ) : Prop where
  small : 1/25 < z
  main : 3/50 < x
  cap : x < mu
  left : 3/50 < y+z
  right : y+z < 2/9
  improve : Plan.v x < Plan.v (y+z)
  allocate : 2*x+y+z < Plan.v (y+z)
  capacity : 2*x+y+z+1/250 < Plan.v (y+z)

set_option maxHeartbeats 1400000 in
theorem usable (d : Domain a Y) (h : Level r) (o : old a Y Z < r) (u : r < alt a Y Z) :
    Usable ((Y+a)/Z) (Y/Z) (1/Z) := by
  obtain ⟨l,m⟩ := crosses.mp (And.intro o u)
  have lz := (low d h).trans l
  have uz := m.trans (high d h)
  have n : 0 < Z := by linarith
  have j := (max_lt_iff.mp l).2
  unfold ceilZ at m
  have z : 4841*Y + 197*a + 4644 < 4606*r := by linarith
  have y : Y+a < r := by linarith only [z,d.a1,h.1]
  have cc : (1+(Y+a)/Z)/2 < Plan.v (Y/Z+1/Z) := by
    rw [← to_old _ _ _ n] at o
    rw [← to_alt _ _ _ n] at u
    unfold arg at o u
    have q := (div_lt_div_iff_of_pos_right (by positivity : 0 < (1:ℝ)/Z)).mp (o.trans u)
    linarith
  have x : 3/50 < (Y+a)/Z := by
    rw [lt_div_iff₀ n];linarith only [m,h.2,d.y1,d.a0]
  have w := (Plan.caps (Y/Z+1/Z)).1
  refine ⟨by rw [lt_div_iff₀ n];linarith,x,?_,by linarith,?_,?_,?_,?_⟩
  · linarith only [cc,v_cap (Y/Z+1/Z)]
  · rw [←add_div,div_lt_iff₀ n]
    linarith only [j,z,h.1,d.a0,d.y1]
  · exact (Plan.caps _).1.trans_lt cc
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
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainLog
section
namespace R124.Paper.Adapt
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
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainLayer
section
namespace R124.Paper.Adapt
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
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainBars
section
namespace R124.Paper.Adapt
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
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainColumns
section
namespace R124.Paper.Adapt
open Finset Filter
open scoped Topology Classical
noncomputable section

open MeasureTheory

set_option maxHeartbeats 1400000 in
def base (r a : ℝ) := (4606*r-4644-197*a)/4841
set_option maxHeartbeats 1400000 in
def ht (r a : ℝ) := max 0 (min (1-a) ((4841/4803)*(base r a-1)))
set_option maxHeartbeats 1400000 in
def corner (r a : ℝ) := base r a - 4803/4841*ht r a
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
    ht r a = min (1-a) ((4841/4803)*(base r a-1)) :=
  max_eq_right (le_min (by linarith) (by linarith))

set_option maxHeartbeats 1400000 in
theorem corn (p : a ≤ 1) (u : 1 ≤ base r a) :
    1 ≤ corner r a ∧ corner r a ≤ base r a := by
  have v : 0 ≤ ht r a := le_max_left _ _
  have e : ht r a ≤ 4841/4803*(base r a-1) := by rw [ht_plain p u]; exact min_le_right _ _
  unfold corner; constructor <;> linarith

set_option maxHeartbeats 1400000 in
theorem width_eq (r a Y : ℝ) :
    width r a Y = max 0 (min (1-a) ((4841/4803)*(base r a-Y))) := by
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
    width r a Y = 4841/4803*(base r a-Y) := by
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
    HasDerivAt (fun y => -(4841/4803)*(top r a*(y+a/2)⁻¹ + Real.log (y+a/2))) (slice r a Y) Y := by
  have t : 0 < Y+a/2 := by linarith only [m.1,p,(corn q u).1]
  have l := (hasDerivAt_id' Y).add_const (a/2)
  have e := (((l.inv t.ne').const_mul (top r a)).add (l.log t.ne')).const_mul (-(4841/4803))
  rw [slice,width_between q u m]
  convert e using 1
  dsimp [top];field_simp;ring

end
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainColumnInt
section
namespace R124.Paper.Adapt
open Finset Filter
open scoped Topology Classical
noncomputable section

open MeasureTheory
variable {r a Y : ℝ}

set_option maxHeartbeats 1400000 in
theorem column_formula (h : Level r) (p : 0 ≤ a) (q : a ≤ 1) (u : 1 ≤ base r a) :
    (∫ Y in (1:ℝ)..3, slice r a Y) =
       ht r a / (1+a/2) - 4841/4803 * Real.log (top r a / bot r a) := by
  obtain ⟨l,m⟩ := corn q u
  have b := (base_le h p).le
  have i := slice_int r p le_rfl l
  have j := slice_int r p l m
  have k := slice_int r p u b
  have i1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y => -ht r a * (y+a/2)⁻¹)
    (fun Y hy => flat_deriv p q u (by rwa [Set.uIcc_of_le l] at hy)) i
  have j1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y => -(4841/4803)*(top r a*(y+a/2)⁻¹ + Real.log (y+a/2)))
    (fun Y hy => slant_deriv p q u (by rwa [Set.uIcc_of_le m] at hy)) j
  have k1 : (∫ Y in base r a..3, slice r a Y) = 0 := by
    have z : Set.EqOn (slice r a) (fun _ => 0) (Set.uIcc (base r a) 3) := by
      intro Y hy
      rw [Set.uIcc_of_le b] at hy
      rw [slice,width_beyond hy.1,zero_div]
    rw [intervalIntegral.integral_congr z];simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (slice_int r p le_rfl u) k,
    ← intervalIntegral.integral_add_adjacent_intervals i j,i1,j1,k1]
  have e : top r a = bot r a + 4803/4841*ht r a := by unfold top bot corner;ring
  have v : 0 < bot r a := by unfold bot;linarith
  have z : 0 < top r a := by unfold top;linarith
  rw [Real.log_div z.ne' v.ne']
  change -ht r a * (bot r a)⁻¹ - -ht r a * (1+a/2)⁻¹ +
    (-(4841/4803)*(top r a*(top r a)⁻¹+Real.log (top r a)) -
      -(4841/4803)*(top r a*(bot r a)⁻¹+Real.log (bot r a))) + 0 = _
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
    have e : top r a - bot r a = 4803/4841*ht r a := by unfold bot top corner;ring
    have r1 := upper_log v k
    rw [e] at r1
    rw [mul_sub,mul_one_div]
    linarith only [r1]
  have w : ht r a = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [estimate,w,zero_mul]
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun Y _ => div_nonneg (le_max_left _ _) (sq_nonneg _))

end
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainIntegral
section
namespace R124.Paper.Adapt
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
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainGrid
section
namespace R124.Paper.Adapt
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
def rp (i : ℕ) := 21/10 + 19*(i:ℝ)/(10*240)
set_option maxHeartbeats 1400000 in
def ap (j : ℕ) := (j:ℝ) / 160

set_option maxHeartbeats 1400000 in
theorem rp_start : rp 0 = 21/10 := by norm_num [rp]
set_option maxHeartbeats 1400000 in
theorem rp_stop : rp 240 = 4 := by norm_num [rp]
set_option maxHeartbeats 1400000 in
theorem rp_mono : Monotone rp := by intro i j e; unfold rp;gcongr
set_option maxHeartbeats 1400000 in
theorem rp_level {i : ℕ} (hi : i ≤ 240) : Level (rp i) :=
  ⟨rp_start ▸ rp_mono (Nat.zero_le _),rp_stop ▸ rp_mono hi⟩

set_option maxHeartbeats 1400000 in
theorem ap_le {j : ℕ} (h : j ≤ 160) : ap j ≤ 1 := by
  rw [ap, div_le_one (by norm_num : (0:ℝ)<160)];exact_mod_cast h
set_option maxHeartbeats 1400000 in
theorem ap_nonneg (j : ℕ) : 0 ≤ ap j := by unfold ap;positivity
set_option maxHeartbeats 1400000 in
theorem ap_step (j : ℕ) : ap (j+1) - ap j = 1/160 := by unfold ap;push_cast;ring

set_option maxHeartbeats 1400000 in
def widthSum (i : ℕ) := ∑ j ∈ range 160, estimate (rp i) (ap (j+1))
set_option maxHeartbeats 1400000 in
def increment (i : ℕ) := f (rp (i+1)) - f (rp i)

set_option maxHeartbeats 1400000 in
theorem grid :
    (∑ i ∈ range 240, increment i * widthSum i) / 160 ≤ total := by
  have h j : IntervalIntegrable inner volume (ap j) (ap (j+1)) :=
    cont_inner.intervalIntegrable _ _
  have v (j : ℕ) (hj : j ∈ range 160) :
      1/160 * ∑ i ∈ range 240, increment i * estimate (rp i) (ap (j+1)) ≤
        ∫ a in ap j..ap (j+1), inner a := by
    let c := ∑ i ∈ range 240, increment i * estimate (rp i) (ap (j+1))
    have b : ap j ≤ ap (j+1) := sub_nonneg.mp (by rw [ap_step];norm_num)
    have r := intervalIntegral.integral_mono_on (f:=fun _ => c) b
      intervalIntegrable_const (h j) (fun a ha =>
      integrate_column ((ap_nonneg _).trans ha.1) ha.2 (ap_le (mem_range.mp hj))
        rp rp_start rp_stop rp_mono)
    rw [intervalIntegral.integral_const,ap_step,smul_eq_mul] at r
    exact r
  have m := sum_le_sum v
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=ap) (fun j _ => h j),
    show ap 0 = 0 by norm_num [ap],show ap 160 = 1 by norm_num [ap],←mul_sum,sum_comm] at m
  unfold widthSum
  simp_rw [mul_sum]
  rw [one_div,inv_mul_eq_div] at m
  exact m

end
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainInteger
section
namespace R124.Paper.Adapt
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

set_option maxHeartbeats 1400000 in
def R (i : ℕ) := 5040+19*i
set_option maxHeartbeats 1400000 in
def A (j : ℕ) := 15*j
set_option maxHeartbeats 1400000 in
def B (i j : ℕ) := 4606*R i - (4644*2400+197*A j)
set_option maxHeartbeats 1400000 in
def W (i j : ℕ) := min (4803*(2400-A j)) (B i j - 4841*2400)
set_option maxHeartbeats 1400000 in
def P (i j : ℕ) := 2*B i j+4841*A j
set_option maxHeartbeats 1400000 in
def Q (i j : ℕ) := P i j - 2*W i j
set_option maxHeartbeats 1400000 in
def S (j : ℕ) := 2*2400+A j
set_option maxHeartbeats 1400000 in
def scale : ℕ := 10000000000
set_option maxHeartbeats 1400000 in
def cube (p q : ℕ) := p*q*(p+q)
set_option maxHeartbeats 1400000 in
def quad (p q : ℕ) := p*p+10*p*q+q*q
set_option maxHeartbeats 1400000 in
def numerator (s p q : ℕ) := 12*cube p q - 9682*s*quad p q
set_option maxHeartbeats 1400000 in
def denom (s p q : ℕ) := 4803*(6*s*cube p q)

set_option maxHeartbeats 1400000 in
def cell (i j : ℕ) : ℕ :=
  scale * W i j * numerator (S j) (P i j) (Q i j) / denom (S j) (P i j) (Q i j)

set_option maxHeartbeats 1400000 in
def term (i k : ℕ) : ℕ :=
  scale * (4*2400) * ((R i - 2*2400)^(2*k+1)) /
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
def subst (i : ℕ) := addUp (fun j => cell i (j+1)) 160
set_option maxHeartbeats 1400000 in
def totalNat := addUp (fun i => jump i * subst i) 240

end Cert

end
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainScale
section
namespace R124.Paper.Adapt
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

variable {i j : ℕ}

set_option maxHeartbeats 1400000 in
theorem r_cast (i : ℕ) : rp i = (R i:ℝ) / 2400 := by
  unfold rp R;push_cast;ring

set_option maxHeartbeats 1400000 in
theorem a_cast (j : ℕ) : ap j = (A j:ℝ) / 2400 := by
  unfold ap A;push_cast;ring

set_option maxHeartbeats 1400000 in
theorem a_bound (h : j ≤ 160) : A j ≤ 2400 := by unfold A;omega
set_option maxHeartbeats 1400000 in
theorem b_bound (i : ℕ) (h : j ≤ 160) : 4831*2400 ≤ B i j := by
  have := a_bound h;unfold B R;omega

set_option maxHeartbeats 1400000 in
theorem b_cast (i : ℕ) (h : j ≤ 160) :
    base (rp i) (ap j) = (B i j:ℝ)/(4841*2400) := by
  have : 4644*2400+197*A j ≤ 4606*R i := by have k := a_bound h;unfold R;omega
  rw [base,r_cast,a_cast,B,Nat.cast_sub this]
  push_cast;ring

set_option maxHeartbeats 1400000 in
theorem w_signed (i : ℕ) (h : j ≤ 160) (e : 4841*2400 ≤ B i j) :
    ht (rp i) (ap j) = (W i j:ℝ)/(4803*2400) := by
  have b : 1 ≤ base (rp i) (ap j) := by
    rw [b_cast _ h,le_div_iff₀ (by norm_num)]
    have s : (4841:ℝ)*2400 ≤ B i j := by exact_mod_cast e
    simpa using s
  rw [ht_plain (ap_le h) b,b_cast _ h,a_cast,W,Nat.cast_min,Nat.cast_mul,
    Nat.cast_sub (a_bound h),Nat.cast_sub e,←min_div_div_right (by norm_num : (0:ℝ) ≤ 4803*2400)]
  push_cast;congr 1 <;> ring

set_option maxHeartbeats 1400000 in
theorem w_cast (i : ℕ) (h : j ≤ 160) :
    ht (rp i) (ap j) = (W i j:ℝ)/(4803*2400) := by
  by_cases u : 4841*2400 ≤ B i j
  · exact w_signed _ h u
  have b : base (rp i) (ap j) ≤ 1 := by
    rw [b_cast _ h,div_le_iff₀ (by norm_num)]
    have s : (B i j:ℝ) ≤ 4841*2400 := by exact_mod_cast le_of_not_ge u
    simpa using s
  rw [ht,max_eq_left (by exact (min_le_right _ _).trans (by linarith)),W,
    Nat.sub_eq_zero_of_le (le_of_not_ge u),Nat.min_zero,Nat.cast_zero,zero_div]

set_option maxHeartbeats 1400000 in
theorem p_cast (i : ℕ) (h : j ≤ 160) :
    top (rp i) (ap j) = (P i j:ℝ)/(9682*2400) := by
  rw [top,b_cast _ h,a_cast,P]
  push_cast;ring

set_option maxHeartbeats 1400000 in
theorem q_bound (i : ℕ) (h : j ≤ 160) : 2*W i j < P i j := by
  have b := b_bound i h
  unfold P W;omega

set_option maxHeartbeats 1400000 in
theorem q_cast (i : ℕ) (h : j ≤ 160) :
    bot (rp i) (ap j) = (Q i j:ℝ)/(9682*2400) := by
  rw [bot,corner,b_cast _ h,w_cast _ h,a_cast,Q,Nat.cast_sub (q_bound _ h).le,P]
  push_cast;ring

set_option maxHeartbeats 1400000 in
theorem s_cast (j : ℕ) : 1 + ap j / 2 = (S j:ℝ) / (2*2400) := by
  rw [a_cast,S]
  push_cast;ring

end Cert
end
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainSeries
section
namespace R124.Paper.Adapt
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

set_option maxHeartbeats 1400000 in
def z (i : ℕ) := ((R i:ℝ) - 2*2400)/R i
set_option maxHeartbeats 1400000 in
def approx (i k : ℕ) := z i ^ (2*k+1) / (2*(k:ℝ)+1)
set_option maxHeartbeats 1400000 in
def coeff (i : ℕ) := (scale:ℝ) * 4 / rp i

set_option maxHeartbeats 1400000 in
theorem r_pos (i : ℕ) : 2*2400 ≤ R i := by unfold R;omega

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
theorem z_bounds {i : ℕ} (h : i ≤ 240) : 0 ≤ z i ∧ z i ≤ 1/2 := by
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
  have b := floor_lem (scale * (4*2400) * ((R i - 2*2400)^(2*k+1)))
    ((2*k+1) * (R i)^(2*k+2)) (by positivity)
  have e : coeff i * approx i k =
      (↑(scale * (4*2400) * ((R i - 2*2400)^(2*k+1))):ℝ) /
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
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainLogBound
section
namespace R124.Paper.Adapt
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
theorem tail_bound (h : i ≤ 240) :
    coeff i * (z i ^ (2*14+1) / (1-z i^2)) ≤ 51 := by
  obtain ⟨l,u⟩ := z_bounds h
  have v : 1-(1/2:ℝ)^2 ≤ 1-z i^2 := sub_le_sub_left (pow_le_pow_left₀ l u 2) _
  refine (mul_le_mul (coeff_bounds i).2
    (div_le_div₀ (by positivity) (pow_le_pow_left₀ l u (2*14+1))
      (by norm_num : (0:ℝ) < 1-(1/2:ℝ)^2) v)
      (div_nonneg (by positivity) (by linarith)) (by norm_num)).trans ?_
  norm_num

set_option maxHeartbeats 1400000 in
theorem logpart_spec (h : i ≤ 240) :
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
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainCell
section
namespace R124.Paper.Adapt
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

variable {i j : ℕ}

set_option maxHeartbeats 1400000 in
theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

set_option maxHeartbeats 1400000 in
theorem shape (p q s w : ℝ) (x : 0 < p) (y : 0 < q) (z : 0 < s) :
    w / (4803*2400) * (1 / (s / (2*2400)) - logCap (p/(9682*2400)) (q/(9682*2400))) =
    w * (12*(p*q*(p+q))-9682*s*(p*p+10*p*q+q*q)) / (4803*(6*s*(p*q*(p+q)))) := by
  unfold logCap
  rw [← add_div]
  field_simp;ring

set_option maxHeartbeats 1400000 in
theorem cell_lower (i : ℕ) (h : j ≤ 160) :
    (cell i j:ℝ) ≤ scale * estimate (rp i) (ap j) := by
  have nn := estimate_nn (r:=rp i) (ap_nonneg j) (ap_le h)
  by_cases t : 9682*S j*quad (P i j) (Q i j) ≤ 12*cube (P i j) (Q i j)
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
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainKernel
section
namespace R124.Paper.Adapt
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 10000 in
theorem verified : 292*160*scale^2 ≤ 10000*totalNat := by decide +kernel

end Cert

end
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainCertified
section
namespace R124.Paper.Adapt
open Finset Filter
open scoped Topology Classical
noncomputable section

namespace Cert

set_option maxHeartbeats 1400000 in
theorem jump_spec {i : ℕ} (h : i < 240) : (jump i:ℝ) ≤ scale * increment i := by
  have hb : i+1 ≤ 240 := h
  by_cases e : logpart i+65 ≤ logpart (i+1)
  · rw [jump,Nat.cast_sub e,Nat.cast_add,Nat.cast_ofNat,increment,mul_sub]
    exact sub_le_sub (logpart_spec hb).1 (logpart_spec h.le).2
  rw [jump,Nat.sub_eq_zero_of_le (le_of_not_ge e),Nat.cast_zero]
  exact mul_nonneg scale_pos.le
    (sub_nonneg.mpr (slope (rp_level h.le) (rp_level hb) (rp_mono (Nat.le_succ _))))

set_option maxHeartbeats 1400000 in
theorem totalNat_spec : (totalNat:ℝ) ≤ (scale:ℝ)^2 * ∑ i ∈ range 240, increment i * widthSum i := by
  rw [totalNat,add_eq,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Nat.cast_mul,sq,mul_mul_mul_comm (scale:ℝ)]
  exact mul_le_mul (jump_spec (mem_range.mp hi)) (subst_lower i) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (jump_spec (mem_range.mp hi)))

end Cert

set_option maxHeartbeats 1400000 in
theorem certified : (0.0292:ℝ) ≤ total := by
  have c : (292:ℝ)*160*(Cert.scale:ℝ)^2 ≤ 10000*(Cert.totalNat:ℝ) := by
    exact_mod_cast Cert.verified
  refine le_trans ?_ grid
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 160)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos Cert.scale_pos)
  linarith only [c,Cert.totalNat_spec]

end
end R124.Paper.Adapt
end

-- R124Port.AdjustedGainSupport
section
namespace R124.Paper.Adapt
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
        g (arg (Plan.v (y+z)) x y z) - g (arg (Plan.v x) x y z) := by
  dsimp only
  intro p
  have v := on_support d p
  refine ⟨v,?_⟩
  have t : Plan.v ((Y+a)/Z) = (1+(Y+a)/Z)/2 := by
    rw [Plan.formula,ite_eq_left (show (Y+a)/Z ≤ 49/250 from v.cap.le)]
  rw [t,to_alt _ _ _ n,to_old _ _ _ n]
  rw [inc,lt_max_iff] at p
  have m := p.resolve_left (lt_irrefl _)
  rw [inc,max_eq_right m.le]
  exact clipped h (sub_pos.mp m)

end
end R124.Paper.Adapt
end

-- R124Port.AdjustedMarkIntegral
section
namespace R124.Paper.Gauge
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
  Adapt.inc a s.2 (1/clamp s.1) / (max 1 (s.2*(s.2+a))) / (clamp s.1)^2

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
  change Continuous (fun s : (ℝ × ℝ) × ℝ => Adapt.inc s.2 s.1.2 (1/clamp s.1.1))
  unfold Adapt.inc Adapt.alt Adapt.first Adapt.old Adapt.last
  have := Adapt.continuous_fc
  fun_prop

set_option maxHeartbeats 800000 in
theorem H_apply {z : ℝ} (p : 1/25 ≤ z) (Y a : ℝ) :
    H (z,Y) a = Adapt.inc a Y (1/z) / (max 1 (Y*(Y+a))) / z^2 := by
  simp only [H,clamp,max_eq_right p]

set_option maxHeartbeats 800000 in
theorem H_int (Y a : ℝ) :
    (∫ z in (1/25:ℝ)..(1/5), H (z,Y) a) = Adapt.zcol a Y := by
  let g := fun t => Adapt.inc a Y t / (max 1 (Y*(Y+a)))
  have hg : Continuous g := by
    unfold g Adapt.inc Adapt.alt Adapt.first Adapt.old Adapt.last
    have := Adapt.continuous_fc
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
  rw [← intervalIntegral.integral_neg, Adapt.zcol, ←intervalIntegral.integral_div]
  refine Eq.trans (intervalIntegral.integral_congr ?_) v
  intro z hz
  rw [Set.uIcc_of_le (by norm_num : (1/25:ℝ) ≤ 1/5)] at hz
  change -H (z,Y) a = g z⁻¹ * (-1/z^2)
  rw [H_apply hz.1,one_div]
  unfold g
  ring

end
end R124.Paper.Gauge
end

-- R124Port.AdjustedMarkSwap
section
namespace R124.Paper.Gauge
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
theorem HJ_eq (a : ℝ) : (∫ z in (1/25:ℝ)..(1/5), HJ z a) = Adapt.inner a := by
  have t : Continuous (Function.uncurry (fun z Y => H (z,Y) a)) := H_cont.uncurry_right a
  unfold HJ Adapt.inner
  rw [swap (by norm_num : (1/25:ℝ) ≤ 1/5) (by norm_num : (1:ℝ) ≤ 3) _ t]
  simp_rw [H_int]

set_option maxHeartbeats 800000 in
theorem HY_total : (∫ z in (1/25:ℝ)..(1/5), HY z) = Adapt.total := by
  simp_rw [HY_eq]
  rw [swap (by norm_num : (1/25:ℝ) ≤ 1/5) (by norm_num : (0:ℝ) ≤ 1) _ HJ_cont]
  simp_rw [HJ_eq]
  rfl

end
end R124.Paper.Gauge
end

-- R124Port.AdjustedMarkLimit
section
namespace R124.Paper.Gauge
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
      |Zprime N d - Adapt.total| ≤ ε := by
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
end R124.Paper.Gauge
end

-- R124Port.AdjustedMarkTriple
section
namespace R124.Paper.Gauge
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 800000 in
def delta (x y z : ℝ) := Adapt.inc ((x-y)/z) (y/z) (1/z)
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
  linarith [(abs_le.mp (t d hd hn)).1,Adapt.certified]

set_option maxHeartbeats 800000 in
theorem delta_nonneg (x y z : ℝ) : 0 ≤ delta x y z := le_max_left _ _

set_option maxHeartbeats 800000 in
theorem delta_support {f : ℝ → ℝ} (t : Adapt.Covers f)
    {x y z : ℝ} (hz : z ∈ Zed) (hy : y ∈ Set.Ioc z (3*z))
    (hx : x ∈ Set.Ioc y (y+z)) (u : 0 < delta x y z) :
    Adapt.Usable x y z ∧ delta x y z ≤
    f (Adapt.arg (Plan.v (y+z)) x y z) - f (Adapt.arg (Plan.v x) x y z) := by
  have j := zp hz
  have v : Adapt.Domain ((x-y)/z) (y/z) := by
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1.le) j.le,
      (div_le_one j).mpr (by linarith [hx.2]), (one_le_div j).mpr hy.1.le,
      (div_le_iff₀ j).mpr hy.2⟩
  have w := Adapt.payable t v (one_div_pos.mpr j) u
  rw [show (y/z+(x-y)/z)/(1/z) = x by field_simp; ring,
    show y/z/(1/z) = y by field_simp,one_div_one_div] at w
  exact w

end
end R124.Paper.Gauge
end

-- R124Port.AdjustedMarkCut
section
namespace R124.Paper.Gauge
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

variable {X : Type} [PseudoMetricSpace X] {K : Set X} {a b ε : ℝ}

set_option maxHeartbeats 800000 in
def price (N : ℕ) (P : Finset ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ P, mass N p * f (loc N p)

set_option maxHeartbeats 800000 in
theorem cut_uniform (k : IsCompact K) (f : X → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f))
    (p : 0 < a) (q : a ≤ b) (l : b ≤ 1) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ x ∈ K, ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ z : ℕ,
      |price N ((band N d u v).erase z) (f x) - ∫ t in u..v, f x t| ≤ ε := by
  obtain ⟨C,hC⟩ := (k.prod (isCompact_Icc (a:=a) (b:=b))).exists_bound_of_continuousOn
    hf.continuousOn
  have h : Tendsto (fun n : ℕ => (2:ℝ)/(n:ℝ)^(Plan.scale*a) * C) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop
      ((tendsto_rpow_atTop (mul_pos Plan.scale_pos p)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).mul_const C
  have t : Frame 0 1 a a b := ⟨q.trans l,by simp,by simpa using l⟩
  have m : 0 < ε/2 := by positivity
  filter_upwards [flexible k f hf q p m,h.eventually (ge_mem_nhds m),
    eventually_gt_atTop 1] with N w r n
  intro d hd dn x hx u v au uv vb z
  have E := w d hd dn 0 1 t x hx u v au uv vb
  simp only [quad,cells,wt,node,one_mul,zero_add,div_one,sub_zero] at E
  have t₀ : |price N ((band N d u v).erase z) (f x) - price N (band N d u v) (f x)| ≤ ε/2 := by
    by_cases hz : z ∈ band N d u v
    · obtain ⟨t₁,_,t₂,t₃⟩ := (mem_band n).mp hz
      have zz := (not_le.mp (mt (loc_le n t₁ a).mpr (not_le.mpr (au.trans_lt t₂)))).le
      have F : |f x (loc N z)| ≤ C := by simpa only [Function.uncurry,Real.norm_eq_abs] using hC (x,loc N z) ⟨hx,(au.trans_lt t₂).le,t₃.trans vb⟩
      have A := mass_nn n t₁
      have Z : mass N z ≤ 2/(N:ℝ)^(Plan.scale*a) :=
        (mul_le_of_le_one_right (by unfold g;positivity) (t₃.trans (vb.trans l))).trans
          ((g_bound t₁).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) zz))
      have k' : price N ((band N d u v).erase z) (f x) + mass N z * f x (loc N z) =
          price N (band N d u v) (f x) := sum_erase_add _ _ hz
      rw [show price N ((band N d u v).erase z) (f x) - price N (band N d u v) (f x)
          = -(mass N z * f x (loc N z)) by linarith only [k'],abs_neg,abs_mul,abs_of_nonneg A]
      exact (mul_le_mul Z F (abs_nonneg _) (by positivity)).trans r
    rw [erase_eq_of_notMem hz,sub_self,abs_zero]
    exact m.le
  exact (abs_sub_le _ _ _).trans ((add_le_add t₀ E).trans (by linarith))

set_option maxHeartbeats 800000 in
theorem band_upper (n : ℕ) {d : ℕ} (hn : 1 < n) {u v : ℝ} (l : 0 < u) (h : v ≤ 1) :
    ∑ p ∈ band n d u v, g p ≤ 4/u := by
  rw [le_div_iff₀ l,sum_mul]
  refine le_trans ?_ (raw_mass (u:=u) hn h)
  have s : band n d u v ⊆ unc n u v := filter_subset _ _
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg s
    (fun p hp _ => mass_nn hn ((mem_unc hn).mp hp).1))
  exact fun p hp => mul_le_mul_of_nonneg_left ((mem_band hn).mp hp).2.2.1.le (by unfold g;positivity)

end
end R124.Paper.Gauge
end

-- R124Port.AdjustedMarkLaw
section
namespace R124.Paper.Gauge
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

variable {X : Type} [PseudoMetricSpace X] {K : Set X} {a b ε : ℝ}

set_option maxHeartbeats 800000 in
def bill (N : ℕ) (P : Finset ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ P, g p * f (loc N p)

set_option maxHeartbeats 800000 in
theorem weighted_cut (k : IsCompact K) (f : X → ℝ → ℝ)
    (hf : Continuous (Function.uncurry fun x t => f x (max a t)))
    (p : 0 < a) (q : a ≤ b) (l : b ≤ 1) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ x ∈ K, ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ z : ℕ,
      |bill N ((band N d u v).erase z) (f x) - ∫ t in u..v, f x t / t| ≤ ε := by
  let h (x : X) (t : ℝ) := f x (max a t) / max a t
  have he : Continuous (Function.uncurry h) :=
    hf.div (show Continuous (fun s : X × ℝ => max a s.2) by fun_prop)
      (fun _ => (p.trans_le (le_max_left _ _)).ne')
  filter_upwards [cut_uniform k h he p q l e,eventually_gt_atTop 1] with N w n
  intro d hd dn x hx u v au uv vb z
  have r := w d hd dn x hx u v au uv vb z
  have s : price N ((band N d u v).erase z) (h x) = bill N ((band N d u v).erase z) (f x) := by
    apply sum_congr rfl
    intro t ht
    have tx := au.trans ((mem_band n).mp (mem_of_mem_erase ht)).2.2.1.le
    have ts := p.trans_le tx
    simp only [mass,h,max_eq_right tx]
    field_simp
  have j : (∫ t in u..v, h x t) = ∫ t in u..v, f x t / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le uv] at ht
    simp only [h,max_eq_right (au.trans ht.1)]
  rwa [s,j] at r

set_option maxHeartbeats 800000 in
theorem weighted_uniform (k : IsCompact K) (f : X → ℝ → ℝ)
    (hf : Continuous (Function.uncurry fun x t => f x (max a t)))
    (p : 0 < a) (q : a ≤ b) (l : b ≤ 1) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ x ∈ K, ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |bill N (band N d u v) (f x) - ∫ t in u..v, f x t / t| ≤ ε := by
  filter_upwards [weighted_cut k f hf p q l e,eventually_gt_atTop 1] with N w n
  intro d hd dn x hx u v au uv vb
  have t : 0 ∉ band N d u v := fun r => Nat.not_prime_zero ((mem_band n).mp r).1
  simpa only [erase_eq_of_notMem t] using w d hd dn x hx u v au uv vb 0

set_option maxHeartbeats 800000 in
theorem square_sum (p : 0 < a) (q : a ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N → ∀ v, a ≤ v → v ≤ 1 → ∀ z : ℕ,
      (∑ t ∈ (band N d a v).erase z, g t * (loc N t)^2) ≤ (v^2-a^2)/2+a^2/4 := by
  have p₁ : 0 < a^2/4 := by positivity
  have k := isCompact_singleton (x:=(0:ℝ))
  have h : Continuous (Function.uncurry (fun (_ : ℝ) (t : ℝ) => t)) := continuous_snd
  filter_upwards [cut_uniform k _ h p q le_rfl p₁] with N w
  intro d hd dn v av vb z
  have u := (abs_le.mp (w d hd dn 0 rfl a v le_rfl av vb z)).2
  simp only [price,mass,mul_assoc,←sq,integral_id] at u
  linarith

end
end R124.Paper.Gauge
end

-- R124Port.AdjustedTreeLevel
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

variable {a b R : ℝ}

set_option maxHeartbeats 1000000 in
def active (k : Bool) (R y : ℝ) : Prop := if k then y ≤ R else 2*y < R

set_option maxHeartbeats 1000000 in
theorem clipped_hi (p : 0 < a) (l : a ≤ R) (u : R ≤ 2*a) :
    coefficient true R a = 2*κ/R := by
  have z := p.trans_le l
  rw [coefficient,cost_eq true ((one_le_div p).mpr l),upper_start
    (by rw [div_le_iff₀ p];linarith : R/a ≤ 3)]
  field_simp

set_option maxHeartbeats 1000000 in
theorem clipped_lo (p : 0 < a) (l : R ≤ 2*a) : coefficient false R a = 0 := by
  rw [coefficient,show cost false (R/a)=0 from lower_seed ((div_le_iff₀ p).mpr l)]
  simp

set_option maxHeartbeats 1000000 in
theorem zero_child (p : 0 < a) (l : a ≤ b) (u : R ≤ 2*a) :
    (∫ t in a..b, child true R t) = 0 := by
  rw [←intervalIntegral.integral_zero (a:=a) (b:=b) (μ:=MeasureTheory.volume) (E:=ℝ)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le l] at ht
  simp only [child,Bool.not_true,clipped_lo (p.trans_le ht.1)
    (by linarith [ht.1] : R-t ≤ 2*t),zero_div]

set_option maxHeartbeats 1000000 in
theorem int_child (p : 0 < a) (l : a ≤ b) (k : Bool) (R : ℝ) :
    IntervalIntegrable (child k R) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  have t : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le l] at hx
    exact (p.trans_le hx.1).ne'
  have c : ContinuousOn (fun x => (R-x)/x) (Set.uIcc a b) :=
    (continuousOn_const.sub continuousOn_id).div continuousOn_id t
  exact ((continuousOn_const.mul ((cost_cont (!k)).comp_continuousOn c)).div
    continuousOn_id t).div continuousOn_id t

set_option maxHeartbeats 1000000 in
theorem recursive_int (p : 0 < a) (l : a ≤ b) {k : Bool} (h : active k R b) :
    (∫ t in a..b, child k R t) = coefficient k R a - coefficient k R b := by
  cases k
  · exact change_level false p l (show 2*b < R from h).le
  change b ≤ R at h
  rcases le_total (2*b) R with u|u
  · exact change_level true p l u
  rcases le_total R (2*a) with v|v
  · rw [clipped_hi p (l.trans h) v,clipped_hi (p.trans_le l) h u,zero_child p l v];ring
  have e : a ≤ R/2 := by linarith
  have z : R/2 ≤ b := by linarith
  have w := p.trans_le e
  rw [←intervalIntegral.integral_add_adjacent_intervals (int_child p e true R) (int_child w z true R),
    zero_child w z (by linarith : R ≤ 2*(R/2)),change_level true p e (by linarith : 2*(R/2) ≤ R),
    clipped_hi w (z.trans h) (by linarith : R ≤ 2*(R/2)),clipped_hi (p.trans_le l) h u,add_zero]

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedTreeMesh
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1000000 in
def regress (k : Bool) (R t : ℝ) := coefficient (!k) (R-t) t
set_option maxHeartbeats 1000000 in
def loss (ξ e y : ℝ) := 4*e*y^2/ξ^2

variable {N d : ℕ} {ξ e y R : ℝ}

set_option maxHeartbeats 1000000 in
def AccurateBranch (N d : ℕ) (ξ e : ℝ) (k : Bool) :=
  ∀ y R, ξ ≤ y → y ≤ 1 → R ≤ 1 → active k R y → ∀ z : ℕ,
    |bill N ((band N d ξ y).erase z) (regress k R) -
        (coefficient k R ξ - coefficient k R y)| ≤ e

set_option maxHeartbeats 1000000 in
structure Mesh (N d : ℕ) (ξ e : ℝ) : Prop where
  big : 1 < N
  start : 0 < ξ
  eps : 0 < e
  square : ∀ y, ξ ≤ y → y ≤ 1 → ∀ z : ℕ, (∑ t ∈ (band N d ξ y).erase z,
    g t * (loc N t)^2) ≤ (y^2-ξ^2)/2+ξ^2/4
  ok : ∀ k, AccurateBranch N d ξ e k

set_option maxHeartbeats 1000000 in
theorem branch_limit (k : Bool) (p : 0 < ξ) (l : ξ ≤ 1) (c : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N → AccurateBranch N d ξ e k := by
  have f : Continuous (Function.uncurry fun R t => regress k R (max ξ t)) := by
    have v : Continuous (fun w : ℝ × ℝ => max ξ w.2) := by fun_prop
    have z (w : ℝ × ℝ) : max ξ w.2 ≠ 0 := (p.trans_le (le_max_left _ _)).ne'
    exact (continuous_const.mul ((cost_cont (!k)).comp ((continuous_fst.sub v).div v z))).div v z
  filter_upwards [weighted_cut (isCompact_Icc (a:=0) (b:=1)) (regress k) f p l le_rfl c]
    with N w
  intro d hd hn y R sy h t v z
  have u : 0 ≤ R := by
    unfold active at v
    split at v <;> linarith
  rw [←recursive_int p sy v]
  exact w d hd hn R ⟨u,t⟩ _ _ le_rfl sy h z

set_option maxHeartbeats 1000000 in
theorem mesh_limit (p : 0 < ξ) (l : ξ ≤ 1) (c : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N → Mesh N d ξ e := by
  filter_upwards [branch_limit false p l c,branch_limit true p l c,
    square_sum p l, eventually_gt_atTop 1] with N f t s n
  intro d hd hn
  refine ⟨n,p,c,s d hd hn,?_⟩
  rintro (_|_)
  · exact f d hd hn
  exact t d hd hn

set_option maxHeartbeats 1000000 in
theorem Mesh.pay (m : Mesh N d ξ e) (a : ξ ≤ y) (h : y ≤ 1) (z : ℕ) :
    bill N ((band N d ξ y).erase z) (loss ξ e) + 2*e ≤ loss ξ e y := by
  have ep := m.eps
  have zp := m.start
  have w := m.square y a h z
  unfold bill loss
  have w' (i : ℕ) : g i * (4*e*(loc N i)^2/ξ^2) = (4*e)*(g i*(loc N i)^2)/ξ^2 := by ring
  simp_rw [w']
  rw [←sum_div,←mul_sum]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left w ep.le, mul_le_mul_of_nonneg_left ((sq_le_sq₀ zp.le (zp.trans_le a).le).mpr a) ep.le]

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedTreeSample
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer

set_option maxHeartbeats 1000000 in
def stop (N : ℕ) (y : ℝ) := ⌊(N:ℝ)^(Plan.scale*y)⌋₊+1
set_option maxHeartbeats 1000000 in
def mult (A : Finset ℕ) := ∏ p ∈ A, g p

set_option maxHeartbeats 1000000 in
theorem mult_pos {A : Finset ℕ} (s : Euler.sound A) : 0 < mult A := by
  rw [mult,prod_g s]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr s.pos))
set_option maxHeartbeats 1000000 in
theorem g_nn (t : ℕ) : 0 ≤ g t := by unfold g;positivity

set_option maxHeartbeats 1000000 in
theorem log_inc {N p q : ℕ} (h : 1 < N) (a : p.Prime) (b : q.Prime) :
    loc N p < loc N q ↔ p < q := by
  have l := Real.log_pos (by exact_mod_cast h : 1 < (N:ℝ))
  rw [loc,loc,div_lt_div_iff_of_pos_right (mul_pos Plan.scale_pos l),Real.log_lt_log_iff
    (Nat.cast_pos.mpr a.pos) (Nat.cast_pos.mpr b.pos)]
  norm_cast

set_option maxHeartbeats 1000000 in
theorem loc_pow {N p : ℕ} (h : 1 < N) (a : p.Prime) :
    (N:ℝ) ^ (Plan.scale*loc N p) = p := by
  have t : 1 < (N:ℝ) := by exact_mod_cast h
  rw [loc_eq,mul_div_cancel₀ _ Plan.scale_pos.ne']
  exact Real.rpow_logb (zero_lt_one.trans t) t.ne' (Nat.cast_pos.mpr a.pos)

set_option maxHeartbeats 1000000 in
theorem less_stop {N p : ℕ} (h : 1 < N) (a : p.Prime) (y : ℝ) :
    p < stop N y ↔ loc N p ≤ y := by
  rw [stop,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),loc_le h a]

set_option maxHeartbeats 1000000 in
structure Sample where
  N : ℕ
  d : ℕ
  ξ : ℝ
  e : ℝ
  K : ℝ
  I : Type
  rows : Finset I
  w : I → ℝ
  hit : I → Finset ℕ
  sample : Mesh N d ξ e
  k : 0 ≤ K
  weights : ∀ i ∈ rows, 0 ≤ w i
  labels : ∀ i ∈ rows, hit i ⊆ band N d ξ Adapt.mu

namespace Sample
variable (T : Sample)
set_option maxHeartbeats 1000000 in
def P := band T.N T.d T.ξ Adapt.mu
set_option maxHeartbeats 1000000 in
def bare (A : Finset ℕ) := Marked.base T.rows T.w T.hit A
set_option maxHeartbeats 1000000 in
def C (A : Finset ℕ) (z : ℕ) := Marked.count T.rows T.w T.hit A z
set_option maxHeartbeats 1000000 in
def topCount (y : ℝ) := T.C ∅ (stop T.N y)

set_option maxHeartbeats 1000000 in
theorem nn (A : Finset ℕ) (z : ℕ) : 0 ≤ T.C A z := by
  unfold C Marked.count
  apply sum_nonneg
  intro i hi
  have := T.weights _ hi
  unfold Marked.alive
  split_ifs <;> positivity

set_option maxHeartbeats 1000000 in
theorem desc (A : Finset ℕ) (z : ℕ) :
    T.C A z = T.bare A - ∑ p ∈ before T.P z, T.C (insert p A) p :=
  buchstab _ _ _ _ T.labels _ _

set_option maxHeartbeats 1000000 in
theorem eligible {p : ℕ} :
    p ∈ T.P ↔ p.Prime ∧ ¬p ∣ Local.W*T.d ∧ T.ξ < loc T.N p ∧ loc T.N p ≤ Adapt.mu :=
  mem_band T.sample.big

set_option maxHeartbeats 1000000 in
theorem sound : Euler.sound T.P := fun _ h => (T.eligible.mp h).1

set_option maxHeartbeats 1000000 in
theorem root_band {y : ℝ} (m : y ≤ Adapt.mu) :
    before T.P (stop T.N y) = band T.N T.d T.ξ y := by
  ext p
  rw [before,mem_filter,T.eligible,mem_band T.sample.big]
  by_cases a : p.Prime
  · rw [less_stop T.sample.big a]
    exact ⟨fun ⟨⟨h,r,s,_⟩,v⟩ => ⟨h,r,s,v⟩,fun ⟨h,r,s,v⟩ => ⟨⟨h,r,s,v.trans m⟩,v⟩⟩
  simp [a]

set_option maxHeartbeats 1000000 in
theorem before_prime {p : ℕ} (t : p ∈ T.P) :
    before T.P p = (band T.N T.d T.ξ (loc T.N p)).erase p := by
  have u := T.eligible.mp t
  ext q
  rw [before,mem_filter,T.eligible,mem_erase,mem_band T.sample.big]
  by_cases a : q.Prime
  · rw [← log_inc T.sample.big a u.1]
    constructor
    · rintro ⟨⟨m,b,h,_⟩,l⟩
      exact ⟨fun e => (show loc T.N q ≠ loc T.N p from l.ne) (by rw [e]),m,b,h,l.le⟩
    rintro ⟨z,m,b,h,l⟩
    have r : q < p := lt_of_le_of_ne (le_of_not_gt (fun k =>
      (not_lt.mpr l) ((log_inc T.sample.big u.1 a).mpr k))) z
    exact ⟨⟨m,b,h,l.trans u.2.2.2⟩,(log_inc T.sample.big a u.1).mpr r⟩
  simp [a]

set_option maxHeartbeats 1000000 in
structure Node (A : Finset ℕ) (z : ℕ) (y : ℝ) : Prop where
  sub : A ⊆ T.P
  ord : ∀ p ∈ A, z ≤ p
  low : T.ξ ≤ y
  high : y ≤ Adapt.mu
  avail : before T.P z = (band T.N T.d T.ξ y).erase z

variable {T} {A : Finset ℕ} {z p : ℕ} {y : ℝ}

set_option maxHeartbeats 1000000 in
theorem Node.next (n : T.Node A z y) (t : p ∈ before T.P z) :
    T.Node (insert p A) p (loc T.N p) := by
  obtain ⟨s,h⟩ := mem_filter.mp t
  obtain ⟨_,_,l,b⟩ := T.eligible.mp s
  refine ⟨insert_subset s n.sub,?_,l.le,b,T.before_prime s⟩
  intro q hq
  rcases mem_insert.mp hq with k|k
  · exact k.ge
  exact le_trans h.le (n.ord q k)

set_option maxHeartbeats 1000000 in
theorem Node.less (n : T.Node A z y) (t : p ∈ before T.P z) : loc T.N p ≤ y := by
  rw [n.avail] at t
  exact ((mem_band T.sample.big).mp (mem_of_mem_erase t)).2.2.2

set_option maxHeartbeats 1000000 in
theorem Node.fresh (n : T.Node A z y) (t : p ∈ before T.P z) : p ∉ A :=
  fun e => not_lt.mpr (n.ord p e) (mem_filter.mp t).2

set_option maxHeartbeats 1000000 in
theorem root (l : T.ξ ≤ y) (h : y ≤ Adapt.mu) :
    T.Node ∅ (stop T.N y) y := by
  refine ⟨empty_subset _,by simp,l,h,?_⟩
  have r : stop T.N y ∉ before T.P (stop T.N y) := fun e => lt_irrefl _ (mem_filter.mp e).2
  rw [←T.root_band h,erase_eq_of_notMem r]

end Sample

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedTreeCharge
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

open Marked
namespace Sample

variable (T : Sample)

set_option maxHeartbeats 1000000 in
def main (A : Finset ℕ) := T.K * mult A
set_option maxHeartbeats 1000000 in
def plus (A : Finset ℕ) := (T.K+1) * mult A
set_option maxHeartbeats 1000000 in
def diff (A : Finset ℕ) := T.bare A - T.main A * (constant/T.ξ)
set_option maxHeartbeats 1000000 in
def charge (k : Bool) (A : Finset ℕ) := sign k * T.diff A - T.plus A * T.e
set_option maxHeartbeats 1000000 in
def fee (A : Finset ℕ) (y : ℝ) := T.plus A * loss T.ξ T.e y
set_option maxHeartbeats 1000000 in
def residual (k : Bool) (A : Finset ℕ) (z : ℕ) (y R : ℝ) :=
  sign k * (T.C A z - T.main A * coefficient k R y)

variable {T} {A : Finset ℕ} {z p : ℕ} {y R : ℝ}

set_option maxHeartbeats 1000000 in
theorem main_nn (T : Sample) (A : Finset ℕ) : 0 ≤ T.main A :=
  mul_nonneg T.k (prod_nonneg (fun i _ => g_nn i))

set_option maxHeartbeats 1000000 in
theorem plus_nn (T : Sample) (A : Finset ℕ) : 0 ≤ T.plus A :=
  mul_nonneg (add_nonneg T.k zero_le_one) (prod_nonneg (fun i _ => g_nn i))

set_option maxHeartbeats 1000000 in
theorem main_le (T : Sample) (A : Finset ℕ) : T.main A ≤ T.plus A :=
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (prod_nonneg (fun i _ => g_nn i))

set_option maxHeartbeats 1000000 in
theorem mult_new (u : p ∉ A) : mult (insert p A) = mult A * g p := by
  rw [mult,prod_insert u,mul_comm,mult]

set_option maxHeartbeats 1000000 in
theorem main_new (T : Sample) (u : p ∉ A) :
    T.main (insert p A) = T.main A * g p := by rw [main,main,mult_new u,mul_assoc]
set_option maxHeartbeats 1000000 in
theorem plus_new (T : Sample) (u : p ∉ A) :
    T.plus (insert p A) = T.plus A * g p := by rw [plus,plus,mult_new u,mul_assoc]

set_option maxHeartbeats 1000000 in
theorem margin (T : Sample) (k : Bool) (R : ℝ) :
    sign k * (constant / T.ξ - coefficient k R T.ξ) ≤ 0 := by
  have s := T.sample.start
  rw [coefficient,← sub_div,←mul_div_assoc]
  apply div_nonpos_of_nonpos_of_nonneg _ s.le
  cases k
  · simpa [sign,constant] using bottom_at (R/T.ξ)
  simpa [sign,constant] using top_at (R/T.ξ)

set_option maxHeartbeats 1000000 in
theorem inactive (n : T.Node A z y) (s : R ≤ 2*y) :
    T.residual false A z y R ≤ T.fee A y := by
  rw [residual,clipped_lo (T.sample.start.trans_le n.low) s,show sign false = -1 by rfl,
    mul_zero,sub_zero,neg_one_mul,fee]
  have := T.sample.eps
  exact (neg_nonpos.mpr (T.nn A z)).trans (mul_nonneg (T.plus_nn A) (by unfold loss; positivity))

set_option maxHeartbeats 1000000 in
theorem Node.one (n : T.Node A z y) : y ≤ 1 := n.high.trans (by norm_num [Adapt.mu])

set_option maxHeartbeats 1000000 in
theorem fees (n : T.Node A z y) :
    (∑ p ∈ before T.P z, T.fee (insert p A) (loc T.N p)) + T.plus A*(2*T.e) ≤ T.fee A y := by
  have r := T.sample.pay n.low n.one z
  rw [←n.avail] at r
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left r (T.plus_nn A))
  rw [mul_add,bill,mul_sum]
  refine congrArg (· + T.plus A * (2*T.e)) (sum_congr rfl fun p hp => ?_)
  rw [fee,T.plus_new (n.fresh hp),mul_assoc]

set_option maxHeartbeats 1000000 in
theorem conserve (n : T.Node A z y) (k : Bool) (R : ℝ) :
    T.residual k A z y R =
      sign k * T.diff A +
      (∑ p ∈ before T.P z, T.residual (!k) (insert p A) p (loc T.N p) (R-loc T.N p)) +
      T.main A*(sign k * (constant/T.ξ - coefficient k R y
        - bill T.N (before T.P z) (regress k R))) := by
  have b : sign (!k) = - sign k := by cases k <;> norm_num [sign]
  have w : (∑ p ∈ before T.P z, T.residual (!k) (insert p A) p (loc T.N p) (R-loc T.N p)) =
      -(sign k)*((∑ p ∈ before T.P z, T.C (insert p A) p)-T.main A*bill T.N (before T.P z) (regress k R)) := by
    rw [bill,mul_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [residual,b,T.main_new (n.fresh hp),regress,mul_assoc]
  rw [w,residual,T.desc A z,diff]
  ring

end Sample

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedTreeDebt
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

open Marked
namespace Sample

variable {T : Sample} {A : Finset ℕ} {z : ℕ} {y R : ℝ} {k : Bool}

set_option maxHeartbeats 1000000 in
theorem amortize (n : T.Node A z y) (a : active k R y) (u : R ≤ 1) (b : ℕ → ℝ)
    (sons : ∀ p ∈ before T.P z, T.residual (!k) (insert p A) p (loc T.N p) (R-loc T.N p) ≤
      T.fee (insert p A) (loc T.N p) + b p) :
    T.residual k A z y R ≤ T.fee A y + (T.charge k A + ∑ p ∈ before T.P z, b p) := by
  have w := T.sample.ok k _ _ n.low n.one u a z
  rw [←n.avail, abs_le] at w
  have t : sign k * (constant/T.ξ - coefficient k R y
        - bill T.N (before T.P z) (regress k R)) ≤ T.e := by
    have h := T.margin k R
    cases k <;> norm_num [sign] at h ⊢ <;> linarith only [h,w.1,w.2]
  have z₁ := (mul_le_mul_of_nonneg_left t (T.main_nn A)).trans
    (mul_le_mul_of_nonneg_right (T.main_le A) T.sample.eps.le)
  have f := sum_le_sum sons
  rw [sum_add_distrib] at f
  rw [conserve n,charge]
  linarith only [f,z₁,fees n]

variable (T) in
set_option maxHeartbeats 1000000 in
def layer : ℕ → Bool → Finset ℕ → ℕ → ℝ → ℝ → ℝ
  | 0,k,A,_,y,R => if active k R y then T.charge k A else 0
  | i+1,k,A,z,y,R => if active k R y then
      ∑ p ∈ before T.P z, layer i (!k) (insert p A) p (loc T.N p) (R-loc T.N p)
    else 0

set_option maxHeartbeats 1000000 in
def debt (T : Sample) (m : ℕ) (k : Bool) (A : Finset ℕ) (z : ℕ) (y R : ℝ) :=
  ∑ i ∈ range m, T.layer i k A z y R

set_option maxHeartbeats 1000000 in
theorem inactive_zero (w : ¬active k R y) (m : ℕ) : T.debt m k A z y R = 0 := by
  apply sum_eq_zero
  intro i _
  cases i <;> rw [layer,ite_eq_right w]

set_option maxHeartbeats 1000000 in
theorem splitting (w : active k R y) (m : ℕ) :
    T.debt (m+1) k A z y R = T.charge k A +
      ∑ p ∈ before T.P z, T.debt m (!k) (insert p A) p (loc T.N p) (R-loc T.N p) := by
  rw [debt,sum_range_succ',add_comm]
  simp only [layer,ite_eq_left w,debt]
  rw [sum_comm (s:=range m)]

set_option maxHeartbeats 1000000 in
theorem continue_branch (a : active k R y) {t : ℝ} (l : t ≤ y) :
    (!k) = true → t ≤ R-t := by
  cases k
  · intro _
    have u : 2*y < R := a
    linarith
  simp

set_option maxHeartbeats 1000000 in
theorem recurse (n : T.Node A z y) (h : k = true → y ≤ R) (u : R ≤ 1)
    (m : ℕ) (t : R ≤ m*T.ξ) :
    T.residual k A z y R ≤ T.fee A y + T.debt m k A z y R := by
  induction m generalizing k A z y R with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at t
    have q := T.sample.start.trans_le n.low
    rw [debt,range_zero,sum_empty,add_zero]
    cases k
    · exact inactive n (by linarith)
    exact False.elim (not_lt.mpr (h rfl) (t.trans_lt q))
  | succ m ih =>
    by_cases w : active k R y
    · rw [splitting w]
      apply amortize n w u
      intro p hp
      have f := n.next hp
      exact ih f (continue_branch w (n.less hp))
        (by linarith [T.sample.start,f.low]) (by push_cast at t;linarith [f.low])
    rw [inactive_zero w,add_zero]
    cases k
    · exact inactive n (le_of_not_gt w)
    exact False.elim (w (h rfl))

end Sample

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedTreeLow
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

open Marked
namespace Sample

set_option maxHeartbeats 1000000 in
def Low (T : Sample) (u : ℝ) := ∀ A ⊆ T.P, (Euler.pack A : ℝ) ≤ (T.N:ℝ)^(Plan.scale*u) →
  |T.diff A| ≤ T.plus A * T.e

variable {T : Sample} {A : Finset ℕ} {z p : ℕ} {y u R : ℝ} {k : Bool}

set_option maxHeartbeats 1000000 in
theorem Low.layer_nonpos (h : T.Low u) (n : T.Node A z y)
    (m : (Euler.pack A:ℝ) * (T.N:ℝ)^(Plan.scale*R) ≤ (T.N:ℝ)^(Plan.scale*u)) (i : ℕ) :
    T.layer i k A z y R ≤ 0 := by
  induction i generalizing A z y R k with
  | zero =>
    rw [layer]
    split
    next w =>
      have a := T.sample.start.trans_le n.low
      have l : 0 ≤ R := by
        unfold active at w
        split at w <;> linarith
      have b : (1:ℝ) ≤ T.N := by exact_mod_cast T.sample.big.le
      have v := h A n.sub ((le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow b (mul_nonneg Plan.scale_pos.le l))).trans m)
      rw [charge,sub_nonpos]
      cases k <;> norm_num [sign] <;> linarith only [(abs_le.mp v).1,(abs_le.mp v).2]
    exact le_rfl
  | succ i ih =>
    rw [layer]
    split
    next =>
      apply sum_nonpos
      intro p hp
      refine ih (n.next hp) ?_
      rw [Euler.pack_insert (n.fresh hp),Nat.cast_mul,mul_comm (p:ℝ),mul_assoc,
        ←loc_pow T.sample.big (T.sound p (mem_filter.mp hp).1)]
      have t : 0 < (T.N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt T.sample.big)
      rw [←Real.rpow_add t,←mul_add,add_sub_cancel]
      exact m
    exact le_rfl

set_option maxHeartbeats 1000000 in
def depth (ξ : ℝ) := ⌈1/ξ⌉₊
set_option maxHeartbeats 1000000 in
theorem depth_ge (T : Sample) : 1 ≤ (depth T.ξ:ℝ) * T.ξ :=
  (div_le_iff₀ T.sample.start).mp (Nat.le_ceil _)

set_option maxHeartbeats 1000000 in
theorem Low.bound (h : T.Low u) (n : T.Node A z y)
    (m : (Euler.pack A:ℝ) * (T.N:ℝ)^(Plan.scale*R) ≤ (T.N:ℝ)^(Plan.scale*u))
    (c : k = true → y ≤ R) (l : R ≤ 1) :
    T.residual k A z y R ≤ T.fee A y :=
  (recurse n c l (depth T.ξ) (l.trans T.depth_ge)).trans
    (add_le_of_nonpos_right (sum_nonpos fun i _ => h.layer_nonpos n m i))

set_option maxHeartbeats 1000000 in
theorem Low.top (h : T.Low u) (a : T.ξ ≤ y)
    (b : y ≤ Adapt.mu) (c : y ≤ u) (v : u ≤ 1) :
    T.topCount y ≤ T.K * coefficient true u y + (T.K+1)*loss T.ξ T.e y := by
  have z := h.bound (k:=true) (root a b) (R:=u)
    (by simp [Euler.pack]) (fun _ => c) v
  simp only [residual,sign,ite_true,one_mul,main,mult,prod_empty,mul_one,fee,plus] at z
  rw [topCount]
  linarith only [z]

end Sample

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedTreeActual
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

set_option maxHeartbeats 1000000 in
def baseSet (N : ℕ) (ij : Pair) (x : ℝ) := Sift.initial N ij (Plan.scale*x)

set_option maxHeartbeats 1000000 in
structure Row (N : ℕ) where
  ij : Pair
  b : ℕ
  big : 2 ≤ N
  key : ij ∈ off (cutoff N)
  side : (2:ℕ)^ij.2 ≤ 2^ij.1
  wheel : b ∈ range W
  x : b.Coprime W
  y : (b+Euler.shift ij).Coprime W

namespace Row
variable {N : ℕ} (a : Row N) {ξ e : ℝ}

set_option maxHeartbeats 1000000 in
def d := Euler.shift a.ij
set_option maxHeartbeats 1000000 in
def K := Euler.classMain N a.ij a.b / Plan.scale

set_option maxHeartbeats 1000000 in
theorem pd : 0 < a.d := (Euler.positive_shift a.big a.key a.side).1
set_option maxHeartbeats 1000000 in
theorem dn : a.d ≤ N := (Euler.positive_shift a.big a.key a.side).2
set_option maxHeartbeats 1000000 in
theorem kn : 0 ≤ a.K := div_nonneg (center_nn a.pd) Plan.scale_pos.le

set_option maxHeartbeats 1000000 in
def actual (h : Mesh N a.d ξ e) : Sample where
  N := N
  d := a.d
  ξ := ξ
  e := e
  K := a.K
  I := Pair
  rows := candidates N a.ij a.b
  w := startWeight N (baseSet N a.ij ξ)
  hit := marks (band N a.d ξ Adapt.mu)
  sample := h
  k := a.kn
  weights := by intro i _;unfold startWeight; split <;> positivity
  labels := by intro i _; exact filter_subset _ _

set_option maxHeartbeats 1000000 in
theorem bare_eq (h : Mesh N a.d ξ e) {A : Finset ℕ} (s : A ⊆ (a.actual h).P) :
    (a.actual h).bare A = sifted N a.ij a.b (baseSet N a.ij ξ) (Euler.pack A) := by
  have z := (a.actual h).sound.sub s
  unfold Sample.bare base sifted
  refine sum_congr rfl fun i _ => ?_
  exact if_congr (marks_iff z s i) rfl rfl

set_option maxHeartbeats 1000000 in
theorem proper_mark (h : Mesh N a.d ξ e) {A : Finset ℕ} (s : A ⊆ (a.actual h).P) :
    proper a.ij (Euler.pack A) ∧
    (Euler.pack A).Coprime (Euler.pack (baseSet N a.ij ξ)) := by
  have n := h.big
  have q (p : ℕ) (hp : p ∈ A) : p.Prime ∧ ¬p ∣ W*a.d ∧ ξ < loc N p :=
    ⟨((mem_band n).mp (s hp)).1, ((mem_band n).mp (s hp)).2.1,
      ((mem_band n).mp (s hp)).2.2.1⟩
  have t (p : ℕ) (hp : p ∈ A) := (q p hp).1.coprime_iff_not_dvd.mpr (q p hp).2.1
  refine ⟨⟨Nat.Coprime.prod_right (fun p hp => (t p hp).of_dvd_right
    (dvd_mul_right W a.d) |>.symm),
    Nat.Coprime.prod_right (fun p hp => (t p hp).of_dvd_right (dvd_mul_left a.d W) |>.symm)⟩,
    Nat.Coprime.symm (Nat.Coprime.prod_right (fun p hp => Nat.Coprime.symm ?_))⟩
  apply Nat.Coprime.prod_right
  intro u hu
  have v := (eligible_iff n u a.d ξ).mp hu
  have b := q p hp
  refine b.1.coprime_iff_not_dvd.mpr fun j => ?_
  have z := (Nat.prime_dvd_prime_iff_eq b.1 v.1).mp j
  exact (not_le.mpr b.2.2) (z.symm ▸ v.2.2)

set_option maxHeartbeats 1000000 in
theorem top_eq (h : Mesh N a.d ξ e) {y : ℝ} (l : ξ ≤ y) (t : y ≤ Adapt.mu) :
    (a.actual h).topCount y = sifted N a.ij a.b (baseSet N a.ij y) 1 := by
  let P := band N a.d ξ Adapt.mu
  have equiv (i : Pair) :
      (∀ p ∈ baseSet N a.ij y, ¬p ∣ i.2) ↔
      (∀ p ∈ baseSet N a.ij ξ, ¬p ∣ i.2) ∧ ∀ p ∈ marks P i, stop N y ≤ p := by
    have r : before P (stop N y) = band N a.d ξ y := (a.actual h).root_band t
    constructor
    · intro z
      refine ⟨fun p hp => z p ?_,?_⟩
      · obtain ⟨u,v,w⟩ := (eligible_iff h.big p a.d ξ).mp hp
        exact (eligible_iff h.big p a.d y).mpr ⟨u,v,w.trans l⟩
      intro p hp
      rcases mem_filter.mp hp with ⟨g,dv⟩
      by_contra! k
      have w : p ∈ band N a.d ξ y := r ▸ (mem_filter.mpr ⟨g,k⟩ : p ∈ before P (stop N y))
      obtain ⟨u,v,_,m⟩ := (mem_band h.big).mp w
      exact z p ((eligible_iff h.big p a.d y).mpr ⟨u,v,m⟩) dv
    rintro ⟨z₁,z₂⟩ p hp dv
    obtain ⟨u,v,w⟩ := (eligible_iff h.big p a.d y).mp hp
    rcases le_or_gt (loc N p) ξ with g|g
    · exact z₁ p ((eligible_iff h.big p a.d ξ).mpr ⟨u,v,g⟩) dv
    have g' : p ∈ P := (mem_band h.big).mpr ⟨u,v,g,w.trans t⟩
    exact (not_lt.mpr (z₂ p (mem_filter.mpr ⟨g',dv⟩))) ((less_stop h.big u y).mpr w)
  change Marked.count (candidates N a.ij a.b) (startWeight N (baseSet N a.ij ξ))
    (marks P) ∅ (stop N y) = _
  unfold Marked.count sifted
  refine sum_congr rfl fun i _ => ?_
  simp only [empty_subset,one_dvd,ite_true,startWeight,alive,equiv i]
  split_ifs <;> simp_all

end Row

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedTreeWidth
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

set_option maxHeartbeats 1000000 in
abbrev Ready := Tree.Ready
export Tree (choose_width choose_reduction)

set_option maxHeartbeats 1000000 in
theorem Row.lower {N : ℕ} (a : Row N) : Euler.classMain N a.ij a.b ≤ a.K := by
  rw [Row.K,le_div_iff₀ Plan.scale_pos]
  exact mul_le_of_le_one_right (center_nn a.pd) Plan.scale_le_one

set_option maxHeartbeats 1000000 in
theorem Row.normal {N : ℕ} (a : Row N) (ξ : ℝ) :
    constant/(Plan.scale*ξ)*Euler.classMain N a.ij a.b = constant/ξ*a.K := by
  rw [Row.K]; ring

set_option maxHeartbeats 1000000 in
theorem Row.density {ξ ε : ℝ} (t : 0 < ξ) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N,
    |Sift.volume N a.ij 1 * Cube.density (baseSet N a.ij ξ) g - constant/ξ*a.K| ≤ ε*(a.K+1) := by
  filter_upwards [density_uniform (mul_pos Plan.scale_pos t) p] with N h
  intro a
  rw [← a.normal]
  exact (h _ a.key a.side _ a.x a.y).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left a.lower _) p.le)

variable {α ξ : ℝ}

set_option maxHeartbeats 1000000 in
theorem fee_small (T : Sample) (e : T.e = T.ξ^3) (y : ℝ) :
    loss T.ξ T.e y = 4*T.ξ*y^2 := by
  have := T.sample.start
  rw [loss,e]
  field_simp

set_option maxHeartbeats 1000000 in
theorem low_families (hg : PrimitiveGRH) (h : Ready α ξ) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∃ m : Mesh N a.d ξ (ξ^3),
    (a.actual m).Low (1/2-6*α) := by
  have t := h.positive
  have p₀ := Plan.scale_pos
  have eq : Plan.scale*ξ/(Plan.scale*α) = ξ/α := mul_div_mul_left _ _ p₀.ne'
  have err : smallError (Plan.scale*α) (Plan.scale*ξ) ≤ 3*ξ^3/4 := by
    have z := h.spare
    rw [smallError,eq,show 4*Cube.tail (ξ/α)*(constant/(Plan.scale*ξ)) =
      smallError α ξ / Plan.scale by rw [smallError];ring,div_le_iff₀ p₀,Plan.scale]
    linarith only [z,pow_pos t 3]
  filter_upwards [low_nodes hg (mul_pos p₀ h.reduced) (mul_pos p₀ t)
    (by rw [eq];exact h.cap) (by rw [eq]; exact h.tiny) (by positivity : 0 < ξ^3/4),
    mesh_limit t h.un (by positivity : 0 < ξ^3)] with N f u
  intro a
  let m := u a.d a.pd a.dn
  refine ⟨m,?_⟩
  intro A sub b
  have s := (a.actual m).sound.sub sub
  obtain ⟨p,q⟩ := a.proper_mark m sub
  have c : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := a.big;omega)
  have k := f a.ij a.key a.side a.b a.wheel a.x a.y _ s.pos p q
    (b.trans (Real.rpow_le_rpow_of_exponent_le c (by unfold Plan.scale;linarith)))
  rw [a.normal] at k
  have w := a.kn
  have t₀ : 0 < ((Euler.pack A).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr s.pos)
  rw [Sample.diff,Sample.main,Sample.plus,mult,prod_g s,a.bare_eq m sub]
  change |sifted N a.ij a.b (baseSet N a.ij ξ) (Euler.pack A) -
    a.K * (1 / ((Euler.pack A).totient:ℝ)) * (constant/ξ)| ≤
    (a.K+1) * (1/((Euler.pack A).totient:ℝ)) * ξ^3
  rw [←mul_le_mul_iff_left₀ t₀,←abs_of_pos t₀,←abs_mul,abs_of_pos t₀,sub_mul]
  rw [show a.K * (1 / ((Euler.pack A).totient:ℝ)) * (constant/ξ)*(Euler.pack A).totient =
    constant/ξ*a.K by field_simp,show (a.K+1) * (1/((Euler.pack A).totient:ℝ)) * ξ^3 *
    (Euler.pack A).totient = ξ^3*(a.K+1) by field_simp]
  exact k.trans (mul_le_mul (by linarith only [err]) (add_le_add_left a.lower _)
    (by have := center_nn (N:=N) (b:=a.b) a.pd;positivity) (by positivity))

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedTreeRoot
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

set_option maxHeartbeats 1000000 in
theorem valid_initial {N : ℕ} (a : Row N) {y : ℝ} (m : y ≤ 1/2) :
    validMarks N (baseSet N a.ij y) := by
  intro p hp
  obtain ⟨l,_,q⟩ := (eligible_iff a.big p a.d y).mp hp
  have t : (1:ℝ) < N := by exact_mod_cast (show 1 < N from a.big)
  refine ⟨l,?_⟩
  have v := Real.rpow_le_rpow_of_exponent_le t.le (by unfold Plan.scale;linarith : Plan.scale * loc N p + Plan.scale * loc N p ≤ 1)
  rw [Real.rpow_add (zero_lt_one.trans t),loc_pow a.big l,Real.rpow_one] at v
  exact_mod_cast v

set_option maxHeartbeats 1000000 in
theorem per_sift {N : ℕ} (a : Row N) {y : ℝ} (m : y ≤ 1/2) :
    perClass N a.ij a.b ≤ sifted N a.ij a.b (baseSet N a.ij y) 1 + deleteCost N := by
  have z := sifted_upper a.big a.ij a.b (valid_initial a m) (P:=∅) (by simp [validMarks])
  simpa [sifted,Marked.count,marks,alive] using z

set_option maxHeartbeats 1000000 in
def Counts (c : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N,
    perClass N a.ij a.b ≤ a.K*c+(a.K+1)*ε

set_option maxHeartbeats 1000000 in
def original {N : ℕ} (s : Tree.Row N) : Row N :=
  ⟨s.ij,s.b,s.big,s.key,s.side,s.wheel,s.x,s.y⟩

set_option maxHeartbeats 1000000 in
theorem to_original {c : ℝ} (h : Counts c) : Tree.Counts (c/Plan.scale) := by
  intro ε e
  filter_upwards [h (ε*Plan.scale) (mul_pos e Plan.scale_pos)] with N a
  intro b
  have m : perClass N b.ij b.b ≤ b.K/Plan.scale*c+(b.K/Plan.scale+1)*(ε*Plan.scale) :=
    a (original b)
  unfold Plan.scale at *
  linarith only [e,m]
end
end R124.Paper.Narrow
end

-- R124Port.AdjustedCost
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1400000 in
theorem root_upper {s : ℝ} (l : η ≤ s) :
    coefficient true (1/2) η - (∫ x in η..min s Adapt.mu, draw x) ≤ κ*gross η s := by
  have j : η ≤ Gain.mu := by norm_num [η,Gain.mu]
  have g : Gain.mu ≤ Adapt.mu := by norm_num [Gain.mu,Adapt.mu]
  have h := le_min l j
  have b : min s Gain.mu ≤ min s Adapt.mu := min_le_min le_rfl g
  have e := ep
  have c {a d : ℝ} (u : 0 < a) (m : a ≤ d) :
      IntervalIntegrable draw MeasureTheory.volume a d := by
    have p : ∀ x ∈ Set.uIcc a d, x ≠ (0:ℝ) := fun x hx => by
      rw [Set.uIcc_of_le m] at hx
      exact (u.trans_le hx.1).ne'
    have v : ContinuousOn (fun t => ((1-t)/2)/t) (Set.uIcc a d) :=
      (continuousOn_const.sub continuousOn_id).div_const _ |>.div continuousOn_id p
    have z : ContinuousOn draw (Set.uIcc a d) :=
      ((continuousOn_const.mul ((cost_cont false).comp_continuousOn v)).div continuousOn_id p).div
        continuousOn_id p
    exact z.intervalIntegrable
  have u := ep.trans_le h
  have w : 0 ≤ ∫ x in min s Gain.mu..min s Adapt.mu, draw x := by
    apply intervalIntegral.integral_nonneg b
    intro x hx
    have z := u.trans_le hx.1
    exact div_nonneg (div_nonneg (mul_nonneg k_pos.le (lo_nn _)) z.le) z.le
  rw [←root_identity ep l j,
    ←intervalIntegral.integral_add_adjacent_intervals (c ep h) (c u b)]
  linarith only [w]

set_option maxHeartbeats 1400000 in
theorem prime_stop_scaled : κ*(gross η Adapt.mu - Adapt.total) ≤ 3.41296 := by
  have x := gross_upper ep (by norm_num [η]) Adapt.mu
  rw [show pt Adapt.mu = 153/50 by rw [pt, min_eq_right (show Gain.mu ≤ Adapt.mu by norm_num [Adapt.mu, Gain.mu])]; norm_num [Gain.mu]] at x
  exact Grid.scale_le (by norm_num) (by linarith only [x,upper_edge,Adapt.certified])

set_option maxHeartbeats 1400000 in
theorem survives : (3.413:ℝ)/Plan.scale < 3.414 := by norm_num [Plan.scale]

end
end R124.Paper.Narrow
end
