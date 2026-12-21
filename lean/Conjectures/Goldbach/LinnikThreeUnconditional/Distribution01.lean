import Conjectures.Goldbach.LinnikThreeUnconditional.Basic04
import Conjectures.Goldbach.LinnikThreeUnconditional.Sum01
import Conjectures.Goldbach.LinnikThreeUnconditional.Divisor06

-- R124Port.LaneLinear
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

variable {vs : List ℕ} {F : Axis → ℕ → Parts} {u : Parts}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def Parts.good (a : Axis) (s : ℕ) (u : Parts) : Prop :=
  ∀ k : ℕ, k % 24=s % 24 → a.period ∣ k →
    u.onhit.1 ≤ u.off.1+u.radius ∧ u.off.1 ≤ u.onhit.1+u.radius

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Complete.mixed_good (v : Complete a) (c m f b h s) :
    (mixed a c m f b h (s % 24)).good a s := by
  intro k e d
  have z : a.g ∣ k := (dvd_mul_left _ _).trans d
  have t : (s % 24) % a.g = 0 := Nat.mod_eq_zero_of_dvd (by
    rw [←e];exact ((Nat.mod_modEq k 24).dvd_iff v.divisor).mpr z)
  simp only [mixed,t,beq_self_eq_true,ite_true]
  omega

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def Parts.choose (u : Parts) (a : Axis) (k : ℕ) :=
  if a.period ∣ k then u.onhit else u.off

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Parts.fits (p : u.good a s) (vs : List ℕ) :
    Fits s vs (u.choose a) (report u vs.sum (toll a.period s vs)) := by
  constructor
  · simp only [Parts.choose,apply_ite Prod.fst,report,(bill_pick _ _ _ _ _).1]
  · have x (k) : (u.choose a k).1^2 =
        if a.period ∣ k then u.onhit.1^2 else u.off.1^2 := by
      rw [Parts.choose]
      split <;> rfl
    rw [show (fun k => (u.choose a k).1^2) = _ from funext x,
      (bill_pick _ _ _ _ _).1]
    simp only [Parts.choose,apply_ite Prod.snd,report,(bill_pick _ _ _ _ _).1]
    ring
  refine ⟨fun k => if a.period ∣ k then u.radius else 0,?_,?_⟩
  · simp only [(bill_pick _ _ _ _ _).1,report,mul_zero,zero_add]
  intro k w
  unfold Parts.choose report
  by_cases g : a.period ∣ k
  · simpa [g] using p k w g
  simp [g]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def momentLine (F : Axis → ℕ → Parts) (b : ℕ) :
    List Axis → List ℕ → ℕ → Values
  | a::rs,c::ds,k => fuse ((F a c).choose a k) (momentLine F b rs ds k)
  | _,_,_ => atomValue (dilation*b)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem line_fits (p : ∀ a ∈ as₀, ∀ c, (F a c).good a s) (b cs vs) :
    Fits s vs (momentLine F b as₀ cs) (sweepLine F vs.sum b as₀ cs
      (as₀.map fun a => toll a.period s vs)) := by
  induction as₀ generalizing cs with
  | nil =>
    have z : momentLine F b [] cs = fun _ => atomValue (dilation*b) :=
      funext (fun _ => by simp [momentLine])
    rw [z]
    simpa only [List.map_nil,sweepLine] using fits_const s vs (dilation*b)
  | cons a rs ih =>
    cases cs with
    | nil =>
      have z : momentLine F b (a::rs) [] = fun _ => atomValue (dilation*b) :=
        funext (fun _ => by simp [momentLine])
      rw [z]
      simpa only [List.map_cons,sweepLine] using fits_const s vs (dilation*b)
    | cons c ds =>
      have z : momentLine F b (a::rs) (c::ds) =
          fun k => fuse ((F a c).choose a k) (momentLine F b rs ds k) :=
        funext (fun _ => by simp [momentLine])
      rw [z,List.map_cons,sweepLine]
      exact ((Parts.fits (p a (by simp) c) vs)).add (ih (fun x h => p x (by simp [h])) ds)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def mixFor (s : ℕ) (J : Finset ℕ) (a : Axis) (c : ℕ) :=
  mixed a c #J (countAt J a.g 0) (countAt J a.g s) (energyJ J a.g) s

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def partPrice (s : ℕ) (w : Bundle) (J : Finset ℕ) (R : Coeff) :=
  (sweepLine (mixFor s J) w.1 R.base axes R.coef w.2).upper w.1

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem lane_bound (s vs J) (R : Coeff) :
    bill (fun k => (momentLine (mixFor (s % 24) J) R.base axes R.coef k).2) s vs ≤
    partPrice (s % 24) (receipts s vs) J R :=
  (line_fits (F:=mixFor (s % 24) J) (as₀:=axes)
    (fun _ h _ => (complete h).mixed_good _ _ _ _ _ _) _ _ _).bound

end
end R124.Paper.Moment
end

-- R124Port.MeterFinish
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def factor : ℝ := (scale:ℝ)*1000000

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem factor_pos : 0 < factor := by
  have p : 0 < scale := by decide +kernel
  unfold factor
  positivity

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem first_ident : factor*normalizer=(μNum:ℝ)/(23205:ℕ).totient := by
  rw [←exact_mu,mean_shift,←av_mul]
  rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem algebra_norm {f t y u z : ℝ} (h : 0 < f) (ht : 0 < t) (hu : 0 < u)
    (w : f*z = u/t) (r : f^2*y = A/t) : y/z^2 = A*t/u^2 := by
  have p := eq_div_iff ht.ne' |>.mp w
  have d := eq_div_iff ht.ne' |>.mp r
  have nz : z ≠ 0 := fun hz => hu.ne' (by rw [←p,hz];ring)
  rw [←d,←p]
  field_simp

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem positive_equation (p : 0 < μNum) :
    momentD W weight = (dNum:ℝ)*(23205:ℕ).totient/(μNum:ℝ)^2 := by
  rw [second_shift]
  have t := Nat.cast_pos (α:=ℝ) |>.mpr
    (Nat.totient_pos.mpr (by decide : 0 < (23205:ℕ)))
  refine algebra_norm factor_pos t (Nat.cast_pos.mpr p) first_ident ?_
  rw [←exact_d,←av_mul]
  exact av_eq (fun k _ => (mul_pow factor (w₀ (k+1)) 2).symm)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem d_from_integers (p : 0 < μNum) (h : 100*dNum*(23205:ℕ).totient ≤ 132*μNum^2) :
    momentD W weight ≤ 1.32 := by
  have t : 0 < (μNum:ℝ) := Nat.cast_pos.mpr p
  have k : 100*(dNum:ℝ)*(23205:ℕ).totient ≤ 132*(μNum:ℝ)^2 := by exact_mod_cast h
  rw [positive_equation p,div_le_iff₀ (by positivity)]
  linarith only [k]

end
end R124.Paper.Moment
end

-- R124Port.SlabScore
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}

set_option maxHeartbeats 1600000 in
def score (Y : ℕ) (K : ℕ → ℂ) (F : AF) : ℂ :=
  ∑ n ∈ box Y, (F n:ℂ)*K n

set_option maxHeartbeats 1600000 in
def residue (R : Beam N a) (c n : ℕ) : ℂ :=
  if n % W = c then R.profile n else 0

set_option maxHeartbeats 1600000 in
def pay (R : Beam N a) (c : ℕ) (F : AF) : ℂ :=
  score (16*N) (residue R c) F

set_option maxHeartbeats 1600000 in
theorem score_eq (h : ∀ n, F n ≠ 0 → n ∈ I) (g : ∀ n, F n ≠ 0 → n ≤ Y) :
    score Y K F = ∑ n ∈ I, (F n:ℂ)*K n := by
  apply sum_congr_of_eq_on_inter _ _ (by intros;rfl)
  · intro n _ v
    simp [not_ne_iff.mp (mt (h n) v)]
  intro n _ v
  have z : F n = 0 := by
    by_contra t
    exact v (mem_Icc.mpr ⟨positive t,g _ t⟩)
  simp [z]

set_option maxHeartbeats 1600000 in
theorem score_mul (h : ∀ i, F i ≠ 0 → i ∈ I) (g : ∀ j, G j ≠ 0 → j ∈ J)
    (v : ∀ i j, F i ≠ 0 → G j ≠ 0 → i*j ≤ Y) :
    score Y K (F*G) = ∑ i ∈ I, ∑ j ∈ J, (F i:ℂ)*(G j:ℂ)*K (i*j) := by
  let T := (I ×ˢ J).filter fun x => F x.1 ≠ 0 ∧ G x.2 ≠ 0
  let w := fun x : ℕ × ℕ => (F x.1:ℂ)*(G x.2:ℂ)*K (x.1*x.2)
  have p : ∀ x ∈ T, x.1*x.2 ∈ box Y := by
    intro x u
    obtain ⟨z,b⟩ := (mem_filter.mp u).2
    exact mem_Icc.mpr ⟨Nat.mul_pos (positive z) (positive b),v _ _ z b⟩
  rw [←show ∑ x ∈ I ×ˢ J, w x = ∑ i ∈ I, ∑ j ∈ J, (F i:ℂ)*(G j:ℂ)*K (i*j)
      from sum_product _ _ w,←show ∑ x ∈ T, w x = ∑ x ∈ I ×ˢ J, w x from
        sum_filter_of_ne (by simp [w];tauto),←sum_fiberwise_of_maps_to p w]
  refine sum_congr rfl fun n q => ?_
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul]
  have d := (show 1 ≤ n from (mem_Icc.mp q).1)
  apply sum_congr_of_eq_on_inter
  · intro x b r
    by_cases e : F x.1 ≠ 0 ∧ G x.2 ≠ 0
    · exact False.elim (r (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨h _ e.1,g _ e.2⟩,e⟩,(Nat.mem_divisorsAntidiagonal.mp b).1⟩))
    push Not at e
    by_cases k : F x.1 = 0
    · simp [k]
    simp [e k]
  · intro x b r
    exact (r (Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp b).2,by omega⟩)).elim
  intro x u _
  simp only [w,Complex.ofReal_mul,(Nat.mem_divisorsAntidiagonal.mp u).1]

set_option maxHeartbeats 1600000 in
theorem pay_add (R : Beam N a) (c : ℕ) (F G : AF) :
    pay R c (F+G) = pay R c F + pay R c G := by
  simp only [pay,score,add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

set_option maxHeartbeats 1600000 in
theorem pay_sub (R : Beam N a) (c : ℕ) (F G : AF) :
    pay R c (F-G) = pay R c F - pay R c G := by
  simp only [pay,score,sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

set_option maxHeartbeats 1600000 in
theorem pay_smul (R : Beam N a) (c : ℕ) (x : ℝ) (F : AF) :
    pay R c (x • F) = x * pay R c F := by
  simp only [pay,score,scale_apply,Complex.ofReal_mul,mul_assoc,mul_sum]

set_option maxHeartbeats 1600000 in
theorem pay_sum {ι : Type} (R : Beam N a) (c : ℕ) (T : Finset ι) (A : ι → AF) :
    pay R c (∑ i ∈ T, A i) = ∑ i ∈ T, pay R c (A i) := by
  simp only [pay,score,sum_apply,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]

set_option maxHeartbeats 1600000 in
theorem pay_norm (R : Beam N a) (c : ℕ) (F : AF) :
    ‖pay R c F‖ ≤ ∑ n ∈ box (16*N), |F n| *‖R.profile n‖ := by
  unfold pay score
  refine (norm_sum_le (box (16*N)) (fun n => (F n:ℂ)*residue R c n)).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,residue]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split <;> simp

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabBound
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}

set_option maxHeartbeats 1600000 in
def Bound (j : ℕ) (F : AF) : Prop := ∀ n, |F n| ≤ tau n^j

set_option maxHeartbeats 1600000 in
theorem Bound.of_ne (h : ∀ n, F n ≠ 0 → |F n| ≤ tau n^j) : Bound j F := by
  intro n
  by_cases z : F n = 0
  · rw [z,abs_zero];exact pow_nonneg (tau_nn _) _
  exact h n z

set_option maxHeartbeats 1600000 in
theorem Bound.up (h : Bound j F) (v : j ≤ k) : Bound k F :=
  .of_ne fun n x => (h n).trans (pow_le_pow_right₀ (tau_ge (positive x)) v)

set_option maxHeartbeats 1600000 in
theorem Bound.cut (h : Bound j F) {P : ℕ → Prop} [DecidablePred P]
    (v : ∀ n, G n = if P n then F n else 0) : Bound j G := by
  refine .of_ne fun n z => ?_
  rw [v] at z ⊢
  split at z
  · simpa only [ite_eq_left ‹P n›] using h n
  contradiction

set_option maxHeartbeats 1600000 in
theorem Bound.strip (Z : ℕ) (h : Bound j F) : Bound j (Slab.strip Z F) :=
  h.cut (P:=Model.rough Z 1 1) (strip_value Z F)

set_option maxHeartbeats 1600000 in
theorem Bound.short (s t : ℕ) (h : Bound j F) : Bound j (Slab.short s t F) :=
  h.cut (P:=fun n => n ∈ Ioc s t) (short_apply s t F)

set_option maxHeartbeats 1600000 in
theorem Bound.one : Bound 0 1 := by
  intro n; by_cases v : n=1 <;> simp [v]

set_option maxHeartbeats 1600000 in
theorem dvd_part (b : n ∈ m.divisors) :
    0 < n ∧ 0 < m/n ∧ tau n ≤ tau m ∧ tau (m/n) ≤ tau m := by
  obtain ⟨e,x⟩ := Nat.mem_divisors.mp b
  have u := Nat.pos_of_ne_zero x
  exact ⟨Nat.pos_of_dvd_of_pos e u,Nat.div_pos (Nat.divisor_le b) (Nat.pos_of_dvd_of_pos e u),
    tau_mono e u,tau_mono (Nat.div_dvd_of_dvd e) u⟩

set_option maxHeartbeats 1600000 in
theorem conv_cap {X : ℝ} (h : ∀ i ∈ n.divisors, |F i| * |G (n/i)| ≤ X) :
    |(F*G) n| ≤ tau n * X := by
  rw [conv]
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa only [sum_const,nsmul_eq_mul,tau,abs_mul] using
      sum_le_sum (f:=fun i => |F i| * |G (n/i)|) (g:=fun _ => X) h)

set_option maxHeartbeats 1600000 in
theorem Bound.div (g : Bound k F) (v : n ∣ m) (p : 0 < m) : |F n| ≤ tau m^k :=
  (g n).trans (pow_le_pow_left₀ (tau_nn _) (tau_mono v p) k)

set_option maxHeartbeats 1600000 in
theorem Bound.mul (h : Bound j F) (g : Bound k G) : Bound (j+k+1) (F*G) := by
  intro n
  rw [pow_succ',pow_add]
  refine conv_cap fun i q => ?_
  obtain ⟨r,y⟩ := Nat.mem_divisors.mp q
  exact mul_le_mul (h.div r (Nat.pos_of_ne_zero y))
    (g.div (Nat.div_dvd_of_dvd r) (Nat.pos_of_ne_zero y)) (abs_nonneg _) (pow_nonneg (tau_nn _) _)

set_option maxHeartbeats 1600000 in
theorem Bound.abs_congr (h : Bound j F) (b : ∀ n, |G n| ≤ |F n|) : Bound j G :=
  fun n => (b n).trans (h n)

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabNoise
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}

set_option maxHeartbeats 1600000 in
def Noise (N j p b : ℕ) (F : AF) : Prop :=
  (∀ n ∈ box (16*N), |F n| ≤ Real.log N^p*tau n^j) ∧
  ∃ I ⊆ box (16*N), (#I:ℝ) ≤ saving N b ∧
    ∀ n ∈ box (16*N), n ∉ I → tau n ≤ Real.log N^b →
      |F n| * Real.log N^b ≤ tau n^j

set_option maxHeartbeats 1600000 in
theorem Noise.upper (p₀ : 1 ≤ Real.log N) (z : Noise N j p b F)
    (w : d ≤ b) : Noise N j p d F := by
  obtain ⟨r,I,u,m,v⟩ := z
  have h := pow_le_pow_right₀ p₀ w
  exact ⟨r,I,u,m.trans (save_mono p₀ w),fun n q t l =>
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (v _ q t (l.trans h))⟩

set_option maxHeartbeats 1600000 in
theorem noise_card (k j p : ℕ) : ∃ b, ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a.natAbs ≤ N →
    ∀ (R : Beam N a) (c : ℕ) (F : AF), Noise N j p b F → ‖pay R c F‖ ≤ saving N k := by
  let t := k+1+p
  let d := degree (j+1)+3
  let b := max (d+t) (demand j t)
  refine ⟨b,?_⟩
  filter_upwards [all_cost (j+1),thin j t,log_event 2,eventually_gt_atTop 1]
    with N cost rare e n a ha R c F h
  have l : 1 ≤ Real.log N := by linarith
  have l₀ := pos n
  obtain ⟨v,I,s,u,f⟩ := h
  let E := box (16*N) \ I
  have T : ∑ i ∈ I, |F i| * ‖R.profile i‖ ≤ saving N (k+1) := by
    calc
      _ ≤ Real.log N^p * ∑ i ∈ I, tau i^j*‖R.profile i‖ := by
        rw [mul_sum]
        refine sum_le_sum fun i w => ?_
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (v _ (s w)) (norm_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (rare ha R I s
          (u.trans (save_mono l (le_max_right _ _)))) (by positivity)).trans_eq
        (power_balance n p (k+1))
  have A : ∑ i ∈ E, |F i| * ‖R.profile i‖ ≤ saving N (k+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log N^b by positivity)
    calc
      _ ≤ Real.log N^p * ∑ i ∈ E, tau i^(j+1)*‖R.profile i‖ := by
        rw [sum_mul,mul_sum]
        refine sum_le_sum fun i w => ?_
        obtain ⟨g,r⟩ := mem_sdiff.mp w
        rw [mul_right_comm,←mul_assoc,pow_succ,←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rcases le_total (tau i) (Real.log N^b) with x|x
        · have q : 1 ≤ tau i := tau_ge (mem_Icc.mp g).1
          exact (f i g r x).trans ((le_mul_of_one_le_left (pow_nonneg (tau_nn i) j)
            (one_le_pow₀ l)).trans (le_mul_of_one_le_right (by positivity) q))
        exact mul_le_mul (v _ g) x (by positivity) (by have := tau_nn i;positivity)
      _ ≤ Real.log N^p * growth N d :=
        mul_le_mul_of_nonneg_left (cost ha R E sdiff_subset) (by positivity)
      _ ≤ _ := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ l (show d+t ≤ b from le_max_left _ _)) (save_nn N (k+1)))
        rw [saving,growth,show d+t = k+1+(p+d) by unfold t;omega,pow_add,pow_add]
        field_simp
        unfold d
        simp only [pow_add,pow_one];exact le_of_eq (by ring)
  refine (pay_norm R c F).trans ?_
  rw [←sum_sdiff s]
  exact (add_le_add A T).trans (save_two e n k)

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabGcd
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus

set_option maxHeartbeats 1600000 in
structure Scale (N H : ℕ) : Prop extends Close N H where
  dyadic : ∃ j : ℕ, H = 2^j
  small : H ≤ 16*N

set_option maxHeartbeats 1600000 in
theorem extend_scale {P : ℕ → Prop} (v : ∀ᶠ H : ℕ in atTop, P H) :
    ∀ᶠ N : ℕ in atTop, ∀ {H}, Scale N H → P H := by
  have r := transfer (P:=fun j => P (2^j)) ((tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1:ℕ)<2)).eventually v)
  filter_upwards [r] with N x H e
  obtain ⟨i,rfl⟩ := e.dyadic
  exact x _ e.toClose

set_option maxHeartbeats 1600000 in
theorem cutoff_event (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {H}, Scale N H → Real.log N^j ≤ (Moving.limit H:ℝ) := by
  have r := extend_scale ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (abl_eventually_logPower_le_roughCutoff j (by positivity : 0 < (2:ℝ)*2^j)))
  filter_upwards [r,log_event 2] with N x l H e
  have s := x e
  change 2*2^j * Real.log H^j ≤ ablRoughCutoff H at s
  have h := pow_le_pow_left₀ (pos e.big).le (by linarith only [e.hi,pos e.large] :
    Real.log N ≤ 2*Real.log H) j
  rw [mul_pow] at h
  have b := Nat.lt_floor_add_one (ablRoughCutoff H)
  have d : 1 ≤ Real.log N^j := one_le_pow₀ (by linarith)
  unfold Moving.limit ablRoughPrimeBound
  linarith only [s,h,b,d]

set_option maxHeartbeats 1600000 in
def shared (N Z r : ℕ) := {n ∈ box (16*N) |
    ∃ p : ℕ, p.Prime ∧ Z < p ∧ p ∣ r ∧ p ∣ n}

set_option maxHeartbeats 1600000 in
theorem shared_bound (p : 0 < r) (z : 0 < Z) (N : ℕ) :
    (#(shared N Z r):ℝ) ≤ (#r.primeFactors:ℝ)*(16*N)/Z := by
  let T := fun d => {n ∈ box (16*N) | Z < d ∧ d ∣ n}
  have h : shared N Z r ⊆ r.primeFactors.biUnion T := by
    intro n u
    obtain ⟨q,i,h,g,v⟩ := (mem_filter.mp u).2
    exact mem_biUnion.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨i,g,p.ne'⟩,
      mem_filter.mpr ⟨(mem_filter.mp u).1,h,v⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,mul_div_assoc,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun q u => ?_
  by_cases e : Z < q
  · simp only [T,e,true_and]
    have b := Bad.multiples (I:=box (16*N)) (X:=16*N)
      (fun n v => mem_Icc.mp v) q (z.trans e)
    push_cast at b
    exact b.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr e.le))
  simp only [T,e,false_and,filter_false,card_empty,Nat.cast_zero]
  positivity

set_option maxHeartbeats 1600000 in
theorem shared_event (b : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {H}, Scale N H →
    ∀ {r}, 0 < r → r ≤ 2*N → (#(shared N (Moving.limit H) r):ℝ) ≤ saving N b := by
  filter_upwards [cutoff_event (b+2),log_event 200,eventually_gt_atTop 2]
    with N t l q H g r y z
  have e := pos g.big
  have w := t g
  have u := Moving.log_primes y (H:=N) (z.trans ((Nat.mul_le_mul_right _ q.le).trans (by rw [pow_succ,sq];apply Nat.mul_le_mul_right;exact Nat.le_mul_of_pos_right _ (by omega))))
  have m : (0:ℝ) < Moving.limit H := lt_of_lt_of_le (by positivity) w
  refine (shared_bound y (Nat.cast_pos.mp m) N).trans ?_
  rw [saving,div_le_div_iff₀ m (by positivity)]
  have j : (#r.primeFactors:ℝ) * 16 ≤ Real.log N^2 := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by positivity))
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ (N:ℝ)*Real.log N^b)]

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabPair
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

set_option maxHeartbeats 1600000 in
structure Light (H U : ℕ) (G : AF) : Prop where
  support : ∀ n, G n ≠ 0 → n ∈ Ioc U (2*U)
  data : Moving.Shifted U (Moving.limit H) 0 (fun n => G n)
  rough : ∀ n, G n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Moving.limit H < p

set_option maxHeartbeats 1600000 in
theorem Light.cap (t : Light H U G) : Bound 0 G := by
  intro n
  simpa only [Complex.norm_real,Real.norm_eq_abs,pow_zero] using t.data.cap n

set_option maxHeartbeats 1600000 in
def gatedAF (r : ℕ) (G : AF) : AF := ⟨fun n => if n.Coprime r then G n else 0,by simp⟩
set_option maxHeartbeats 1600000 in
def trimmed (x : ℝ) (F : AF) : AF := ⟨fun n => if |F n| ≤ x then F n else 0,by simp⟩

set_option maxHeartbeats 1600000 in
theorem gate_eq (r n : ℕ) (G : AF) :
    gatedAF r G n = if n.Coprime r then G n else 0 := rfl
set_option maxHeartbeats 1600000 in
theorem trim_eq (x : ℝ) (F : AF) (n : ℕ) :
    trimmed x F n = if |F n| ≤ x then F n else 0 := rfl

set_option maxHeartbeats 1600000 in
theorem gate_ne (h : gatedAF r G n ≠ 0) : G n ≠ 0 ∧ n.Coprime r := by
  rw [gate_eq] at h
  split at h
  · exact ⟨h,‹_›⟩
  contradiction

set_option maxHeartbeats 1600000 in
theorem trim_ne (h : trimmed x F n ≠ 0) : F n ≠ 0 ∧ |F n| ≤ x := by
  rw [trim_eq] at h
  split at h
  · exact ⟨h,‹_›⟩
  contradiction

set_option maxHeartbeats 1600000 in
def small (a : ℤ) (G : AF) (i n : ℕ) := if n % W = i then gatedAF (2*a.natAbs) G n else 0
set_option maxHeartbeats 1600000 in
def other (F : AF) (c i m : ℕ) := if m*i % W = c then F m else 0

set_option maxHeartbeats 1600000 in
theorem Light.small (t : Light H U G) (a : ℤ) (r : i ∈ units W) :
    Moving.Short H U W i 0 a (Slab.small a G i) := by
  refine ⟨⟨W_pos,r⟩,_,t.data,fun n => ?_⟩
  by_cases e : n ∈ Ioc U (2*U)
  · simp only [Slab.small,gate_eq,Moving.onClass,ite_eq_left e,Moving.gated,Dispersion.restrictTo]
    split_ifs <;> simp
  have z := not_ne_iff.mp (mt (t.support n) e)
  simp [Slab.small,gate_eq,Moving.onClass,e,z]

set_option maxHeartbeats 1600000 in
theorem other_ne (v : other F c i m ≠ 0) : F m ≠ 0 := by
  intro u
  simp [other,u] at v

set_option maxHeartbeats 1600000 in
theorem small_ne (v : small a G i n ≠ 0) : G n ≠ 0 := by
  intro u
  simp [small,gate_eq,u] at v

set_option maxHeartbeats 1600000 in
theorem mod_eq (m n W : ℕ) : m*(n % W) % W = m*n % W := by
  conv_rhs => rw [Nat.mul_mod]
  rw [Nat.mul_mod m (n % W),Nat.mod_mod]

set_option maxHeartbeats 1600000 in
theorem unit_of_mul (b : c ∈ units W) (t : m*n % W=c) : n % W ∈ units W := by
  have v (x : ℕ) : (x % W).Coprime W ↔ x.Coprime W := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm x W,Nat.gcd_rec W x]
  refine unit_mem.mpr ⟨Nat.mod_lt _ W_pos,(v _).mpr ?_⟩
  exact (Nat.coprime_mul_iff_left.mp ((v _).mp (t.symm ▸ (unit_mem.mp b).2))).2

set_option maxHeartbeats 1600000 in
theorem split_one (v : c ∈ units W) (R : Beam N a) (F G : AF) (m n : ℕ) :
    (F m:ℂ)*(gatedAF (2*a.natAbs) G n:ℂ)*residue R c (m*n) =
      ∑ i ∈ units W, (other F c i m:ℂ)*(small a G i n:ℂ)*R.profile (m*n) := by
  have cast (p : Prop) [Decidable p] (t : ℝ) : ((if p then t else 0:ℝ):ℂ) =
      if p then (t:ℂ) else 0 := by split <;> simp
  simp only [small,cast,mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq]
  simp only [other,mod_eq,residue]
  by_cases x : m*n % W=c
  · simp [x,unit_of_mul v x]
  simp [x]

set_option maxHeartbeats 1600000 in
structure Product (H M U : ℕ) (F G : AF) : Prop where
  low : H ≤ 10000000*M*U
  high : M*U ≤ H
  upos : 0 < U
  ulo : 0.003 ≤ r6Log H U
  uhi : r6Log H U ≤ 0.334
  side : ∀ m, F m ≠ 0 → m ∈ (Ioc M (2*M)).filter Odd
  light : Light H U G
  top : ∀ m n, F m ≠ 0 → G n ≠ 0 → m*n < H

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabCluster
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

set_option maxHeartbeats 1600000 in
theorem Product.trim (h : Product H M U F G) (x : ℝ) :
    Product H M U (trimmed x F) G :=
  { h with side := fun m v => h.side m (trim_ne v).1
           top := fun m n v w => h.top m n (trim_ne v).1 w }

set_option maxHeartbeats 1600000 in
theorem Product.cluster (h : Product H M U F G) (v : ∀ m, |F m| ≤ x)
    (z : 0 < x) (c i : ℕ) :
    Moving.Cluster M (fun m => other F c i m / x) := by
  have s (m) (u : other F c i m / x ≠ 0) : m ∈ (Ioc M (2*M)).filter Odd :=
    h.side _ (other_ne (fun t => u (by rw [t,zero_div])))
  refine ⟨fun m u => (mem_filter.mp (s m u)).1,fun m => ?_⟩
  by_cases t : other F c i m / x = 0
  · rw [t,abs_zero];positivity
  have d : 0 < m := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp (s m t)).1).1
  refine le_trans ?_ (one_le_pow₀ (tau_ge d) (n:=7))
  rw [abs_div,abs_of_pos z,div_le_one z,other]
  split
  · exact v _
  simp [z.le]

set_option maxHeartbeats 1600000 in
theorem Product.each (h : Product H M U F G) (v : ∀ m, |F m| ≤ x) (z : 0 < x)
    (e : Scale N H) (u : Medium R k) (c : ℕ) (r : i ∈ units W) :
    ‖∑ m ∈ (Ioc M (2*M)).filter Odd, ∑ n ∈ Ioc U (2*U),
      (other F c i m:ℂ)*(small a G i n:ℂ)*R.profile (m*n)‖ ≤ x * saving N k := by
  obtain ⟨j,rfl⟩ := e.dyadic
  have y := u j e.toClose e.small M U h.low h.high h.upos h.ulo h.uhi i _ _
    (h.cluster v z c i) (h.light.small a r)
    (fun m n w b => h.top m n (other_ne (fun g => w (by rw [g,zero_div]))) (small_ne b))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left y z.le)
  conv_rhs => lhs;rw [← abs_of_pos z,← Real.norm_eq_abs,← Complex.norm_real]
  rw [←norm_mul]
  apply le_of_eq
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_div]
  have hx := Complex.ofReal_ne_zero.mpr z.ne'
  field_simp

set_option maxHeartbeats 1600000 in
theorem Product.gated (h : Product H M U F G) (v : ∀ m, |F m| ≤ x) (z : 0 < x)
    (e : Scale N H) (u : Medium R k) (b : c ∈ units W) :
    ‖pay R c (F * gatedAF (2*a.natAbs) G)‖ ≤ (#(units W):ℝ)*x * saving N k := by
  unfold pay
  rw [score_mul h.side (fun n q => h.light.support n (gate_ne q).1)
    (fun m n y t => ((h.top _ _ y (gate_ne t).1).le.trans e.small))]
  simp_rw [split_one b]
  conv_lhs =>
    arg 1
    arg 2
    ext m
    rw [sum_comm]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ r => h.each v z e u _ r

set_option maxHeartbeats 1600000 in
theorem Product.use_trimmed (h : Product H M U F G) (z : 0 < x)
    (e : Scale N H) (u : Medium R k) (b : c ∈ units W) :
    ‖pay R c (trimmed x F * gatedAF (2*a.natAbs) G)‖ ≤ (#(units W):ℝ)*x * saving N k := by
  refine (h.trim x).gated (fun m => ?_) z e u b
  rw [trim_eq]
  split
  · assumption
  rw [abs_zero]; exact z.le

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabMedium
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

set_option maxHeartbeats 1600000 in
theorem noiseless (l : 2 ≤ Real.log N) (h : Bound j F) (g : Bound j G)
    (s : I ⊆ box (16*N)) (u : (#I:ℝ) ≤ saving N b)
    (v : ∀ n ∈ box (16*N), n ∉ I → tau n ≤ Real.log N^b → F n = G n) :
    Noise N j 1 b (F-G) := by
  refine ⟨fun i _ => ?_,I,s,u,fun n e q z => ?_⟩
  · rw [sub_apply,pow_one]
    exact (abs_sub _ _).trans ((add_le_add (h i) (g i)).trans (by
      rw [←two_mul];exact mul_le_mul_of_nonneg_right l (pow_nonneg (tau_nn _) _)))
  rw [sub_apply,v n e q z,sub_self,abs_zero,zero_mul]
  exact pow_nonneg (tau_nn _) _

set_option maxHeartbeats 1600000 in
theorem Product.sound (h : Product H M U F G) (v : Bound j F)
    (r : ℕ) (e : n ∈ box (16*N)) (q : n ∉ shared N (Moving.limit H) r)
    (z : tau n ≤ Real.log N^b) :
    (F*G) n = (trimmed (Real.log N^(b*j)) F * gatedAF r G) n := by
  apply mul_local
  · intro i u
    rw [trim_eq,pow_mul]
    exact (ite_eq_left ((v i).trans (pow_le_pow_left₀ (tau_nn _)
      ((dvd_part u).2.2.1.trans z) _))).symm
  intro i u
  rw [gate_eq]
  by_cases g : G i = 0
  · simp [g]
  refine (ite_eq_left ?_).symm
  by_contra y
  obtain ⟨p,t,x,w⟩ := Nat.Prime.not_coprime_iff_dvd.mp y
  exact q (mem_filter.mpr ⟨e,p,t,h.light.rough i g p t x,w,x.trans (Nat.mem_divisors.mp u).1⟩)

set_option maxHeartbeats 1600000 in
theorem product_event (k j : ℕ) :
    ∃ d, ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a ≠ 0 → a.natAbs ≤ N →
    ∀ (R : Beam N a), Medium R d → ∀ {H}, Scale N H → ∀ {c}, c ∈ units W →
    ∀ {M U F G}, Product H M U F G → Bound j F → ‖pay R c (F*G)‖ ≤ saving N k := by
  obtain ⟨b,t⟩ := noise_card (k+1) (j+0+1) 1
  refine ⟨k+1+(b*j+1),?_⟩
  filter_upwards [t,shared_event b,charge_event (#(units W)) (b*j) (k+1),log_event 2]
    with N cost w y l a p z R med H e c v M U F G h g
  have s := pos e.big
  have r : 0 < 2*a.natAbs := Nat.mul_pos (by decide)
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr p))
  have k₁ := cost z R c _ (noiseless l (g.mul h.light.cap)
    ((g.cut (P:=fun n => |F n| ≤ Real.log N^(b*j)) (trim_eq _ _)).mul
      (h.light.cap.cut (P:=fun n => n.Coprime (2*a.natAbs)) (gate_eq _ · _)))
    (filter_subset _ _) (w e r (Nat.mul_le_mul_left 2 z)) (fun _ => h.sound g _))
  rw [pay_sub] at k₁
  have k₂ := (h.use_trimmed (x:=Real.log N^(b*j)) (by positivity) e med v).trans y
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add k₁ k₂).trans (save_two l e.big k))

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabTag
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

set_option maxHeartbeats 1600000 in
def level (N : ℕ) := 1 + Real.log (↑(16*N:ℕ):ℝ)

set_option maxHeartbeats 1600000 in
theorem level_ge (N : ℕ) : 1 ≤ level N :=
  le_add_of_nonneg_right (Real.log_natCast_nonneg _)
set_option maxHeartbeats 1600000 in
theorem level_pos (N : ℕ) : 0 < level N := zero_lt_one.trans_le (level_ge _)
set_option maxHeartbeats 1600000 in
theorem level_top (v : 1 < N) (l : 10 ≤ Real.log N) : level N ≤ 2*Real.log N := by
  have : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [level,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),
    show (16:ℝ) = 2^4 by norm_num,Real.log_pow,Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9]

set_option maxHeartbeats 1600000 in
def realPrime : AF := ⟨fun n => if n.Prime then 1 else 0,by simp [Nat.not_prime_zero]⟩
set_option maxHeartbeats 1600000 in
theorem prime_val (n : ℕ) : realPrime n = if n.Prime then 1 else 0 := rfl

set_option maxHeartbeats 1600000 in
inductive Kind where
  | one | mu | logw | prime
  deriving DecidableEq

set_option maxHeartbeats 1600000 in
def Kind.base (N : ℕ) : Kind → AF
  | .one => unitAF
  | .mu => (moebius:AF)
  | .logw => (level N)⁻¹ • log
  | .prime => realPrime

set_option maxHeartbeats 1600000 in
def Kind.long (d : Kind) := d = .one ∨ d = .logw

variable {D₀ : Kind}
set_option maxHeartbeats 1600000 in
theorem Kind.cap (D₀ : Kind) (h : n ≤ 16*N) : |D₀.base N n| ≤ 1 := by
  cases D₀ with
  | one => rw [base,zeta_apply]; split <;> simp
  | mu => change |((moebius n : ℤ):ℝ)| ≤ 1;exact_mod_cast (abs_moebius_le_one (n:=n))
  | logw =>
    rw [base,scale_apply,log_apply]
    have e := level_pos N
    have z := Real.log_natCast_nonneg n
    rw [abs_of_nonneg (by positivity),inv_mul_le_iff₀ e,mul_one]
    by_cases b : n = 0
    · simpa [b] using e.le
    have x := Nat.pos_of_ne_zero b
    have y := Real.log_le_log (show 0 < (n:ℝ) by positivity) (Nat.cast_le.mpr h)
    unfold level;linarith
  | prime => rw [base,prime_val];split <;> simp

set_option maxHeartbeats 1600000 in
def piece (H N : ℕ) (D₀ : Kind) (s t : ℕ) : AF :=
  strip (Moving.limit H) (short s t (D₀.base N))

set_option maxHeartbeats 1600000 in
theorem piece_apply (H N : ℕ) (D₀ : Kind) (s t n : ℕ) :
    piece H N D₀ s t n = if n ∈ Ioc s t then
      (if Model.rough (Moving.limit H) 1 1 n then D₀.base N n else 0) else 0 := by
  rw [piece,←short_strip,short_apply,strip_value]

set_option maxHeartbeats 1600000 in
theorem piece_ne (h : piece H N D₀ s t n ≠ 0) :
    n ∈ Ioc s t ∧ Model.rough (Moving.limit H) 1 1 n ∧ D₀.base N n ≠ 0 := by
  rw [piece_apply] at h
  split_ifs at h <;> first | contradiction | exact ⟨‹_›,‹_›,h⟩

set_option maxHeartbeats 1600000 in
theorem piece_cap (H : ℕ) (D₀ : Kind) (s : ℕ) (h : t ≤ 16*N) :
    Bound 0 (piece H N D₀ s t) := by
  refine .of_ne fun n v => ?_
  obtain ⟨e,w,_⟩ := piece_ne v
  rw [piece_apply,ite_eq_left e,ite_eq_left w,pow_zero]
  exact D₀.cap ((mem_Ioc.mp e).2.trans h)

set_option maxHeartbeats 1600000 in
theorem Light.of_strand (s : ∀ n, G n ≠ 0 → n ∈ Ioc U (2*U))
    (g : Cut.strand (2*U) (Moving.limit H) 0 (fun n => G n))
    (w : ∀ n, G n ≠ 0 → Model.rough (Moving.limit H) 1 1 n) : Light H U G := by
  refine ⟨s,⟨g,fun n _ e => (mem_Ioc.mp (s n (by simpa using e))).1⟩,?_⟩
  intro n y p hp a
  simpa using ((Wedge.all_factors (positive y)).mp (w n y)) _ hp a

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabStrand
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

variable {D₀ : Kind}

set_option maxHeartbeats 1600000 in
theorem atom_eq (n Z : ℕ) (f : ℕ → ℂ) (g : ℕ → ℝ) :
    Cut.atom Z f g 0 n = if Model.rough Z 1 1 n then
    (g n:ℂ) * Real.log n * f n else 0 := by
  simp only [Cut.atom,Wedge.tone,Twist.iv,Complex.ofReal_zero,zero_mul,Complex.cpow_zero,
    one_mul,Cut.logMul,Cut.mask,Wedge.filtered]
  split <;> simp [mul_assoc]

set_option maxHeartbeats 1600000 in
theorem tag_represent (v : D₀ ≠ .prime) (N : ℕ) :
    ∃ (f : ℕ → ℂ) (z : ℂ) (g : ℕ → ℝ), Cut.Data f z ∧ Cut.Attenuate g ∧
    ∀ n ≥ 2, (D₀.base N n:ℂ) = (g n:ℂ)*Real.log n*f n := by
  have m {n : ℕ} (h : 2 ≤ n) :
      (Wedge.ilWeight n:ℂ) * Real.log n = 1 := by
    have l := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast (show 1 < n from h))
    rw [Wedge.ilWeight,max_eq_right h,Complex.ofReal_inv,inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr l.ne')]
  cases D₀ with
  | prime => contradiction
  | one =>
    refine ⟨_,_,_,Cut.ones,Cut.inverse,fun n h => ?_⟩
    rw [m h];simp [Kind.base,zeta_apply,show n ≠ 0 by omega]
  | mu =>
    refine ⟨_,_,_,Cut.signs,Cut.inverse,fun n h => ?_⟩
    rw [m h,one_mul,Wedge.mob,←Complex.ofReal_intCast]
    rfl
  | logw =>
    have e := level_pos N
    have q := inv_le_one_of_one_le₀ (level_ge N)
    refine ⟨_,_,_,Cut.ones,Cut.constant (by positivity : 0 ≤ (level N)⁻¹)
      (by linarith),fun n _ => ?_⟩
    rw [mul_one,Kind.base,scale_apply,log_apply,Complex.ofReal_mul]

set_option maxHeartbeats 1600000 in
theorem real_piece (v : Moving.limit H ≤ s) :
    (fun n => (piece H N .prime s t n:ℂ)) = Dispersion.primeCut s t := by
  ext n
  simp only [piece_apply,Kind.base,prime_val,Dispersion.primeCut]
  by_cases e : n ∈ Ioc s t
  · by_cases p : n.Prime
    · have z : Model.rough (Moving.limit H) 1 1 n := by
        rw [Wedge.all_factors p.pos]
        intro q b d
        rw [(Nat.prime_dvd_prime_iff_eq b p).mp d,pow_one,pow_one]
        exact v.trans_lt (mem_Ioc.mp e).1
      simp [e,p,z]
    simp [e,p]
  simp [e]

set_option maxHeartbeats 1600000 in
theorem piece_light (d : Kind) (y : 0 < U) (lo : U ≤ s) (up : s ≤ t) (top : t ≤ 2*U)
    (cap : t ≤ 16*N) (u : Moving.limit H ≤ s) : Light H U (piece H N d s t) := by
  refine .of_strand (fun n h => Ioc_subset_Ioc lo top (piece_ne h).1) ?_
    (fun n h => (piece_ne h).2.1)
  refine ⟨s,t,y.trans_le lo,up,top,?_⟩
  by_cases p : d = .prime
  · subst d; exact .inl (real_piece u)
  obtain ⟨f,z,g,k,w,e⟩ := tag_represent p N
  have v (n) (r : n ∈ Ioc s t) :
      (piece H N d s t n:ℂ) = Cut.atom (Moving.limit H) f g 0 n := by
    have q := (mem_Ioc.mp r).1
    rw [piece_apply,ite_eq_left r,atom_eq]
    split
    · exact e _ (by omega)
    simp
  refine .inr ⟨f,z,g,0,k,w,by simp,fun n r => ?_,?_⟩
  · rw [← v n r,Complex.norm_real,Real.norm_eq_abs]
    simpa using piece_cap H d s cap n
  funext n
  rw [Cut.part]
  split
  · exact v _ ‹_›
  simp [piece_apply,‹n ∉ Ioc s t›]

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabMask
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

set_option maxHeartbeats 1600000 in
def mask (Z d : ℕ) : ℝ := if d ∣ Z.factorial then ((moebius d : ℤ):ℝ) else 0

set_option maxHeartbeats 1600000 in
theorem mask_bound (Z d : ℕ) : |mask Z d| ≤ 1 := by
  rw [mask]
  split
  · exact_mod_cast (abs_moebius_le_one (n:=d))
  simp

set_option maxHeartbeats 1600000 in
theorem mask_small (e : mask Z d ≠ 0) : d ≤ Z^#d.primeFactors := by
  have u : d ∣ Z.factorial := by
    by_contra z
    simp [mask,z] at e
  have p : Squarefree d := by
    by_contra z
    simp [mask,u,moebius_eq_zero_of_not_squarefree z] at e
  refine (Nat.prod_primeFactors_of_squarefree p).symm.le.trans (prod_le_pow_card _ _ _ ?_)
  intro i t
  exact (Nat.mem_primeFactors.mp t).1.dvd_factorial.mp ((Nat.mem_primeFactors.mp t).2.1.trans u)

set_option maxHeartbeats 1600000 in
theorem mask_all (p : 0 < n) (Z : ℕ) : (∑ d ∈ n.divisors, mask Z d) =
    if Model.rough Z 1 1 n then 1 else 0 := by
  have r : Model.rough Z 1 1 n ↔ n.gcd Z.factorial = 1 := by
    rw [Wedge.all_factors p,←Nat.coprime_iff_gcd_eq_one]
    simp only [pow_one]
    constructor
    · intro h
      by_contra v
      obtain ⟨q,e,t,y⟩ := Nat.Prime.not_coprime_iff_dvd.mp v
      exact (h _ e t).not_ge (e.dvd_factorial.mp y)
    intro h q e t
    by_contra! z
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,e,t,e.dvd_factorial.mpr z⟩) h
  have y := Nat.gcd_pos_of_pos_left Z.factorial p
  have j : {d ∈ n.divisors | d ∣ Z.factorial} = (n.gcd Z.factorial).divisors := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,y.ne',p.ne']
  unfold mask
  rw [←sum_filter,j]
  simp only [r]
  have s := congrArg (fun F : AF => F (n.gcd Z.factorial))
    (coe_moebius_mul_coe_zeta (R:=ℝ))
  change ((moebius : AF)*unitAF) (n.gcd Z.factorial) =
    (1:AF) (n.gcd Z.factorial) at s
  rw [conv] at s
  have v : (1:AF) (n.gcd Z.factorial) = if n.gcd Z.factorial = 1 then 1 else 0 := by
    by_cases t : n.gcd Z.factorial = 1 <;> simp [t]
  rw [←v,←s]
  exact sum_congr rfl fun i g => by rw [zeta_apply,ite_eq_right (dvd_part g).2.1.ne',mul_one];rfl

set_option maxHeartbeats 1600000 in
def stop (N : ℕ) := ⌊(N:ℝ)^(0.004:ℝ)⌋₊

set_option maxHeartbeats 1600000 in
theorem stop_le (N : ℕ) : (stop N:ℝ) ≤ (N:ℝ)^(0.004:ℝ) :=
  Nat.floor_le (by positivity)

set_option maxHeartbeats 1600000 in
theorem primes_count (e : Scale N H) (v : 2 + 2000*b ≤ Real.log (Real.log H))
    (r : 0 < d) (c : tau d ≤ Real.log N^b) :
    (#d.primeFactors:ℝ) ≤ 0.002 * Real.log (Real.log H)^2 := by
  have t : (2:ℝ)^#d.primeFactors ≤ Real.log N^b :=
    (show (2:ℝ)^#d.primeFactors ≤ tau d by unfold tau;exact_mod_cast Euler.pf_count r).trans c
  have y := Real.log_le_log (by positivity) t
  rw [Real.log_pow,Real.log_pow] at y
  have l := pos e.large
  have j := Real.log_le_log (pos e.big)
    (show Real.log N ≤ 2*Real.log H by linarith only [l,e.hi])
  rw [Real.log_mul (by norm_num) l.ne'] at j
  have f : 0 ≤ Real.log (Real.log H) := by linarith
  have z : Real.log (Real.log N) ≤ 2*Real.log (Real.log H) := by
    linarith [Real.log_two_lt_d9]
  have w := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg b)
  have a := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg #d.primeFactors)
  nlinarith only [mul_le_mul_of_nonneg_right v f,f,w,y,a,sq_nonneg (Real.log (Real.log H))]

set_option maxHeartbeats 1600000 in
theorem mask_tail (e : Scale N H) (v : 2 + 2000*b ≤ Real.log (Real.log H))
    (r : 0 < d) (c : tau d ≤ Real.log N^b) (t : mask (Moving.limit H) d ≠ 0) :
    d ≤ stop N := by
  have w : (Moving.limit H:ℝ) ≤
      Real.exp (Real.log H/Real.log (Real.log H)^2) :=
    Nat.floor_le (by unfold ablRoughCutoff;positivity)
  have g := pow_le_pow_left₀ (Nat.cast_nonneg _) w #d.primeFactors
  refine Nat.le_floor (le_trans (Nat.cast_le.mpr (mask_small t)) ?_)
  rw [Nat.cast_pow]
  refine g.trans ?_
  have a := e.big
  have x : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [←Real.exp_nat_mul,Real.rpow_def_of_pos x,Real.exp_le_exp,←mul_div_assoc,
    div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log (Real.log H)))]
  have i := primes_count e v r c
  have y : Real.log H ≤ 2*Real.log N := by linarith only [e.lo,pos e.large]
  linarith only [mul_le_mul_of_nonneg_right i (pos e.large).le,
    mul_le_mul_of_nonneg_right y (sq_nonneg (Real.log (Real.log H)))]

set_option maxHeartbeats 1600000 in
theorem mask_event (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {H}, Scale N H → ∀ {n}, 0 < n → tau n ≤ Real.log N^b →
      (∑ d ∈ box (stop N), if d ∣ n then mask (Moving.limit H) d else 0) =
      if Model.rough (Moving.limit H) 1 1 n then 1 else 0 := by
  filter_upwards [extend_scale ((Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually_ge_atTop
    (2+2000*b))] with N u H h n p r
  rw [←mask_all p,←sum_filter]
  refine sum_subset (fun d g => Nat.mem_divisors.mpr ⟨(mem_filter.mp g).2,p.ne'⟩) ?_
  intro d g y
  by_contra z
  have a := dvd_part g
  exact y (mem_filter.mpr ⟨mem_Icc.mpr ⟨a.1,mask_tail h (u h) a.1
    (a.2.2.1.trans r) z⟩,(Nat.mem_divisors.mp g).1⟩)

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabGrid
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus

set_option maxHeartbeats 1600000 in
def width (Q s t r : ℕ) := (t-s-r+(Q-1))/Q

set_option maxHeartbeats 1600000 in
theorem width_eq (v : 0 < Q) (s t i r : ℕ) : i < width Q s t r ↔ s+1+r+Q*i ≤ t := by
  rw [width,Nat.lt_div_iff_mul_lt v,Nat.add_sub_cancel,mul_comm]
  omega

set_option maxHeartbeats 1600000 in
theorem ap_split (v : 0 < Q) (s t : ℕ) (A : ℕ → ℂ) :
    ∑ n ∈ Ioc s t, A n =
      ∑ r ∈ range Q, ∑ i ∈ range (width Q s t r), A (s+1+r+Q*i) := by
  rw [sum_sigma' (σ:=fun _ => ℕ) (range Q) (fun r => range (width Q s t r))
    (fun r i => A (s+1+r+Q*i))]
  have y (n) (h : n ∈ Ioc s t) :
      s+1+(n-(s+1)) % Q + Q*((n-(s+1))/Q)=n := by
    rw [add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (mem_Ioc.mp h).1]
  refine sum_bij' (fun n _ => ⟨(n-(s+1)) % Q,(n-(s+1))/Q⟩)
    (fun x _ => s+1+x.1+Q*x.2) ?_ ?_ y ?_ (by intro n h;rw [y n h])
  · intro n h
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt _ v),mem_range.mpr
      ((width_eq v _ _ _ _).mpr ((y n h).le.trans (mem_Ioc.mp h).2))⟩
  · intro x h
    exact mem_Ioc.mpr ⟨by omega,(width_eq v _ _ _ _).mp (mem_range.mp (mem_sigma.mp h).2)⟩
  rintro ⟨r,i⟩ h
  have p : r < Q := mem_range.mp (mem_sigma.mp h).1
  dsimp only
  rw [add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p,
    Nat.add_mul_div_left _ _ v,Nat.div_eq_of_lt p,zero_add]

set_option maxHeartbeats 1600000 in
theorem ap_both (v : 0 < Q) (s t l b : ℕ) (A : ℕ → ℕ → ℂ) :
    ∑ n ∈ Ioc s t, ∑ m ∈ Ioc l b, A n m =
      ∑ r ∈ range Q, ∑ u ∈ range Q, ∑ i ∈ range (width Q s t r),
        ∑ j ∈ range (width Q l b u), A (s+1+r+Q*i) (l+1+u+Q*j) := by
  rw [ap_split v]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => ap_split v _ _ _

set_option maxHeartbeats 1600000 in
structure Gentle (f : ℕ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ f n
  cap : ∀ n, f n ≤ 1
  mono : Monotone f

set_option maxHeartbeats 1600000 in
theorem Gentle.along (h : Gentle f) (p q : ℕ) :
    Gentle (fun i => f (p+q*i)) :=
  ⟨fun _ => h.nn _,fun _ => h.cap _,fun _ _ v =>
    h.mono (Nat.add_le_add_left (Nat.mul_le_mul_left q v) p)⟩

set_option maxHeartbeats 1600000 in
theorem ap_mask (Q c u v e : ℕ) (F : ℕ → ℂ) (i j : ℕ) :
    (if e*(u+Q*i)*(v+Q*j) % Q = c then F (e*(u+Q*i)*(v+Q*j)) else 0) =
    if e*u*v % Q = c then F (e*(u+Q*i)*(v+Q*j)) else 0 := by
  have z : e*(u+Q*i)*(v+Q*j) % Q = e*u*v % Q := by
    rw [Nat.mul_mod, Nat.add_mul_mod_self_left, Nat.mul_mod e (u+_),
      Nat.add_mul_mod_self_left,←Nat.mul_mod e u Q,←Nat.mul_mod]
  rw [z]

set_option maxHeartbeats 1600000 in
theorem ap_cost (Q : ℕ) (F : ℕ → ℂ) (c e u v l m : ℕ)
    (A : ‖∑ i ∈ range l, ∑ j ∈ range m, (f i:ℂ)*(g j:ℂ)*
      F (e*(u+Q*i)*(v+Q*j))‖ ≤ x) :
    ‖∑ i ∈ range l, ∑ j ∈ range m, (f i:ℂ)*(g j:ℂ)*
      (if e*(u+Q*i)*(v+Q*j) % Q = c then F (e*(u+Q*i)*(v+Q*j)) else 0)‖ ≤ x := by
  simp_rw [ap_mask Q c u v e F]
  by_cases p : e*u*v % Q=c
  · simpa only [ite_eq_left p] using A
  simp only [ite_eq_right p,mul_zero,sum_const_zero,norm_zero]
  exact (norm_nonneg _).trans A

set_option maxHeartbeats 1600000 in
theorem interval_cost (Q : ℕ) (q : 0 < Q) (F : ℕ → ℂ) (x : ℝ) (c e s t l b : ℕ)
    (h : ∀ u v m n (f g : ℕ → ℝ), Gentle f → Gentle g →
     ‖∑ i ∈ range m, ∑ j ∈ range n, (f i:ℂ)*(g j:ℂ)*F (e*(u+Q*i)*(v+Q*j))‖ ≤ x)
    (A : Gentle f) (B : Gentle g) :
    ‖∑ i ∈ Ioc s t, ∑ j ∈ Ioc l b, (f i:ℂ)*(g j:ℂ)*
      (if e*i*j % Q = c then F (e*i*j) else 0)‖ ≤ (Q:ℝ)^2 * x := by
  rw [ap_both q,sq,mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  have w (x : ℝ) : (Q:ℝ)*x = ∑ _ ∈ range Q, x := by simp
  rw [w]
  refine sum_le_sum fun r _ => ?_
  rw [w]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  exact ap_cost Q F c e _ _ _ _ (h (s+1+r) (l+1+u) _ _ _ _ (A.along _ _) (B.along _ _))

set_option maxHeartbeats 1600000 in
theorem gentle_box (A : Gentle f) (B : Gentle g) (R : Beam N a) (c e s t l b : ℕ) :
    ‖∑ i ∈ Ioc s t, ∑ j ∈ Ioc l b, (f i:ℂ)*(g j:ℂ)*
      residue R c (e*i*j)‖ ≤ (W:ℝ)^2 * Beam.wealth N := by
  refine interval_cost W W_pos R.profile (Beam.wealth N) c e s t l b ?_ A B
  intro u v m n f g A₁ B₁
  refine (R.long_bound u v m n e A₁.nn B₁.nn A₁.mono B₁.mono).trans ?_
  apply mul_le_of_le_one_left (Beam.wealth_nn _)
  exact (mul_le_of_le_one_left (B₁.nn _) (A₁.cap _)).trans (B₁.cap _)

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabBar
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

set_option maxHeartbeats 1600000 in
structure Bar where
  s : ℕ
  t : ℕ
  g : ℕ → ℝ
  good : Gentle g

namespace Bar
variable {A B : Bar}

set_option maxHeartbeats 1600000 in
def make (B : Bar) (w : ℕ → ℝ) : AF :=
  ⟨fun n => if n ∈ Ioc B.s B.t then w n * B.g n else 0,by simp⟩

set_option maxHeartbeats 1600000 in
def full (B : Bar) (H : ℕ) : AF :=
  B.make (fun n => if Model.rough (Moving.limit H) 1 1 n then 1 else 0)
set_option maxHeartbeats 1600000 in
def fast (B : Bar) (H N : ℕ) : AF :=
  B.make fun n => ∑ d ∈ box (stop N), if d ∣ n then mask (Moving.limit H) d else 0

set_option maxHeartbeats 1600000 in
theorem make_eq (B : Bar) (w : ℕ → ℝ) (n) : B.make w n =
    if n ∈ Ioc B.s B.t then w n * B.g n else 0 := rfl
set_option maxHeartbeats 1600000 in
theorem mem (r : B.make w n ≠ 0) : n ∈ Ioc B.s B.t := by
  by_contra v
  simp [make_eq,v] at r

set_option maxHeartbeats 1600000 in
theorem gentle_bound (B : Bar) (n) : |B.g n| ≤ 1 := by
  rw [abs_of_nonneg (B.good.nn n)]; exact B.good.cap n

set_option maxHeartbeats 1600000 in
theorem full_bound (B : Bar) (H) : Bound 1 (B.full H) := by
  refine Bound.of_ne fun n r => ?_
  have v := mem r
  rw [full,make_eq,ite_eq_left v,pow_one]
  refine le_trans ?_ (tau_ge (positive r))
  split
  · rw [one_mul];exact B.gentle_bound _
  simp

set_option maxHeartbeats 1600000 in
theorem cheap (Z N : ℕ) (p : 0 < n) :
    |∑ d ∈ box (stop N), if d ∣ n then mask Z d else 0| ≤ tau n := by
  rw [←sum_filter]
  have u : {d ∈ box (stop N) | d ∣ n} ⊆ n.divisors :=
    fun d y => Nat.mem_divisors.mpr ⟨(mem_filter.mp y).2,p.ne'⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 (fun i _ => mask_bound _ i)).trans ?_
  simpa only [nsmul_eq_mul,mul_one,tau] using Nat.cast_le (α:=ℝ) |>.mpr (card_le_card u)

set_option maxHeartbeats 1600000 in
theorem fast_bound (B : Bar) (H N) : Bound 1 (B.fast H N) := by
  refine Bound.of_ne fun n r => ?_
  have v := mem r
  have p := positive r
  rw [fast,make_eq,ite_eq_left v,pow_one,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (B.gentle_bound n)).trans (cheap _ _ p)

set_option maxHeartbeats 1600000 in
def Good (H N b : ℕ) : Prop :=
  ∀ {n}, 0 < n → tau n ≤ Real.log N^b →
    (∑ d ∈ box (stop N), if d ∣ n then mask (Moving.limit H) d else 0) =
    if Model.rough (Moving.limit H) 1 1 n then 1 else 0

set_option maxHeartbeats 1600000 in
theorem agree (v : Good H N b) (B : Bar) (u : 0 < n) (h : tau n ≤ Real.log N^b) :
    B.full H n = B.fast H N n := by
  rw [full,fast,make_eq,make_eq,v u h]

set_option maxHeartbeats 1600000 in
def single : Bar := ⟨0,1,fun _ => 1,⟨fun _ => zero_le_one,fun _ => le_rfl,monotone_const⟩⟩
set_option maxHeartbeats 1600000 in
theorem single_val (H) : single.full H = 1 := by
  ext n
  have y : Model.rough (Moving.limit H) 1 1 1 := .inl rfl
  by_cases t : n=1
  · simp [full,make_eq,single,t,y]
  rw [full,make_eq,ite_eq_right (show n ∉ Ioc single.s single.t by simp [single];omega)]
  simp [t]

end Bar

set_option maxHeartbeats 1600000 in
theorem log_gentle (N : ℕ) :
    Gentle (fun n => min 1 ((level N)⁻¹ * Real.log n)) := by
  have v := level_pos N
  refine ⟨fun n => le_min zero_le_one (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)),
    fun n => min_le_left _ _,fun i j r => min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_
      (by positivity))⟩
  by_cases z : i = 0
  · simp only [z,Nat.cast_zero,Real.log_zero];exact Real.log_natCast_nonneg _
  have h := Nat.pos_of_ne_zero z
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr r)

set_option maxHeartbeats 1600000 in
theorem long_bar {d : Kind} (g : d.long) (v : t ≤ 16*N) (s H : ℕ) :
    ∃ B : Bar, B.s=s ∧ B.t=t ∧ piece H N d s t = B.full H := by
  rcases g with rfl|rfl
  · refine ⟨⟨s,t,fun _ => 1,⟨fun _ => zero_le_one,fun _ => le_rfl,monotone_const⟩⟩,rfl,rfl,?_⟩
    ext n
    rw [piece_apply,Bar.full,Bar.make_eq]
    by_cases y : n ∈ Ioc s t
    · have a := (mem_Ioc.mp y).1
      simp [y,Kind.base,zeta_apply,show n≠0 by omega]
    simp [y]
  refine ⟨⟨s,t,_,log_gentle N⟩,rfl,rfl,?_⟩
  ext n
  rw [piece_apply,Bar.full,Bar.make_eq]
  by_cases y : n ∈ Ioc s t
  · have e := (le_abs_self _).trans (Kind.logw.cap ((mem_Ioc.mp y).2.trans v))
    rw [Kind.base,scale_apply,log_apply] at e
    simp only [y,ite_true,Kind.base,scale_apply,log_apply,min_eq_right e]
    split <;> simp
  simp [y]

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabDual
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

set_option maxHeartbeats 1600000 in
theorem divide (p : 0 < d) (s t : ℕ) (K : ℕ → ℂ) :
    (∑ n ∈ Ioc s t with d ∣ n, K n) = ∑ i ∈ Ioc (s/d) (t/d), K (d*i) := by
  symm
  refine sum_bij' (fun i _ => d*i) (fun n _ => n/d) ?_ ?_
    (fun i _ => Nat.mul_div_cancel_left i p)
    (fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2) (by intros;rfl)
  · intro i h
    obtain ⟨u,v⟩ := mem_Ioc.mp h
    rw [Nat.div_lt_iff_lt_mul p,mul_comm] at u
    rw [Nat.le_div_iff_mul_le p,mul_comm] at v
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨u,v⟩,dvd_mul_right _ _⟩
  intro n h
  obtain ⟨u,v⟩ := mem_filter.mp h
  rw [mem_Ioc,Nat.div_lt_iff_lt_mul p,Nat.le_div_iff_mul_le p,mul_comm,Nat.mul_div_cancel' v]
  exact mem_Ioc.mp u

set_option maxHeartbeats 1600000 in
theorem Bar.expand (B : Bar) (H N : ℕ) (K : ℕ → ℂ) :
    (∑ n ∈ Ioc B.s B.t, (B.fast H N n:ℂ)*K n) =
      ∑ d ∈ box (stop N), (mask (Moving.limit H) d:ℂ) *
        ∑ i ∈ Ioc (B.s/d) (B.t/d), (B.g (d*i):ℂ)*K (d*i) := by
  simp only [fast,make_eq]
  have u (n : ℕ) (y : n ∈ Ioc B.s B.t) :
      (↑(if n ∈ Ioc B.s B.t then
        (∑ d ∈ box (stop N), if d ∣ n then mask (Moving.limit H) d else 0)*B.g n else (0:ℝ)):ℂ)*K n =
      ∑ d ∈ box (stop N), if d ∣ n then (mask (Moving.limit H) d:ℂ)*((B.g n:ℂ)*K n) else 0 := by
    rw [ite_eq_left y,Complex.ofReal_mul,Complex.ofReal_sum,sum_mul,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    split <;> simp [mul_assoc]
  rw [sum_congr rfl u,sum_comm]
  refine sum_congr rfl fun d t => ?_
  rw [←sum_filter,←mul_sum,divide (mem_Icc.mp t).1]

set_option maxHeartbeats 1600000 in
theorem Bar.control (B : Bar) (H N : ℕ) (K : ℕ → ℂ) (_v : 0 ≤ x)
    (h : ∀ d ∈ box (stop N), ‖∑ i ∈ Ioc (B.s/d) (B.t/d), (B.g (d*i):ℂ)*K (d*i)‖ ≤ x) :
    ‖∑ n ∈ Ioc B.s B.t, (B.fast H N n:ℂ)*K n‖ ≤ (stop N:ℝ)*x := by
  rw [expand]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [←card_box (stop N),←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun d t => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mask_bound _ d)).trans (h _ t)

set_option maxHeartbeats 1600000 in
theorem Bar.along (B : Bar) (d : ℕ) : Gentle (fun i => B.g (d*i)) := by
  simpa only [zero_add] using B.good.along 0 d

set_option maxHeartbeats 1600000 in
theorem Bar.dual (A B : Bar) (H : ℕ) (R : Beam N a) (c e : ℕ) :
    ‖∑ n ∈ Ioc A.s A.t, ∑ m ∈ Ioc B.s B.t, (A.fast H N n:ℂ)*(B.fast H N m:ℂ)*
        residue R c (e*n*m)‖ ≤ (stop N:ℝ)^2*((W:ℝ)^2*Beam.wealth N) := by
  have v := Beam.wealth_nn N
  simp_rw [mul_assoc (G:=ℂ),←mul_sum]
  rw [sq,mul_assoc]
  refine A.control H N (fun n => ∑ m ∈ Ioc B.s B.t, (B.fast H N m:ℂ)*residue R c (e*n*m)) (by positivity) (fun d _ => ?_)
  simp_rw [mul_sum]
  rw [sum_comm]
  have eq (m i) : (A.g (d*i):ℂ)*((B.fast H N m:ℂ)*residue R c (e*(d*i)*m)) =
      (B.fast H N m:ℂ)*((A.g (d*i):ℂ)*residue R c (e*(d*i)*m)) := mul_left_comm _ _ _
  simp_rw [eq,←mul_sum]
  refine B.control H N (fun m => ∑ i ∈ Ioc (A.s/d) (A.t/d), (A.g (d*i):ℂ)*residue R c (e*(d*i)*m)) (by positivity) (fun r _ => ?_)
  simp_rw [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (gentle_box (A.along d) (B.along r) R c (e*d*r)
    (A.s/d) (A.t/d) (B.s/r) (B.t/r))
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show e*(d*i)*(r*j) = e*d*r*i*j by ring]
  ring

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabTriple
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

variable {A B : Bar}

set_option maxHeartbeats 1600000 in
structure Large (N X : ℕ) (F : AF) (A B : Bar) : Prop where
  xp : 0 < X
  small : (X:ℝ) ≤ (N:ℝ)^(0.04:ℝ)
  top : X * (A.t*B.t) ≤ 16*N
  support : ∀ n, F n ≠ 0 → n ≤ X

set_option maxHeartbeats 1600000 in
theorem Large.sum (v : Large N X F A B) (R : Beam N a) (H c : ℕ) :
    pay R c (F*(A.fast H N * B.fast H N)) = ∑ m ∈ box X, (F m:ℂ) *
      ∑ i ∈ Ioc A.s A.t, ∑ j ∈ Ioc B.s B.t, (A.fast H N i:ℂ)*(B.fast H N j:ℂ)*
          residue R c (m*i*j) := by
  have y {i j} (l : A.fast H N i ≠ 0) (r : B.fast H N j ≠ 0) : i*j ≤ A.t*B.t :=
    Nat.mul_le_mul (mem_Ioc.mp (Bar.mem l)).2 (mem_Ioc.mp (Bar.mem r)).2
  have w := (Nat.le_mul_of_pos_left _ v.xp).trans v.top
  have z (n) (p : (A.fast H N*B.fast H N) n ≠ 0) : n ≤ A.t*B.t := by
    obtain ⟨i,j,rfl,l,r⟩ := factor p
    exact y l r
  have x (n) (p : (A.fast H N*B.fast H N) n ≠ 0) : n ∈ box (16*N) :=
    mem_Icc.mpr ⟨positive p,(z n p).trans w⟩
  unfold pay
  rw [score_mul (fun n r => mem_Icc.mpr ⟨positive r,v.support n r⟩) x
    (fun m n q r => (Nat.mul_le_mul (v.support _ q) (z _ r)).trans v.top)]
  refine sum_congr rfl fun m _ => ?_
  have k := score_mul (F:=A.fast H N) (G:=B.fast H N) (Y:=16*N)
    (K:=fun i => residue R c (m*i)) (fun _ t => Bar.mem t) (fun _ t => Bar.mem t)
    (fun _ _ l r => (y l r).trans w)
  simp only [score,←mul_assoc (a:=m)] at k
  rw [←k,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

set_option maxHeartbeats 1600000 in
theorem Large.candidate (v : Large N X F A B) (g : Bound j F)
    (R : Beam N a) (H c : ℕ) :
    ‖pay R c (F*(A.fast H N * B.fast H N))‖ ≤
    (X:ℝ)*Dispersion.ht X^(2^j) * ((stop N:ℝ)^2*((W:ℝ)^2*Beam.wealth N)) := by
  rw [v.sum]
  refine (norm_sum_le _ _).trans ?_
  have p := Beam.wealth_nn N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Bad.moment X j) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun m _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (g m) (A.dual B H R c m) (norm_nonneg _) (pow_nonneg (tau_nn m) _)

set_option maxHeartbeats 1600000 in
theorem agree_large (v : Bar.Good H N b) (A B : Bar) (F : AF) (l : 0 < n)
    (q : tau n ≤ Real.log N^b) :
    (F*(A.full H*B.full H)) n = (F*(A.fast H N*B.fast H N)) n := by
  refine mul_local (fun _ _ => rfl) ?_
  intro i h
  refine mul_local ?_ ?_ <;> intro d u <;> apply Bar.agree v _ (dvd_part u).1 <;>
    exact ((dvd_part u).2.2.1.trans (tau_mono (Nat.mem_divisors.mp h).1 l)).trans q

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabLarge
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

open Dispersion
set_option maxHeartbeats 1600000 in
theorem mass_event (r : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {X : ℕ}, 0 < X → (X:ℝ) ≤ (N:ℝ)^(0.04:ℝ) →
      8 * ((X:ℝ)*ht X^r * ((stop N:ℝ)^2*(W:ℝ)^2)) ≤ (N:ℝ)^(1/20:ℝ) := by
  have g := W_pos
  filter_upwards [logSaving (2*r) (show (0:ℝ)<0.002 by norm_num)
    (show (0:ℝ)<8*(W:ℝ)^2 by positivity),log_event 100,eventually_gt_atTop 1]
    with N u l n X x b
  have p : (1:ℝ) ≤ N := by exact_mod_cast n.le
  have h : X ≤ N := Nat.cast_le (α:=ℝ) |>.mp
    (b.trans (Real.rpow_le_self_of_one_le p (by norm_num)))
  have v := pow_le_pow_left₀ (zero_le_one.trans (ht_ge X)) (ht_double n l x (by omega)) r
  rw [←pow_mul] at v
  have y := mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ 8*(W:ℝ)^2)
  calc
    _ = (X:ℝ) * (stop N:ℝ)^2 * (8*(W:ℝ)^2 * ht X^r) := by ring
    _ ≤ (N:ℝ)^(0.04:ℝ)*((N:ℝ)^(0.004:ℝ))^2*(N:ℝ)^(0.002:ℝ) := by
      have z := ht_ge X
      have z' := stop_le N
      have u' := y.trans u
      have d : 0 ≤ ht X := zero_le_one.trans z
      gcongr
    _ = _ := by
      have a := zero_lt_one.trans_le p
      rw [sq,←Real.rpow_add a,←Real.rpow_add a,←Real.rpow_add a]
      norm_num

set_option maxHeartbeats 1600000 in
theorem fast_event (k j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ} (R : Beam N a) (H c : ℕ) {X F A B},
    Large N X F A B → Bound j F →
    ‖pay R c (F*(A.fast H N * B.fast H N))‖ ≤ saving N k := by
  filter_upwards [mass_event (2^j),Box.log_pay k 2,eventually_gt_atTop 1]
    with N h v n a R H c X F A B x g
  refine (x.candidate g R H c).trans ?_
  have m := h x.xp x.small
  have y := v (cap N) (cap_pos (by omega)) (cap_le N)
  have u := mul_le_mul_of_nonneg_right m (Beam.wealth_nn N)
  rw [mul_assoc (a:=(8:ℝ))] at u
  rw [saving]
  unfold Beam.wealth at *
  linarith only [u,y]

set_option maxHeartbeats 1600000 in
theorem large_event (k j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a.natAbs ≤ N → ∀ (R : Beam N a) {H},
    Scale N H → ∀ c {X F A B}, Large N X F A B → Bound j F →
    ‖pay R c (F*(A.full H * B.full H))‖ ≤ saving N k := by
  obtain ⟨b,t⟩ := noise_card (k+1) (j+(1+1+1)+1) 1
  filter_upwards [t,fast_event (k+1) j,mask_event b,log_event 2]
    with N h v g l a p R H e c X F A B x q
  have r := h p R c _ (noiseless l (q.mul ((A.full_bound H).mul (B.full_bound H)))
    (q.mul ((A.fast_bound H N).mul (B.fast_bound H N)))
    (empty_subset (box (16*N))) (by simpa using save_nn N b)
    (fun _ w _ y => agree_large (g e) _ _ _ (mem_Icc.mp w).1 y))
  rw [pay_sub] at r
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add r (v R H c x q)).trans (save_two l e.big k))

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabSize
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

set_option maxHeartbeats 1600000 in
theorem scale_big (s : Scale N H) : (1:ℝ) < H := by exact_mod_cast s.large
set_option maxHeartbeats 1600000 in
theorem scale_pos (s : Scale N H) : (0:ℝ) < H := zero_lt_one.trans (scale_big s)
set_option maxHeartbeats 1600000 in
theorem scale_log (s : Scale N H) : 0 < Real.log H := pos s.large

set_option maxHeartbeats 1600000 in
theorem scale_dust (s : Scale N H) : (2:ℝ) ≤ (H:ℝ)^(0.00000001:ℝ) := by
  rw [Real.rpow_def_of_pos (scale_pos s),←Real.log_le_iff_le_exp (by norm_num)]
  linarith only [s.thin]

set_option maxHeartbeats 1600000 in
theorem scale_const (s : Scale N H) (t : 0.0000001 ≤ x) :
    (1024:ℝ) ≤ (H:ℝ)^x := by
  have g := pow_le_pow_left₀ (by norm_num) (scale_dust s) 10
  rw [← Real.rpow_mul_natCast (scale_pos s).le] at g
  exact (by norm_num : (1024:ℝ) ≤ 2^10).trans (g.trans
    (Real.rpow_le_rpow_of_exponent_le (scale_big s).le (by norm_num at t ⊢;exact t)))

set_option maxHeartbeats 1600000 in
theorem scale_times (s : Scale N H) (t : x+0.0000001 ≤ y) :
    1024*(H:ℝ)^x ≤ (H:ℝ)^y := by
  refine (mul_le_mul_of_nonneg_right (scale_const s (x:=0.0000001) le_rfl)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [←Real.rpow_add (scale_pos s)]
  exact Real.rpow_le_rpow_of_exponent_le (scale_big s).le (by linarith)

set_option maxHeartbeats 1600000 in
theorem scale_ineq (s : Scale N H) (t : 0 < m) :
    (H:ℝ)^x ≤ (m:ℝ) ↔ x ≤ r6Log H m := by
  rw [r6Log,le_div_iff₀ (scale_log s),Real.rpow_def_of_pos (scale_pos s),
    ←Real.le_log_iff_exp_le (by positivity),mul_comm]
set_option maxHeartbeats 1600000 in
theorem scale_rev (s : Scale N H) (t : 0 < m) :
    (m:ℝ) ≤ (H:ℝ)^x ↔ r6Log H m ≤ x := by
  rw [r6Log,div_le_iff₀ (scale_log s),Real.rpow_def_of_pos (scale_pos s),
    ←Real.log_le_iff_le_exp (by positivity),mul_comm]

set_option maxHeartbeats 1600000 in
def Middle (H U : ℕ) : Prop :=
  (H:ℝ)^(0.003:ℝ) ≤ U ∧ (U:ℝ) ≤ (H:ℝ)^(0.334:ℝ)

set_option maxHeartbeats 1600000 in
theorem Mid_pos (e : Scale N H) (v : Middle H U) : 1024 ≤ U :=
  Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_ofNat]
                               exact (scale_const e (by norm_num)).trans v.1)

set_option maxHeartbeats 1600000 in
theorem Mid_product (e : Scale N H) (y : Middle H U)
    (v : H ≤ 16*(m*(U+1))) : 4 ≤ m := by
  by_contra! b
  have r : (H:ℝ) ≤ 16*(m*(U+1)) := by exact_mod_cast v
  have z : (m:ℝ) ≤ 4 := by exact_mod_cast b.le
  have x := scale_times e (x:=0.334) (y:=1) (by norm_num)
  rw [Real.rpow_one] at x
  have w := Mid_pos e y
  have k : (1024:ℝ) ≤ U := by exact_mod_cast w
  nlinarith only [r,mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (U:ℝ)+1),y.2,x,k]

set_option maxHeartbeats 1600000 in
theorem as_product (e : Scale N H) (u : Middle H s) (low : H ≤ 16*(m*(s+1)))
    (high : m ≤ r) (width : 2*r ≤ 3*m) (w : s+1 ≤ t) (y : 2*t ≤ 3*(s+1))
    (top : r*t < H) (z : Moving.limit H ≤ s) (d : Kind)
    (v : ∀ i, F i ≠ 0 → m ≤ i ∧ i ≤ r ∧ Odd i) :
    Product H (m-1) s F (piece H N d s t) := by
  have p := Mid_product e u low
  have l := Mid_pos e u
  have b : 0 < s := by omega
  have x : t ≤ 16*N := (Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans
    (top.le.trans e.small)
  refine ⟨low.trans ?_,(Nat.mul_le_mul (by omega : m-1 ≤ r) (by omega : s ≤ t)).trans top.le,
    b,(scale_ineq e b).mp u.1,(scale_rev e b).mp u.2,?_,piece_light d b le_rfl
      (by omega) (by omega) x z,?_⟩
  · have j := Nat.mul_le_mul (show m ≤ 2*(m-1) by omega) (show s+1 ≤ 2*s by omega)
    linarith only [j,Nat.zero_le ((m-1)*s)]
  · intro i g
    obtain ⟨t,u,q⟩ := v i g
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,q⟩
  intro i j f g
  exact (Nat.mul_le_mul (v _ f).2.1 (mem_Ioc.mp (piece_ne g).1).2).trans_lt top

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabList
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment

set_option maxHeartbeats 1600000 in
structure Slot where
  kind : Kind
  s : ℕ
  t : ℕ
  deriving DecidableEq

set_option maxHeartbeats 1600000 in
structure Slot.Ready (N H : ℕ) (δ : ℝ) (P : Slot) : Prop where
  nonempty : P.s+1 ≤ P.t
  top : P.t ≤ 16*N
  narrow : (P.t:ℝ) ≤ (1+δ)*(P.s+1)
  light : ¬P.kind.long → (P.t:ℝ) ≤ (H:ℝ)^(0.334:ℝ)

set_option maxHeartbeats 1600000 in
def Slot.asAF (H N : ℕ) (P : Slot) : AF := piece H N P.kind P.s P.t

set_option maxHeartbeats 1600000 in
def lo (T : List Slot) := (T.map (fun u => u.s+1)).prod
set_option maxHeartbeats 1600000 in
def hi (T : List Slot) := (T.map Slot.t).prod
set_option maxHeartbeats 1600000 in
def val (H N : ℕ) (T : List Slot) : AF := (T.map (Slot.asAF H N)).prod
set_option maxHeartbeats 1600000 in
def Ready (N H : ℕ) (δ : ℝ) (T : List Slot) := ∀ P ∈ T, Slot.Ready N H δ P

variable {A B T : List Slot} {P₀ : Slot} {δ : ℝ}
set_option maxHeartbeats 1600000 in
@[simp] theorem lo_nil : lo [] = 1 := rfl
set_option maxHeartbeats 1600000 in
@[simp] theorem hi_nil : hi [] = 1 := rfl
set_option maxHeartbeats 1600000 in
@[simp] theorem val_nil (H N : ℕ) : val H N [] = 1 := rfl
set_option maxHeartbeats 1600000 in
@[simp] theorem lo_cons (P : Slot) (T) : lo (P::T) = (P.s+1)*lo T := rfl
set_option maxHeartbeats 1600000 in
@[simp] theorem hi_cons (P : Slot) (T) : hi (P::T) = P.t*hi T := rfl
set_option maxHeartbeats 1600000 in
@[simp] theorem val_cons (H N : ℕ) (P : Slot) (T) :
    val H N (P::T) = piece H N P.kind P.s P.t * val H N T := rfl
set_option maxHeartbeats 1600000 in
@[simp] theorem lo_append (A B) : lo (A++B) = lo A*lo B := by simp [lo]
set_option maxHeartbeats 1600000 in
@[simp] theorem hi_append (A B) : hi (A++B) = hi A*hi B := by simp [hi]
set_option maxHeartbeats 1600000 in
@[simp] theorem val_append (H N : ℕ) (A B) : val H N (A++B) =
    val H N A*val H N B := by simp [val]

set_option maxHeartbeats 1600000 in
theorem Ready.head (v : Ready N H δ (P₀::T)) : Slot.Ready N H δ P₀ := v _ (by simp)
set_option maxHeartbeats 1600000 in
theorem Ready.tail (v : Ready N H δ (P₀::T)) : Ready N H δ T := fun _ u => v _ (.tail _ u)
set_option maxHeartbeats 1600000 in
theorem Ready.append (a : Ready N H δ A) (b : Ready N H δ B) : Ready N H δ (A++B) :=
  fun _ h => (List.mem_append.mp h).elim (a _) (b _)

set_option maxHeartbeats 1600000 in
theorem lo_pos (T : List Slot) : 0 < lo T := by
  induction T with
  | nil => simp
  | cons _ _ ih => exact Nat.mul_pos (Nat.succ_pos _) ih

set_option maxHeartbeats 1600000 in
theorem Ready.le (v : Ready N H δ T) : lo T ≤ hi T := by
  induction T with
  | nil => exact le_rfl
  | cons _ _ ih => exact Nat.mul_le_mul v.head.nonempty (ih v.tail)

set_option maxHeartbeats 1600000 in
theorem Ready.control (v : Ready N H δ T) : Bound T.length (val H N T) := by
  induction T with
  | nil => exact .one
  | cons p t ih =>
    simpa only [zero_add,List.length_cons,val_cons] using
      (piece_cap H p.kind p.s v.head.top).mul (ih v.tail)

set_option maxHeartbeats 1600000 in
theorem val_span (v : val H N T n ≠ 0) :
    lo T ≤ n ∧ n ≤ hi T ∧ Model.rough (Moving.limit H) 1 1 n := by
  induction T generalizing n with
  | nil =>
    have z : n = 1 := by by_contra g;simp [g] at v
    exact z.symm ▸ ⟨by simp,by simp,.inl rfl⟩
  | cons p t ih =>
    rw [val_cons] at v
    obtain ⟨i,k,rfl,y,z⟩ := factor v
    obtain ⟨e,r,_⟩ := piece_ne y
    obtain ⟨s,u⟩ := mem_Ioc.mp e
    obtain ⟨a,b,c⟩ := ih z
    exact ⟨Nat.mul_le_mul s a,Nat.mul_le_mul u b,
      (rough_factor _ (positive y) (positive z)).mpr ⟨r,c⟩⟩

set_option maxHeartbeats 1600000 in
theorem val_odd (z : 2 ≤ Moving.limit H) (v : val H N T n ≠ 0) : Odd n := by
  have x := (Wedge.all_factors (positive v)).mp (val_span v).2.2
  rw [←Nat.coprime_two_left,Nat.prime_two.coprime_iff_not_dvd]
  intro w
  exact z.not_gt (by simpa using x 2 Nat.prime_two w)

set_option maxHeartbeats 1600000 in
theorem Ready.ratio (v : Ready N H δ T) (q : 0 ≤ δ) :
    (hi T:ℝ) ≤ (1+δ)^T.length*lo T := by
  induction T with
  | nil => simp
  | cons p t ih =>
    rw [hi_cons,lo_cons,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,List.length_cons,
      pow_succ]
    exact (mul_le_mul v.head.narrow (ih v.tail) (by positivity) (by positivity)).trans_eq
      (by ring)

set_option maxHeartbeats 1600000 in
def Tiny (δ : ℝ) : Prop := 0 ≤ δ ∧ δ ≤ 1/32768

set_option maxHeartbeats 1600000 in
theorem ratio_bound (h : Tiny δ) (j : ℕ) : (1+δ)^j ≤ 1+2^(j+1)*δ := by
  obtain ⟨p,l⟩ := h
  induction j with
  | zero => simp; positivity
  | succ j ih =>
    rw [pow_succ (1+δ),pow_succ (2:ℝ) (j+1)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity : (0:ℝ) ≤ 1+δ)).trans ?_
    have w : (2:ℝ) ≤ 2^(j+1) := by simpa using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ j+1 by omega))
    have r : (0:ℝ) ≤ 1-δ := by linarith
    have a : 1 ≤ 2^(j+1)*(1-δ) :=
      le_trans (by linarith) (mul_le_mul_of_nonneg_right w r)
    linarith only [mul_le_mul_of_nonneg_right a p]

set_option maxHeartbeats 1600000 in
theorem Ready.ranged (v : Ready N H δ T) (w : T.length ≤ 12) (h : Tiny δ) :
    (hi T:ℝ) ≤ (1+8192*δ)*lo T := by
  refine (v.ratio h.1).trans (mul_le_mul_of_nonneg_right ((ratio_bound h _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right ?_ h.1) _)) (by positivity))
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_succ w)).trans (by norm_num)

set_option maxHeartbeats 1600000 in
theorem Ready.width (v : Ready N H δ T) (w : T.length ≤ 12) (h : Tiny δ) : 2*hi T ≤ 3*lo T := by
  have s := v.ranged w h
  have a := mul_le_mul_of_nonneg_right (show 1+8192*δ ≤ 3/2 by linarith [h.2])
    (Nat.cast_nonneg (α:=ℝ) (lo T))
  exact_mod_cast (show 2*(hi T:ℝ) ≤ 3*lo T by linarith)

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabSplit
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}

set_option maxHeartbeats 1600000 in
theorem permute (v : A.Perm B) (H N) :
    lo A = lo B ∧ hi A = hi B ∧ val H N A = val H N B :=
  ⟨(v.map _).prod_eq,(v.map _).prod_eq,(v.map _).prod_eq⟩

set_option maxHeartbeats 1600000 in
theorem Ready.permute (g : Ready N H δ A) (v : A.Perm B) : Ready N H δ B :=
  fun _ b => g _ (v.mem_iff.mpr b)

set_option maxHeartbeats 1600000 in
def Huge (H : ℕ) (P : Slot) : Prop := (H:ℝ)^(0.334:ℝ) < P.s

set_option maxHeartbeats 1600000 in
theorem Slot.Ready.wide (v : P₀.Ready N H δ) (h : Tiny δ) : 2*P₀.t ≤ 3*(P₀.s+1) := by
  have l := v.narrow
  have z := mul_le_mul_of_nonneg_right (show 1+δ ≤ 3/2 by linarith [h.2])
    (by positivity : 0 ≤ (P₀.s:ℝ)+1)
  exact_mod_cast (show 2*(P₀.t:ℝ) ≤ 3*((P₀.s:ℝ)+1) by linarith)

set_option maxHeartbeats 1600000 in
theorem Huge.long (g : Huge H P₀) (v : P₀.Ready N H δ) : P₀.kind.long := by
  by_contra z
  exact g.not_ge ((Nat.cast_le.mpr (Nat.le_of_succ_le v.nonempty)).trans (v.light z))

set_option maxHeartbeats 1600000 in
theorem Slot.Ready.small (v : P₀.Ready N H δ) (e : Scale N H) (h : Tiny δ)
    (r : ¬Middle H P₀.s) (m : ¬Huge H P₀) : (P₀.t:ℝ) ≤ (H:ℝ)^(0.0032:ℝ) := by
  have d : (P₀.s:ℝ) < (H:ℝ)^(0.003:ℝ) :=
    lt_of_not_ge fun i => r ⟨i,le_of_not_gt m⟩
  have g : 2*(P₀.t:ℝ) ≤ 3*((P₀.s:ℝ)+1) := by exact_mod_cast v.wide h
  have z := scale_const e (x:=0.003) (by norm_num)
  linarith only [d,g,z,scale_times e (x:=0.003) (y:=0.0032) (by norm_num)]

set_option maxHeartbeats 1600000 in
theorem pure_small (v : Ready N H δ T) (e : Scale N H) (h : Tiny δ)
    (r : ∀ P ∈ T, ¬Middle H P.s) (m : ∀ P ∈ T, ¬Huge H P) :
    (hi T:ℝ) ≤ ((H:ℝ)^(0.0032:ℝ))^T.length := by
  induction T with
  | nil => simp
  | cons p t ih =>
    rw [hi_cons,List.length_cons,pow_succ',Nat.cast_mul]
    exact mul_le_mul (v.head.small e h (r p (by simp)) (m p (by simp)))
      (ih v.tail (fun _ u => r _ (.tail _ u)) (fun _ u => m _ (.tail _ u)))
      (by positivity) (by positivity)

set_option maxHeartbeats 1600000 in
theorem all_tiny (v : Ready N H δ T) (e : Scale N H) (h : Tiny δ) (y : T.length ≤ 12)
    (r : ∀ P ∈ T, ¬Middle H P.s) (m : ∀ P ∈ T, ¬Huge H P) :
    (hi T:ℝ) ≤ (N:ℝ)^(0.04:ℝ) := by
  have t := pure_small v e h r m
  rw [←Real.rpow_mul_natCast (scale_pos e).le,Real.rpow_def_of_pos (scale_pos e)] at t
  have s : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt e.big
  refine t.trans ?_
  rw [Real.rpow_def_of_pos s,Real.exp_le_exp]
  have l : (T.length:ℝ) ≤ 12 := by exact_mod_cast y
  linarith only [e.lo,mul_le_mul_of_nonneg_left l (scale_log e).le,(scale_log e)]

set_option maxHeartbeats 1600000 in
theorem no_three {p q r : Slot} (e : Scale N H) (x : Huge H p) (y : Huge H q) (z : Huge H r)
    (u : lo (p::q::r::T) < H) : False := by
  have f (d : Slot) (k : Huge H d) : (H:ℝ)^(0.334:ℝ) ≤ (↑(d.s+1:ℕ):ℝ) :=
    k.le.trans (Nat.cast_le.mpr (Nat.le_succ _))
  have a : (1:ℝ) ≤ lo T := by exact_mod_cast lo_pos T
  have h : (lo (p::q::r::T):ℝ) < (H:ℝ) := by exact_mod_cast u
  simp only [lo_cons,Nat.cast_mul] at h
  have c : (H:ℝ)^(0.334:ℝ)*((H:ℝ)^(0.334:ℝ)*((H:ℝ)^(0.334:ℝ)*1)) < H :=
    lt_of_le_of_lt (mul_le_mul (f p x) (mul_le_mul (f q y) (mul_le_mul (f r z) a
      zero_le_one (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) h
  rw [mul_one,←Real.rpow_add (scale_pos e),←Real.rpow_add (scale_pos e)] at c
  exact c.not_ge (Real.self_le_rpow_of_one_le (scale_big e).le (by norm_num))

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabClassify
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}

set_option maxHeartbeats 1600000 in
structure Rectangle (N H : ℕ) (δ : ℝ) (T : List Slot) : Prop where
  ready : Ready N H δ T
  length : T.length ≤ 12
  bottom : H ≤ 16*lo T
  top : hi T < H

set_option maxHeartbeats 1600000 in
def Admits (N H : ℕ) (V : AF) :=
  ∃ (X : ℕ) (F : AF) (A B : Bar), V = F * (A.full H * B.full H) ∧ Large N X F A B ∧ Bound 12 F

set_option maxHeartbeats 1600000 in
def Middles (H : ℕ) (V : AF) :=
  ∃ (M U : ℕ) (F G : AF), V = F*G ∧ Product H M U F G ∧ Bound 12 F

set_option maxHeartbeats 1600000 in
theorem Rectangle.middle (v : Rectangle N H δ T) (e : Scale N H) (l : Tiny δ)
    (z : 2 ≤ Moving.limit H) (r : (Moving.limit H:ℝ) ≤ (H:ℝ)^(0.003:ℝ))
    (g : P₀ ∈ T) (y : Middle H P₀.s) : Middles H (val H N T) := by
  let J := T.erase P₀
  have f : T.Perm (P₀::J) := List.perm_cons_erase g
  obtain ⟨u,s,b⟩ := permute f H N
  have w := v.ready.permute f
  have c := w.tail
  have i : J.length ≤ 12 := by
    have t := f.length_eq
    rw [List.length_cons] at t
    have := v.length;omega
  refine ⟨lo J-1,P₀.s,val H N J,piece H N P₀.kind P₀.s P₀.t,?_,?_,c.control.up i⟩
  · rw [b,val_cons,mul_comm]
  refine as_product e y ?_ c.le (c.width i l) w.head.nonempty (w.head.wide l) ?_
    (Nat.cast_le.mp (r.trans y.1)) _ (fun _ k => ⟨(val_span k).1,(val_span k).2.1,val_odd z k⟩)
  · rw [mul_comm (lo J),←lo_cons,←u]
    exact v.bottom
  rw [mul_comm (hi J),←hi_cons,←s]
  exact v.top

set_option maxHeartbeats 1600000 in
theorem admits_if (v : Ready N H δ T) (e : Scale N H) (l : Tiny δ)
    (k : T.length ≤ 12) (n : ∀ P ∈ T, ¬Middle H P.s) (p : ∀ P ∈ T, ¬Huge H P)
    (A B : Bar) (x : hi T * (A.t*B.t) < H)
    (w : V = val H N T * (A.full H * B.full H)) : Admits N H V :=
  ⟨hi T,_,_,_,w,⟨(lo_pos T).trans_le v.le,all_tiny v e l k n p,x.le.trans e.small,
    fun _ r => (val_span r).2.1⟩,v.control.up k⟩

set_option maxHeartbeats 1600000 in
theorem remove_huge {p : Slot} (v : Ready N H δ T) (b : T.length ≤ 12)
    (n : ∀ P ∈ T, ¬Middle H P.s) (a : p ∈ T) (g : Huge H p) :
    ∃ (J : List Slot) (B : Bar), Ready N H δ J ∧ J.length ≤ 12 ∧
    (∀ P ∈ J, ¬Middle H P.s) ∧ p.t = B.t ∧ lo T=(p.s+1)*lo J ∧
    hi T=B.t*hi J ∧ val H N T=B.full H*val H N J := by
  obtain ⟨B,_,u,w⟩ := long_bar (g.long (v _ a)) (v _ a).top p.s H
  have f := List.perm_cons_erase a
  obtain ⟨y,s,t⟩ := permute f H N
  have m := (v.permute f).tail
  have k := f.length_eq
  rw [List.length_cons] at k
  refine ⟨T.erase p,B,m,by omega,fun _ r => n _ (List.mem_of_mem_erase r),u.symm,y,?_,?_⟩
  · rw [s,hi_cons,u]
  rw [t,val_cons,w]

set_option maxHeartbeats 1600000 in
theorem Rectangle.long (v : Rectangle N H δ T) (e : Scale N H) (l : Tiny δ)
    (n : ∀ P ∈ T, ¬Middle H P.s) : Admits N H (val H N T) := by
  by_cases t : ∀ P ∈ T, ¬Huge H P
  · refine admits_if v.ready e l v.length n t Bar.single Bar.single ?_ ?_
    · simpa [Bar.single] using v.top
    simp [Bar.single_val]
  push Not at t
  obtain ⟨p,w,h⟩ := t
  obtain ⟨I,A,r,s,m,_,x,y,z⟩ := remove_huge v.ready v.length n w h
  by_cases j : ∀ P ∈ I, ¬Huge H P
  · refine admits_if r e l s m j A Bar.single ?_ ?_
    · have a := v.top
      rw [y] at a
      simpa [Bar.single,mul_comm] using a
    rw [z,Bar.single_val,mul_one,mul_comm]
  push Not at j
  obtain ⟨q,b,f⟩ := j
  obtain ⟨J,B,o,u,c,_,x',y',z'⟩ := remove_huge r s m b f
  have d : ∀ P ∈ J, ¬Huge H P := by
    intro P a g
    have k := v.ready.le.trans_lt v.top
    rw [x,x',(permute (List.perm_cons_erase a) H N).1] at k
    exact no_three (T:=J.erase P) e h f g k
  refine admits_if o e l u c d A B ?_ ?_
  · have a := v.top
    rw [y,y',←mul_assoc,mul_comm] at a
    exact a
  rw [z,z',←mul_assoc,mul_comm]

set_option maxHeartbeats 1600000 in
def Sweep (R : Beam N a) (H c k : ℕ) : Prop :=
  ∀ {δ}, Tiny δ → ∀ {T}, Rectangle N H δ T → ‖pay R c (val H N T)‖ ≤ saving N k

set_option maxHeartbeats 1600000 in
theorem sweep_event (k : ℕ) :
    ∃ d, ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a ≠ 0 → a.natAbs ≤ N →
      ∀ (R : Beam N a), Medium R d → ∀ {H}, Scale N H → ∀ {c}, c ∈ units W →
        Sweep R H c k := by
  obtain ⟨d,q⟩ := product_event k 12
  refine ⟨d,?_⟩
  filter_upwards [q,large_event k 12,cutoff_event 1,extend_scale (Moving.cutoff_lt
    (show 0 < (0.003:ℝ) by norm_num)),log_event 2] with N x j g y b a u p R h H e c r δ t T v
  by_cases m : ∀ P ∈ T, ¬Middle H P.s
  · obtain ⟨X,F,A,B,w,l,z⟩ := v.long e t m
    rw [w]
    exact j p R e c l z
  push Not at m
  obtain ⟨P,f,n⟩ := m
  have z : 2 ≤ Moving.limit H := Nat.cast_le (α:=ℝ) |>.mp (by
    simpa only [Nat.cast_ofNat,pow_one] using b.trans (by simpa using g e))
  obtain ⟨M,U,F,G,w,l,k⟩ := v.middle e t z (y e).le f n
  rw [w]
  exact x u p R h e r l k

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabCell
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}
variable {u v w₀ : ℕ × ℕ}

set_option maxHeartbeats 1600000 in
def keyCell (k n : ℕ) : ℕ × ℕ := (Nat.log 2 n, (n*k)/2^(Nat.log 2 n))
set_option maxHeartbeats 1600000 in
def tiles (s t k : ℕ) := (Ioc s t).image (keyCell k)
set_option maxHeartbeats 1600000 in
def row (s t k : ℕ) (u : ℕ × ℕ) := (Ioc s t).filter fun n => keyCell k n = u

set_option maxHeartbeats 1600000 in
theorem key_mono {i : ℕ} (a : keyCell k i = keyCell k n) (h : i ≤ m) (z : m ≤ n) :
    keyCell k m = keyCell k n := by
  obtain ⟨p,b⟩ := Prod.mk.inj a
  have r := Nat.log_mono_right (b:=2) h
  have t := Nat.log_mono_right (b:=2) z
  have c : Nat.log 2 m = Nat.log 2 n := le_antisymm t (p ▸ r)
  unfold keyCell
  rw [c]
  congr 1
  rw [p] at b
  exact le_antisymm (Nat.div_le_div_right (Nat.mul_le_mul_right k z))
    (b ▸ Nat.div_le_div_right (Nat.mul_le_mul_right k h))

set_option maxHeartbeats 1600000 in
theorem key_width (p : 0 < i) (h : keyCell k i = keyCell k n) : n*k ≤ i*k+i := by
  obtain ⟨a,b⟩ := Prod.mk.inj h
  rw [←a] at b
  have q := Nat.pow_log_le_self 2 p.ne'
  have s := Nat.mod_lt (n*k) (show 0 < 2^Nat.log 2 i by positivity)
  have v := Nat.mod_add_div (n*k) (2^Nat.log 2 i)
  rw [←b] at v
  have u := Nat.mod_add_div (i*k) (2^Nat.log 2 i)
  omega

set_option maxHeartbeats 1600000 in
theorem tiles_card (p : 0 < k) (s t : ℕ) :
    #(tiles s t k) ≤ (Nat.log 2 t + 1) * (2*k) := by
  suffices u : tiles s t k ⊆ range (Nat.log 2 t+1) ×ˢ range (2*k) by
    simpa using card_le_card u
  intro x r
  obtain ⟨i,a,rfl⟩ := mem_image.mp r
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2)
    (mem_Ioc.mp a).2)),mem_range.mpr ?_⟩
  have w := Nat.lt_pow_succ_log_self (b:=2) (by decide) i
  rw [pow_succ] at w
  change i*k/2^Nat.log 2 i < _
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  exact (Nat.mul_lt_mul_of_pos_right w p).trans_eq (by ring)

set_option maxHeartbeats 1600000 in
theorem row_nonempty (v : u ∈ tiles s t k) : (row s t k u).Nonempty := by
  obtain ⟨i,a,h⟩ := mem_image.mp v
  exact ⟨i,mem_filter.mpr ⟨a,h⟩⟩

set_option maxHeartbeats 1600000 in
def first (s t k : ℕ) (u : ℕ × ℕ) :=
  if h : u ∈ tiles s t k then (row s t k u).min' (row_nonempty h) else 0
set_option maxHeartbeats 1600000 in
def last (s t k : ℕ) (u : ℕ × ℕ) :=
  if h : u ∈ tiles s t k then (row s t k u).max' (row_nonempty h) else 0

set_option maxHeartbeats 1600000 in
theorem first_mem (y : u ∈ tiles s t k) : first s t k u ∈ row s t k u := by
  rw [first,dite_eq_left y]; exact min'_mem _ _
set_option maxHeartbeats 1600000 in
theorem last_mem (y : u ∈ tiles s t k) : last s t k u ∈ row s t k u := by
  rw [last,dite_eq_left y]; exact max'_mem _ _

set_option maxHeartbeats 1600000 in
theorem first_pos (y : u ∈ tiles s t k) : 0 < first s t k u :=
  Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp (first_mem y)).1).1

set_option maxHeartbeats 1600000 in
theorem first_le (y : u ∈ tiles s t k) : first s t k u ≤ last s t k u := by
  rw [first,dite_eq_left y]; exact min'_le _ _ (last_mem y)

set_option maxHeartbeats 1600000 in
theorem row_eq (y : u ∈ tiles s t k) :
    row s t k u = Ioc (first s t k u-1) (last s t k u) := by
  have p := first_pos y
  ext n
  constructor
  · intro a
    rw [mem_Ioc,first,last,dite_eq_left y,dite_eq_left y]
    have u := min'_le _ _ a
    rw [first,dite_eq_left y] at p
    exact ⟨by omega,le_max' _ _ a⟩
  intro a
  obtain ⟨r,q⟩ := mem_Ioc.mp a
  have l : first s t k u ≤ n := by omega
  obtain ⟨v,h⟩ := mem_filter.mp (first_mem y)
  obtain ⟨w,d⟩ := mem_filter.mp (last_mem y)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp v).1.trans_le l,
    q.trans (mem_Ioc.mp w).2⟩,(key_mono (h.trans d.symm) l q).trans d⟩

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabMesh
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}
variable {u v w₀ : ℕ × ℕ}

set_option maxHeartbeats 1600000 in
def mesh (N j : ℕ) : ℕ := ⌈Real.log N^j⌉₊
set_option maxHeartbeats 1600000 in
def delta (N j : ℕ) : ℝ := (Real.log N^j)⁻¹

set_option maxHeartbeats 1600000 in
theorem mesh_pos (p : 1 < N) (j) : 0 < mesh N j :=
  Nat.ceil_pos.mpr (pow_pos (pos p) _)

set_option maxHeartbeats 1600000 in
theorem mesh_lim (l : 1 ≤ Real.log N) (j) : (mesh N j:ℝ) ≤ 2*Real.log N^j := by
  have v : (mesh N j:ℝ) < Real.log N^j + 1 :=
    Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans l) j)
  linarith [one_le_pow₀ l (n:=j)]

set_option maxHeartbeats 1600000 in
theorem delta_tiny (l : 32768 ≤ Real.log N) (v : 1 ≤ j) : Tiny (delta N j) := by
  have q := pow_le_pow_right₀ (by linarith : 1 ≤ Real.log N) v
  rw [pow_one] at q
  exact ⟨inv_nonneg.mpr (by linarith),by
    simpa only [delta,one_div] using one_div_le_one_div_of_le
      (by norm_num : (0:ℝ)<32768) (l.trans q)⟩

set_option maxHeartbeats 1600000 in
theorem cell_range (y : u ∈ tiles s t (mesh N j)) (p : 1 < N) :
    (last s t (mesh N j) u:ℝ) ≤ (1+delta N j)*first s t (mesh N j) u := by
  let a := first s t (mesh N j) u
  let b := last s t (mesh N j) u
  have z : b*mesh N j ≤ a*mesh N j+a := key_width (first_pos y)
    ((mem_filter.mp (first_mem y)).2.trans (mem_filter.mp (last_mem y)).2.symm)
  have d : 0 < Real.log N^j := pow_pos (pos p) _
  have e : Real.log N^j ≤ (mesh N j:ℝ) := Nat.le_ceil _
  have v : (b:ℝ)*mesh N j ≤ (a:ℝ)*mesh N j+a := by exact_mod_cast z
  have l : (a:ℝ) ≤ b := by exact_mod_cast first_le y
  apply le_of_mul_le_mul_right _ d
  rw [delta,add_mul,one_mul,add_mul,mul_right_comm _ _ (Real.log N^j),
    inv_mul_cancel₀ d.ne',one_mul]
  change (b:ℝ)*_ ≤ (a:ℝ)*_+_
  linarith only [v,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr l)]

set_option maxHeartbeats 1600000 in
theorem levels (p : 1 < N) (l : 100 ≤ Real.log N) (v : t ≤ 16*N) :
    (Nat.log 2 t:ℝ)+1 ≤ 4*Real.log N := by
  have q := Nat.zero_lt_of_lt p
  have a := Nat.pow_log_le_self 2 (show 16*N ≠ 0 by omega)
  have z := Real.log_le_log (by positivity : (0:ℝ) < ↑(2^Nat.log 2 (16*N) : ℕ))
    (Nat.cast_le.mpr a)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at z
  have y := level_top p (by linarith)
  unfold level at y
  have r : (Nat.log 2 t:ℝ) ≤ Nat.log 2 (16*N) := Nat.cast_le.mpr (Nat.log_mono_right v)
  linarith only [l,y,z,r,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (Nat.log 2 (16*N)))]

set_option maxHeartbeats 1600000 in
theorem mesh_cost (p : 1 < N) (l : 100 ≤ Real.log N) (v : t ≤ 16*N) (s j) :
    (#(tiles s t (mesh N j)):ℝ) ≤ Real.log N^(j+2) := by
  refine (Nat.cast_le.mpr (tiles_card (mesh_pos p j) s t)).trans ?_
  push_cast
  refine (mul_le_mul (levels p l v)
    (mul_le_mul_of_nonneg_left (mesh_lim (by linarith : 1 ≤ Real.log N) j)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by linarith)).trans ?_
  rw [pow_add]
  have r := pos p
  linarith only [mul_le_mul_of_nonneg_right (by linarith : 16 ≤ Real.log N)
    (by positivity : 0 ≤ Real.log N^j*Real.log N)]

set_option maxHeartbeats 1600000 in
def cell (s t k : ℕ) (u : ℕ × ℕ) (d : Kind) : Slot :=
  ⟨d,first s t k u-1,last s t k u⟩

set_option maxHeartbeats 1600000 in
theorem cell_ready (p : 1 < N) (v : t ≤ 16*N) (r : ¬D₀.long → (t:ℝ) ≤ (H:ℝ)^(0.334:ℝ))
    (y : u ∈ tiles s t (mesh N j)) : (cell s t (mesh N j) u D₀).Ready N H (delta N j) := by
  have z := first_pos y
  have b := (mem_Ioc.mp (mem_filter.mp (last_mem y)).1).2
  refine ⟨?_,b.trans v,?_,fun a => (Nat.cast_le.mpr b).trans (r a)⟩
  · simp only [cell,Nat.sub_add_cancel z];exact first_le y
  simp only [cell,←Nat.cast_one (R:=ℝ),←Nat.cast_add,Nat.sub_add_cancel z]
  simpa using cell_range y p

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabPack
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}

set_option maxHeartbeats 1600000 in
structure Pack where
  ι : Type
  support : Finset ι
  coeff : ι → ℝ
  terms : ι → List Slot

namespace Pack
variable {D E : Pack}

set_option maxHeartbeats 1600000 in
def eval (H N : ℕ) (D : Pack) : AF :=
  ∑ i ∈ D.support, D.coeff i • val H N (D.terms i)
set_option maxHeartbeats 1600000 in
def fee (D : Pack) := ∑ i ∈ D.support, |D.coeff i|
set_option maxHeartbeats 1600000 in
def mass (H N : ℕ) (D : Pack) (n : ℕ) :=
  ∑ i ∈ D.support, |D.coeff i| * |val H N (D.terms i) n|

set_option maxHeartbeats 1600000 in
def multiple (x : ℝ) (D : Pack) : Pack :=
  ⟨D.ι,D.support,fun i => x*D.coeff i,D.terms⟩

set_option maxHeartbeats 1600000 in
def plus (D E : Pack) : Pack :=
  ⟨D.ι ⊕ E.ι,D.support.disjSum E.support,Sum.elim D.coeff E.coeff,Sum.elim D.terms E.terms⟩

set_option maxHeartbeats 1600000 in
def times (D E : Pack) : Pack :=
  ⟨D.ι × E.ι,D.support ×ˢ E.support,fun t => D.coeff t.1 * E.coeff t.2,
    fun t => D.terms t.1 ++ E.terms t.2⟩

set_option maxHeartbeats 1600000 in
def modify (D : Pack) (f : List Slot → ℝ) : Pack :=
  ⟨D.ι,D.support,fun i => D.coeff i * f (D.terms i),D.terms⟩

set_option maxHeartbeats 1600000 in
theorem fee_nn (D : Pack) : 0 ≤ D.fee := sum_nonneg (fun _ _ => abs_nonneg _)
set_option maxHeartbeats 1600000 in
theorem mass_nn (H N) (D : Pack) (n) : 0 ≤ D.mass H N n := by unfold mass;positivity

set_option maxHeartbeats 1600000 in
theorem mass_bound (H N) (D : Pack) (n) : |D.eval H N n| ≤ D.mass H N n := by
  unfold eval mass
  rw [sum_apply]
  simpa only [scale_apply,abs_mul] using abs_sum_le_sum_abs
    (fun i => (D.coeff i • val H N (D.terms i)) n) D.support

set_option maxHeartbeats 1600000 in
@[simp] theorem eval_multiple (H N x) (D : Pack) :
    (D.multiple x).eval H N = x • D.eval H N := by
  simp [eval,multiple,smul_sum,smul_smul]

set_option maxHeartbeats 1600000 in
@[simp] theorem fee_multiple (x) (D : Pack) :
    (D.multiple x).fee = |x| * D.fee := by simp [fee,multiple,mul_sum,abs_mul]

set_option maxHeartbeats 1600000 in
@[simp] theorem mass_multiple (H N x) (D : Pack) (n) :
    (D.multiple x).mass H N n = |x| * D.mass H N n := by
  simp [mass,multiple,mul_sum,abs_mul,mul_assoc]

set_option maxHeartbeats 1600000 in
@[simp] theorem eval_plus (H N) (D E : Pack) :
    (D.plus E).eval H N = D.eval H N + E.eval H N := by
  simp [eval,plus,sum_disjSum]

set_option maxHeartbeats 1600000 in
@[simp] theorem fee_plus (D E : Pack) : (D.plus E).fee = D.fee + E.fee := by
  simp [fee,plus,sum_disjSum]

set_option maxHeartbeats 1600000 in
@[simp] theorem mass_plus (H N) (D E : Pack) (n) :
    (D.plus E).mass H N n = D.mass H N n + E.mass H N n := by
  simp [mass,plus,sum_disjSum]

set_option maxHeartbeats 1600000 in
theorem mult_scale (x y : ℝ) (F G : AF) :
    (x • F) * (y • G) = (x*y) • (F*G) := by
  ext n
  rw [conv,scale_apply,conv,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [scale_apply,scale_apply];ring

set_option maxHeartbeats 1600000 in
@[simp] theorem eval_times (H N) (D E : Pack) :
    (D.times E).eval H N = D.eval H N * E.eval H N := by
  simp only [eval,times,val_append,sum_product,sum_mul_sum,mult_scale]

set_option maxHeartbeats 1600000 in
@[simp] theorem fee_times (D E : Pack) : (D.times E).fee = D.fee * E.fee := by
  simp only [fee,times,sum_product,sum_mul_sum,abs_mul]

set_option maxHeartbeats 1600000 in
theorem mass_times (H N) (D E : Pack) (n) :
    (D.times E).mass H N n ≤ ∑ d ∈ n.divisors, D.mass H N d * E.mass H N (n/d) := by
  simp only [mass,times,val_append,sum_product,abs_mul,sum_mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2;ext i
    rw [sum_comm]
  refine sum_le_sum fun i _ => sum_le_sum fun u _ => ?_
  rw [conv]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun d _ => by rw [abs_mul];exact le_of_eq (by ring)

end Pack

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabStats
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}
namespace Pack
variable {D E : Pack} {r₁ r₂ d₁ d₂ l₁ l₂ : ℕ}

set_option maxHeartbeats 1600000 in
structure Stats (N H : ℕ) (δ : ℝ) (l r d : ℕ) (D : Pack) : Prop where
  pos : 1 ≤ l
  allowed : ∀ i ∈ D.support, Ready N H δ (D.terms i) ∧ (D.terms i).length ≤ l
  outer : D.fee ≤ Real.log N^d
  inner : ∀ n, 0 < n → D.mass H N n ≤ Real.log N^r*tau n^(l-1)

set_option maxHeartbeats 1600000 in
theorem Stats.up (a : Stats N H δ l r d D) (v : 1 ≤ Real.log N) (i : l ≤ l₁) (j : r ≤ r₁)
    (k : d ≤ d₁) : Stats N H δ l₁ r₁ d₁ D := by
  refine ⟨a.pos.trans i,fun q y => ⟨(a.allowed q y).1,(a.allowed q y).2.trans i⟩,
    a.outer.trans (pow_le_pow_right₀ v k),fun n p => ?_⟩
  exact (a.inner n p).trans (mul_le_mul (pow_le_pow_right₀ v j)
    (pow_le_pow_right₀ (tau_ge p) (Nat.sub_le_sub_right i 1))
      (pow_nonneg (tau_nn _) _) (pow_nonneg (zero_le_one.trans v) _))

set_option maxHeartbeats 1600000 in
theorem Stats.plus (a : Stats N H δ l r d D) (b : Stats N H δ l r d E)
    (v : 2 ≤ Real.log N) : Stats N H δ l (r+1) (d+1) (D.plus E) := by
  refine ⟨a.pos,?_,?_,?_⟩
  · intro q y
    rcases mem_disjSum.mp y with ⟨i,z,rfl⟩ | ⟨i,z,rfl⟩
    · exact a.allowed i z
    exact b.allowed i z
  · rw [fee_plus,pow_succ']
    exact (add_le_add a.outer b.outer).trans (by
      rw [←two_mul];exact mul_le_mul_of_nonneg_right v (pow_nonneg (Real.log_natCast_nonneg _) _))
  intro n p
  rw [mass_plus,pow_succ',mul_assoc]
  refine (add_le_add (a.inner n p) (b.inner n p)).trans ?_
  rw [←two_mul]
  exact mul_le_mul_of_nonneg_right v (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)
    (pow_nonneg (tau_nn _) _))

set_option maxHeartbeats 1600000 in
theorem Stats.multiple (a : Stats N H δ l r d D) (h : |x| ≤ Real.log N) :
    Stats N H δ l (r+1) (d+1) (D.multiple x) := by
  have e := Real.log_natCast_nonneg N
  refine ⟨a.pos,a.allowed,?_,fun n p => ?_⟩
  · rw [fee_multiple,pow_succ']
    exact mul_le_mul h a.outer (fee_nn _) e
  rw [mass_multiple,pow_succ',mul_assoc]
  exact mul_le_mul h (a.inner n p) (mass_nn _ _ _ _) e

set_option maxHeartbeats 1600000 in
theorem Stats.times (a : Stats N H δ l₁ r₁ d₁ D) (b : Stats N H δ l₂ r₂ d₂ E) :
    Stats N H δ (l₁+l₂) (r₁+r₂) (d₁+d₂) (D.times E) := by
  have e := Real.log_natCast_nonneg N
  have o := a.pos
  have u := b.pos
  refine ⟨by omega,?_,?_,fun n p => ?_⟩
  · intro i h
    obtain ⟨v,q⟩ := mem_product.mp h
    obtain ⟨f,g⟩ := a.allowed _ v
    obtain ⟨w,y⟩ := b.allowed _ q
    exact ⟨f.append w,List.length_append.le.trans (Nat.add_le_add g y)⟩
  · rw [fee_times,pow_add]
    exact mul_le_mul a.outer b.outer (fee_nn _) (by positivity)
  have z := tau_nn n
  refine (mass_times _ _ _ _ _).trans ?_
  have k (i) (h : i ∈ n.divisors) :
      D.mass H N i * E.mass H N (n/i) ≤
        Real.log N^(r₁+r₂)*tau n^((l₁-1)+(l₂-1)) := by
    obtain ⟨s,t,g,j⟩ := dvd_part h
    have v := (a.inner i s).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tau_nn i) g _) (by positivity))
    have w := (b.inner (n/i) t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tau_nn _) j _) (by positivity))
    exact (mul_le_mul v w (mass_nn _ _ _ _) (by positivity)).trans_eq (by rw [pow_add,pow_add];ring)
  refine (sum_le_sum k).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,show l₁+l₂-1 = (l₁-1)+(l₂-1)+1 by omega,pow_succ]
  unfold tau;ring

variable {w : List Slot → ℝ}

set_option maxHeartbeats 1600000 in
theorem Stats.modify (a : Stats N H δ l r d D)
    (v : ∀ T, |w T| ≤ 1) : Stats N H δ l r d (D.modify w) := by
  have h (i : D.ι) : |D.coeff i * w (D.terms i)| ≤ |D.coeff i| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (v _)
  refine ⟨a.pos,a.allowed,le_trans ?_ a.outer,fun n p => le_trans ?_ (a.inner n p)⟩
  · exact sum_le_sum fun i _ => h i
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

set_option maxHeartbeats 1600000 in
theorem eval_modified (D : Pack) (H N : ℕ) (w : List Slot → ℝ) (n) :
    (D.modify w).eval H N n =
      ∑ i ∈ D.support, (D.coeff i * w (D.terms i)) * val H N (D.terms i) n := by
  simp only [eval,modify,sum_apply,scale_apply]

set_option maxHeartbeats 1600000 in
theorem local_change (D : Pack) (H N n) (w : List Slot → ℝ) (x y : ℝ) (_p : 0 ≤ y)
    (h : ∀ i ∈ D.support, val H N (D.terms i) n ≠ 0 → |w (D.terms i) - x| ≤ y) :
    |(D.modify w).eval H N n - x*D.eval H N n| ≤ y * D.mass H N n := by
  rw [eval_modified,eval,sum_apply,mul_sum,←sum_sub_distrib,mass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i t => ?_)
  rw [scale_apply]
  by_cases z : val H N (D.terms i) n = 0
  · simp [z]
  have v := h _ t z
  rw [show D.coeff i*w (D.terms i)*val H N (D.terms i) n -
    x*(D.coeff i*val H N (D.terms i) n) =
    (w (D.terms i)-x)*(D.coeff i*val H N (D.terms i) n) by ring,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right v (by positivity)

set_option maxHeartbeats 1600000 in
theorem local_exact (D : Pack) (H N n) (w : List Slot → ℝ) (x : ℝ)
    (h : ∀ i ∈ D.support, val H N (D.terms i) n ≠ 0 → w (D.terms i)=x) :
    (D.modify w).eval H N n = x*D.eval H N n := by
  have v := D.local_change H N n w x 0 le_rfl (by
    intro i y z;rw [h i y z,sub_self,abs_zero])
  rw [zero_mul] at v
  exact sub_eq_zero.mp (abs_nonpos_iff.mp v)

end Pack

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabBasic
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}
namespace Pack
variable {D E : Pack} {r₁ r₂ d₁ d₂ l₁ l₂ : ℕ}

set_option maxHeartbeats 1600000 in
def basic (s t k : ℕ) (d : Kind) : Pack :=
  ⟨ℕ × ℕ,tiles s t k,fun _ => 1,fun u => [cell s t k u d]⟩

set_option maxHeartbeats 1600000 in
theorem cell_piece (H N : ℕ) {u : ℕ × ℕ} (e : u ∈ tiles s t k) (d : Kind) (n : ℕ) :
    val H N [cell s t k u d] n =
      if keyCell k n=u then piece H N d s t n else 0 := by
  rw [val_cons,val_nil,mul_one,piece_apply]
  simp only [cell,←row_eq e,row,mem_filter,piece_apply]
  split_ifs <;> simp_all

set_option maxHeartbeats 1600000 in
theorem cell_sum (H N s t k n) (d : Kind) (u : ℝ → ℝ) (y : u 0 = 0) :
    (∑ x ∈ tiles s t k, u (val H N [cell s t k x d] n)) = u (piece H N d s t n) := by
  have v (x) (r : x ∈ tiles s t k) :
      u (val H N [cell s t k x d] n) = if keyCell k n = x then u (piece H N d s t n) else 0 := by
    rw [cell_piece H N r]
    split <;> simp [y]
  rw [sum_congr rfl v,sum_ite_eq]
  split
  · rfl
  rename_i g
  have z : n ∉ Ioc s t := fun r => g (mem_image_of_mem _ r)
  simp [piece_apply,z,y]

set_option maxHeartbeats 1600000 in
@[simp] theorem eval_basic (H N s t k) (d : Kind) :
    (basic s t k d).eval H N = piece H N d s t := by
  ext n
  simp only [eval,basic,sum_apply,scale_apply,one_mul]
  exact cell_sum H N s t k n d id rfl

set_option maxHeartbeats 1600000 in
theorem mass_basic (H N s t k n) (d : Kind) :
    (basic s t k d).mass H N n = |piece H N d s t n| := by
  simp only [mass,basic,abs_one,one_mul]
  exact cell_sum H N s t k n d (fun x => |x|) abs_zero

set_option maxHeartbeats 1600000 in
theorem basic_stats (p : 1 < N) (l : 100 ≤ Real.log N) (v : t ≤ 16*N)
    (r : ¬D₀.long → (t:ℝ) ≤ (H:ℝ)^(0.334:ℝ)) (s j) :
    Stats N H (delta N j) 1 0 (j+2) (basic s t (mesh N j) D₀) := by
  refine ⟨le_rfl,?_,?_,fun n _ => ?_⟩
  · intro i q
    refine ⟨?_,by exact le_rfl⟩
    intro x h
    obtain rfl := List.mem_singleton.mp h
    exact cell_ready p v r q
  · simpa [fee,basic] using mesh_cost p l v s j
  rw [mass_basic,pow_zero,one_mul]
  exact piece_cap H D₀ s v n

end Pack

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabLambda
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}
namespace Pack
variable {D E : Pack} {r₁ r₂ d₁ d₂ l₁ l₂ : ℕ}

set_option maxHeartbeats 1600000 in
def poly3 (A B C : Pack) : Pack :=
  (((A.times C).multiple 3).plus (((A.times B).times (A.times C)).multiple (-3))).plus
    (((A.times B).times (A.times B)).times (A.times C))

set_option maxHeartbeats 1600000 in
theorem eval_poly3 (H N) (A B C : Pack) :
    (poly3 A B C).eval H N = poly (A.eval H N) (B.eval H N) (C.eval H N) := by
  simp only [poly3,eval_plus,eval_multiple,eval_times,poly,sub_eq_add_neg]
  ext n
  simp only [add_apply,neg_apply,scale_apply,neg_mul]

set_option maxHeartbeats 1600000 in
theorem Stats.poly3 {A B C : Pack} (p : 3 ≤ Real.log N)
    (y : Stats N H δ 1 0 d A) (v : Stats N H δ 1 0 d B)
    (g : Stats N H δ 1 2 d C) :
    Stats N H δ 6 5 (6*d+3) (Pack.poly3 A B C) := by
  have a : 1 ≤ Real.log N := by linarith
  have b : 2 ≤ Real.log N := by linarith
  have t := y.times g
  have u := y.times v
  have r := (t.multiple (x:=3) (by simpa)).up a (l₁:=4) (r₁:=3) (d₁:=4*d+1)
    (by decide) (by decide) (by omega)
  have w := ((u.times t).multiple (x:=-3) (by simpa)).up a (l₁:=4) (r₁:=3) (d₁:=4*d+1)
    (by decide) (by decide) (by omega)
  have h := (r.plus w b).up a (l₁:=6) (r₁:=4) (d₁:=6*d+2)
    (by decide) (by decide) (by omega)
  have m := ((u.times u).times t).up a (l₁:=6) (r₁:=4) (d₁:=6*d+2)
    (by decide) (by decide) (by omega)
  exact h.plus m b

set_option maxHeartbeats 1600000 in
def span (H : ℕ) := ⌊(H:ℝ)^(0.334:ℝ)⌋₊

set_option maxHeartbeats 1600000 in
theorem span_le (H) : (span H:ℝ) ≤ (H:ℝ)^(0.334:ℝ) := Nat.floor_le (by positivity)

set_option maxHeartbeats 1600000 in
theorem span_small (e : Scale N H) : span H ≤ 16*N :=
  le_trans (Nat.cast_le (α:=ℝ) |>.mp ((span_le _).trans
    (Real.rpow_le_self_of_one_le (scale_big e).le (by norm_num)))) e.small

set_option maxHeartbeats 1600000 in
theorem span_power (e : Scale N H) : H < span H^3 := by
  have r := scale_const e (x:=0.334) (by norm_num)
  have w : (H:ℝ)^(0.334:ℝ) < span H+1 := Nat.lt_floor_add_one _
  have u : (H:ℝ)^(0.334:ℝ) < 2*(span H:ℝ) := by linarith
  have b := pow_lt_pow_left₀ u (by positivity) (show (3:ℕ) ≠ 0 by decide)
  rw [←Real.rpow_mul_natCast (scale_pos e).le,mul_pow,Nat.cast_ofNat] at b
  have q := scale_times e (x:=1) (y:=0.334*3) (by norm_num)
  rw [Real.rpow_one] at q
  have z : 0 < (H:ℝ) := scale_pos e
  exact_mod_cast (show (H:ℝ) < (span H:ℝ)^3 by linarith)

set_option maxHeartbeats 1600000 in
def lambda (H N j : ℕ) : Pack :=
  poly3 (basic 0 (span H) (mesh N j) .mu)
    (basic 0 H (mesh N j) .one) ((basic 0 H (mesh N j) .logw).multiple (level N))

set_option maxHeartbeats 1600000 in
theorem restore_log (N H Z : ℕ) :
    level N • strip Z (short 0 H (Kind.logw.base N)) = strip Z (short 0 H log) := by
  have h := level_pos N
  ext n
  simp only [scale_apply,strip_value,short_apply,Kind.base]
  split_ifs <;> simp [h.ne']

set_option maxHeartbeats 1600000 in
theorem lambda_value (e : Scale N H) (j) (v : n ≤ H) :
    (lambda H N j).eval H N n = strip (Moving.limit H) vonMangoldt n := by
  rw [lambda,eval_poly3,eval_basic,eval_basic,eval_multiple,eval_basic,
    poly_at (v.trans_lt (span_power e)) v]
  unfold piece
  rw [restore_log]
  rfl

set_option maxHeartbeats 1600000 in
theorem Stats.rescale (a : Stats N H δ l r d D) (h : |x| ≤ Real.log N^j) :
    Stats N H δ l (j+r) (j+d) (D.multiple x) := by
  have e := pow_nonneg (Real.log_natCast_nonneg N) j
  refine ⟨a.pos,a.allowed,?_,fun n p => ?_⟩
  · rw [fee_multiple,pow_add]
    exact mul_le_mul h a.outer (fee_nn _) e
  rw [mass_multiple,pow_add,mul_assoc]
  exact mul_le_mul h (a.inner n p) (mass_nn _ _ _ _) e

set_option maxHeartbeats 1600000 in
def budget (j : ℕ) := 6*(j+4)+3

set_option maxHeartbeats 1600000 in
theorem lambda_stats (e : Scale N H) (v : 100 ≤ Real.log N) (j : ℕ) :
    Stats N H (delta N j) 6 5 (budget j) (lambda H N j) := by
  have h : 1 ≤ Real.log N := by linarith
  have r : |level N| ≤ Real.log N^2 := by
    rw [abs_of_pos (level_pos _)]
    nlinarith [level_top e.big (by linarith)]
  refine Stats.poly3 (by linarith) ?_ ?_ ?_
  · exact (basic_stats (D₀:=.mu) e.big v (span_small e) (fun _ => span_le H) 0 j).up h
      le_rfl le_rfl (by omega)
  · exact (basic_stats (D₀:=.one) e.big v e.small
      (fun k => (k (.inl rfl)).elim) 0 j).up h le_rfl le_rfl (by omega)
  exact ((basic_stats (D₀:=.logw) e.big v e.small
    (fun k => (k (.inr rfl)).elim) 0 j).rescale r).up h le_rfl le_rfl (by omega)

end Pack

end
end R124.Paper.Ray.Slab
end
