import Conjectures.Goldbach.LinnikThreeUnconditional.Mellin
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds

-- R124Port.MellinOsc
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
structure Amp where
  val : ℝ → ℂ
  cs : HasCompactSupport val
  sm : ContDiff ℝ ∞ val

set_option maxHeartbeats 950000 in
def wave (A x : ℝ) : ℂ := Complex.exp ((↑(2 * π * x * A) : ℂ) * Complex.I)

set_option maxHeartbeats 950000 in
@[simp] theorem wave_norm (A x : ℝ) : ‖wave A x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

set_option maxHeartbeats 950000 in
def factor (s : ℝ) := 2 * (π:ℂ) * Complex.I * (Real.exp s:ℂ)

set_option maxHeartbeats 950000 in
theorem smooth_real {n : ℕ∞ω} : ContDiff ℝ n Complex.ofReal :=
  Complex.ofRealCLM.contDiff

set_option maxHeartbeats 950000 in
theorem wave_smooth (A : ℝ) : ContDiff ℝ ∞ (fun x => wave A (Real.exp x)) := by
  unfold wave
  have r124Fact0 := @smooth_real; fun_prop

set_option maxHeartbeats 950000 in
theorem wave_exp_deriv (A s : ℝ) :
    HasDerivAt (fun x => wave A (Real.exp x))
      (wave A (Real.exp s) * (A:ℂ) * factor s) s := by
  have h := (((((Real.hasDerivAt_exp s).const_mul (2 * π)).mul_const A).ofReal_comp).mul_const
    Complex.I).cexp
  unfold wave factor
  convert h using 1
  push_cast
  ring

set_option maxHeartbeats 950000 in
def Amp.diff (φ : Amp) : Amp :=
  ⟨deriv φ.val, φ.cs.deriv, (contDiff_infty_iff_deriv.mp φ.sm).2⟩

set_option maxHeartbeats 950000 in
def Amp.step (φ : Amp) : Amp :=
  ⟨fun x => φ.val x * factor x, φ.cs.mul_right (f':=factor),
    φ.sm.mul (show ContDiff ℝ ∞ factor by unfold factor; have r124Fact0 := @smooth_real; fun_prop)⟩

set_option maxHeartbeats 950000 in
def oscill (φ : Amp) (A : ℝ) : 𝓢(ℝ, ℂ) :=
  (φ.cs.mul_right (f':=fun x => wave A (Real.exp x))).toSchwartzMap
    (φ.sm.mul (wave_smooth A))

set_option maxHeartbeats 950000 in
theorem oscill_apply (φ : Amp) (A x : ℝ) :
    oscill φ A x = φ.val x * wave A (Real.exp x) := rfl

set_option maxHeartbeats 950000 in
theorem oscill_deriv (φ : Amp) (A : ℝ) :
    deriv (oscill φ A) =
      ⇑(oscill φ.diff A + (A:ℂ) • oscill φ.step A) := by
  funext s
  have h := ((contDiff_infty_iff_deriv.mp φ.sm).1 s).hasDerivAt.mul (wave_exp_deriv A s)
  refine h.deriv.trans ?_
  change _ = deriv φ.val s * wave A (Real.exp s) +
    (A:ℂ) * (φ.val s * factor s * wave A (Real.exp s))
  ring

set_option maxHeartbeats 950000 in
theorem step_formula (φ : Amp) (A t : ℝ) :
    (2 * π * Complex.I * (t:ℂ)) * (𝓕 (oscill φ A)) t =
    (𝓕 (oscill φ.diff A)) t + (A:ℂ) * (𝓕 (oscill φ.step A)) t := by
  have d : Integrable (deriv (oscill φ A)) := by
    rw [oscill_deriv]
    exact SchwartzMap.integrable _
  have eq := congrFun (Real.fourier_deriv (oscill φ A).integrable
    ((oscill φ A).differentiable) d) t
  rw [oscill_deriv,← SchwartzMap.fourier_coe,FourierTransform.fourier_add,FourierTransform.fourier_smul] at eq
  exact eq.symm

set_option maxHeartbeats 950000 in
theorem frequency_decay (k : ℕ) (φ : Amp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A t : ℝ), |t|^k * ‖(𝓕 (oscill φ A)) t‖ ≤ C * (1+|A|)^k := by
  induction k generalizing φ with
  | zero =>
    let C := ∫ x, ‖φ.val x‖
    have p : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
    refine ⟨C+1,by positivity,fun A t => ?_⟩
    rw [pow_zero,pow_zero,one_mul,mul_one]
    refine (Real.norm_fourier_le_integral_norm (oscill φ A) t).trans ?_
    simp only [oscill_apply,norm_mul,wave_norm,mul_one]
    exact le_add_of_nonneg_right zero_le_one
  | succ k ih =>
    obtain ⟨C,p,c⟩ := ih φ.diff
    obtain ⟨D,q,d⟩ := ih φ.step
    refine ⟨(C+D)/(2*π),by positivity,fun A t => ?_⟩
    have r := norm_add_le ((𝓕 (oscill φ.diff A)) t) ((A:ℂ) * (𝓕 (oscill φ.step A)) t)
    rw [← step_formula,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs] at r
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ |t|^k by positivity),c A t,
      mul_le_mul_of_nonneg_left (d A t) (abs_nonneg A),
      show 0 ≤ C*(1+|A|)^k * |A| by positivity,show 0 ≤ D*(1+|A|)^k by positivity]

end
end R124.Paper.Scale
end

-- R124Port.MellinWindow
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
def bump : ContDiffBump (3/2:ℝ) := ⟨1/2,1, by norm_num, by norm_num⟩

set_option maxHeartbeats 950000 in
theorem bump_out (y : ℝ) (hy : y ∉ Icc (1/2:ℝ) 3) : bump y = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change (1:ℝ) ≤ |y-3/2|
  simp only [mem_Icc,not_and_or,not_le] at hy
  rw [le_abs]
  rcases hy with h|h
  · right; linarith
  · left; linarith

set_option maxHeartbeats 950000 in
theorem bump_one {y : ℝ} (hy : y ∈ Icc (1:ℝ) 2) : bump y = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  change |y-3/2| ≤ (1:ℝ)/2
  rw [abs_le]
  constructor <;> linarith [hy.1,hy.2]

set_option maxHeartbeats 950000 in
def wval (y : ℝ) : ℂ := (y⁻¹:ℝ) * (bump y:ℂ)

set_option maxHeartbeats 950000 in
theorem wout (y : ℝ) (hy : y ∉ Icc (1/2:ℝ) 3) : wval y = 0 := by
  rw [wval,bump_out y hy,Complex.ofReal_zero,mul_zero]

set_option maxHeartbeats 950000 in
def wgt : 𝓢(ℝ, ℂ) := by
  have hs : HasCompactSupport wval :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1/2:ℝ)) (b:=3))
      (fun y hy => by_contra fun h => hy (wout y h))
  refine hs.toSchwartzMap (contDiff_iff_contDiffAt.mpr ?_)
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1/2)] with y hy
    exact wout y (fun m => not_lt_of_ge m.1 hy)
  exact (smooth_real.contDiffAt.comp x (contDiffAt_id.inv h)).mul
    (smooth_real.contDiffAt.comp x (bump.contDiffAt))

set_option maxHeartbeats 950000 in
theorem w_window : Window wgt := by
  refine ⟨wout,fun y hy => ?_⟩
  change ‖wval y‖ ≤ _
  have py : 0 < y := by linarith [hy.1]
  rw [wval,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg bump.nonneg,abs_of_pos (inv_pos.mpr py)]
  exact mul_le_of_le_one_right (by positivity) bump.le_one

set_option maxHeartbeats 950000 in
def base : Amp where
  val s := (bump (Real.exp s):ℂ)
  cs := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a:=Real.log (1/2)) (b:=Real.log 3)) (fun y hy => ?_)
    have sub : Real.exp y ∈ Icc (1/2:ℝ) 3 := by
      by_contra h
      exact hy (by simp [bump_out _ h])
    rw [← Real.log_exp y]
    exact ⟨Real.log_le_log (by norm_num) sub.1,Real.log_le_log (exp_pos _) sub.2⟩
  sm := smooth_real.comp (bump.contDiff.comp Real.contDiff_exp)

set_option maxHeartbeats 950000 in
theorem log_change (f : 𝓢(ℝ, ℂ)) (A : ℝ) :
    (𝓕 (cut w_window f)) (-A) = ∫ t, f t * 𝓕 (oscill base A) t := by
  rw [← SchwartzMap.integral_fourier_mul_eq,← integral_comp_log_Ioi_zero,
    SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  have hzero : ∀ y ∉ Ioi (0:ℝ), Complex.exp (↑(-2 * π * y * -A) * Complex.I) •
      cut w_window f y = 0 := by
    intro y hy
    change _ • logKernel wgt f y = _
    rw [outside_log w_window f y (fun m => hy (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) m.1)),
      smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change Complex.exp (↑(-2 * π * y * -A) * Complex.I) • (wval y * (𝓕 f) (Real.log y)) =
    y⁻¹ • ((𝓕 f) (Real.log y) * ((bump (Real.exp (Real.log y)):ℂ) *
      wave A (Real.exp (Real.log y))))
  rw [Real.exp_log (show 0 < y from hy),smul_eq_mul,Complex.real_smul,
    show -2 * π * y * -A = 2 * π * y * A by ring, wval,wave]
  ring

end
end R124.Paper.Scale
end

-- R124Port.MellinBand
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
abbrev Band := ↥(Icc (1:ℝ) 2)
set_option maxHeartbeats 950000 in
abbrev Test := C(Band, ℂ)
set_option maxHeartbeats 950000 in
abbrev Weight := Test →L[ℂ] ℂ

set_option maxHeartbeats 950000 in
def pos : C(Band,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩

set_option maxHeartbeats 950000 in
def logPos : C(Band,ℝ) :=
  ⟨fun y => Real.log y,continuous_subtype_val.log fun y =>
    (lt_of_lt_of_le zero_lt_one y.property.1).ne'⟩

set_option maxHeartbeats 950000 in
def packet (f : C(Band,ℝ)) (t : ℝ) : Test :=
  ⟨fun y => wave t (f y),by unfold wave; fun_prop⟩

set_option maxHeartbeats 950000 in
theorem packet_size (f : C(Band,ℝ)) (t : ℝ) : ‖packet f t‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro y
  exact (wave_norm t (f y)).le

set_option maxHeartbeats 950000 in
theorem packet_smooth (f : C(Band,ℝ)) : ContDiff ℝ ∞ (packet f) := by
  let g : Test := ⟨fun y => (↑(2*π*f y):ℂ)*Complex.I, by fun_prop⟩
  have e : (packet f) = fun t : ℝ => NormedSpace.exp (t • g) := by
    funext t
    apply ContinuousMap.ext
    intro y
    let h := ContinuousMap.evalAlgHom ℂ ℂ y
    have hc : Continuous h := continuous_eval_const y
    have m := NormedSpace.map_exp h hc (t • g)
    change wave t (f y) = h (NormedSpace.exp (t • g))
    rw [m,← Complex.exp_eq_exp_ℂ]
    change Complex.exp ((↑(2*π*f y*t):ℂ)*Complex.I) =
      Complex.exp (t • ((↑(2*π*f y):ℂ)*Complex.I))
    rw [Complex.real_smul,Complex.ofReal_mul]
    congr 1
    ring
  rw [e]
  have d : ContDiff ℝ ∞ (NormedSpace.exp (𝔸:=Test)) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp (𝔸:=Test)) univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  exact d.comp (contDiff_id.smul contDiff_const)

set_option maxHeartbeats 950000 in
def transform (μ : Weight) (t : ℝ) : ℂ := μ (packet logPos t)

set_option maxHeartbeats 950000 in
theorem transform_smooth (μ : Weight) : ContDiff ℝ ∞ (transform μ) :=
  (μ.restrictScalars ℝ).contDiff.comp (packet_smooth logPos)

set_option maxHeartbeats 950000 in
theorem transform_le (μ : Weight) (t : ℝ) : ‖transform μ t‖ ≤ ‖μ‖ :=
  (μ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (packet_size _ _))

set_option maxHeartbeats 950000 in
theorem packet_int (A : ℝ) :
    Integrable (fun t => (𝓕 (oscill base A)) t • packet logPos t) := by
  refine (𝓕 (oscill base A)).integrable.norm.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact ((𝓕 (oscill base A)).continuous.smul
      (packet_smooth logPos).continuous).aestronglyMeasurable
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (packet_size _ _)

set_option maxHeartbeats 950000 in
theorem inverse (A : ℝ) :
    (∫ t, (𝓕 (oscill base A)) t • packet logPos t) = packet pos A := by
  apply ContinuousMap.ext
  intro y
  have m := (ContinuousMap.evalCLM ℂ y).integral_comp_comm (packet_int A)
  refine m.symm.trans ?_
  let F := oscill base A
  have z : (𝓕⁻ (𝓕 F)) (Real.log y) = wave A y := by
    rw [FourierTransform.fourierInv_fourier_eq]
    change (bump (Real.exp (Real.log y)):ℂ) * wave A (Real.exp (Real.log y)) = _
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one y.property.1),bump_one y.property,
      Complex.ofReal_one,one_mul]
  refine Eq.trans ?_ z
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  change (𝓕 F) t * wave t (Real.log y) =
    Complex.exp (↑(-2 * π * t * -Real.log y) * Complex.I) * (𝓕 F) t
  rw [mul_comm,wave,show -2 * π * t * -Real.log y = 2 * π * Real.log y * t by ring]

set_option maxHeartbeats 950000 in
theorem Mellin (μ : Weight) (A : ℝ) :
    μ (packet pos A) = ∫ t, transform μ t * (𝓕 (oscill base A)) t := by
  rw [← inverse,← μ.integral_comp_comm (packet_int A)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul,smul_eq_mul,mul_comm]; rfl

end
end R124.Paper.Scale
end

-- R124Port.MellinTail
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
def thick {V : ℝ} (hv : 0 < V) : ContDiffBump (0:ℝ) :=
  ⟨V,2*V,hv,by linarith⟩

set_option maxHeartbeats 950000 in
def low {V : ℝ} (hv : 0 < V) (μ : Weight) : 𝓢(ℝ,ℂ) := by
  have s : HasCompactSupport (fun t => (thick hv t:ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (thick hv).hasCompactSupport
    intro t ht
    exact subset_tsupport _ (by intro h; exact ht (by simp [h]))
  exact (s.mul_right (f':=transform μ)).toSchwartzMap
    ((smooth_real.comp (thick hv).contDiff).mul (transform_smooth μ))

set_option maxHeartbeats 950000 in
theorem low_eq {V : ℝ} (hv : 0 < V) (μ : Weight) (t : ℝ) :
    low hv μ t = (thick hv t:ℂ) * transform μ t := rfl

set_option maxHeartbeats 950000 in
theorem low_support {V : ℝ} (hv : 0 < V) (μ : Weight) (t : ℝ)
    (ht : t ∉ Icc (-2*V) (2*V)) : low hv μ t = 0 := by
  have h : 2*V ≤ |t| := by
    rw [le_abs]
    simp only [mem_Icc,not_and_or,not_le] at ht
    rcases ht with h|h
    · right; linarith
    · exact Or.inl h.le
  rw [low_eq,(thick hv).zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact h)]
  simp

set_option maxHeartbeats 950000 in
theorem low_bound {V B : ℝ} (hv : 0 < V) (μ : Weight)
    (h : ∀ t, |t| ≤ 2*V → ‖transform μ t‖ ≤ B) (t : ℝ) : ‖low hv μ t‖ ≤ B := by
  by_cases p : |t| ≤ 2*V
  · rw [low_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (thick hv).nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (thick hv).le_one).trans (h t p)
  rw [low_support hv μ t (fun k => p (abs_le.mpr ⟨by linarith [k.1],k.2⟩)),norm_zero]
  exact (norm_nonneg _).trans (h 0 (by rw [abs_zero];positivity))

set_option maxHeartbeats 950000 in
theorem low_one {V : ℝ} (hv : 0 < V) (μ : Weight) (t : ℝ) (ht : |t| ≤ V) :
    low hv μ t = transform μ t := by
  rw [low_eq,(thick hv).one_of_mem_closedBall
    (by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]; exact ht),
    Complex.ofReal_one,one_mul]

set_option maxHeartbeats 950000 in
theorem high_bound {V : ℝ} (hv : 0 < V) (μ : Weight) (t : ℝ) :
    ‖transform μ t - low hv μ t‖ ≤ ‖μ‖ := by
  rw [low_eq,← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (thick hv).le_one)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self _ (thick hv).nonneg)).trans (transform_le μ t)

set_option maxHeartbeats 950000 in
theorem decay_at_scale {t A R W C D : ℝ} {k : ℕ} (hd : 0 ≤ D) (hc : 0 < C)
    (hr : 1 ≤ R) (ha : 1+|A| ≤ W) (ht : W * R ≤ |t|)
    (h : |t|^(k+2) * D ≤ C * (1+|A|)^(k+2)) :
    D ≤ (2*C*W^2/R^k) * (1 + t^2)⁻¹ := by
  have hw : 1 ≤ W := by linarith [abs_nonneg A]
  have hp := zero_lt_one.trans_le hw
  have rp := zero_lt_one.trans_le hr
  have tp : 1 ≤ |t| := le_trans (one_le_mul_of_one_le_of_one_le hw hr) ht
  have a : 1 + t^2 ≤ 2 * |t|^2 := by nlinarith only [one_le_pow₀ (n:=2) tp,sq_abs t]
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht k)
    (mul_nonneg (sq_nonneg |t|) hd)
  have x := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha _) hc.le)
  rw [pow_add, mul_assoc] at x
  have y := z.trans x
  rw [mul_pow, pow_add] at y
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos hp k)
  calc
    _ ≤ W^k * (D * (2 * |t|^2) * R^k) := by gcongr
    _ = 2 * (W^k * R^k * (|t|^2 * D)) := by ring
    _ ≤ _ := by linarith only [y]

set_option maxHeartbeats 950000 in
theorem tail (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Weight) (A R W : ℝ), 1 ≤ R → 1+|A| ≤ W →
      ∀ hv : 0 < W*R, ‖μ (packet pos A) - (𝓕 (cut w_window (low hv μ))) (-A)‖ ≤
        C * ‖μ‖ * W^2 / R^k := by
  obtain ⟨C,pc,c⟩ := frequency_decay (k+2) base
  let I := ∫ t : ℝ, (1+t^2)⁻¹
  have hI : 0 ≤ I := integral_nonneg (fun t => by positivity)
  refine ⟨2*C*(I+1),by positivity,fun μ A R W hr ha hv => ?_⟩
  let F := 𝓕 (oscill base A)
  have fi : Integrable (fun t => transform μ t * F t) := by
    refine (F.integrable.norm.const_mul ‖μ‖).mono'
      (((transform_smooth μ).continuous.mul F.continuous).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (transform_le _ _) (norm_nonneg _)
  have li : Integrable (fun t => low hv μ t * F t) := by
    refine (F.integrable.norm.const_mul ‖μ‖).mono'
      (((low hv μ).continuous.mul F.continuous).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (low_bound hv μ (fun z _ => transform_le _ _) t)
      (norm_nonneg _)
  rw [Mellin μ A,log_change,← integral_sub fi li]
  refine (norm_integral_le_integral_norm _).trans ?_
  have rp := zero_lt_one.trans_le hr
  refine (integral_mono (fi.sub li).norm
    (integrable_inv_one_add_sq.const_mul (‖μ‖ * (2*C*W^2/R^k))) ?_).trans ?_
  · intro t
    change ‖transform μ t * F t - low hv μ t * F t‖ ≤ _
    rw [← sub_mul]
    by_cases ht : |t| ≤ W*R
    · rw [low_one hv μ t ht,sub_self,zero_mul,norm_zero]
      positivity
    dsimp only
    rw [norm_mul,mul_assoc ‖μ‖]
    exact mul_le_mul (high_bound hv μ t)
      (decay_at_scale (norm_nonneg _) pc hr ha (le_of_not_ge ht) (c A t))
      (norm_nonneg (F t)) (norm_nonneg μ)
  · rw [integral_const_mul]
    change ‖μ‖ * (2*C*W^2/R^k) * I ≤ _
    have r : 0 ≤ 2*C*‖μ‖*W^2/R^k := by positivity
    simp only [div_eq_mul_inv] at r ⊢
    linarith only [r]

end
end R124.Paper.Scale
end

-- R124Port.MellinEstimate
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
theorem from_transform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Weight) (M u R B : ℝ), 0 < M → 0 ≤ u → 1 ≤ R →
      (∀ t, |t| ≤ 2*((1+M*u)*R) → ‖transform μ t‖ ≤ B) →
      (∫ x in Icc (-u) u, ‖μ (packet pos (M*x))‖^2) ≤
        16*((1+M*u)*R)*B^2/M + 4*u*(C * ‖μ‖ * (1+M*u)^2 / R^k)^2 := by
  obtain ⟨C,pc,h⟩ := tail k
  refine ⟨C,pc,fun μ M u R B hm hu hr hb => ?_⟩
  have pr := zero_lt_one.trans_le hr
  have hv : 0 < (1+M*u)*R := by positivity
  refine window_energy w_window (low hv μ) hm hv.le hu (low_support hv μ)
    (low_bound hv μ hb) (μ.continuous.comp
      ((packet_smooth pos).continuous.comp (continuous_const.mul continuous_id))) ?_
  intro t ht
  have a : 1 + |M*t| ≤ 1+M*u := by
    rw [abs_mul,abs_of_pos hm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hm.le)
  rw [neg_mul]
  exact h μ (M*t) R (1+M*u) hr a hv

set_option maxHeartbeats 950000 in
theorem noise {C N M u A ε : ℝ} {k d : ℕ} (pc : 0 < C)
    (pn : 4 ≤ N) (cn : 4*C ≤ N) (ma : 0 < M) (mn : M ≤ N^d)
    (hu : 0 ≤ u) (u1 : u ≤ 1) (pa : 0 ≤ A) (an : A ≤ N^d)
    (ek : ((↑(3*d+52 : ℕ)) : ℝ) ≤ ε * k) :
    4*u*(C * A * (1+M*u)^2 / (N^ε)^k)^2 ≤ 1/N^100 := by
  have np : 0 < N := by linarith
  have one : 1 ≤ N := by linarith
  have nn : 1 ≤ N^d := one_le_pow₀ one
  have w : 1+M*u ≤ 2*N^d := by linarith only [nn,mn,mul_le_of_le_one_right ma.le u1]
  have h : N^(3*d+52) ≤ (N^ε)^k := by
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one ek
  have b : C * A * (1+M*u)^2 / (N^ε)^k ≤ 1/N^51 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ C * N^d * (2*N^d)^2 * N^51 := by gcongr
      _ = (4*C) * (N^d)^3 * N^51 := by ring
      _ ≤ N * (N^d)^3 * N^51 := by gcongr
      _ = N^(3*d+52) := by rw [mul_comm 3 d,pow_add,pow_mul]; ring
      _ ≤ _ := h
  calc
    _ ≤ 4*1*(1/N^51)^2 := by gcongr
    _ ≤ 1/N^100 := by
      rw [mul_one,div_pow,one_pow,← pow_mul,← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have b2 : 4 ≤ N^2 := by nlinarith
      convert mul_le_mul_of_nonneg_right b2 (show 0 ≤ N^100 by positivity) using 1 <;> ring

set_option maxHeartbeats 950000 in
theorem polynomial_window (d : ℕ) {ε : ℝ} (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ N : ℝ in atTop, ∀ (μ : Weight) (M u B : ℝ), 0 < M → M ≤ N^d →
      0 ≤ u → u ≤ 1 → ‖μ‖ ≤ N^d →
      (∀ t, |t| ≤ N^(d+2) → ‖transform μ t‖ ≤ B) →
      (∫ x in Icc (-u) u, ‖μ (packet pos (M*x))‖^2) ≤
        16*((1+M*u)*N^ε)*B^2/M + 1/N^100 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((↑(3*d+52:ℕ)):ℝ)/ε)
  rw [div_lt_iff₀ e,mul_comm _ ε] at hk
  obtain ⟨C,pc,h⟩ := from_transform k
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (4*C)] with N hn cn
  intro μ M u B pm mn hu u1 ma b
  have np : 0 < N := by linarith
  have one : 1 ≤ N := by linarith
  have nn : 1 ≤ N^d := one_le_pow₀ one
  have w : 1+M*u ≤ 2*N^d := by linarith only [nn,mn,mul_le_of_le_one_right pm.le u1]
  have p : N^ε ≤ N := by
    exact (Real.rpow_le_rpow_of_exponent_le one e1).trans_eq (Real.rpow_one _)
  have a : 2*((1+M*u)*N^ε) ≤ N^(d+2) := by
    calc
      _ ≤ 2 * (2*N^d*N) := by gcongr
      _ = 4 * (N^d*N) := by ring
      _ ≤ N * (N^d*N) := by gcongr
      _ = N^(d+2) := by rw [pow_add];ring
  exact (h μ M u (N^ε) B pm hu (Real.one_le_rpow one e.le)
    (fun t ht => b t (ht.trans a))).trans (add_le_add le_rfl
      (noise pc hn cn pm mn hu u1 (norm_nonneg μ) ma hk.le))

end
end R124.Paper.Scale
end

-- R124Port.MellinMain
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
def reduced : Amp where
  val s := base.val s * (Real.exp (-s):ℂ) / 2
  cs := by
    simp only [div_eq_mul_inv]
    exact (base.cs.mul_right (f':=fun s => (Real.exp (-s):ℂ))).mul_right (f':=fun _ => (2:ℂ)⁻¹)
  sm := by
    have := base.sm
    have r124Fact0 := @smooth_real; fun_prop

set_option maxHeartbeats 950000 in
theorem flat (y : Band) : deriv base.val (Real.log y) = 0 := by
  let f (s : ℝ) := bump (Real.exp s)
  have m : IsLocalMax f (Real.log y) := by
    filter_upwards with s
    change bump (Real.exp s) ≤ bump (Real.exp (Real.log y))
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one y.property.1),bump_one y.property]
    exact bump.le_one
  have g : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp (bump.contDiff.comp Real.contDiff_exp)).1
  have h := (g (Real.log y)).hasDerivAt.ofReal_comp.deriv
  rw [m.deriv_eq_zero,Complex.ofReal_zero] at h
  exact h

set_option maxHeartbeats 950000 in
theorem reduced_diff (y : Band) :
    reduced.diff.val (Real.log y) = -reduced.val (Real.log y) := by
  let s := Real.log y
  have b := ((contDiff_infty_iff_deriv.mp base.sm).1 s).hasDerivAt
  have e := ((hasDerivAt_id' s).neg.exp.ofReal_comp)
  have h := ((b.mul e).div_const 2).deriv
  rw [show deriv base.val s = 0 from flat y] at h
  refine h.trans ?_
  change _ = -(base.val s * (Real.exp (-s):ℂ) / 2)
  simp only [Pi.neg_apply]
  push_cast
  ring

set_option maxHeartbeats 950000 in
def lead (A : ℝ) := oscill reduced.diff A + (A:ℂ) • oscill reduced.step A + oscill reduced A

set_option maxHeartbeats 950000 in
theorem leading (A : ℝ) (y : Band) :
    lead A (Real.log y) = ((A:ℂ)*π*Complex.I) * wave A y := by
  change reduced.diff.val (Real.log y) * wave A (Real.exp (Real.log y)) +
    (A:ℂ)*(reduced.val (Real.log y)*factor (Real.log y)*wave A (Real.exp (Real.log y))) +
      reduced.val (Real.log y)*wave A (Real.exp (Real.log y)) = _
  have u := lt_of_lt_of_le zero_lt_one y.property.1
  have z : reduced.val (Real.log y) = ((y:ℝ):ℂ)⁻¹/2 := by
    change ↑(bump (Real.exp (Real.log y))) * (Real.exp (-Real.log y):ℂ) / 2 = _
    rw [Real.exp_neg,Real.exp_log u,bump_one y.property]
    push_cast
    ring
  rw [reduced_diff,z,factor,Real.exp_log u]
  have nz : ((y:ℝ):ℂ) ≠ 0 := by exact_mod_cast u.ne'
  field_simp
  ring

set_option maxHeartbeats 950000 in
def twistFactor (t : ℝ) := 2 * π * Complex.I * (t:ℂ) + 1

set_option maxHeartbeats 950000 in
theorem lead_transform (A t : ℝ) :
    (𝓕 (lead A)) t = twistFactor t * (𝓕 (oscill reduced A)) t := by
  rw [twistFactor,add_mul,step_formula,one_mul]
  rw [lead,FourierTransform.fourier_add,FourierTransform.fourier_add,FourierTransform.fourier_smul]
  rfl

set_option maxHeartbeats 950000 in
theorem factor_bound (t : ℝ) : ‖twistFactor t‖ ≤ 8 * (1+|t|) := by
  unfold twistFactor
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
    Complex.norm_I,norm_one]
  nlinarith [Real.pi_lt_four,abs_nonneg t]

set_option maxHeartbeats 950000 in
theorem packetLead (A : ℝ) :
    Integrable (fun t => (𝓕 (lead A)) t • packet logPos t) := by
  refine (𝓕 (lead A)).integrable.norm.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact ((𝓕 (lead A)).continuous.smul (packet_smooth logPos).continuous).aestronglyMeasurable
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (packet_size _ _)

set_option maxHeartbeats 950000 in
theorem lead_inverse (A : ℝ) :
    (∫ t, (𝓕 (lead A)) t • packet logPos t) = ((A:ℂ)*π*Complex.I) • packet pos A := by
  apply ContinuousMap.ext
  intro y
  have m := (ContinuousMap.evalCLM ℂ y).integral_comp_comm (packetLead A)
  refine m.symm.trans ?_
  have z : (𝓕⁻ (𝓕 (lead A))) (Real.log y) = ((A:ℂ)*π*Complex.I) * wave A y := by
    rw [FourierTransform.fourierInv_fourier_eq,leading]
  refine Eq.trans ?_ z
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  change (𝓕 (lead A)) t * wave t (Real.log y) =
    Complex.exp (↑(-2 * π * t * -Real.log y) * Complex.I) * (𝓕 (lead A)) t
  rw [mul_comm,wave,show -2 * π * t * -Real.log y = 2 * π * Real.log y * t by ring]

set_option maxHeartbeats 950000 in
theorem leadingMellin (μ : Weight) (A : ℝ) :
    ((A:ℂ)*π*Complex.I) * μ (packet pos A) =
      ∫ t, (twistFactor t * transform μ t) * (𝓕 (oscill reduced A)) t := by
  rw [← smul_eq_mul,← map_smul,← lead_inverse,← μ.integral_comp_comm (packetLead A)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [map_smul,smul_eq_mul,lead_transform,transform];ring

end
end R124.Paper.Scale
end

-- R124Port.MellinRamp
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
def doubleVal (y : ℝ) := wval y * (y⁻¹:ℝ) / 2

set_option maxHeartbeats 950000 in
theorem doubleOut (y : ℝ) (h : y ∉ Icc (1/2:ℝ) 3) : doubleVal y = 0 := by
  simp only [doubleVal,wout y h,zero_mul,zero_div]

set_option maxHeartbeats 950000 in
def doubleCut : 𝓢(ℝ, ℂ) := by
  have hs : HasCompactSupport doubleVal :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1/2:ℝ)) (b:=3))
      (fun y hy => by_contra fun h => hy (doubleOut y h))
  refine hs.toSchwartzMap (contDiff_iff_contDiffAt.mpr ?_)
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1/2)] with y hy
    exact doubleOut y (fun m => not_lt_of_ge m.1 hy)
  exact ((wgt.smooth ⊤).contDiffAt.mul
    (smooth_real.contDiffAt.comp x (contDiffAt_id.inv h))).div_const _

set_option maxHeartbeats 950000 in
theorem doubleWindow : Window doubleCut := by
  refine ⟨doubleOut,fun y hy => ?_⟩
  have p : 0 < y := by linarith [hy.1]
  have e : y⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ p).mpr (by linarith [hy.1])
  change ‖wgt y * (y⁻¹:ℝ) / 2‖ ≤ _
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),Complex.norm_ofNat]
  nlinarith only [mul_le_mul_of_nonneg_right (w_window.size y hy) (inv_nonneg.mpr p.le),
    mul_le_mul_of_nonneg_right e (inv_nonneg.mpr p.le)]

set_option maxHeartbeats 950000 in
theorem any_change {w : 𝓢(ℝ, ℂ)} (hw : Window w) (φ : Amp)
    (e : ∀ y : ℝ, 0 < y → w y = (y⁻¹:ℝ) * φ.val (Real.log y)) (f : 𝓢(ℝ, ℂ)) (A : ℝ) :
    (𝓕 (cut hw f)) (-A) = ∫ t, f t * 𝓕 (oscill φ A) t := by
  rw [← SchwartzMap.integral_fourier_mul_eq,← integral_comp_log_Ioi_zero,
    SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  have hzero : ∀ y ∉ Ioi (0:ℝ), Complex.exp (↑(-2 * π * y * -A) * Complex.I) •
      cut hw f y = 0 := by
    intro y hy
    change _ • logKernel w f y = _
    rw [outside_log hw f y (fun m => hy (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) m.1)),
      smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change Complex.exp (↑(-2 * π * y * -A) * Complex.I) • (w y * (𝓕 f) (Real.log y)) =
    y⁻¹ • ((𝓕 f) (Real.log y) * oscill φ A (Real.log y))
  rw [oscill_apply,e y hy,Real.exp_log (show 0 < y from hy),smul_eq_mul,Complex.real_smul,
    show -2 * π * y * -A = 2 * π * y * A by ring, wave]
  ring

set_option maxHeartbeats 950000 in
theorem double_change (f : 𝓢(ℝ, ℂ)) (A : ℝ) :
    (𝓕 (cut doubleWindow f)) (-A) = ∫ t, f t * 𝓕 (oscill reduced A) t := by
  apply any_change
  intro y hy
  change doubleVal y = (y⁻¹:ℝ) * ((bump (Real.exp (Real.log y)):ℂ) * (Real.exp (-Real.log y):ℂ) / 2)
  rw [Real.exp_neg,Real.exp_log hy,doubleVal,wval]
  ring

set_option maxHeartbeats 950000 in
def ramp {V : ℝ} (hv : 0 < V) (μ : Weight) : 𝓢(ℝ, ℂ) := by
  have h : HasCompactSupport (low hv μ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-2*V) (b:=2*V))
      (fun y hy => by_contra fun h => hy (low_support hv μ y h))
  exact (h.mul_left (f:=twistFactor)).toSchwartzMap
    ((show ContDiff ℝ ∞ twistFactor by unfold twistFactor;have r124Fact0 := @smooth_real; fun_prop).mul ((low hv μ).smooth ⊤))

set_option maxHeartbeats 950000 in
theorem ramp_eq {V : ℝ} (hv : 0 < V) (μ : Weight) (t : ℝ) :
    ramp hv μ t = twistFactor t * low hv μ t := rfl

set_option maxHeartbeats 950000 in
theorem ramp_support {V : ℝ} (hv : 0 < V) (μ : Weight) (t : ℝ) (h : t ∉ Icc (-2*V) (2*V)) :
    ramp hv μ t = 0 := by rw [ramp_eq,low_support hv μ _ h,mul_zero]

set_option maxHeartbeats 950000 in
theorem ramp_bound {V B : ℝ} (hv : 0 < V) (μ : Weight)
    (h : ∀ t, |t| ≤ 2*V → (1+|t|)*‖transform μ t‖ ≤ B)
    (t : ℝ) : ‖ramp hv μ t‖ ≤ 8*B := by
  by_cases p : |t| ≤ 2*V
  · rw [ramp_eq,norm_mul,low_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (thick hv).nonneg]
    have e := mul_le_of_le_one_left (norm_nonneg (transform μ t)) ((thick hv).le_one (x:=t))
    exact (mul_le_mul (factor_bound t) e (by have := (thick hv).nonneg (x:=t);positivity) (by positivity)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (h t p) (by norm_num))
  rw [ramp_support hv μ t (fun k => p (abs_le.mpr ⟨by linarith [k.1],k.2⟩)),norm_zero]
  have := h 0 (by rw [abs_zero];positivity)
  have a : 0 ≤ B := le_trans (by positivity) this
  positivity

end
end R124.Paper.Scale
end
