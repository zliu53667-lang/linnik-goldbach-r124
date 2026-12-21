import Conjectures.Goldbach.LinnikThreeUnconditional.Basic02
import Conjectures.Goldbach.LinnikThreeUnconditional.Basic01
import Conjectures.Goldbach.LinnikThreeUnconditional.Density01
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.LargeSieve.AdditiveLargeSieve
import Mathlib.Analysis.Real.Pi.Bounds

-- R124Port.Conductor
section
namespace R124.Paper.Center
open DirichletCharacter

def PrimitiveGRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ.IsPrimitive →
  ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem factor_nonzero {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    {s : ℂ} (hs : 0 < s.re) {p : ℕ} (hp : p.Prime) :
    1 - χ p * (p:ℂ) ^ (-s) ≠ 0 := by
  have a : ‖(p:ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have h : ‖χ p * (p:ℂ)^(-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt a
  intro z
  rw [← sub_eq_zero.mp z,norm_one] at h
  exact (lt_irrefl _) h

theorem all_of_primitive (g : PrimitiveGRH) : DirichletGRH := by
  intro Q inst χ s hs ht hz
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have ne : s ≠ 1 := by
    rintro rfl
    simp at ht
  have e := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (s:=s) (Or.inr ne)
  rw [changeLevel_primitiveCharacter,hz] at e
  apply g _ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs ht
  exact (mul_eq_zero.mp e.symm).resolve_right (Finset.prod_ne_zero_iff.mpr
    (fun p hp => factor_nonzero _ hs (Nat.prime_of_mem_primeFactors hp)))

theorem grh_iff : PrimitiveGRH ↔ DirichletGRH :=
  ⟨all_of_primitive,fun g q _ χ _ s => g q χ s⟩

end R124.Paper.Center
end

-- R124Port.ShiftSeries
section
namespace R124.Paper.Twist
open Complex Filter MeasureTheory Set DirichletCharacter Goldbach GoldbachSmoothing
open scoped Topology Interval BigOperators
noncomputable section

set_option maxHeartbeats 1200000 in
def iv (v : ℝ) : ℂ := v * I
set_option maxHeartbeats 1200000 in
@[simp] theorem iv_re (v : ℝ) : (iv v).re = 0 := by simp [iv]
set_option maxHeartbeats 1200000 in
@[simp] theorem iv_im (v : ℝ) : (iv v).im = v := by simp [iv]

set_option maxHeartbeats 1200000 in
theorem translate (s : ℂ) (t v : ℝ) :
    s + (↑(t+v) : ℂ)*I = s + (t:ℂ)*I + iv v := by
  rw [ofReal_add,add_mul,← add_assoc]; rfl

set_option maxHeartbeats 1200000 in
def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) : ℂ :=
  twistedCoefficient χ n * (n:ℂ) ^ iv v

set_option maxHeartbeats 1200000 in
@[simp] theorem coeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) :
    coeff χ v 0 = 0 := by rw [coeff,twistedCoefficient_zero,zero_mul]

set_option maxHeartbeats 1200000 in
theorem coeff_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) :
    ‖coeff χ v n‖ = ‖twistedCoefficient χ n‖ := by
  by_cases h : n = 0
  · rw [h,coeff_zero,twistedCoefficient_zero]
  rw [coeff,norm_mul,norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h),iv_re,
    Real.rpow_zero,mul_one]

set_option maxHeartbeats 1200000 in
theorem shifted_series {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ) :
    LSeries (coeff χ v) (z + iv v) = LSeries (twistedCoefficient χ) z := by
  unfold LSeries
  refine tsum_congr fun n => ?_
  by_cases h : n = 0
  · subst n; simp
  have d : (n:ℂ) ≠ 0 := by exact_mod_cast h
  rw [LSeries.term_of_ne_zero h,LSeries.term_of_ne_zero h,coeff,cpow_add _ _ d]
  exact mul_div_mul_right _ _ (cpow_ne_zero_iff.mpr (Or.inl d))

set_option maxHeartbeats 1200000 in
theorem absolute {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ) :
    Summable fun n => ‖LSeries.term (coeff χ v) (2 : ℂ) n‖ := by
  have s : Summable fun n => ‖LSeries.term (twistedCoefficient χ) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  refine s.congr fun n => ?_
  by_cases h : n = 0
  · subst n; simp
  rw [LSeries.term_of_ne_zero h,LSeries.term_of_ne_zero h,norm_div,norm_div,coeff_norm]

set_option maxHeartbeats 1200000 in
def right {q : ℕ} (χ : DirichletCharacter ℂ q) (v x h t : ℝ) :=
    LSeries (coeff χ v) (2+(t:ℂ)*I) * GoldbachSmoothing.kernel x h (2+(t:ℂ)*I)

set_option maxHeartbeats 1200000 in
theorem right_int {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) : Integrable (right χ v x h) := by
  unfold right
  simpa only [ofReal_ofNat] using
    integrable_LSeries_mul_kernel (coeff χ v) hx hh (σ:=2) (by norm_num) (absolute χ v)

set_option maxHeartbeats 1200000 in
theorem right_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∑' n, coeff χ v n * GoldbachSmoothing.cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, right χ v x h t) := by
  simpa only [right,ofReal_ofNat] using
    cutoff_tsum_eq_vertical (coeff χ v) (coeff_zero χ v) hx hh (σ:=2)
      (by norm_num) (absolute χ v)

set_option maxHeartbeats 1200000 in
theorem right_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (v x h t : ℝ) :
    right χ v x h (t+v) =
      contourLog χ (2+(t:ℂ)*I) * GoldbachSmoothing.kernel x h (2+(t:ℂ)*I + iv v) := by
  let s : ℂ := 2 + (t:ℂ)*I
  have hr : 1 < s.re := by norm_num [s]
  have hn : s ≠ 1 := by rintro he; rw [he,one_re] at hr; exact lt_irrefl _ hr
  have hz := LFunction_ne_zero_of_one_le_re χ (Or.inr hn) hr.le
  rw [right,translate,shifted_series,LSeries_twistedCoefficient_eq χ hr,contourLog,
    logDeriv_regularizedL_eq χ hn hz]
  ring

set_option maxHeartbeats 1200000 in
theorem unsmooth {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) (X : ℕ)
    (hX : 2 ≤ X) :
    ‖(∑' n, coeff χ v n * GoldbachSmoothing.cutoff X (Real.sqrt X) n) -
        ∑ n ∈ Finset.range (X + 1), coeff χ v n‖ ≤
      Real.sqrt (X : ℝ) * Real.log (2 * (X : ℝ)) := by
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast hX
  have hs : Real.sqrt (X:ℝ) ≤ (X:ℝ) := by
    simpa [Real.sqrt_sq (show 0 ≤ (X:ℝ) by positivity)] using
      Real.sqrt_le_sqrt (show (X:ℝ) ≤ X^2 by nlinarith)
  apply norm_cutoff_sub_sharp _ _ (by positivity) (Real.log_nonneg (by linarith))
  intro n hn
  rw [coeff_norm]
  by_cases h : n = 0
  · rw [h,twistedCoefficient_zero,norm_zero]; exact Real.log_nonneg (by linarith)
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  change ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hp (by linarith)))

end
end R124.Paper.Twist
end

-- R124Port.ShiftZeros
section
namespace R124.Paper.Twist
open Complex Filter MeasureTheory Set DirichletCharacter Goldbach GoldbachSmoothing
open scoped Classical Topology Interval BigOperators
noncomputable section

set_option maxHeartbeats 950000 in
def Q (q : ℕ) (v : ℝ) : ℝ := 2*(q:ℝ)*(1+|v|)

set_option maxHeartbeats 950000 in
theorem Q_one (q : ℕ) [NeZero q] (v : ℝ) : 1 ≤ Q q v := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold Q
  nlinarith [abs_nonneg v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg v)]

set_option maxHeartbeats 950000 in
theorem log_boost (q : ℕ) [NeZero q] (t v : ℝ) :
    logHeight q t ≤ Real.log (2*Q q v*(2+|t+v|)) := by
  have h : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply Real.log_le_log (by positivity : 0 < 2*(q:ℝ)*(2+|t|))
  rw [show 2*Q q v*(2+|t+v|) = 2*q*(2*(1+|v|)*(2+|t+v|)) by unfold Q; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : |t| ≤ |t+v| + |v| := by simpa using abs_sub (t+v) v
  nlinarith [abs_nonneg (t+v),abs_nonneg v,mul_nonneg (abs_nonneg v) (abs_nonneg (t+v))]

set_option maxHeartbeats 950000 in
theorem log_bucket (q : ℕ) [NeZero q] {t k : ℝ} (v : ℝ) (hk : 0 ≤ k)
    (ht : |t| ≤ k+1) :
    logHeight q (t-v) ≤ Real.log (2*Q q v*(k+2)) := by
  have h : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply Real.log_le_log (by positivity : 0 < 2*(q:ℝ)*(2+|t-v|))
  rw [show 2*Q q v*(k+2) = 2*q*(2*(1+|v|)*(k+2)) by unfold Q; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [abs_sub t v,abs_nonneg v,mul_nonneg hk (abs_nonneg v)]

set_option maxHeartbeats 950000 in
theorem slice_count (hg : Goldbach.GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (S : Finset ℂ) (t : ℝ),
      (∑ z ∈ S.filter (fun z => z ∈ criticalZeroSlice (regularizedL χ) t),
        (analyticOrderNatAt (regularizedL χ) z:ℝ)) ≤ K * logHeight q t := by
  classical
  obtain ⟨K,hK,h⟩ := uniform_dirichlet_zero_slice hg
  refine ⟨K,hK,?_⟩
  intro q _ χ S t
  let F := regularizedL χ
  let m : ℂ → ℝ := fun z => analyticOrderNatAt F z
  obtain ⟨hf,hb⟩ := h q χ t
  have sub : S.filter (fun z => z ∈ criticalZeroSlice F t) ⊆ hf.toFinset :=
    fun _ hz => hf.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  have hs : Function.support ((criticalZeroSlice F t).indicator m) ⊆ (hf.toFinset:Set ℂ) := by
    intro z hz
    apply hf.mem_toFinset.mpr
    exact by_contra fun h => hz (indicator_of_notMem h _)
  have he : (∑ᶠ z : ℂ, (criticalZeroSlice F t).indicator m z) = ∑ z ∈ hf.toFinset, m z := by
    rw [finsum_eq_sum_of_support_subset _ hs]
    exact Finset.sum_congr rfl fun z hz => indicator_of_mem (hf.mem_toFinset.mp hz) _
  exact (Finset.sum_le_sum_of_subset_of_nonneg (f:=m) sub (fun z _ _ => by unfold m; positivity)).trans
    (he.symm.le.trans hb)

set_option maxHeartbeats 950000 in
theorem shifted_residues (hg : Goldbach.GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (v x : ℝ) (S : Finset ℂ), 2 ≤ x →
      (∀ ρ ∈ S, 0 < ρ.re ∧ regularizedL χ ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt (regularizedL χ) ρ : ℂ) *
          GoldbachSmoothing.kernel x (Real.sqrt x) (ρ + iv v)‖ ≤
        D * Real.sqrt x * Real.log (2 * Q q v * x) ^ 2 := by
  classical
  obtain ⟨K,hK,hc⟩ := slice_count hg
  refine ⟨256*(2*K),by positivity,?_⟩
  intro q _ χ v x S hx hS
  let F := regularizedL χ
  let m := fun z : ℂ => (analyticOrderNatAt F z:ℝ)
  let T := S.image (fun z => z + iv v)
  let w := fun z => m (z - iv v)
  have inj : Set.InjOn (fun z => z + iv v) (S:Set ℂ) :=
    fun _ _ _ _ hz => add_right_cancel hz
  have hp (z : ℂ) : 0 ≤ m z := by dsimp [m]; positivity
  have line (z : ℂ) (hz : z ∈ S) : z.re = 1/2 :=
    regularizedL_zero_line χ hg (hS z hz).1 (hS z hz).2
  have tl (z : ℂ) (hz : z ∈ T) : z.re = 1/2 := by
    obtain ⟨z,hz₀,rfl⟩ := Finset.mem_image.mp hz
    rw [add_re,iv_re,add_zero,line z hz₀]
  have bucket (k : ℕ) :
      (∑ z ∈ T.filter (fun z => Nat.floor |z.im| = k), w z) ≤
        2*K * Real.log (2 * Q q v * ((k:ℝ)+2)) := by
    let t : ℝ := (k:ℝ)+1/2
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have valid (z : ℂ) (hz : z ∈ S) (hu : Nat.floor |z.im+v| = k) :
        z ∈ criticalZeroSlice F (t-v) ∨ z ∈ criticalZeroSlice F (-t-v) := by
      have a := Nat.floor_le (abs_nonneg (z.im+v))
      have b := Nat.lt_floor_add_one |z.im+v|
      rw [hu] at a b
      have u : z.re < 1 := by linarith [line z hz]
      by_cases e : 0 ≤ z.im+v
      · rw [abs_of_nonneg e] at a b
        exact Or.inl ⟨(hS z hz).1,u,abs_le.mpr ⟨by dsimp [t]; linarith,by dsimp [t];linarith⟩,
          (hS z hz).2⟩
      · rw [abs_of_neg (lt_of_not_ge e)] at a b
        exact Or.inr ⟨(hS z hz).1,u,abs_le.mpr ⟨by dsimp [t]; linarith,by dsimp [t];linarith⟩,
          (hS z hz).2⟩
    have hsplit : (∑ z ∈ T.filter (fun z => Nat.floor |z.im| = k), w z) ≤
        (∑ z ∈ S.filter (fun z => z ∈ criticalZeroSlice F (t-v)), m z) +
        (∑ z ∈ S.filter (fun z => z ∈ criticalZeroSlice F (-t-v)), m z) := by
      unfold T
      simp only [Finset.sum_filter,Finset.sum_image inj,← Finset.sum_add_distrib,
        w,add_sub_cancel_right,add_im,iv_im]
      refine Finset.sum_le_sum fun z hz => ?_
      have nonneg (p : Prop) [Decidable p] : 0 ≤ (if p then m z else 0) := by
        split
        · exact hp z
        · exact le_rfl
      by_cases h : Nat.floor |z.im+v| = k
      · rcases valid z hz h with h₁|h₂
        · simp only [h,ite_true,h₁]; exact le_add_of_nonneg_right (nonneg _)
        · simp only [h,ite_true,h₂]; exact le_add_of_nonneg_left (nonneg _)
      · rw [ite_eq_right h]
        exact add_nonneg (nonneg _) (nonneg _)
    have per (t' : ℝ) (ht' : |t'| ≤ (k:ℝ)+1) :=
      (hc q χ S (t'-v)).trans (mul_le_mul_of_nonneg_left
          (log_bucket q v (Nat.cast_nonneg k) ht') hK.le)
    have e : |t| ≤ (k:ℝ)+1 := by rw [abs_of_nonneg ht]; dsimp [t]; linarith
    refine hsplit.trans ?_
    refine (add_le_add (per t e) (per (-t) (by rwa [abs_neg]))).trans_eq ?_
    ring
  have bound := smoothed_zero_sum_le (Q_one q v) hx (by positivity : 0 ≤ 2*K)
      T w (fun z _ => hp _) tl bucket
  unfold T at bound
  rw [Finset.sum_image inj] at bound
  simp only [w,add_sub_cancel_right] at bound
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => (show
    ‖(analyticOrderNatAt (regularizedL χ) z : ℂ) * GoldbachSmoothing.kernel x (Real.sqrt x) (z + iv v)‖ ≤
      m z * ‖GoldbachSmoothing.kernel x (Real.sqrt x) (z + iv v)‖ by simp [m,F])).trans bound)

end
end R124.Paper.Twist
end

-- R124Port.ShiftContour
section
namespace R124.Paper.Twist
open Complex Filter MeasureTheory Set DirichletCharacter Goldbach GoldbachSmoothing
open scoped Topology Interval BigOperators
noncomputable section

set_option maxHeartbeats 950000 in
def path {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v x h : ℝ) (z : ℂ) :=
  contourLog χ z * GoldbachSmoothing.kernel x h (z + iv v)

set_option maxHeartbeats 950000 in
def vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v x h a b : ℝ) :=
  ∫ t : ℝ in a..b, path χ v x h (((9/20:ℝ):ℂ) + (t:ℂ)*I)

set_option maxHeartbeats 950000 in
def horizontal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v x h u : ℝ) :=
  ∫ σ : ℝ in (9/20:ℝ)..2, path χ v x h ((σ:ℂ) + (u:ℂ)*I)

set_option maxHeartbeats 950000 in
theorem left_estimate :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (v x A a b : ℝ), 2 ≤ x → 0 ≤ A → Goldbach.GRH →
      (∀ t : ℝ, ‖contourLog χ (((9/20:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ A*logHeight q t) →
      ‖vertical χ v x (Real.sqrt x) a b‖ ≤
        D * A * Real.sqrt x * Real.log (2*Q q v*x)^2 := by
  obtain ⟨D,hD,h⟩ := norm_left_vertical_integral_le
  refine ⟨D,hD,?_⟩
  intro q _ χ v x A a b hx hA hg hb
  let g := fun t : ℝ => contourLog χ (((9/20:ℝ):ℂ)+((t-v:ℝ):ℂ)*I)
  have hc : Continuous g := (contourLog_continuous_left χ hg).comp
    (continuous_id.sub continuous_const)
  have bd (t : ℝ) : ‖g t‖ ≤ A*Real.log (2*Q q v*(2+|t|)) := by
    have e := log_boost q (t-v) v
    rw [sub_add_cancel] at e
    exact (hb (t-v)).trans (mul_le_mul_of_nonneg_left e hA)
  have r := h g x (Q q v) A (a+v) (b+v) hx (Q_one q v) hA hc bd
  rw [← intervalIntegral.integral_comp_add_right _ v] at r
  simpa only [vertical,path,g,add_sub_cancel_right,translate] using r

set_option maxHeartbeats 950000 in
theorem horizontal_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h B : ℝ} (v : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (hB : 0 ≤ B)
    (u : ℕ → ℝ) (hu : Tendsto (fun n => |u n|) atTop atTop)
    (hb : ∀ n, ∀ σ ∈ Icc (9/20:ℝ) 2, ‖contourLog χ ((σ:ℂ)+(u n:ℂ)*I)‖ ≤
      B * logHeight q (u n) ^ 2) :
    Tendsto (fun n => horizontal χ v x h (u n)) atTop (𝓝 0) := by
  let j := fun n => u n + v
  let g := fun z : ℂ => contourLog χ (z - iv v)
  have ht : Tendsto (fun n => |j n|) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hu.eventually_ge_atTop (a+|v|)] with n hn
    have e : |u n| ≤ |j n|+|v| := by simpa [j] using abs_sub (u n + v) v
    linarith
  have hs (σ : ℝ) (n : ℕ) :
      g ((σ:ℂ)+(j n:ℂ)*I) = contourLog χ ((σ:ℂ)+(u n:ℂ)*I) := by
    unfold g j; rw [translate,add_sub_cancel_right]
  have bb (n : ℕ) (σ : ℝ) (hσ : σ ∈ Icc (9/20:ℝ) 2) :
      ‖g ((σ:ℂ)+(j n:ℂ)*I)‖ ≤ B*Real.log (2*Q q v*(2+|j n|))^2 := by
    rw [hs]
    exact (hb n σ hσ).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (logHeight_ge_one q (u n)))
        (log_boost q (u n) v) 2) hB)
  have e := tendsto_horizontal_kernel_integral_zero hx hh
    (by norm_num : (9/20:ℝ) ≤ 2) (Q_one q v) hB g j ht (Eventually.of_forall bb)
  simp only [hs] at e
  simpa only [j,translate,horizontal,path] using e

set_option maxHeartbeats 950000 in
theorem right_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (v x h a b : ℝ) :
    (∫ t : ℝ in a..b, path χ v x h (((2:ℝ):ℂ)+(t:ℂ)*I)) =
      ∫ t : ℝ in a+v..b+v, right χ v x h t := by
  rw [← intervalIntegral.integral_comp_add_right _ v]
  simp only [path,ofReal_ofNat,right_line]

set_option maxHeartbeats 950000 in
theorem smooth (hg : Goldbach.GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ)
      (X : ℕ), 2 ≤ X →
      ‖(∑' n, coeff χ v n * GoldbachSmoothing.cutoff X (Real.sqrt X) n) -
        principalFlag χ * GoldbachSmoothing.kernel X (Real.sqrt X) (1 + iv v)‖ ≤
        D * Real.sqrt X * Real.log (2*Q q v*X)^2 := by
  classical
  obtain ⟨A,B,hA,hB,bd⟩ := dirichlet_contour_bounds hg uniform_dirichlet_log_control
  obtain ⟨L,hL,hvel⟩ := left_estimate
  obtain ⟨Z,hZ,hres⟩ := shifted_residues hg
  let c : ℝ := 1/(2*Real.pi)
  refine ⟨c*(L*A)+Z,by dsimp [c]; positivity,?_⟩
  intro q _ χ v X hX
  let x : ℝ := X
  let h := Real.sqrt x
  let K := fun z : ℂ => GoldbachSmoothing.kernel x h (z+iv v)
  let F := regularizedL χ
  let δ := principalFlag χ
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hX
  have p : 0 < x := by linarith
  have hp : 0 < h := Real.sqrt_pos.2 p
  obtain ⟨lb,ub⟩ := bd q χ
  let good := fun u : ℝ =>
    (∀ z : ℂ, 0 < z.re → F z = 0 → z.im ≠ u) ∧
      (∀ σ ∈ Icc (9/20:ℝ) 2, ‖contourLog χ ((σ:ℂ)+(u:ℂ)*I)‖ ≤ B*logHeight q u^2)
  obtain ⟨lo,up,_,sign,gu,bot,top,ab,atp⟩ := exists_height_sequences good ub
  choose S hz hi hr using fun n : ℕ => exists_regularizedL_contourZeros χ hg
    (lo n) (up n) (gu n).1.1 (gu n).2.1
  let zsum := fun n => ∑ z ∈ S n, (analyticOrderNatAt F z:ℂ) * K z
  let vert := fun n => vertical χ v x h (lo n) (up n)
  let hori := horizontal χ v x h
  let err := fun n => I * (hori (lo n) - hori (up n))
  have vl (n) : ‖vert n‖ ≤ L*A*Real.sqrt x*Real.log (2*Q q v*x)^2 :=
    hvel q χ v x A _ _ hx hA.le hg lb
  have zl (n) : ‖zsum n‖ ≤ Z*Real.sqrt x*Real.log (2*Q q v*x)^2 :=
    hres q χ v x _ hx (hr n)
  have hor1 := horizontal_zero χ v hx hp hB.le lo ab (fun n => (gu n).1.2)
  have hor2 := horizontal_zero χ v hx hp hB.le up atp (fun n => (gu n).2.2)
  have tend : Tendsto err atTop (𝓝 0) := by
    simpa only [err,hori,sub_zero,mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => I) atTop (𝓝 I)).mul (hor1.sub hor2)
  have rect (n) : (∫ t : ℝ in lo n+v..up n+v, right χ v x h t) =
      vert n + (2 * Real.pi) • (δ*K 1-zsum n) + err n := by
    have ha : AnalyticOnNhd ℂ F (Icc (9/20:ℝ) 2 ×ℂ Icc (lo n) (up n)) :=
      (analytic_regularizedL χ).mono (subset_univ _)
    have hk : AnalyticOnNhd ℂ K (Icc (9/20:ℝ) 2 ×ℂ Icc (lo n) (up n)) := by
      intro s hs
      have e : 0 < (s+iv v).re := by
        rw [add_re,iv_re,add_zero]; exact (by norm_num : (0:ℝ)<9/20).trans_le hs.1.1
      exact (kernel_analytic p hp _ e).comp (analyticAt_id.add analyticAt_const)
    have r := rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K (S n) δ
      (by norm_num) (by norm_num) (sign n).1 (sign n).2 ha hk
      (fun z h => ⟨fun e => (hz n z).2 ⟨h,e⟩, fun e => ((hz n z).1 e).2⟩)
      (fun z e => ⟨(hi n z e).1.1,(hi n z e).1.2,(hi n z e).2.1,(hi n z e).2.2⟩)
      (fun z _ => regularizedL_analyticOrder_ne_top χ z) (regularizedL_ne_zero_at_one χ)
    rw [← right_shift]
    simpa only [Complex.real_smul,ofReal_mul,ofReal_ofNat,vert,vertical,err,hori,
      horizontal,path,contourLog,zsum,K] using right_vertical_integral_of_rect r
  have a : Tendsto (fun i => lo i+v) atTop atBot := by
    refine tendsto_atBot.2 fun y => ?_
    filter_upwards [bot.eventually_le_atBot (y-v)] with i e using le_sub_iff_add_le.mp e
  have b : Tendsto (fun i => up i+v) atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [top.eventually_ge_atTop (y-v)] with i e using sub_le_iff_le_add.mp e
  have g := vertical_contour_error_le (right_int χ v p hp) a b tend
    (Eventually.of_forall rect) (Eventually.of_forall vl) (Eventually.of_forall zl)
  rw [right_eq χ v p hp]
  change ‖c • (∫ t : ℝ, right χ v x h t) - δ*K 1‖ ≤ _
  exact g.trans_eq (by dsimp [c,x]; ring)

end
end R124.Paper.Twist
end

-- R124Port.TwistedPNT
section
namespace R124.Paper.Twist
open Complex Filter MeasureTheory Set DirichletCharacter Goldbach GoldbachSmoothing
open scoped Topology Interval BigOperators
noncomputable section

set_option maxHeartbeats 950000 in
def primitive (v x : ℝ) : ℂ := (x:ℂ) ^ (1+iv v) / (1+iv v)

set_option maxHeartbeats 950000 in
theorem primitive_sub (v x y : ℝ) :
    primitive v y - primitive v x = ∫ t : ℝ in x..y, (t:ℂ) ^ (iv v) := by
  rw [integral_cpow (Or.inl (show -1 < (iv v).re by simp)),primitive,primitive,
    ← sub_div,add_comm (iv v)]

set_option maxHeartbeats 950000 in
theorem primitive_lip (v : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    ‖primitive v y - primitive v x‖ ≤ y-x := by
  rw [primitive_sub]
  have h : ∀ t ∈ uIoc x y, ‖(t:ℂ) ^ (iv v)‖ ≤ 1 := by
    intro t ht
    rw [uIoc_of_le hy] at ht
    rw [norm_cpow_eq_rpow_re_of_pos (hx.trans ht.1),iv_re,Real.rpow_zero]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq
    (by rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hy)])

set_option maxHeartbeats 950000 in
theorem kernel_shift {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (v : ℝ) :
    ‖GoldbachSmoothing.kernel x h (1+iv v) - primitive v x‖ ≤ h := by
  have p : 0 < (1+iv v).re := by simp
  have ip : IntervalIntegrable (primitive v) volume x (x+h) :=
    ((continuous_ofReal_cpow_const p).intervalIntegrable _ _).div_const (1+iv v)
  have d : GoldbachSmoothing.kernel x h (1+iv v) - primitive v x =
      (∫ t : ℝ in x..x+h, primitive v t - primitive v x) / (h:ℂ) := by
    rw [kernel_eq_interval p,intervalIntegral.integral_sub ip intervalIntegrable_const,
        intervalIntegral.integral_const,show x+h-x=h by ring,Complex.real_smul]
    unfold primitive
    rw [intervalIntegral.integral_div]
    have u : (h:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
    have s : 1+iv v ≠ 0 := by intro he; simp [he] at p
    field_simp
  have le : ∀ t ∈ uIoc x (x+h), ‖primitive v t - primitive v x‖ ≤ h := by
    intro t ht
    rw [uIoc_of_le (by linarith : x ≤ x+h)] at ht
    exact (primitive_lip v hx ht.1.le).trans (by linarith [ht.2])
  rw [d,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
  simpa only [add_sub_cancel_left,abs_of_pos hh] using
    intervalIntegral.norm_integral_le_of_norm_le_const le

set_option maxHeartbeats 950000 in
theorem flag (q : ℕ) (χ : DirichletCharacter ℂ q) : ‖principalFlag χ‖ ≤ 1 := by
  classical
  unfold principalFlag
  split <;> simp

set_option maxHeartbeats 950000 in
def height (q : ℕ) (v x : ℝ) : ℝ := 1+Real.log (2*Q q v*x)
set_option maxHeartbeats 950000 in
theorem height_one (q : ℕ) [NeZero q] (v : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ height q v x := by
  have h := Q_one q v
  have a := one_le_mul_of_one_le_of_one_le (show 1 ≤ 2*Q q v by linarith) hx
  exact le_add_of_nonneg_right (Real.log_nonneg a)

set_option maxHeartbeats 950000 in
theorem height_mono (q : ℕ) [NeZero q] (v : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    height q v x ≤ height q v y := by
  have p := zero_lt_one.trans_le (Q_one q v)
  exact add_le_add le_rfl (Real.log_le_log (by positivity) (by gcongr))

set_option maxHeartbeats 950000 in
theorem height_log (q : ℕ) [NeZero q] (v : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.log (2*x) ≤ height q v x := by
  have h := Q_one q v
  have e : 2*x ≤ 2*Q q v*x := mul_le_mul_of_nonneg_right (by linarith) hx.le
  exact (Real.log_le_log (by positivity) e).trans (le_add_of_nonneg_left zero_le_one)

set_option maxHeartbeats 950000 in
theorem sharp (hg : Center.PrimitiveGRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (v : ℝ) (X : ℕ), 2 ≤ X →
      ‖(∑ n ∈ Finset.range (X+1), coeff χ v n) - principalFlag χ * primitive v X‖ ≤
        D * Real.sqrt X * height q v X ^ 2 := by
  obtain ⟨D,hD,h⟩ := smooth (Center.all_of_primitive hg)
  refine ⟨D+2,by positivity,?_⟩
  intro q _ χ v X hX
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast hX
  have hp : 0 < (X:ℝ) := by linarith
  let W := height q v X
  have w : 1 ≤ W := height_one q v (by linarith)
  have b : 1 ≤ W^2 := by nlinarith
  have sq : Real.log (2*Q q v*X)^2 ≤ W^2 := by
    change (1:ℝ) ≤ 1 + Real.log (2*Q q v*X) at w
    unfold W height
    nlinarith
  have u := (unsmooth χ v X hX).trans (mul_le_mul_of_nonneg_left
    ((height_log q v hp).trans (by nlinarith : W ≤ W^2)) (Real.sqrt_nonneg _))
  have p := (h q χ v X hX).trans (mul_le_mul_of_nonneg_left sq (by positivity))
  have t : ‖principalFlag χ * GoldbachSmoothing.kernel X (Real.sqrt X) (1+iv v) -
          principalFlag χ * primitive v X‖ ≤ Real.sqrt X * W^2 := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (flag q χ)).trans
      ((kernel_shift hp (Real.sqrt_pos.2 hp) v).trans
        (le_mul_of_one_le_right (Real.sqrt_nonneg _) b))
  rw [norm_sub_rev] at u
  have tri {a b c : ℂ} {x y : ℝ} (u : ‖a-b‖ ≤ x) (t : ‖b-c‖ ≤ y) :
      ‖a-c‖ ≤ x+y := by
    rw [← sub_add_sub_cancel a b c]
    exact (norm_add_le _ _).trans (add_le_add u t)
  refine (tri u (tri p t)).trans_eq ?_
  dsimp [W]
  ring

end
end R124.Paper.Twist
end

-- R124Port.PrimeTwist
section
namespace R124.Paper.Twist
open Complex Filter MeasureTheory Set DirichletCharacter Goldbach GoldbachSmoothing
open scoped Topology Interval BigOperators
noncomputable section

set_option maxHeartbeats 950000 in
def cum (c : ℕ → ℂ) (x : ℝ) := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n

set_option maxHeartbeats 950000 in
theorem cum_eq (c : ℕ → ℂ) (x : ℝ) :
    cum c x = ∑ n ∈ Finset.range (⌊x⌋₊+1), c n := by
  rw [cum,Finset.range_eq_Ico,Finset.Ico_add_one_right_eq_Icc]

set_option maxHeartbeats 950000 in
theorem cum_diff (c : ℕ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    cum c b - cum c a = ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c n := by
  rw [cum_eq,cum_eq,← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.floor_mono hab)),
    Nat.succ_eq_add_one,Nat.succ_eq_add_one,Finset.Ico_add_one_add_one_eq_Ioc]

set_option maxHeartbeats 950000 in
def size (q : ℕ) (v x : ℝ) := Real.sqrt x * height q v x ^ 2

set_option maxHeartbeats 950000 in
theorem realPrefix (hg : Center.PrimitiveGRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (v x X : ℝ), 2 ≤ x → x ≤ X →
      ‖cum (coeff χ v) x - principalFlag χ * primitive v x‖ ≤ D * size q v X := by
  obtain ⟨D,hD,h⟩ := sharp hg
  refine ⟨D+1,by positivity,?_⟩
  intro q _ χ v x X hx hX
  have h2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hx)
  have hf : 2 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast h2
  have p : 0 < (⌊x⌋₊:ℝ) := by linarith
  have fl := Nat.floor_le (show 0 ≤ x by linarith)
  have hfX := fl.trans hX
  have u := height_one q v (show 1 ≤ X by linarith)
  have g := height_one q v (show 1 ≤ (⌊x⌋₊:ℝ) by linarith)
  have h1 : 1 ≤ size q v X := by
    have r : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le r (by nlinarith : 1 ≤ height q v X ^ 2)
  have w : ‖principalFlag χ * primitive v ⌊x⌋₊ - principalFlag χ * primitive v x‖ ≤ 1 := by
    rw [← mul_sub,norm_mul,norm_sub_rev]
    have e := Nat.lt_floor_add_one x
    exact (mul_le_of_le_one_left (norm_nonneg _) (flag q χ)).trans
      ((primitive_lip v p fl).trans (by linarith))
  have old := (h q χ v _ h2).trans (show D * Real.sqrt ⌊x⌋₊ * height q v ⌊x⌋₊ ^ 2 ≤
      D * size q v X from by
    rw [mul_assoc,size]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hfX)
      (pow_le_pow_left₀ (zero_le_one.trans g) (height_mono q v p hfX) 2)
      (sq_nonneg _) (Real.sqrt_nonneg _)) hD.le)
  rw [cum_eq,← sub_add_sub_cancel _ (principalFlag χ * primitive v ⌊x⌋₊) _]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add old (w.trans h1)).trans_eq (by ring)

set_option maxHeartbeats 950000 in
theorem interval_grh (hg : Center.PrimitiveGRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (v a b X : ℝ), 2 ≤ a → a ≤ b → b ≤ X →
      ‖(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, coeff χ v n) -
        principalFlag χ * (∫ t : ℝ in a..b, (t:ℂ) ^ iv v)‖ ≤ D * size q v X := by
  obtain ⟨D,hD,h⟩ := realPrefix hg
  refine ⟨2*D,by positivity,?_⟩
  intro q _ χ v a b X ha hb hx
  rw [← cum_diff _ hb, ← primitive_sub, mul_sub, sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (h q χ v b X (ha.trans hb) hx) (h q χ v a X ha (hb.trans hx))).trans_eq (by ring)

set_option maxHeartbeats 950000 in
def il (x : ℝ) : ℂ := ↑(Real.log x)⁻¹
set_option maxHeartbeats 950000 in
def dil (x : ℝ) : ℂ := ↑(-x⁻¹ / (Real.log x)^2)

set_option maxHeartbeats 950000 in
theorem il_deriv {x : ℝ} (hx : 1 < x) : HasDerivAt il (dil x) x := by
  have p : 0 < x := by linarith
  exact ((Real.hasDerivAt_log p.ne').inv (Real.log_pos hx).ne').ofReal_comp

set_option maxHeartbeats 950000 in
theorem il_size {a x : ℝ} (ha : 2 ≤ a) (hx : a ≤ x) :
    ‖il x‖ ≤ 2 ∧ ‖dil x‖ ≤ 4/a := by
  have p : 0 < a := by linarith
  have h : 1/2 ≤ Real.log x := by
    linarith [Real.log_le_log (show (0:ℝ)<2 by norm_num) (ha.trans hx),Real.log_two_gt_d9]
  have lp : 0 < Real.log x := by linarith
  unfold il dil
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr lp),Complex.norm_real,
      Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (inv_pos.mpr (p.trans_le hx)),
      abs_of_pos (sq_pos_of_pos lp)]
  refine ⟨(inv_le_iff_one_le_mul₀ lp).mpr (by linarith),?_⟩
  have u : 1 ≤ 4*Real.log x^2 := by nlinarith
  rw [div_le_iff₀ (sq_pos_of_pos lp)]
  calc
    x⁻¹ ≤ a⁻¹ := inv_anti₀ p hx
    _ ≤ (4*Real.log x^2)*a⁻¹ := le_mul_of_one_le_left (by positivity) u
    _ = _ := by ring

set_option maxHeartbeats 950000 in
theorem prim_deriv (v : ℝ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (primitive v) ((x:ℂ) ^ iv v) x := by
  have ne : 1+iv v ≠ 0 := by intro e; have a := congrArg Complex.re e; simp at a
  have d := (hasDerivAt_ofReal_cpow_const h.ne' ne).div_const (1+iv v)
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ne] at d
  exact d

set_option maxHeartbeats 950000 in
theorem dil_cont {a b : ℝ} (ha : 2 ≤ a) : ContinuousOn dil (Icc a b) := by
  intro x hx
  have ht : 1 < x := by linarith [hx.1]
  have hp : x ≠ 0 := by linarith
  have hl := (Real.log_pos ht).ne'
  apply ContinuousAt.continuousWithinAt
  unfold dil
  fun_prop (disch := first | assumption | positivity)

set_option maxHeartbeats 950000 in
def density (v t : ℝ) : ℂ := il t * (t:ℂ)^iv v

set_option maxHeartbeats 950000 in
theorem abel_main (v : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, density v t) =
      il b * primitive v b - il a * primitive v a -
      ∫ t in a..b, dil t * primitive v t := by
  have p (x : ℝ) (hx : x ∈ [[a,b]]) : 1 < x := by
    rw [uIcc_of_le hab] at hx; linarith [hx.1]
  have c : ContinuousOn (fun t : ℝ => (t:ℂ) ^ iv v) [[a,b]] :=
    fun x hx => (continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [p x hx]))).continuousWithinAt
  refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=il) (v:=primitive v) (u':=dil) (v':=fun t => (t:ℂ)^iv v)
    (fun x hx => (il_deriv (p x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (prim_deriv v (by linarith [p x hx] : 0 < x)).continuousAt.continuousWithinAt)
    (fun x hx => il_deriv (p x (Ioo_subset_Icc_self hx)))
    (fun x hx => prim_deriv v (by linarith [p x (Ioo_subset_Icc_self hx)])) ?_
    c.intervalIntegrable
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact dil_cont ha

set_option maxHeartbeats 950000 in
def err (c : ℕ → ℂ) (δ : ℂ) (v t : ℝ) := cum c t - δ * primitive v t

set_option maxHeartbeats 950000 in
theorem abel_exact (c : ℕ → ℂ) (δ : ℂ) (v : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, il n * c n) - δ * (∫ t in a..b, density v t) =
      il b * err c δ v b - il a * err c δ v a -
        ∫ t in a..b, dil t * err c δ v t := by
  have h0 : 0 ≤ a := by linarith
  have d (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt il (dil t) t :=
    il_deriv (by linarith [ht.1])
  have h1 : IntegrableOn (deriv il) (Icc a b) :=
    ((dil_cont ha).integrableOn_Icc).congr_fun (fun t ht => (d t ht).deriv.symm) measurableSet_Icc
  have z := sum_mul_eq_sub_sub_integral_mul c h0 hab (fun t ht =>
    (d t ht).differentiableAt) h1
  have e : (∫ t in Ioc a b, deriv il t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      ∫ t in a..b, dil t * cum c t := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      congrArg (fun x => x * cum c t) (d t (Ioc_subset_Icc_self ht)).deriv
  rw [e] at z
  have ic : IntervalIntegrable (fun t => dil t * cum c t) volume a b :=
    intervalIntegrable_iff_integrableOn_Icc_of_le hab |>.mpr
      (integrableOn_mul_sum_Icc c h0 (dil_cont ha).integrableOn_Icc)
  have ip : IntervalIntegrable (fun t => δ * (dil t * primitive v t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul ((dil_cont ha).mul (fun t ht =>
      (prim_deriv v (by linarith [ht.1] : 0<t)).continuousAt.continuousWithinAt))
  have alt (t : ℝ) :
      dil t * err c δ v t = dil t * cum c t - δ * (dil t * primitive v t) := by
    unfold err; ring
  simp_rw [alt]
  rw [intervalIntegral.integral_sub ic ip,intervalIntegral.integral_const_mul,
      abel_main v ha hab,z]
  simp only [err,cum]
  ring

set_option maxHeartbeats 950000 in
theorem abel_bound (c : ℕ → ℂ) (δ : ℂ) (v : ℝ) {a b E : ℝ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hd : b ≤ 2*a) (he : 0 ≤ E)
    (h : ∀ t ∈ Icc a b, ‖err c δ v t‖ ≤ E) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, il n * c n) - δ * (∫ t in a..b, density v t)‖ ≤ 8*E := by
  have p : 0 < a := by linarith
  have endpt (x : ℝ) (hx : x ∈ Icc a b) : ‖il x * err c δ v x‖ ≤ 2*E := by
    rw [norm_mul]
    exact mul_le_mul (il_size ha hx.1).1 (h x hx) (norm_nonneg _) (by norm_num)
  have per (x : ℝ) (hx : x ∈ uIoc a b) : ‖dil x * err c δ v x‖ ≤ 4/a*E := by
    rw [uIoc_of_le hab] at hx
    rw [norm_mul]
    exact mul_le_mul (il_size ha hx.1.le).2 (h x (Ioc_subset_Icc_self hx))
      (norm_nonneg _) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const per
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  have ct := (hi.trans (mul_le_mul_of_nonneg_left (by linarith : b-a ≤ a)
    (by positivity))).trans_eq (show 4/a*E*a = 4*E by field_simp)
  rw [abel_exact c δ v ha hab]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (endpt b ⟨hab,le_rfl⟩) (endpt a ⟨le_rfl,hab⟩))) ct).trans_eq ?_
  ring

end
end R124.Paper.Twist
end

-- R124Port.TwistedPrimes
section
namespace R124.Paper.Twist
open Complex Filter MeasureTheory Set DirichletCharacter Goldbach GoldbachSmoothing
open scoped Topology Interval BigOperators
noncomputable section

open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 950000 in
def prime {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then χ (n : ZMod q) * (n:ℂ)^iv v else 0

open Finset in
set_option maxHeartbeats 950000 in
theorem remove {X s t q : ℕ} [NeZero q] (hs : 1 ≤ s) (ht : t ≤ X)
    (χ : DirichletCharacter ℂ q) (v : ℝ) :
    ‖(∑ n ∈ Finset.Ioc s t, prime χ v n) - ∑ n ∈ Finset.Ioc s t, il n * coeff χ v n‖ ≤
      (Nat.sqrt X:ℝ)*Nat.log 2 X := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.Ioc s t, if n ∈ highPowers X then (1:ℝ) else 0 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨a₁,a₂⟩ := Finset.mem_Ioc.mp hn
      have p : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have z := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
      unfold prime
      by_cases b : n.Prime
      · have k : il n * (Λ n:ℂ) = 1 := by
          rw [il, ArithmeticFunction.vonMangoldt_apply_prime b,← ofReal_mul,
            inv_mul_cancel₀ p.ne',ofReal_one]
        have e : il n * coeff χ v n = χ (n:ZMod q) * (n:ℂ)^iv v := by
          change il n * (χ (n:ZMod q) * (Λ n:ℂ) * _) = _
          linear_combination (χ (n:ZMod q) * (n:ℂ)^iv v) * k
        rw [ite_eq_left b,e,sub_self,norm_zero]
        split <;> norm_num
      rw [ite_eq_right b,zero_sub,norm_neg,norm_mul,coeff_norm]
      change ‖il n‖ * ‖χ (n : ZMod q) * (Λ n:ℂ)‖ ≤ _
      by_cases h : Λ n = 0
      · simp only [h,ofReal_zero,mul_zero,norm_zero]; split <;> norm_num
      rw [ite_eq_left (mem_highPowers (a₂.trans ht)
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h) b),il,norm_mul,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr p),abs_of_nonneg z,inv_mul_le_iff₀ p,mul_one]
      exact (mul_le_of_le_one_left z (χ.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have e : #{n ∈ Finset.Ioc s t | n ∈ highPowers X} ≤ Nat.sqrt X * Nat.log 2 X := by
        refine (Finset.card_le_card (show _ ⊆ highPowers X from fun _ hx => (mem_filter.mp hx).2)).trans ?_
        unfold highPowers
        exact Finset.card_image_le.trans_eq (by rw [card_product,card_box,card_box])
      exact_mod_cast e

set_option maxHeartbeats 950000 in
theorem powerSize {q : ℕ} [NeZero q] (v : ℝ) {X : ℝ} (hx : 2 ≤ X) :
    (Nat.sqrt ⌊X⌋₊ : ℝ) * Nat.log 2 ⌊X⌋₊ ≤ 2 * size q v X := by
  have f : (⌊X⌋₊:ℝ) ≤ X := Nat.floor_le (by linarith)
  have a : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa)
  have hs : (Nat.sqrt ⌊X⌋₊ : ℝ) ≤ Real.sqrt X := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ f)
    rw [pow_two]; exact_mod_cast Nat.sqrt_le ⌊X⌋₊
  have hlog : (Nat.log 2 ⌊X⌋₊ : ℝ) ≤ 2 * Real.log ⌊X⌋₊ := by
    have r := Real.natLog_le_logb ⌊X⌋₊ 2
    rw [Nat.cast_ofNat,Real.logb,le_div_iff₀ (by positivity)] at r
    linarith only [r, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
       (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 ⌊X⌋₊)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 ⌊X⌋₊)]
  have one := height_one q v (x:=X) (by linarith)
  have l := (Real.log_le_log (show 0 < (⌊X⌋₊:ℝ) by positivity)
    (show (⌊X⌋₊:ℝ) ≤ 2*X by linarith)).trans (height_log q v (by linarith))
  have h : (Nat.log 2 ⌊X⌋₊ : ℝ) ≤ 2 * height q v X ^ 2 := by nlinarith
  unfold size
  rw [← mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_mul hs h (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

set_option maxHeartbeats 950000 in
theorem primes (hg : Center.PrimitiveGRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (v a b X : ℝ), 2 ≤ a → a ≤ b → b ≤ 2*a → b ≤ X →
      ‖(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, prime χ v n) -
        principalFlag χ * (∫ t in a..b, density v t)‖ ≤ D * size q v X := by
  obtain ⟨D,hD,h⟩ := realPrefix hg
  refine ⟨2+8*D,by positivity,?_⟩
  intro q _ χ v a b X ha hab hd hb
  have er := abel_bound (coeff χ v) (principalFlag χ) v ha hab hd
    (E:=D * size q v X) (by unfold size; positivity)
    (fun t ht => h q χ v t X (ha.trans ht.1) (ht.2.trans hb))
  have h₁ : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by push_cast; linarith)
  have e := (remove h₁ (Nat.floor_mono hb) χ v).trans (powerSize v (q:=q) (by linarith))
  rw [add_mul,mul_assoc 8]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add e er)

end
end R124.Paper.Twist
end

-- R124Port.MajorAtom
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

set_option maxHeartbeats 1150000 in
def posAt (M n : ℕ) : Band :=
  Set.projIcc 1 2 (by norm_num) ((n:ℝ)/M)

set_option maxHeartbeats 1150000 in
def atoms (M t : ℕ) (c : ℕ → ℂ) : Weight :=
  ∑ n ∈ Ioc M t, c n • ContinuousMap.evalCLM ℂ (posAt M n)

set_option maxHeartbeats 1150000 in
def part (s t : ℕ) (c : ℕ → ℂ) (x : ℝ) := ∑ n ∈ Ioc s t, c n * osc n x

set_option maxHeartbeats 1150000 in
def twistSum (s t : ℕ) (c : ℕ → ℂ) (v : ℝ) :=
  ∑ n ∈ Ioc s t, c n * (n:ℂ)^Twist.iv v

set_option maxHeartbeats 1150000 in
theorem atoms_apply (M t : ℕ) (c : ℕ → ℂ) (f : Test) :
    atoms M t c f = ∑ n ∈ Ioc M t, c n * f (posAt M n) := by
  rw [atoms,sum_apply];rfl

set_option maxHeartbeats 1150000 in
theorem atoms_norm (M t : ℕ) (c : ℕ → ℂ) :
    ‖atoms M t c‖ ≤ ∑ n ∈ Ioc M t, ‖c n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun _ _ => norm_nonneg _)
  intro f
  rw [atoms_apply,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))

set_option maxHeartbeats 1150000 in
theorem posAt_eq {M t n : ℕ} (hp : 0 < M) (ht : t ≤ 2*M) (hn : n ∈ Ioc M t) :
    (posAt M n:ℝ) = n / (M:ℝ) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
  have h : (n:ℝ)/M ∈ Set.Icc (1:ℝ) 2 := by
    rw [Set.mem_Icc,le_div_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity)]
    exact ⟨by exact_mod_cast lo.le,by exact_mod_cast hi.trans ht⟩
  rw [posAt,Set.projIcc_of_mem _ h]

set_option maxHeartbeats 1150000 in
theorem additive {M t : ℕ} (hp : 0 < M) (ht : t ≤ 2*M) (c : ℕ → ℂ) (x : ℝ) :
    atoms M t c (packet pos (M*x)) = part M t c x := by
  rw [atoms_apply,part]
  apply sum_congr rfl
  intro n hn
  change c n * Scale.wave _ (posAt M n) = _
  rw [posAt_eq hp ht hn,Scale.wave,osc]
  congr 2
  have m : (M:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

set_option maxHeartbeats 1150000 in
theorem pure_phase {y : ℝ} (py : 0 < y) (v : ℝ) :
    (y:ℂ) ^ Twist.iv v = Complex.exp (↑(Real.log y*v)*Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast py.ne'),← Complex.ofReal_log py.le,
    Complex.ofReal_mul,Twist.iv,mul_assoc]

set_option maxHeartbeats 1150000 in
theorem twist_atom {M t n : ℕ} (hp : 0 < M) (ht : t ≤ 2*M) (hn : n ∈ Ioc M t)
    (z : ℝ) :
    packet logPos z (posAt M n) =
      Scale.wave z (-Real.log M) * (n:ℂ)^Twist.iv (2*Real.pi*z) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hp.trans (mem_Ioc.mp hn).1
  have q := pure_phase p (2*Real.pi*z)
  rw [Complex.ofReal_natCast] at q
  change Scale.wave z (Real.log (posAt M n)) = _
  rw [posAt_eq hp ht hn,Real.log_div p.ne' (by positivity),q,Scale.wave,Scale.wave,
    ← Complex.exp_add]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 1150000 in
theorem atom_transform {M t : ℕ} (hp : 0 < M) (ht : t ≤ 2*M)
    (c : ℕ → ℂ) (z : ℝ) :
    ‖Scale.transform (atoms M t c) z‖ = ‖twistSum M t c (2*Real.pi*z)‖ := by
  have e : Scale.transform (atoms M t c) z =
      Scale.wave z (-Real.log M) * twistSum M t c (2*Real.pi*z) := by
    rw [Scale.transform,atoms_apply,twistSum,Finset.mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [twist_atom hp ht hn,mul_left_comm]
  rw [e,norm_mul,wave_norm,one_mul]

set_option maxHeartbeats 1150000 in
theorem atom_window (d : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (M t : ℕ) (c : ℕ → ℂ) (u B : ℝ), 0 < M → t ≤ 2*M →
      (M:ℝ) ≤ (N:ℝ)^d → 0 ≤ u → u ≤ 1 → (∑ n ∈ Ioc M t, ‖c n‖) ≤ (N:ℝ)^d →
      (∀ z, |z| ≤ 2*((1+M*u)*(N:ℝ)^ε) → ‖twistSum M t c (2*Real.pi*z)‖ ≤ B) →
      (∫ x in Set.Icc (-u) u, ‖part M t c x‖^2) ≤
        16*((1+M*u)*(N:ℝ)^ε)*B^2/M + 1/(N:ℝ)^100 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((↑(3*d+52:ℕ)):ℝ)/ε)
  rw [div_lt_iff₀ e,mul_comm _ ε] at hk
  obtain ⟨C,pc,h⟩ := from_transform k
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 4,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*C)] with N hn cn
  intro M t c u B hp ht mn hu u1 a b
  have pm : 0 < (M:ℝ) := by positivity
  have h1 : (1:ℝ) ≤ N := by linarith
  have y := h (atoms M t c) M u ((N:ℝ)^ε) B pm hu (Real.one_le_rpow h1 e.le)
    (fun z hz => (atom_transform hp ht _ _).le.trans (b z hz))
  simp_rw [additive hp ht] at y
  exact y.trans (add_le_add le_rfl
    (noise pc hn cn pm mn hu u1 (norm_nonneg (atoms M t c)) ((atoms_norm M t c).trans a) hk.le))

end
end R124.Paper.Major
end

-- R124Port.MajorIntegral
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

set_option maxHeartbeats 1150000 in
theorem step_bound {s x y : ℝ} (hs : 0 < s) (hx : s ≤ x) (hxy : x ≤ y)
    (hy : y ≤ x+1) (v : ℝ) : ‖(y:ℂ)^Twist.iv v - (x:ℂ)^Twist.iv v‖ ≤ |v|/s := by
  have px := hs.trans_le hx
  have py := px.trans_le hxy
  have hd : Real.log y - Real.log x ≤ 1/s := by
    rw [← Real.log_div py.ne' px.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans
      ((show y/x-1 ≤ 1/x by field_simp; linarith).trans (one_div_le_one_div_of_le hs hx))
  have id : (y:ℂ)^Twist.iv v - (x:ℂ)^Twist.iv v =
      Complex.exp (↑(Real.log x*v)*Complex.I) *
        (Complex.exp (Complex.I * ↑(v*(Real.log y - Real.log x))) - 1) := by
    rw [pure_phase px,pure_phase py,mul_sub,mul_one,← Complex.exp_add]
    push_cast
    ring_nf
  rw [id,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log px hxy)),
    div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

set_option maxHeartbeats 1150000 in
theorem discrete_twist (v : ℝ) {s t : ℕ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 2*s) :
    ‖(∑ n ∈ Ioc s t, (n:ℂ)^Twist.iv v) -
        ∫ x : ℝ in (s:ℝ)..t, (x:ℂ)^Twist.iv v‖ ≤ |v| := by
  have ps : 0 < (s:ℝ) := by positivity
  have h (k : ℕ) (hk : k ∈ Set.Ico s t) :
      IntervalIntegrable (fun x : ℝ => (x:ℂ)^Twist.iv v) volume (k:ℝ) (↑(k+1:ℕ)) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by push_cast; linarith)]
    intro x hx
    have pk : (s:ℝ) ≤ k := by exact_mod_cast hk.1
    exact (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [hx.1]))).continuousWithinAt
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun k : ℕ => (k:ℝ)) hst h,
    ← Ico_add_one_add_one_eq_Ioc,← Finset.sum_Ico_add',← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ Ico s t, |v|/(s:ℝ) := by
      apply sum_le_sum
      intro k hk
      have hsk : (s:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
      have hh := h k (mem_Ico.mp hk)
      have i : (↑(k+1:ℕ):ℂ)^Twist.iv v =
          ∫ _x : ℝ in (k:ℝ)..↑(k+1:ℕ), (↑(k+1:ℕ):ℂ)^Twist.iv v := by
        rw [intervalIntegral.integral_const];simp
      rw [i,← intervalIntegral.integral_sub intervalIntegrable_const hh]
      have b : (k:ℝ) ≤ ↑(k+1:ℕ) := by push_cast;linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=|v|/(s:ℝ)) ?_).trans ?_
      · intro x hx
        rw [Set.uIoc_of_le b] at hx
        rw [← Complex.ofReal_natCast (k+1)]
        exact step_bound ps (hsk.trans hx.1.le) hx.2 (by push_cast; linarith [hx.1]) v
      · simp
    _ ≤ _ := by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
      have e : (↑(t-s:ℕ):ℝ) ≤ s := by exact_mod_cast (by omega : t-s ≤ s)
      exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ |v|/(s:ℝ))).trans_eq
        (by field_simp)

set_option maxHeartbeats 1150000 in
def centered {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  twistedCoefficient χ n - principalFlag χ

set_option maxHeartbeats 1150000 in
theorem centered_twists (hg : PrimitiveGRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (v : ℝ) (s t : ℕ), 2 ≤ s → s ≤ t → t ≤ 2*s →
      ‖twistSum s t (centered χ) v‖ ≤ D * Twist.size q v t + |v| := by
  obtain ⟨D,p,h⟩ := Twist.interval_grh hg
  refine ⟨D,p,?_⟩
  intro q _ χ v s t hs st ht
  have b := h q χ v s t t (by exact_mod_cast hs) (by exact_mod_cast st) le_rfl
  rw [Nat.floor_natCast,Nat.floor_natCast] at b
  have d := discrete_twist v (show 0 < s by omega) st ht
  have e : twistSum s t (centered χ) v =
      (∑ n ∈ Ioc s t, Twist.coeff χ v n) -
       principalFlag χ * (∑ n ∈ Ioc s t, (n:ℂ)^Twist.iv v) := by
    simp only [twistSum,centered,sub_mul,sum_sub_distrib,mul_sum,Twist.coeff]
  rw [e,← sub_add_sub_cancel _ (principalFlag χ * ∫ x : ℝ in (s:ℝ)..t, (x:ℂ)^Twist.iv v)]
  refine (norm_add_le _ _).trans (add_le_add b ?_)
  rw [← mul_sub,norm_mul,norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Twist.flag q χ)).trans d

end
end R124.Paper.Major
end

-- R124Port.ResidueVariance
section
namespace R124.Paper.Dispersion
open Finset Moment
noncomputable section

set_option maxHeartbeats 600000 in
def row (I : Finset ℕ) (f : ℕ → ℂ) (s c : ℕ) : ℂ :=
  ∑ x ∈ I, if x % s = c then f x else 0

set_option maxHeartbeats 600000 in
def restrictTo (w b : ℕ) (f : ℕ → ℂ) (x : ℕ) : ℂ :=
  if x % w = b then f x else 0

set_option maxHeartbeats 600000 in
def mean (I : Finset ℕ) (f : ℕ → ℂ) (s : ℕ) : ℂ :=
  (∑ x ∈ I, if x.Coprime s then f x else 0) / s.totient

set_option maxHeartbeats 600000 in
def variance (I : Finset ℕ) (f : ℕ → ℂ) (s : ℕ) : ℝ :=
  ∑ c ∈ units s, ‖row I f s c - mean I f s‖^2

set_option maxHeartbeats 600000 in
theorem var_nonneg (I : Finset ℕ) (f : ℕ → ℂ) (s : ℕ) :
    0 ≤ variance I f s := by unfold variance; positivity

set_option maxHeartbeats 600000 in
theorem defect (I : Finset ℕ) (f : ℕ → ℂ) (s c : ℕ) :
    row I f s c - mean I f s =
    ∑ x ∈ I, f x * ((if x % s = c then (1:ℂ) else 0) -
      (if x.Coprime s then (1:ℂ) else 0) / s.totient) := by
  unfold row mean
  rw [sum_div,← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  rw [mul_sub,← mul_div_assoc]
  simp only [mul_ite,mul_one,mul_zero]

set_option maxHeartbeats 600000 in
theorem row_mean (I : Finset ℕ) (f : ℕ → ℂ) {s : ℕ} (hs : 0 < s) :
    (∑ c ∈ units s, row I f s c) / #(units s) = mean I f s := by
  unfold row mean
  rw [unit_card,sum_comm]
  congr 1
  apply sum_congr rfl; intro x _
  rw [sum_ite_eq _ (x % s) (fun _ => f x)]
  simp only [unit_mem,
    coprime_transfer (Nat.mod_modEq x s),and_iff_right (Nat.mod_lt _ hs)]

set_option maxHeartbeats 600000 in
theorem real_min {ι : Type} (J : Finset ι) (g : ι → ℝ) (a : ℝ) :
    (∑ j ∈ J, (g j - (∑ k ∈ J, g k) / #J)^2) ≤ ∑ j ∈ J, (g j - a)^2 := by
  by_cases h : #J = 0
  · simp [card_eq_zero.mp h]
  let b := (∑ k ∈ J, g k) / #J
  have z : ∑ j ∈ J, (g j-b) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold b
    rw [mul_div_cancel₀ _ (by exact_mod_cast h : (#J:ℝ) ≠ 0),sub_self]
  have e (j) : (g j-a)^2 = (g j-b)^2 + (g j-b)*(2*(b-a)) + (b-a)^2 := by ring
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,z,zero_mul,add_zero]
  exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 600000 in
theorem complex_min {ι : Type} (J : Finset ι) (g : ι → ℂ) (a : ℂ) :
    (∑ j ∈ J, ‖g j - (∑ k ∈ J, g k) / #J‖^2) ≤ ∑ j ∈ J, ‖g j - a‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.div_natCast_re,Complex.div_natCast_im,Complex.re_sum,Complex.im_sum,
    ← sq,sum_add_distrib]
  exact add_le_add (real_min J (fun j => (g j).re) a.re) (real_min J (fun j => (g j).im) a.im)

variable {w s b : ℕ}

set_option maxHeartbeats 600000 in
def liftClass (co : w.Coprime s) (b c : ℕ) : ℕ := (Nat.chineseRemainder co b c).val

set_option maxHeartbeats 600000 in
theorem lift_mem (hw : 0 < w) (hs : 0 < s) (co : w.Coprime s)
    (hb : b ∈ units w) {c : ℕ} (hc : c ∈ units s) :
    liftClass co b c ∈ units (w*s) := by
  let l := Nat.chineseRemainder co b c
  exact unit_mem.mpr ⟨Nat.chineseRemainder_lt_mul co b c hw.ne' hs.ne',
    Nat.coprime_mul_iff_right.mpr
      ⟨(coprime_transfer l.property.1).mpr (unit_mem.mp hb).2,
      (coprime_transfer l.property.2).mpr (unit_mem.mp hc).2⟩⟩

set_option maxHeartbeats 600000 in
theorem lift_inj (co : w.Coprime s) (b : ℕ) : Set.InjOn (liftClass co b) ↑(units s) := by
  intro i hi j hj e
  have u : liftClass co b i ≡ i [MOD s] := (Nat.chineseRemainder co b i).property.2
  have v : liftClass co b j ≡ j [MOD s] := (Nat.chineseRemainder co b j).property.2
  rw [e] at u
  exact (u.symm.trans v).eq_of_lt_of_lt (unit_mem.mp hi).1 (unit_mem.mp hj).1

set_option maxHeartbeats 600000 in
theorem lift_row (I : Finset ℕ) (f : ℕ → ℂ) (hw : 0 < w) (hs : 0 < s)
    (co : w.Coprime s) (hb : b ∈ units w) {c : ℕ} (hc : c ∈ units s) :
    row I (restrictTo w b f) s c = row I f (w*s) (liftClass co b c) := by
  apply sum_congr rfl
  intro x _
  have hl := (unit_mem.mp (lift_mem hw hs co hb hc)).1
  have u : liftClass co b c % w = b :=
    Eq.trans (Nat.chineseRemainder co b c).property.1 (Nat.mod_eq_of_lt (unit_mem.mp hb).1)
  have v : liftClass co b c % s = c :=
    Eq.trans (Nat.chineseRemainder co b c).property.2 (Nat.mod_eq_of_lt (unit_mem.mp hc).1)
  have e : x % (w*s) = liftClass co b c ↔ x % w = b ∧ x % s = c := by
    have both := Nat.modEq_and_modEq_iff_modEq_mul (a:=x) (b:=liftClass co b c) co
    unfold Nat.ModEq at both
    rwa [u,v,Nat.mod_eq_of_lt hl,iff_comm] at both
  unfold restrictTo
  simp only [e]
  split_ifs <;> simp_all

set_option maxHeartbeats 600000 in
theorem restricted (I : Finset ℕ) (f : ℕ → ℂ) (hw : 0 < w) (hs : 0 < s)
    (co : w.Coprime s) (hb : b ∈ units w) :
    variance I (restrictTo w b f) s ≤ variance I f (w*s) := by
  unfold variance
  rw [← row_mean I _ hs]
  refine (complex_min (units s) (row I (restrictTo w b f) s) (mean I f (w*s))).trans ?_
  calc
    _ = ∑ j ∈ (units s).image (liftClass co b),
        ‖row I f (w*s) j - mean I f (w*s)‖^2 := by
      rw [sum_image (lift_inj co b)]
      exact sum_congr rfl (fun j hj => by rw [lift_row I f hw hs co hb hj])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr (fun _ h => lift_mem hw hs co hb h)) (fun _ _ _ => sq_nonneg _)

set_option maxHeartbeats 600000 in
def weighted (I : Finset ℕ) (f : ℕ → ℂ) (k r : ℕ) : ℝ :=
  (#r.divisors : ℝ)^k * variance I f r

set_option maxHeartbeats 600000 in
def full (I : Finset ℕ) (f : ℕ → ℂ) (k S : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 S, weighted I f k s

set_option maxHeartbeats 600000 in
def fixedClass (I : Finset ℕ) (f : ℕ → ℂ) (w b k S : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 S with w.Coprime s, weighted I (restrictTo w b f) k s

set_option maxHeartbeats 600000 in
theorem weighted_le (I : Finset ℕ) (f : ℕ → ℂ) (hw : 0 < w) (hs : 0 < s)
    (co : w.Coprime s) (hb : b ∈ units w) (k : ℕ) :
    weighted I (restrictTo w b f) k s ≤ weighted I f k (w*s) := by
  have sub := Nat.divisors_subset_of_dvd (mul_pos hw hs).ne' (dvd_mul_left s w)
  unfold weighted
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (card_le_card sub)) _)
    (restricted I f hw hs co hb) (var_nonneg _ _ _) (by positivity)

set_option maxHeartbeats 600000 in
theorem projection (I : Finset ℕ) (f : ℕ → ℂ) (hw : 0 < w) (hb : b ∈ units w)
    (k S : ℕ) : fixedClass I f w b k S ≤ full I f k (w*S) := by
  let T := (Icc 1 S).filter (fun s => w.Coprime s)
  have inj : Set.InjOn (fun s => w*s) ↑T :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hw h
  have sub : T.image (fun s => w*s) ⊆ Icc 1 (w*S) := by
    intro r h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hs).1
    exact mem_Icc.mpr ⟨Nat.mul_pos hw l,Nat.mul_le_mul_left w u⟩
  unfold fixedClass full
  calc
    _ ≤ ∑ s ∈ T, weighted I f k (w*s) := by
      apply sum_le_sum; intro s hs
      obtain ⟨a,c⟩ := mem_filter.mp hs
      exact weighted_le I f hw (mem_Icc.mp a).1 c hb k
    _ = ∑ r ∈ T.image (fun s => w*s), weighted I f k r := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => mul_nonneg (by positivity) (var_nonneg _ _ _))

end
end R124.Paper.Dispersion
end

-- R124Port.Fractions
section
namespace R124.Paper.Dispersion
open Finset Moment
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 600000 in
def freqSet (s : ℕ) : Finset (Σ _ : ℕ, ℕ) := s.divisors.sigma units

set_option maxHeartbeats 600000 in
def expand (s : ℕ) (a : Σ _ : ℕ, ℕ) : ℕ := (s / a.1) * a.2

set_option maxHeartbeats 600000 in
theorem freq_gcd {s : ℕ} {a : Σ _ : ℕ, ℕ} (ha : a ∈ freqSet s) :
    s.gcd (expand s a) = s / a.1 := by
  obtain ⟨u,h⟩ := mem_sigma.mp ha
  have w := (unit_mem.mp h).2.symm
  calc
    _ = ((s/a.1)*a.1).gcd ((s/a.1)*a.2) := by
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors u)]; rfl
    _ = _ := by rw [Nat.gcd_mul_left,w.gcd_eq_one,mul_one]

set_option maxHeartbeats 600000 in
theorem expand_inj (s : ℕ) : Set.InjOn (expand s) ↑(freqSet s) := by
  rintro ⟨d,k⟩ ha ⟨e,l⟩ hb h
  have u := (mem_sigma.mp ha).1
  have v := (mem_sigma.mp hb).1
  have ne := (Nat.mem_divisors.mp u).2
  have p := Nat.dvd_of_mem_divisors u
  have q := Nat.dvd_of_mem_divisors v
  have eq : s/d = s/e := by rw [← freq_gcd ha,h,freq_gcd hb]
  have de : d = e := by
    have t := congrArg (fun x => s / x) eq
    simpa only [Nat.div_div_self p ne,Nat.div_div_self q ne] using t
  subst e
  have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) p) (Nat.pos_of_mem_divisors u)
  exact congrArg (fun x => Sigma.mk d x) (Nat.eq_of_mul_eq_mul_left pos h)

set_option maxHeartbeats 600000 in
theorem freq_image (s : ℕ) : (freqSet s).image (expand s) = range s := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨u,h⟩ := mem_sigma.mp ha
    have ne := (Nat.mem_divisors.mp u).2
    have p := Nat.dvd_of_mem_divisors u
    have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) p) (Nat.pos_of_mem_divisors u)
    refine mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (unit_mem.mp h).1 pos).trans_eq ?_)
    exact Nat.div_mul_cancel p
  · rw [card_image_of_injOn (expand_inj s),freqSet,card_sigma,card_range]
    simp_rw [unit_card]
    exact (Nat.sum_totient s).ge

set_option maxHeartbeats 600000 in
def reduce (s k : ℕ) : ℕ := s / s.gcd k

set_option maxHeartbeats 600000 in
theorem sum_reduce {M : Type} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ range s, f (reduce s j) j) =
    ∑ d ∈ s.divisors, ∑ k ∈ units d, f d ((s/d)*k) := by
  rw [← freq_image s,sum_image (expand_inj s),sum_sigma']
  apply sum_congr rfl
  intro a ha
  have u := Nat.mem_divisors.mp (mem_sigma.mp ha).1
  rw [reduce,freq_gcd ha,Nat.div_div_self u.1 u.2]; rfl

set_option maxHeartbeats 600000 in
def wave (s k x : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k:ℝ) / (s:ℝ) : ℝ) * x)

set_option maxHeartbeats 600000 in
theorem norm_wave (s k x : ℕ) : ‖wave s k x‖ = 1 := by
  unfold wave
  rw [Complex.norm_exp]
  simp

set_option maxHeartbeats 600000 in
theorem wave_char {s : ℕ} [NeZero s] (k x : ℕ) :
    wave s k x = ZMod.stdAddChar ((k : ZMod s) * (x : ZMod s)) := by
  rw [← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
  unfold wave
  push_cast
  congr 1; ring

set_option maxHeartbeats 600000 in
theorem wave_reduce {s d : ℕ} (hs : 0 < s) (hd : d ∣ s) (k x : ℕ) :
    wave s (s/d*k) x = wave d k x := by
  have e : (0:ℝ) < ↑(s/d) := by exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hs hd)
    (Nat.pos_of_dvd_of_pos hd hs))
  have f : ((s/d*k:ℕ):ℝ) / s = (k:ℝ) / d := by
    rw [Nat.cast_mul]
    calc
      _ = (↑(s/d:ℕ) * (k:ℝ)) / (↑(s/d:ℕ) * (d:ℝ)) := by rw [← Nat.cast_mul (s/d) d,Nat.div_mul_cancel hd]
      _ = _ := mul_div_mul_left _ _ e.ne'
  rw [wave,wave,f]

set_option maxHeartbeats 600000 in
theorem wave_mod {s : ℕ} (hs : 0 < s) (k x : ℕ) : wave s k (x % s) = wave s k x := by
  let _ : NeZero s := ⟨hs.ne'⟩
  rw [wave_char,wave_char,ZMod.natCast_mod]

set_option maxHeartbeats 600000 in
theorem sym_wave (s k x : ℕ) : wave s k x = wave s x k := by
  unfold wave; push_cast; congr 1; ring

set_option maxHeartbeats 600000 in
theorem unit_wave {s x : ℕ} (hs : 0 < s) (hx : x.Coprime s) :
    ∑ k ∈ units s, wave s k x = ∑ k ∈ units s, wave s k 1 := by
  let _ : NeZero s := ⟨hs.ne'⟩
  let t := fun k : ℕ => (k*x) % s
  have i : Set.InjOn t ↑(units s) := by
    intro k hk l hl eq
    exact (Nat.ModEq.cancel_right_of_coprime hx.symm eq).eq_of_lt_of_lt
      (unit_mem.mp hk).1 (unit_mem.mp hl).1
  have e : (units s).image t = units s := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn i).ge
    intro j hj
    obtain ⟨k,h,rfl⟩ := mem_image.mp hj
    exact unit_mem.mpr ⟨Nat.mod_lt _ hs,(coprime_transfer (Nat.mod_modEq _ _)).mpr
      (Nat.coprime_mul_iff_left.mpr ⟨(unit_mem.mp h).2,hx⟩)⟩
  calc
    _ = ∑ k ∈ units s, wave s (t k) 1 := by
      apply sum_congr rfl; intro k _
      rw [wave_char,wave_char]
      simp only [t,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_one,mul_one]
    _ = ∑ k ∈ (units s).image t, wave s k 1 := by rw [sum_image i]
    _ = _ := by rw [e]

end
end R124.Paper.Dispersion
end

-- R124Port.FiniteTransform
section
namespace R124.Paper.Dispersion
open Finset Moment
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 750000 in
theorem sum_val_complex {s : ℕ} [NeZero s] (g : ℕ → ℂ) :
    (∑ x : ZMod s, g x.val) = ∑ j ∈ range s, g j :=
  sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ _ _ e => ZMod.val_injective s e)
    (fun a ha => ⟨(a:ZMod s),mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha)]⟩)
    (fun _ _ => rfl)

set_option maxHeartbeats 750000 in
theorem ortho_wave {s : ℕ} (hs : 0 < s) (a b : ℕ) :
    ∑ x ∈ range s, wave s a x * conj (wave s b x) =
    if a % s = b % s then (s:ℂ) else 0 := by
  let _ : NeZero s := ⟨hs.ne'⟩
  have t (v : ZMod s) :
      ∑ j : ZMod s, ZMod.stdAddChar (v*j) = if v = 0 then (s:ℂ) else 0 := by
    split_ifs with h
    · simp only [h,zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,ZMod.card,
        nsmul_eq_mul,mul_one]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar s h)
  rw [← sum_val_complex (s:=s) (fun x => wave s a x * conj (wave s b x))]
  simp only [wave_char,ZMod.natCast_zmod_val,← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul,← sub_eq_add_neg,← sub_mul]
  have iff : (a:ZMod s) - (b:ZMod s) = 0 ↔ a % s = b % s := by
    rw [sub_eq_zero,ZMod.natCast_eq_natCast_iff]; rfl
  simp only [t,iff]

set_option maxHeartbeats 750000 in
def transform (I : Finset ℕ) (f : ℕ → ℂ) (s k : ℕ) :=
  ∑ x ∈ I, f x * wave s k x

set_option maxHeartbeats 750000 in
def back (s : ℕ) (g : ℕ → ℂ) (x : ℕ) :=
  (∑ k ∈ range s, g k * conj (wave s k x)) / s

set_option maxHeartbeats 750000 in
theorem transform_lift (I : Finset ℕ) (f : ℕ → ℂ) {s d : ℕ}
    (hs : 0 < s) (hd : d ∣ s) (k : ℕ) :
    transform I f s (s/d*k) = transform I f d k := by
  simp only [transform,wave_reduce hs hd]

set_option maxHeartbeats 750000 in
theorem fourier_inversion (I : Finset ℕ) (f : ℕ → ℂ) {s x : ℕ}
    (hs : 0 < s) (hx : x < s) : back s (transform I f s) x = row I f s x := by
  unfold back transform row
  simp only [sum_mul]
  rw [sum_comm,sum_div]
  apply sum_congr rfl; intro n _
  simp_rw [mul_assoc, sym_wave s _ n, sym_wave s _ x]
  rw [← mul_sum,ortho_wave hs,Nat.mod_eq_of_lt hx]
  split
  · rw [mul_div_cancel_right₀ _ (by exact_mod_cast hs.ne')]
  · simp

set_option maxHeartbeats 750000 in
theorem orthogonal_pair {s i j : ℕ} (hs : 0 < s) (hi : i ∈ range s) (hj : j ∈ range s)
    (f : ℕ → ℂ) :
    (∑ x ∈ range s, (f i * conj (wave s i x)) * (conj (f j) * wave s j x)) =
    if j = i then (‖f i‖:ℂ)^2 * s else 0 := by
  calc
    _ = (f i * conj (f j)) * ∑ x ∈ range s, wave s j x * conj (wave s i x) := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ = _ := by
      rw [ortho_wave hs,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)]
      split
      · rename_i h; subst j; rw [Complex.mul_conj']
      · rw [mul_zero]

set_option maxHeartbeats 750000 in
theorem back_parseval {s : ℕ} (hs : 0 < s) (f : ℕ → ℂ) :
    (∑ x ∈ range s, ‖back s f x‖ ^ 2) = (∑ k ∈ range s, ‖f k‖ ^ 2) / s := by
  have z : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have p : (∑ x ∈ range s, ∑ i ∈ range s, ∑ j ∈ range s,
      (f i * conj (wave s i x)) * (conj (f j) * wave s j x)) =
      (∑ i ∈ range s, (‖f i‖:ℂ)^2) * s := by
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    calc
      _ = ∑ j ∈ range s, if j = i then (‖f i‖:ℂ)^2 * s else 0 :=
        sum_congr rfl (fun j hj => orthogonal_pair hs hi hj f)
      _ = _ := by simp [hi]
  apply Complex.ofReal_injective
  simp only [back,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast,← Complex.mul_conj',map_div₀,map_sum,map_natCast,
    map_mul,starRingEnd_self_apply,div_mul_div_comm,sum_mul_sum,← sum_div]
  rw [← show (∑ i ∈ range s, f i * conj (f i)) = ∑ i ∈ range s, (‖f i‖:ℂ)^2 by
    simp only [Complex.mul_conj']] at p
  rw [p]
  field_simp

end
end R124.Paper.Dispersion
end

-- R124Port.ProjectionBound
section
namespace R124.Paper.Dispersion
open Finset Moment
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 700000 in
theorem back_uniform {s x : ℕ} (hs : 0 < s) (hx : x.Coprime s) (c : ℕ → ℂ) :
    back s (fun k => c (reduce s k)) x = back s (fun k => c (reduce s k)) 1 := by
  unfold back
  congr 1
  rw [sum_reduce s (fun d j => c d * conj (wave s j x)),
      sum_reduce s (fun d j => c d * conj (wave s j 1))]
  apply sum_congr rfl
  intro d hd
  have dv := Nat.dvd_of_mem_divisors hd
  simp only [wave_reduce hs dv,← mul_sum,← map_sum]
  rw [unit_wave (Nat.pos_of_mem_divisors hd) (hx.of_dvd_right dv)]

set_option maxHeartbeats 700000 in
def band (I : Finset ℕ) (f : ℕ → ℂ) (c : ℕ → ℂ) (d : ℕ) : ℝ :=
  ∑ k ∈ units d, ‖transform I f d k - c d‖^2

set_option maxHeartbeats 700000 in
theorem band_nonneg (I : Finset ℕ) (f : ℕ → ℂ) (c : ℕ → ℂ) (d : ℕ) :
    0 ≤ band I f c d := by unfold band; positivity

set_option maxHeartbeats 700000 in
theorem var_spectral (I : Finset ℕ) (f : ℕ → ℂ) {s : ℕ} (hs : 0 < s) (c : ℕ → ℂ) :
    variance I f s ≤ (∑ d ∈ s.divisors, band I f c d) / s := by
  let g := fun k => transform I f s k - c (reduce s k)
  let a := back s (fun k => c (reduce s k)) 1
  have inv (x) (hx : x ∈ units s) : row I f s x - a = back s g x := by
    obtain ⟨h,u⟩ := unit_mem.mp hx
    unfold a
    rw [← fourier_inversion I f hs h,← back_uniform hs u c]
    simp only [g,back,sub_mul,sum_sub_distrib,sub_div]
  have eq : (∑ j ∈ range s, ‖g j‖^2) = ∑ d ∈ s.divisors, band I f c d := by
    unfold g
    rw [sum_reduce s (fun d j => ‖transform I f s j - c d‖^2)]
    apply sum_congr rfl
    intro d hd
    simp only [band,transform_lift I f hs (Nat.dvd_of_mem_divisors hd)]
  unfold variance
  rw [← row_mean I _ hs]
  calc
    _ ≤ ∑ x ∈ units s, ‖row I f s x - a‖^2 := complex_min _ _ a
    _ = ∑ x ∈ units s, ‖back s g x‖^2 :=
      sum_congr rfl fun x hx => by rw [inv x hx]
    _ ≤ ∑ x ∈ range s, ‖back s g x‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [back_parseval hs,eq]

set_option maxHeartbeats 700000 in
structure Small (I : Finset ℕ) (f : ℕ → ℂ) (B : ℕ) (E : ℝ) (m : ℕ → ℂ) : Prop where
  nonneg : 0 ≤ E
  bound : ∀ d, 0 < d → d ≤ B → ∀ i < d,
    ‖row I f d i - (if i.Coprime d then m d else 0)‖ ≤ E

set_option maxHeartbeats 700000 in
def base (B : ℕ) (m : ℕ → ℂ) (d : ℕ) :=
  if d ≤ B then m d * ∑ i ∈ units d, wave d i 1 else 0

set_option maxHeartbeats 700000 in
theorem transform_rows (I : Finset ℕ) (f : ℕ → ℂ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    transform I f d k = ∑ i ∈ range d, row I f d i * wave d k i := by
  unfold transform row
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=range d)]
  apply sum_congr rfl
  intro n _
  rw [sum_ite_eq _ (n % d) (fun i => f n * wave d k i),
    ite_eq_left (mem_range.mpr (Nat.mod_lt _ hd)),wave_mod hd]

variable {I : Finset ℕ} {f : ℕ → ℂ} {B d : ℕ} {m : ℕ → ℂ} {E : ℝ}

set_option maxHeartbeats 700000 in
theorem Small.point (h : Small I f B E m) (hd : 0 < d) (hb : d ≤ B)
    {k : ℕ} (hk : k ∈ units d) :
    ‖transform I f d k - base B m d‖ ≤ d * E := by
  have e : base B m d = ∑ i ∈ range d, (if i.Coprime d then m d else 0) * wave d k i := by
    rw [base,ite_eq_left hb,← unit_wave hd (unit_mem.mp hk).2,mul_sum,units,sum_filter]
    apply sum_congr rfl; intro i _
    rw [sym_wave d i k,ite_mul,zero_mul]
  rw [transform_rows I f hd,e,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range d, E := by
      apply sum_le_sum; intro i hi
      rw [← sub_mul,norm_mul,norm_wave,mul_one]
      exact h.bound d hd hb i (mem_range.mp hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

set_option maxHeartbeats 700000 in
theorem Small.band_le (h : Small I f B E m) (hd : 0 < d) (hb : d ≤ B) :
    band I f (base B m) d ≤ (d:ℝ)^3 * E^2 := by
  unfold band
  calc
    _ ≤ ∑ _ ∈ units d, ((d:ℝ)*E)^2 :=
      sum_le_sum fun _ hk => pow_le_pow_left₀ (norm_nonneg _) (h.point hd hb hk) _
    _ ≤ (d:ℝ)*((d:ℝ)*E)^2 := by
      rw [sum_const,nsmul_eq_mul,unit_card]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) (sq_nonneg _)
    _ = _ := by ring

end
end R124.Paper.Dispersion
end

-- R124Port.SieveNorm
section
namespace R124.Paper.Dispersion
open Finset Moment BuchstabSwitchingK2.External
noncomputable section

set_option maxHeartbeats 600000 in
def energy (I : Finset ℕ) (f : ℕ → ℂ) : ℝ := ∑ i ∈ I, ‖f i‖^2

set_option maxHeartbeats 600000 in
def spectrum (I : Finset ℕ) (f : ℕ → ℂ) (d : ℕ) : ℝ :=
  ∑ k ∈ units d, ‖transform I f d k‖^2

set_option maxHeartbeats 600000 in
theorem spec_nonneg (I : Finset ℕ) (f : ℕ → ℂ) (d : ℕ) : 0 ≤ spectrum I f d :=
  sum_nonneg (fun _ _ => sq_nonneg _)

set_option maxHeartbeats 600000 in
theorem unit_values {d : ℕ} [NeZero d] (g : ℕ → ℝ) :
    (∑ u : (ZMod d)ˣ, g (u:ZMod d).val) = ∑ k ∈ units d, g k := by
  refine sum_bij (fun u _ => (u : ZMod d).val) ?_ ?_ ?_ (by intros; rfl)
  · intro u _
    apply unit_mem.mpr
    refine ⟨ZMod.val_lt _,?_⟩
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]; exact u.isUnit
  · intro x _ y _ eq; exact Units.ext (ZMod.val_injective _ eq)
  · intro k hk
    obtain ⟨h,c⟩ := unit_mem.mp hk
    have a : IsUnit (k:ZMod d) := (ZMod.isUnit_iff_coprime k d).mpr c
    exact ⟨a.unit,mem_univ _,by rw [a.unit_spec,ZMod.val_natCast,Nat.mod_eq_of_lt h]⟩

set_option maxHeartbeats 600000 in
theorem unit_sum {Q : ℕ} (g : ℕ → ℕ → ℝ) :
    (∑ x : Σ q : Fin Q, (ZMod (q.1 + 1))ˣ, g (x.1.1+1) x.2.val.val) =
    ∑ d ∈ Icc 1 Q, ∑ k ∈ units d, g d k := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ q : Fin Q, ∑ k ∈ units (q.val+1), g (q.val+1) k :=
      sum_congr rfl fun q _ => unit_values (g (q.val+1))
    _ = ∑ q ∈ range Q, ∑ k ∈ units (q+1), g (q+1) k :=
      Fin.sum_univ_eq_sum_range (fun q => ∑ k ∈ units (q+1), g (q+1) k) Q
    _ = _ := by
      rw [← Nat.Ico_zero_eq_range,
        sum_Ico_add' (fun d => ∑ k ∈ units d, g d k) 0 Q 1,zero_add,← Ico_succ_right_eq_Icc]
      rfl

set_option maxHeartbeats 600000 in
theorem sieve_prefix (M L : ℕ) (f : ℕ → ℂ) (Q : ℕ) :
    (∑ d ∈ Icc 1 Q, spectrum (Ico M (M+L)) f d) ≤
    ((L:ℝ) + (Q:ℝ)^2) * energy (Ico M (M+L)) f := by
  by_cases h : Q = 0
  · subst Q
    have a : Icc 1 (0:ℕ) = ∅ := by decide
    rw [a,sum_empty]; unfold energy; positivity
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero h
  have hsep := @farey_sigma_well_spaced Q
  have l := additiveLargeSieve_Ico (x := @fareyPoint Q) (δ := ((Q:ℝ)^2)⁻¹)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hq)) hsep M L f
  rw [inv_inv] at l
  unfold spectrum
  rw [← unit_sum (fun d k => ‖transform (Ico M (M+L)) f d k‖ ^ 2)]
  exact l

end
end R124.Paper.Dispersion
end

-- R124Port.PartialSums
section
namespace R124.Paper.Dispersion
open Finset Moment
noncomputable section

set_option maxHeartbeats 750000 in
theorem prefix_abel (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {B : ℕ} (hb : 0 < B) {L R : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R)
    (h : ∀ q : ℕ, ∑ d ∈ Icc 1 q, a d ≤ (L + (q:ℝ)^2)*R) (Q : ℕ) :
    (∑ d ∈ Icc 1 Q, if B < d then a d / d else 0) ≤ (L / B + 2*Q) * R := by
  let A (q : ℕ) := ∑ d ∈ Icc 1 q, a d
  let T (q : ℕ) := ∑ d ∈ Icc 1 q, if B < d then a d / d else 0
  have b : 0 < (B:ℝ) := by exact_mod_cast hb
  have empty (q) (hq : q ≤ B) : T q = 0 := sum_eq_zero (fun d hd =>
    ite_eq_right_iff.mpr (fun e => (e.not_ge ((mem_Icc.mp hd).2.trans hq)).elim))
  by_cases l : B ≤ Q
  · have partBound (q) (hq : B ≤ q) :
        T q - A q / q ≤ (L/B - L/q + q)*R := by
      induction q, hq using Nat.le_induction with
      | base =>
        rw [empty B le_rfl,sub_self,zero_add]
        exact (sub_nonpos.mpr (show 0 ≤ A B / (B:ℝ) from
          div_nonneg (sum_nonneg fun i _ => ha i) b.le)).trans (by positivity)
      | succ q hq ih =>
        have op : (0:ℝ) < q := by exact_mod_cast hb.trans_le hq
        have sub : 0 ≤ 1/(q:ℝ)-1/((q:ℝ)+1) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le op (by linarith))
        have s : (L+(q:ℝ)^2)*(1/(q:ℝ)-1/((q:ℝ)+1)) ≤ L/q-L/((q:ℝ)+1)+1 := by
          field_simp
          nlinarith
        have t : A q * (1/(q:ℝ)-1/((q:ℝ)+1)) ≤ (L/q-L/((q:ℝ)+1)+1)*R := by
          exact (mul_le_mul_of_nonneg_right (h q) sub).trans (by
            rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right s hr)
        have da : A (q+1) = A q + a (q+1) := sum_Icc_succ_top (by omega) _
        have dt : T (q+1) = T q + a (q+1) / ↑(q+1:ℕ) := by
          unfold T; rw [sum_Icc_succ_top (by omega),ite_eq_left (by omega : B < q+1)]
        rw [da,dt,Nat.cast_succ,add_div]
        simp only [div_eq_mul_inv] at t ih ⊢
        linarith only [ih,t]
    have qp : (0:ℝ) < Q := by exact_mod_cast hb.trans_le l
    have t : A Q / (Q:ℝ) ≤ (L/Q+Q)*R := by
      refine (div_le_div_of_nonneg_right (h Q) qp.le).trans_eq ?_
      field_simp
    change T Q ≤ _
    linarith only [partBound Q l,t]
  · change T Q ≤ _
    rw [empty Q (by omega)]
    positivity

set_option maxHeartbeats 750000 in
theorem spectrum_tail (M L : ℕ) (f : ℕ → ℂ) {B : ℕ} (hb : 0 < B) (Q : ℕ) :
    (∑ d ∈ box Q, if B < d then spectrum (Ico M (M+L)) f d / d else 0) ≤
    ((L:ℝ)/B + 2*Q) * energy (Ico M (M+L)) f := by
  exact prefix_abel _ (spec_nonneg _ _) hb (by positivity) (by unfold energy; positivity)
    (sieve_prefix M L f) Q

set_option maxHeartbeats 750000 in
theorem band_sum {M L Q B : ℕ} {E : ℝ} {m f : ℕ → ℂ} (hb : 0 < B)
    (h : Small (Ico M (M+L)) f B E m) :
    (∑ d ∈ box Q, band (Ico M (M+L)) f (base B m) d / d) ≤
    (B:ℝ)^3 * E^2 + ((L:ℝ)/B + 2*Q) * energy (Ico M (M+L)) f := by
  let g (d : ℕ) := if d ≤ B then (B:ℝ)^2 * E^2 else 0
  have low : ∑ d ∈ box Q, g d ≤ (B:ℝ)^3 * E^2 := by
    unfold g
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have sub : (box Q).filter (fun d => d ≤ B) ⊆ box B := by
      intro d hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
    have a : (#((box Q).filter (fun d => d ≤ B)):ℝ) ≤ B :=
      Nat.cast_le.mpr ((card_le_card sub).trans_eq (card_box B))
    exact (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (B:ℝ)^2 * E^2)).trans_eq (by ring)
  refine le_trans ?_ (add_le_add low (spectrum_tail M L f hb Q))
  rw [← sum_add_distrib]
  apply sum_le_sum; intro d hd
  have p : 0 < d := (mem_Icc.mp hd).1
  have t : (0:ℝ) < d := by exact_mod_cast p
  by_cases l : d ≤ B
  · simp only [g,l,ite_true,not_lt.mpr l,ite_false,add_zero]
    refine (div_le_div_of_nonneg_right (h.band_le p l) t.le).trans ?_
    rw [div_le_iff₀ t]
    calc
      _ = (d:ℝ)^2 * E^2 * d := by ring
      _ ≤ _ := by gcongr
  · simp only [g,band,base,l,ite_false,lt_of_not_ge l,ite_true,sub_zero,zero_add,spectrum,le_refl]

end
end R124.Paper.Dispersion
end

-- R124Port.ModulusSum
section
namespace R124.Paper.Dispersion
open Finset Moment
noncomputable section

set_option maxHeartbeats 600000 in
theorem convolution_le (Q : ℕ) (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ box Q, ∑ d ∈ n.divisors, a d * b (n/d)) ≤
    (∑ d ∈ box Q, a d) * ∑ l ∈ box Q, b l := by
  let T : Finset (Σ _ : ℕ, ℕ) := (box Q).sigma Nat.divisors
  let e := fun v : Σ _ : ℕ, ℕ => (v.2,v.1/v.2)
  have inj : Set.InjOn e ↑T := by
    rintro ⟨n,d⟩ hn ⟨m,c⟩ hm h
    have z : d = c := congrArg Prod.fst h
    subst c
    have t : n/d = m/d := congrArg Prod.snd h
    have u := Nat.dvd_of_mem_divisors (mem_sigma.mp hn).2
    have v := Nat.dvd_of_mem_divisors (mem_sigma.mp hm).2
    have nm := congrArg (fun x => d*x) t
    have eq : n = m := by simpa only [Nat.mul_div_cancel' u,Nat.mul_div_cancel' v] using nm
    subst m; rfl
  have sub : T.image e ⊆ (box Q) ×ˢ (box Q) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,hd⟩ := mem_sigma.mp hv
    have dv := Nat.mem_divisors.mp hd
    have hd' : v.1/v.2 ∈ v.1.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dv.1,dv.2⟩
    rw [TypeOne.divisors_box hn] at hd hd'
    exact mem_product.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd').1⟩
  rw [sum_sigma',sum_mul_sum,← sum_product' (box Q) (box Q) (fun d l => a d * b l)]
  exact sum_le_sum_of_injOn e inj sub (fun _ _ => le_rfl)
    (fun _ _ _ => mul_nonneg (ha _) (hb _))

set_option maxHeartbeats 600000 in
def ht (Q : ℕ) := 1 + Real.log Q

set_option maxHeartbeats 600000 in
theorem ht_ge (Q : ℕ) : 1 ≤ ht Q := by
  by_cases h : Q = 0
  · simp [ht,h]
  · have p : (1:ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero h
    exact le_add_of_nonneg_right (Real.log_nonneg p)

set_option maxHeartbeats 600000 in
theorem tau_mul (m n : ℕ) : #(m*n).divisors ≤ #m.divisors * #n.divisors := by
  have s : (m*n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun x => x.1*x.2) := by
    intro k hk
    obtain ⟨dv,t⟩ := Nat.mem_divisors.mp hk
    obtain ⟨i,j,hi,hj,eq⟩ := Nat.dvd_mul.mp dv
    exact mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hi,left_ne_zero_of_mul t⟩,
       Nat.mem_divisors.mpr ⟨hj,right_ne_zero_of_mul t⟩⟩,eq⟩
  exact ((card_le_card s).trans card_image_le).trans_eq (card_product _ _)

set_option maxHeartbeats 600000 in
def harmonicWeight (k n : ℕ) : ℝ := (#n.divisors:ℝ)^k / n

set_option maxHeartbeats 600000 in
theorem moment_tau (Q k : ℕ) :
    ∑ n ∈ box Q, harmonicWeight k n ≤ (ht Q)^(2^k) := by
  induction k with
  | zero =>
    simpa only [harmonicWeight,pow_zero,one_div,pow_one,ht] using TypeOne.harmonic Q
  | succ k ih =>
    have h (n) : 0 ≤ harmonicWeight k n := by unfold harmonicWeight; positivity
    calc
      _ ≤ ∑ n ∈ box Q, ∑ d ∈ n.divisors, harmonicWeight k d * harmonicWeight k (n/d) := by
        apply sum_le_sum; intro n hn
        have p : 0 < n := (mem_Icc.mp hn).1
        calc
          _ = ∑ _d ∈ n.divisors, (#n.divisors:ℝ)^k / n := by
            rw [sum_const,nsmul_eq_mul,harmonicWeight,pow_succ]; ring
          _ ≤ _ := by
            apply sum_le_sum; intro d hd
            have t := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
            have a := tau_mul d (n/d)
            rw [t] at a
            rw [harmonicWeight,harmonicWeight,div_mul_div_comm,← Nat.cast_mul d (n/d),
              t,← mul_pow,← Nat.cast_mul]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr a) _) (by positivity)
      _ ≤ _ := (convolution_le Q _ _ h h).trans (by
        rw [← sq,pow_succ 2 k,pow_mul]; exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => h _)) ih _)

set_option maxHeartbeats 600000 in
theorem sum_variance (I : Finset ℕ) (f : ℕ → ℂ) (c : ℕ → ℂ) (Q : ℕ) :
    (∑ s ∈ box Q, variance I f s) ≤ (∑ d ∈ box Q, band I f c d / d) * ht Q := by
  let a := fun d : ℕ => band I f c d / d
  let b := fun l : ℕ => (l:ℝ)⁻¹
  have h (d) : 0 ≤ a d := div_nonneg (band_nonneg _ _ _ d) (by positivity)
  refine le_trans ?_ ((convolution_le Q a b h (fun _ => by unfold b; positivity)).trans
    (mul_le_mul_of_nonneg_left (TypeOne.harmonic Q) (sum_nonneg fun i _ => h i)))
  apply sum_le_sum; intro s hs
  refine (var_spectral I f (mem_Icc.mp hs).1 c).trans_eq ?_
  rw [sum_div]
  apply sum_congr rfl; intro d hd
  unfold a b
  rw [← div_eq_mul_inv,div_div,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

set_option maxHeartbeats 600000 in
theorem unweighted_bound {M L B : ℕ} {E : ℝ} {m f : ℕ → ℂ}
    (h : Small (Ico M (M+L)) f B E m) (hb : 0 < B) (Q : ℕ) :
    (∑ s ∈ box Q, variance (Ico M (M+L)) f s) ≤
    ((B:ℝ)^3*E^2 + ((L:ℝ)/B + 2*Q) * energy (Ico M (M+L)) f) * ht Q :=
  (sum_variance _ _ (base B m) Q).trans
    (mul_le_mul_of_nonneg_right (band_sum hb h) (zero_le_one.trans (ht_ge Q)))

end
end R124.Paper.Dispersion
end

-- R124Port.WeightedVariance
section
namespace R124.Paper.Dispersion
open Finset Moment
noncomputable section

set_option maxHeartbeats 750000 in
theorem row_count (M L c : ℕ) {s : ℕ} :
    #((Ico M (M+L)).filter (fun x => x % s = c)) ≤ L/s + 1 := by
  let g := fun x : ℕ => (x-M)/s
  have inj : Set.InjOn g ↑((Ico M (M+L)).filter (fun x => x % s = c)) := by
    intro x hx y hy e
    obtain ⟨hx',hxc⟩ := mem_filter.mp hx
    obtain ⟨hy',hyc⟩ := mem_filter.mp hy
    have z : x ≡ y [MOD s] := hxc.trans hyc.symm
    have a := (mem_Ico.mp hx').1
    have b := (mem_Ico.mp hy').1
    have v : (x-M) % s = (y-M) % s := z.sub_right a b
    have d : (x-M)/s = (y-M)/s := e
    have t := Nat.div_add_mod (x-M) s
    rw [v,d,Nat.div_add_mod] at t
    omega
  rw [← card_image_of_injOn inj]
  refine le_trans (card_le_card (t := range (L/s+1)) ?_) (card_range _).le
  intro k hk
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  have h := (mem_Ico.mp (mem_filter.mp hx).1).2
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x-M ≤ L)))

variable {M L B Q w b : ℕ} {f m : ℕ → ℂ} {E : ℝ}

set_option maxHeartbeats 750000 in
theorem row_bound (hf : ∀ n ∈ Ico M (M+L), ‖f n‖ ≤ 1)
    {s : ℕ} (hs : 0 < s) (le : s ≤ L) (c : ℕ) :
    ‖row (Ico M (M+L)) f s c‖ ≤ 2 * (L:ℝ) / s := by
  have p : (0:ℝ) < s := by exact_mod_cast hs
  have z : (s:ℝ) ≤ L := by exact_mod_cast le
  rw [row,← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (Ico M (M+L)).filter (fun x => x % s = c), (1:ℝ) :=
      sum_le_sum (fun i hi => hf _ (mem_filter.mp hi).1)
    _ ≤ (↑(L/s:ℕ):ℝ) + 1 := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast row_count M L c (s:=s)
    _ ≤ (L:ℝ)/s + 1 := add_le_add Nat.cast_div_le le_rfl
    _ ≤ _ := by field_simp; linarith

set_option maxHeartbeats 750000 in
theorem crude (hf : ∀ n ∈ Ico M (M+L), ‖f n‖ ≤ 1)
    {s : ℕ} (hs : 0 < s) (le : s ≤ L) :
    variance (Ico M (M+L)) f s ≤ 4 * (L:ℝ)^2 / s := by
  have p : (0:ℝ) < s := by exact_mod_cast hs
  rw [variance,← row_mean _ _ hs]
  refine (complex_min _ _ 0).trans ?_
  simp only [sub_zero]
  calc
    _ ≤ ∑ _ ∈ units s, (2 * (L:ℝ)/s)^2 :=
      sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (row_bound hf hs le i) _)
    _ ≤ (s:ℝ) * (2 * (L:ℝ)/s)^2 := by
      rw [sum_const,nsmul_eq_mul,unit_card]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le s)) (sq_nonneg _)
    _ = _ := by field_simp; ring

set_option maxHeartbeats 750000 in
theorem mean_crude (hf : ∀ n ∈ Ico M (M+L), ‖f n‖ ≤ 1) (hq : Q ≤ L) (k : ℕ) :
    full (Ico M (M+L)) f k Q ≤ 4 * (L:ℝ)^2 * (ht Q)^(2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment_tau Q k) (by positivity : (0:ℝ) ≤ 4*L^2))
  rw [full,mul_sum]
  apply sum_le_sum; intro s hs
  obtain ⟨l,u⟩ := mem_Icc.mp hs
  rw [weighted,harmonicWeight]
  exact (mul_le_mul_of_nonneg_left (crude hf l (u.trans hq)) (by positivity :
    (0:ℝ) ≤ (#s.divisors:ℝ)^k)).trans_eq (by ring)

set_option maxHeartbeats 750000 in
theorem full_sq (I : Finset ℕ) (f : ℕ → ℂ) (Q k : ℕ) :
    (full I f k Q)^2 ≤ (∑ s ∈ box Q, variance I f s) * full I f (2*k) Q := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => var_nonneg I f i)
    (fun i _ => mul_nonneg (by positivity) (var_nonneg _ _ _)) ?_
  intro s _
  rw [weighted,weighted,mul_comm 2 k,pow_mul]
  exact le_of_eq (by ring)

set_option maxHeartbeats 750000 in
theorem energy_le (hf : ∀ n ∈ Ico M (M+L), ‖f n‖ ≤ 1) :
    energy (Ico M (M+L)) f ≤ L := by
  refine (sum_le_sum (s:=Ico M (M+L)) (fun i hi =>
    pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2)).trans_eq ?_
  rw [one_pow,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left,mul_one]

set_option maxHeartbeats 750000 in
theorem restricted_bdh (hf : ∀ n ∈ Ico M (M+L), ‖f n‖ ≤ 1)
    (h : Small (Ico M (M+L)) f B E m) (hb : 0 < B) (hw : 0 < w)
    (hc : b ∈ units w) (k S : ℕ) (hq : w*S ≤ L) :
    (fixedClass (Ico M (M+L)) f w b k S)^2 ≤
    ((B:ℝ)^3*E^2 + ((L:ℝ)/B + 2*↑(w*S:ℕ)) * L) * ht (w*S) *
      (4 * (L:ℝ)^2 * (ht (w*S))^(2^(2*k))) := by
  have p := zero_le_one.trans (ht_ge (w*S))
  have z : 0 ≤ fixedClass (Ico M (M+L)) f w b k S :=
    sum_nonneg fun _ _ => mul_nonneg (by positivity) (var_nonneg _ _ _)
  refine (pow_le_pow_left₀ z (projection _ _ hw hc k S) 2).trans ((full_sq _ _ _ _).trans ?_)
  refine mul_le_mul ((unweighted_bound h hb _).trans ?_) (mean_crude hf hq _)
    (sum_nonneg fun _ _ => mul_nonneg (by positivity) (var_nonneg _ _ _)) (by positivity)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (energy_le hf) (by positivity))) p

end
end R124.Paper.Dispersion
end

-- R124Port.VarianceSaving
section
namespace R124.Paper.Dispersion
open Finset Moment
noncomputable section

set_option maxHeartbeats 900000 in
theorem saving_algebra (A k : ℕ) {T B L Q H E : ℝ}
    (ht : 1 ≤ T) (hn : 0 ≤ L) (_hq : 0 ≤ Q) (hh : 0 ≤ H)
    (hb : B = T^(2*A+1+2^(2*k))) (hsmall : 0 ≤ E) (hE : E ≤ L/B^2)
    (hQ : Q ≤ L/B) (hH : H ≤ T) :
    (B^3*E^2 + (L/B + 2*Q)*L) * H * (4*L^2*H^(2^(2*k))) ≤
    (4*L^2/T^A)^2 := by
  have tp : 0 < T := lt_of_lt_of_le zero_lt_one ht
  have p : 0 < B := by rw [hb]; positivity
  calc
    _ ≤ (B^3*(L/B^2)^2 + (L/B + 2*(L/B))*L) * T * (4*L^2*T^(2^(2*k))) := by
      gcongr
    _ = (4*L^2/B) * T * (4*L^2*T^(2^(2*k))) := by
      congr 2; field_simp; ring
    _ = (4*L^2/T^A)^2 := by
      rw [hb,pow_add,pow_succ,mul_comm 2 A,pow_mul]
      field_simp; ring

set_option maxHeartbeats 900000 in
theorem saving {M L B S w b T : ℕ} (A k : ℕ) {m f : ℕ → ℂ} {E : ℝ}
    (hf : ∀ n ∈ Ico M (M+L), ‖f n‖ ≤ 1)
    (h : Small (Ico M (M+L)) f B E m)
    (hw : 0 < w) (hc : b ∈ units w)
    (hT : ht (w*S) ≤ T) (hb : B = T^(2*A+1+2^(2*k)))
    (hE : E ≤ (L:ℝ) / (B:ℝ)^2) (hq : (w*S:ℕ)*B ≤ L) :
    fixedClass (Ico M (M+L)) f w b k S ≤ 4*(L:ℝ)^2/(T:ℝ)^A := by
  have htp := (ht_ge (w*S)).trans hT
  have t : 0 < T := by exact_mod_cast htp
  have bp : 0 < B := by rw [hb]; positivity
  have l : w*S ≤ L :=
    (Nat.le_mul_of_pos_right _ bp).trans hq
  have be : (B:ℝ) = (T:ℝ)^(2*A+1+2^(2*k)) := by exact_mod_cast hb
  have q : (↑(w*S:ℕ):ℝ) ≤ (L:ℝ)/B :=
    (le_div_iff₀ (by positivity : (0:ℝ) < B)).mpr (by exact_mod_cast hq)
  have fin := (restricted_bdh hf h bp hw hc k S l).trans
    (saving_algebra A k htp (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (zero_le_one.trans (ht_ge _)) be h.nonneg hE q hT)
  exact le_of_sq_le_sq fin (by positivity)

set_option maxHeartbeats 900000 in
theorem rescale {d w : ℕ} (h : d.Coprime w) (u v t : ℕ) :
    (u*(w*v) ≡ w*t [MOD d] ↔ u*v ≡ t [MOD d]) ∧
    ((u*(w*v)).Coprime d ↔ (u*v).Coprime d) := by
  rw [mul_left_comm]
  exact ⟨⟨Nat.ModEq.cancel_left_of_coprime h,fun e => e.mul_left w⟩,
    Nat.coprime_mul_iff_left.trans (and_iff_right h.symm)⟩

set_option maxHeartbeats 900000 in
theorem allowed_modulus {q d w : ℕ} {a : ℤ}
    (hq : q.Coprime ((w:ℤ)*a).natAbs) (hd : d.Coprime ((w:ℤ)*a).natAbs) :
    w.Coprime (q*d) := by
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hq hd
  exact Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_mul_iff_right.mp hq).1.symm,(Nat.coprime_mul_iff_right.mp hd).1.symm⟩

end
end R124.Paper.Dispersion
end

-- R124Port.PrimeClass
section
namespace R124.Paper.Dispersion
open Finset Filter Center
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

set_option maxHeartbeats 1150000 in
def invLog (n : ℕ) : ℝ := (Real.log (n:ℝ))⁻¹

set_option maxHeartbeats 1150000 in
theorem inv_bounds {n : ℕ} (hn : 2 ≤ n) : 0 < invLog n ∧ invLog n ≤ 2 := by
  have g : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have p : 0 < Real.log n := by linarith [Real.log_two_gt_d9]
  exact ⟨inv_pos.mpr p,(inv_le_iff_one_le_mul₀ p).mpr (by linarith [Real.log_two_gt_d9])⟩

set_option maxHeartbeats 1150000 in
theorem abel_bound (a : ℕ → ℝ) {s t : ℕ} (hs : 1 ≤ s) (st : s ≤ t)
    {E : ℝ} (he : 0 ≤ E) (err : ∀ j, s ≤ j → j ≤ t → |∑ n ∈ Ioc s j, a n| ≤ E) :
    |∑ n ∈ Ioc s t, a n * invLog n| ≤ 2*E := by
  have main : ∀ j, s+1 ≤ j → j ≤ t →
      |(∑ n ∈ Ioc s j, a n * invLog n) - (∑ n ∈ Ioc s j, a n)*invLog j| ≤
         E*(2-invLog j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      rw [sum_Ioc_succ_top le_rfl,sum_Ioc_succ_top le_rfl]
      simp only [Ioc_self,sum_empty,zero_add,sub_self,abs_zero]
      exact mul_nonneg he (sub_nonneg.mpr (inv_bounds (by omega)).2)
    | succ j hj ih =>
      intro h
      have a₁ : s ≤ j := by omega
      have a₂ : j ≤ t := by omega
      have m : invLog (j+1) ≤ invLog j := by
        have u : (1:ℝ) < j := by exact_mod_cast (show 1 < j by omega)
        apply inv_anti₀ (Real.log_pos u)
        exact Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ j)
      rw [sum_Ioc_succ_top a₁,sum_Ioc_succ_top a₁]
      have add := mul_le_mul_of_nonneg_right (err j a₁ a₂) (sub_nonneg.mpr m)
      have b := ih a₂
      rw [abs_le] at b ⊢
      have c := mul_le_mul_of_nonneg_right (le_abs_self (∑ n ∈ Ioc s j, a n)) (sub_nonneg.mpr m)
      have d := mul_le_mul_of_nonneg_right (neg_le_abs (∑ n ∈ Ioc s j, a n)) (sub_nonneg.mpr m)
      constructor <;> linarith only [b,add,c,d]
  rcases Nat.eq_or_lt_of_le st with rfl|ht
  · simp; positivity
  have k := main t ht le_rfl
  have i := (inv_bounds (show 2 ≤ t by omega)).1.le
  have l := mul_le_mul_of_nonneg_right (err t st le_rfl) i
  have c := mul_le_mul_of_nonneg_right (le_abs_self (∑ n ∈ Ioc s t, a n)) i
  have d := mul_le_mul_of_nonneg_right (neg_le_abs (∑ n ∈ Ioc s t, a n)) i
  rw [abs_le] at k ⊢
  constructor <;> linarith only [k,l,c,d]

set_option maxHeartbeats 1150000 in
theorem remove_powers {X s t : ℕ} (hs : 1 ≤ s) (ht : t ≤ X) (q a : ℕ) :
    |∑ n ∈ Ioc s t, (if n % q = a then Λ n * invLog n - (if n.Prime then 1 else 0)
                         else 0)| ≤ (Nat.sqrt X:ℝ)*Nat.log 2 X := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Ioc s t, if n ∈ highPowers X then (1:ℝ) else 0 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨a₁,a₂⟩ := mem_Ioc.mp hn
      have p : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have z := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
      by_cases b : n.Prime
      · simp only [ite_eq_left b,ArithmeticFunction.vonMangoldt_apply_prime b,invLog,
          mul_inv_cancel₀ p.ne',sub_self,ite_self,abs_zero]
        split <;> norm_num
      rw [ite_eq_right b,sub_zero]
      by_cases h : Λ n = 0
      · simp only [h,zero_mul,ite_self,abs_zero]; split <;> norm_num
      rw [ite_eq_left (mem_highPowers (a₂.trans ht)
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h) b)]
      split
      · rw [invLog,abs_of_nonneg (mul_nonneg z (inv_nonneg.mpr p.le)),← div_eq_mul_inv]
        exact (div_le_one p).mpr ArithmeticFunction.vonMangoldt_le_log
      · norm_num
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have e : #{n ∈ Ioc s t | n ∈ highPowers X} ≤ Nat.sqrt X * Nat.log 2 X := by
        refine (card_le_card (show _ ⊆ highPowers X from fun _ hx => (mem_filter.mp hx).2)).trans ?_
        unfold highPowers
        exact card_image_le.trans_eq (by rw [card_product,card_box,card_box])
      exact_mod_cast e

set_option maxHeartbeats 1150000 in
def primeCut (s t n : ℕ) : ℂ := if n ∈ Ioc s t ∧ n.Prime then 1 else 0

set_option maxHeartbeats 1150000 in
def primeMass (s t q : ℕ) : ℂ :=
  ↑((∑ n ∈ Ioc s t, invLog n) * (1/(q.totient:ℝ)))

set_option maxHeartbeats 1150000 in
def primeErr (C : ℝ) (X : ℕ) : ℝ :=
  4 * (C * Real.sqrt X * Real.log X ^ 2) + (Nat.sqrt X:ℝ)*Nat.log 2 X

set_option maxHeartbeats 1150000 in
theorem cut_eq {s t M L q a : ℕ} (m : M ≤ s+1) (l : t < M+L) :
    row (Ico M (M+L)) (primeCut s t) q a =
      ↑(∑ n ∈ Ioc s t, if n % q = a then (if n.Prime then (1:ℝ) else 0) else 0) := by
  have h : Ioc s t ⊆ Ico M (M+L) := by
    intro n hn
    obtain ⟨u,v⟩ := mem_Ioc.mp hn
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  unfold row
  rw [← sum_subset h (f:=fun n => if n % q = a then primeCut s t n else 0)
      (by intro i _ hi; simp [primeCut,hi]),Complex.ofReal_sum]
  refine sum_congr rfl fun n hn => ?_
  simp [primeCut,hn,apply_ite Complex.ofReal]

set_option maxHeartbeats 1150000 in
theorem primeSmall (g : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {M L s t B : ℕ},
    1 ≤ s → s ≤ t → t ≤ X → M ≤ s+1 → t < M+L → 2*B ≤ X^2 →
    Small (Ico M (M+L)) (primeCut s t) B (primeErr C X) (primeMass s t) := by
  obtain ⟨C,hC,z⟩ := prefix_bound (all_of_primitive g)
  refine ⟨C,hC,?_⟩
  filter_upwards [z] with X hx
  intro M L s t B hs st tx ms tl b
  refine ⟨by unfold primeErr; positivity,?_⟩
  intro q hq qb a ha
  let E := C * Real.sqrt X * Real.log X^2
  have e : 0 ≤ E := by unfold E; positivity
  let A (n : ℕ) := (if n % q = a then Λ n else 0) - unitDensity q a
  have d := hx q a s hq (by omega) (st.trans tx)
  have w : ∀ j, s ≤ j → j ≤ t → |∑ n ∈ Ioc s j, A n| ≤ 2*E := by
    intro j sj jt
    have f := hx q a j hq (by omega) (jt.trans tx)
    have eq : (∑ n ∈ Ioc s j, if n % q = a then Λ n else 0) = psi q a j - psi q a s := by
      rw [← interval_psi sj,sum_filter]
      simp only [Nat.ModEq,Nat.mod_eq_of_lt ha]
    unfold A
    rw [sum_sub_distrib,eq,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub sj]
    unfold E
    rw [abs_le] at d f ⊢
    constructor <;> linarith
  have k := abel_bound A hs st (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) e) w
  have p := remove_powers hs tx q a
  let Y : ℝ := ∑ n ∈ Ioc s t, if n % q = a then (if n.Prime then (1:ℝ) else 0) else 0
  let Z := (∑ n ∈ Ioc s t, invLog n) * unitDensity q a
  have id : (∑ n ∈ Ioc s t, A n * invLog n) -
      (∑ n ∈ Ioc s t, if n % q = a then Λ n * invLog n - (if n.Prime then 1 else 0) else 0)
      = Y - Z := by
    unfold Y Z
    rw [sum_mul,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold A
    by_cases h : n % q = a <;> simp only [h,ite_true,ite_false] <;> ring
  have r : (if a.Coprime q then primeMass s t q else 0) = (Z:ℂ) := by
    unfold Z unitDensity primeMass
    split
    · rfl
    · simp only [mul_zero,Complex.ofReal_zero]
  rw [cut_eq ms tl,r,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |Y-Z| ≤ primeErr C X
  rw [← id]
  refine (abs_sub _ _).trans ?_
  unfold primeErr
  unfold E at k
  linarith only [k,p]

end
end R124.Paper.Dispersion
end

-- R124Port.PrimeSaving
section
namespace R124.Paper.Dispersion
open Finset Filter Center Topology Moment
noncomputable section

set_option maxHeartbeats 1200000 in
def height (X : ℕ) := ⌈ht X⌉₊

set_option maxHeartbeats 1200000 in
theorem height_bound {X : ℕ} (h : 2 ≤ Real.log X) :
    0 < height X ∧ (height X:ℝ) ≤ 2*Real.log X ∧ Real.log X ≤ height X := by
  have lo : 1+Real.log X ≤ (height X:ℝ) := Nat.le_ceil _
  have hi : (height X:ℝ) < 1+Real.log X + 1 := Nat.ceil_lt_add_one (by unfold ht; linarith)
  exact ⟨by exact_mod_cast (by linarith : (0:ℝ) < height X),by linarith,by linarith⟩

set_option maxHeartbeats 1200000 in
theorem logSaving (a : ℕ) {δ C : ℝ} (hd : 0 < δ) (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, C * Real.log X ^ a ≤ (X:ℝ)^δ := by
  have t := (isLittleO_log_rpow_rpow_atTop a hd).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,
    t.eventually (ge_mem_nhds (show (0:ℝ) < 1 / C by positivity))] with X hx g
  have p : 0 < (X:ℝ) := by exact_mod_cast hx
  change Real.log X ^ (↑a:ℝ) / (X:ℝ)^δ ≤ 1/C at g
  rw [Real.rpow_natCast,div_le_div_iff₀ (by positivity) hc] at g
  linarith only [g]

set_option maxHeartbeats 1200000 in
theorem errorSmall (d : ℕ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ L : ℕ, X ≤ 2*L →
    primeErr C X ≤ (L:ℝ)/((↑(height X ^ d:ℕ):ℝ)^2) := by
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lt.eventually_ge_atTop 2,eventually_ge_atTop 2,
    logSaving (2+d*2) (show (0:ℝ) < 1/2 by norm_num)
      (show 0 < 2*(4*C+2)*((2:ℝ)^d)^2 by positivity)] with X hl hx sm
  change 2 ≤ Real.log X at hl
  intro L hL
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have logp : 0 < Real.log X := by linarith
  have hs : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [pow_two]; exact_mod_cast Nat.sqrt_le X
  have hlog : (Nat.log 2 X : ℝ) ≤ 2 * Real.log X := by
    have r := Real.natLog_le_logb X 2
    rw [Nat.cast_ofNat,Real.logb,le_div_iff₀ (by positivity)] at r
    linarith only [r, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
       (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)]
  have y : primeErr C X ≤ (4*C+2)*Real.sqrt X*Real.log X^2 := by
    have f := mul_le_mul hs hlog (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have g := mul_le_mul_of_nonneg_left (show Real.log X ≤ Real.log X^2 by nlinarith)
        (Real.sqrt_nonneg (X:ℝ))
    unfold primeErr; linarith only [f,g]
  obtain ⟨tp,hi,_⟩ := height_bound hl
  rw [Nat.cast_pow,le_div_iff₀ (by positivity)]
  refine (mul_le_mul y (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) hi d) 2) (by positivity) (by positivity)).trans ?_
  rw [← Real.sqrt_eq_rpow,pow_add,pow_mul] at sm
  have k := mul_le_mul_of_nonneg_right sm (Real.sqrt_nonneg (X:ℝ))
  rw [← sq,Real.sq_sqrt hx'.le] at k
  have m : (X:ℝ) ≤ 2*L := by exact_mod_cast hL
  rw [mul_pow (2:ℝ) (Real.log X) d]
  linarith only [k,m]

set_option maxHeartbeats 1200000 in
theorem length_ok (d : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ w S L : ℕ, X ≤ 2*L → (↑(w*S:ℕ):ℝ) ≤ (X:ℝ)^(1-η) →
    w*S*(height X ^ d) ≤ L := by
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lt.eventually_ge_atTop 2,eventually_ge_atTop 2,
    logSaving d he (show 0 < (2:ℝ)*2^d by positivity)] with X hl hx sm
  change 2 ≤ Real.log X at hl
  intro w S L hL hw
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have g : 2 * (height X:ℝ)^d ≤ (X:ℝ)^η := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (height_bound hl).2.1 d) (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [mul_pow,← mul_assoc]
    exact sm
  have f := mul_le_mul hw g (by positivity) (by positivity)
  rw [← Real.rpow_add hx',sub_add_cancel,Real.rpow_one] at f
  have m : (X:ℝ) ≤ 2*L := by exact_mod_cast hL
  have y : (↑(w*S:ℕ):ℝ) * (height X:ℝ)^d ≤ L := by linarith only [f,m]
  exact_mod_cast y

set_option maxHeartbeats 1200000 in
theorem primes_fixed_class (g : PrimitiveGRH) (A k : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ {M L s t w S b : ℕ},
    X ≤ 2*L → L ≤ X → 1 ≤ s → s ≤ t → t ≤ X → M ≤ s+1 → t < M+L →
    0 < w → 0 < S → b ∈ units w → (↑(w*S:ℕ):ℝ) ≤ (X:ℝ)^(1-η) →
    fixedClass (Ico M (M+L)) (primeCut s t) w b k S ≤ 4*(L:ℝ)^2/(Real.log X)^A := by
  obtain ⟨C,hC,z⟩ := primeSmall g
  let d := 2*A+1+2^(2*k)
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [z,errorSmall d hC,length_ok d he,lt.eventually_ge_atTop 2,
    eventually_ge_atTop 2] with X hx err lengths hl x
  change 2 ≤ Real.log X at hl
  intro M L s t w S b xl lx hs st tx ms tl hw hS hu pow
  have hq := lengths w S L xl pow
  have pw : 0 < w*S := Nat.mul_pos hw hS
  have ts : w*S ≤ X :=
    (Nat.le_mul_of_pos_right _ (pow_pos (height_bound hl).1 d)).trans (hq.trans lx)
  have bX := (Nat.le_mul_of_pos_left _ pw).trans (hq.trans lx)
  have b2 : 2*height X ^ d ≤ X^2 := by nlinarith
  have hh : ht (w*S) ≤ height X :=
    le_trans (b:=ht X) (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast pw)
       (by exact_mod_cast ts))) (Nat.le_ceil _)
  have h := hx hs st tx ms tl b2
  have f : ∀ n ∈ Ico M (M+L), ‖primeCut s t n‖ ≤ 1 := by
    intro n _; unfold primeCut; split <;> simp
  refine (saving A k f h hw hu hh rfl (err L xl) hq).trans ?_
  have lp : 0 < Real.log X := by linarith only [hl]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos lp _)
    (pow_le_pow_left₀ lp.le (height_bound hl).2.2 A)

end
end R124.Paper.Dispersion
end

-- R124Port.MajorSize
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

set_option maxHeartbeats 1150000 in
theorem frequency_bound {M N u z r : ℝ} (mn : M ≤ N) (m : 1 ≤ M)
    (p : 0 < r) (_hu : 0 ≤ u) (width : N*u^2 ≤ 1)
    (hz : |z| ≤ 2*((1+M*u)*r)) :
    |2 * Real.pi * z| ≤ 32 * Real.sqrt M * r := by
  have pm : 0 < M := zero_lt_one.trans_le m
  have mu : M*u ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq M,mul_assoc]
    exact mul_le_of_le_one_right pm.le
      ((mul_le_mul_of_nonneg_right mn (sq_nonneg _)).trans width)
  have a : 1+M*u ≤ 2 * Real.sqrt M := by linarith [Real.one_le_sqrt.mpr m]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  refine (mul_le_mul (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four]) hz
      (abs_nonneg _) (by norm_num)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right a p.le]

set_option maxHeartbeats 1150000 in
theorem height_bound {q : ℕ} [NeZero q] {v t M N r : ℝ} (n : 132 ≤ N)
    (ln : 1 ≤ Real.log N) (qn : (q:ℝ) ≤ N) (pt : 1 ≤ t) (tn : t ≤ N)
    (pm : 1 ≤ M) (mn : M ≤ N) (rn : r ≤ N)
    (hv : |v| ≤ 32 * Real.sqrt M * r) :
    Twist.height q v t ≤ 6 * Real.log N := by
  have m : 0 < M := by linarith
  have u : 0 < N := by linarith
  have p : 0 < t := by linarith
  have s : Real.sqrt M ≤ N := (Real.sqrt_le_iff.mpr ⟨u.le,by nlinarith⟩)
  have hz : 1+|v| ≤ 33 * N^2 := by
    have b := hv.trans (mul_le_mul_of_nonneg_left rn (by positivity))
    linarith [mul_le_mul_of_nonneg_right s u.le,sq_nonneg (N-1)]
  have c : 2 * Twist.Q q v * t ≤ N^5 := by
    unfold Twist.Q
    calc
      _ ≤ 2 * (2*N*(33*N^2)) * N := by gcongr
      _ = 132 * N^4 := by ring
      _ ≤ N*N^4 := by gcongr
      _ = _ := by ring
  have qp : 0 < q := NeZero.pos _
  have a := Real.log_le_log (by unfold Twist.Q; positivity) c
  rw [Real.log_pow] at a
  unfold Twist.height
  push_cast at a
  linarith

set_option maxHeartbeats 1150000 in
theorem size_bound {q : ℕ} [NeZero q] {v t M N r D : ℝ} (n : 132 ≤ N)
    (ln : 1 ≤ Real.log N) (qn : (q:ℝ) ≤ N) (pt : 1 ≤ t) (tn : t ≤ N)
    (pm : 1 ≤ M) (mn : M ≤ N) (tm : t ≤ 2*M)
    (pd : 0 < D) (r1 : 32 ≤ r) (rn : r ≤ N)
    (lr : 72*D*Real.log N^2 ≤ r)
    (hv : |v| ≤ 32 * Real.sqrt M * r) :
    D * Twist.size q v t + |v| ≤ Real.sqrt M * (2*r^2) := by
  have h := height_bound n ln qn pt tn pm mn rn hv
  have a := Twist.height_one q v pt
  have m : 0 < M := by linarith
  have r0 : 0 < r := by linarith
  have s : Real.sqrt t ≤ 2*Real.sqrt M := by
    rw [Real.sqrt_le_iff, mul_pow,Real.sq_sqrt m.le]
    exact ⟨by positivity,by linarith⟩
  have w : D * Twist.size q v t ≤ Real.sqrt M * r := by
    unfold Twist.size
    calc
      _ ≤ D * (2*Real.sqrt M*(6*Real.log N)^2) := by
        gcongr
      _ = Real.sqrt M * (72*D*Real.log N^2) := by ring
      _ ≤ _ := by gcongr
  have y : 32 * Real.sqrt M * r ≤ Real.sqrt M * r^2 := by
    linarith only [mul_le_mul_of_nonneg_right r1 (by positivity : 0 ≤ Real.sqrt M * r)]
  linarith only [w,hv,y,mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith)
    (Real.sqrt_nonneg M)]

end
end R124.Paper.Major
end

-- R124Port.MajorBlock
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

set_option maxHeartbeats 1150000 in
theorem centered_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (h : 0 < n) : ‖centered χ n‖ ≤ (n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast h
  apply (norm_sub_le _ _).trans
  apply (add_le_add _ (Twist.flag q χ)).trans (show Real.log n + 1 ≤ (n:ℝ) from by
    linarith [Real.log_le_sub_one_of_pos hp])
  change ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

set_option maxHeartbeats 1150000 in
theorem total_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s t N : ℕ} (ht : t ≤ N) : ∑ n ∈ Ioc s t, ‖centered χ n‖ ≤ (N:ℝ)^2 := by
  refine (sum_le_card_nsmul _ _ (N:ℝ) (fun n hn => ?_)).trans ?_
  · obtain ⟨a,b⟩ := mem_Ioc.mp hn
    exact (centered_norm χ (show 0 < n by omega)).trans (Nat.cast_le.mpr (b.trans ht))
  · rw [nsmul_eq_mul,Nat.card_Ioc,sq]
    gcongr
    omega

set_option maxHeartbeats 1150000 in
def root (N : ℕ) := (N:ℝ)^(0.001:ℝ)

set_option maxHeartbeats 1150000 in
theorem root_le {N : ℕ} (h : 1 ≤ (N:ℝ)) : root N ≤ N := by
  simpa [root] using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (0.001:ℝ) ≤ 1)

set_option maxHeartbeats 1150000 in
theorem root_large (C : ℝ) : ∀ᶠ N : ℕ in atTop, C ≤ root N :=
  ((tendsto_rpow_atTop (show (0:ℝ) < 0.001 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C

set_option maxHeartbeats 1150000 in
theorem block (hg : PrimitiveGRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s t : ℕ) (u : ℝ), q ≤ N → 2 ≤ s → s ≤ t → t ≤ 2*s → t ≤ N →
      0 ≤ u → N*u^2 ≤ 1 →
      (∫ x in Set.Icc (-u) u, ‖part s t (centered χ) x‖^2) ≤ 65*(1+N*u)*root N^5 := by
  obtain ⟨D,p,h⟩ := centered_twists hg
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lt.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 132,
    atom_window 2 (show (0:ℝ) < 0.001 by norm_num),root_large 32,
    Dispersion.logSaving 2 (show (0:ℝ) < 0.001 by norm_num)
      (show 0 < 72*D by positivity)] with N ln H A r1 logB
  change 1 ≤ Real.log N at ln
  change 132 ≤ (N:ℝ) at H
  have hN : 1 ≤ (N:ℝ) := by linarith
  have rp : 0 < root N := by linarith
  intro q _ χ s t u qn hs st ht tn hu width
  have m : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have sp : 0 < (s:ℝ) := by linarith
  have sn : (s:ℝ) ≤ N := by exact_mod_cast st.trans tn
  have u1 : u ≤ 1 := by nlinarith [le_mul_of_one_le_left (sq_nonneg u) hN]
  have a := A s t (centered χ) u (Real.sqrt s*(2*root N^2))
    (by omega) ht (by nlinarith) hu u1 (total_norm χ tn) (fun z hz => by
      exact (h q χ _ s t hs st ht).trans (size_bound H ln (by exact_mod_cast qn)
        (by exact_mod_cast (show 1 ≤ t by omega)) (by exact_mod_cast tn) m sn
        (by exact_mod_cast ht) p r1 (root_le hN) logB (frequency_bound sn m rp hu width hz)))
  apply a.trans
  have small : 1/(N:ℝ)^100 ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hN) |>.trans_eq (by norm_num)
  have pay : 1 ≤ (1+N*u)*root N^5 :=
    one_le_mul_of_one_le_of_one_le (by simp; positivity) (one_le_pow₀ (by linarith))
  rw [mul_pow (Real.sqrt s),Real.sq_sqrt sp.le]
  change 16*((1+s*u)*root N)*((s:ℝ)*(2*root N^2)^2)/(s:ℝ)+_ ≤ _
  calc
    _ = 64*(1+s*u)*root N^5 + 1/(N:ℝ)^100 := by field_simp;ring
    _ ≤ 64*(1+N*u)*root N^5 + (1+N*u)*root N^5 := by
      apply add_le_add _ (small.trans pay)
      gcongr
    _ = _ := by ring

end
end R124.Paper.Major
end
