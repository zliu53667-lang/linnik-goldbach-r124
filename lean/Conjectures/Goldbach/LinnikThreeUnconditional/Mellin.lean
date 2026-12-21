import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

-- R124Port.MellinEnergy
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 800000 in
structure Window (w : 𝓢(ℝ, ℂ)) : Prop where
  outside : ∀ y ∉ Icc (1/2:ℝ) 3, w y = 0
  size : ∀ y ∈ Icc (1/2:ℝ) 3, ‖w y‖ ≤ y⁻¹

set_option maxHeartbeats 800000 in
def logKernel (w f : 𝓢(ℝ, ℂ)) (y : ℝ) : ℂ := w y * (𝓕 f) (Real.log y)

set_option maxHeartbeats 800000 in
theorem outside_log {w : 𝓢(ℝ, ℂ)} (hw : Window w) (f : 𝓢(ℝ, ℂ))
    (y : ℝ) (hy : y ∉ Icc (1/2:ℝ) 3) : logKernel w f y = 0 := by
  rw [logKernel,hw.outside _ hy,zero_mul]

set_option maxHeartbeats 800000 in
def cut {w : 𝓢(ℝ, ℂ)} (hw : Window w) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := by
  have hs : HasCompactSupport (logKernel w f) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1/2:ℝ)) (b:=3))
      (fun y hy => by_contra fun h => hy (outside_log hw f y h))
  refine hs.toSchwartzMap (contDiff_iff_contDiffAt.mpr ?_)
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1/2)] with y hy
    exact outside_log hw f y (fun m => not_lt_of_ge m.1 hy)
  · exact ((w.smooth ⊤).contDiffAt).mul (((𝓕 f).smooth ⊤).contDiffAt.comp x
      (contDiffAt_id.log h))

set_option maxHeartbeats 800000 in
theorem squareInt (f : 𝓢(ℝ, ℂ)) : Integrable (fun y => ‖f y‖^2) := by
  exact MemLp.integrable_norm_pow (p:=2) (f.memLp (↑(2:ℕ)) volume) (by decide)

set_option maxHeartbeats 800000 in
theorem first_energy {w : 𝓢(ℝ, ℂ)} (hw : Window w) (f : 𝓢(ℝ, ℂ)) :
    (∫ y, ‖cut hw f y‖^2) ≤ 2 * ∫ t, ‖f t‖^2 := by
  let g := fun s => ‖(𝓕 f) s‖^2
  have h : IntegrableOn (fun y => y⁻¹ • g (Real.log y)) (Ioi 0) :=
    (integrableOn_comp_log_Ioi_zero g).mpr (squareInt _)
  have h0 : ∀ y ∉ Ioi (0:ℝ), ‖cut hw f y‖^2 = 0 := by
    intro y hy
    change ‖logKernel w f y‖^2 = 0
    rw [outside_log hw f y (fun m => hy (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) m.1))]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  calc
    _ ≤ ∫ y in Ioi (0:ℝ), 2 * (y⁻¹ • g (Real.log y)) := by
      refine setIntegral_mono_on (squareInt _).integrableOn
        (Integrable.const_mul h _) measurableSet_Ioi ?_
      intro y hy
      have p : 0 < y := hy
      change ‖logKernel w f y‖^2 ≤ _
      rw [smul_eq_mul]
      by_cases m : y ∈ Icc (1/2:ℝ) 3
      · have i : y⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ p).mpr (by linarith [m.1])
        rw [logKernel,norm_mul,mul_pow,← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [hw.size y m,norm_nonneg (w y)]
      · rw [outside_log hw f y m]
        simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
        unfold g
        positivity
    _ = _ := by rw [integral_const_mul,integral_comp_log_Ioi_zero]; unfold g
                rw [integral_norm_sq_fourier]

set_option maxHeartbeats 800000 in
theorem second_energy {w : 𝓢(ℝ, ℂ)} (hw : Window w) (f : 𝓢(ℝ, ℂ))
    {M V B : ℝ} (hm : 0 < M) (hv : 0 ≤ V)
    (s : ∀ t ∉ Icc (-2*V) (2*V), f t = 0) (b : ∀ t, ‖f t‖ ≤ B) :
    (∫ x : ℝ, ‖(𝓕 (cut hw f)) (-M*x)‖^2) ≤ 8*V*B^2/M := by
  have r : (∫ t, ‖f t‖^2) ≤ 4*V*B^2 := by
    have z : ∀ t ∉ Icc (-2*V) (2*V), ‖f t‖^2 = 0 := by
      intro t h; rw [s _ h]; simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z]
    refine (setIntegral_mono_on (squareInt f).integrableOn
      (integrableOn_const (C:=B^2) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
      (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (b t) 2)).trans_eq ?_
    rw [setIntegral_const,volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
    ring
  have sc := Measure.integral_comp_mul_left (fun t : ℝ => ‖(𝓕 (cut hw f)) t‖^2) (-M)
  rw [sc,
      integral_norm_sq_fourier,smul_eq_mul,abs_inv,abs_neg,abs_of_pos hm,
      inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith only [first_energy hw f,r]) hm.le

set_option maxHeartbeats 800000 in
theorem window_energy {w : 𝓢(ℝ, ℂ)} (hw : Window w) (f : 𝓢(ℝ, ℂ))
    {M V B u E : ℝ} (hm : 0 < M) (hv : 0 ≤ V) (hu : 0 ≤ u)
    (s : ∀ t ∉ Icc (-2*V) (2*V), f t = 0) (b : ∀ t, ‖f t‖ ≤ B)
    {A : ℝ → ℂ} (ha : Continuous A)
    (err : ∀ t ∈ Icc (-u) u, ‖A t - (𝓕 (cut hw f)) (-M*t)‖ ≤ E) :
    (∫ t in Icc (-u) u, ‖A t‖^2) ≤ 16*V*B^2/M + 4*u*E^2 := by
  let P := fun t : ℝ => ‖(𝓕 (cut hw f)) (-M*t)‖^2
  have pi : Integrable P := by
    have h := integrable_comp_mul_left_iff (fun x => ‖(𝓕 (cut hw f)) x‖^2)
      (neg_ne_zero.mpr hm.ne')
    exact h.mpr (squareInt _)
  have pe : (∫ t in Icc (-u) u, P t) ≤ 8*V*B^2/M := by
    refine (setIntegral_le_integral pi (Eventually.of_forall (fun x => ?_))).trans
      (second_energy hw f hm hv s b)
    exact sq_nonneg _
  have c : IntegrableOn (fun _ : ℝ => 2*E^2) (Icc (-u) u) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∫ t in Icc (-u) u, 2 * P t + 2 * E^2 := by
      refine setIntegral_mono_on ((ha.norm.pow 2).integrableOn_Icc)
        (((pi.const_mul 2).integrableOn).add c) measurableSet_Icc ?_
      intro t ht
      let a := ‖(𝓕 (cut hw f)) (-M*t)‖
      have g : ‖A t‖ ≤ a + E := by
        have n := norm_sub_norm_le (A t) ((𝓕 (cut hw f)) (-M*t))
        unfold a
        linarith only [n,err t ht]
      change ‖A t‖^2 ≤ 2*a^2 + 2*E^2
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) g 2,sq_nonneg (a-E)]
    _ ≤ _ := by
      rw [integral_add (pi.const_mul 2).integrableOn c,integral_const_mul,
        setIntegral_const,volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
      rw [div_eq_mul_inv] at pe ⊢
      linarith only [pe]

end
end R124.Paper.Scale
end
