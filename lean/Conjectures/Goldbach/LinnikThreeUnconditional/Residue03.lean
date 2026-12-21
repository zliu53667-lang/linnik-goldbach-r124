import Conjectures.Goldbach.LinnikThreeUnconditional.Residue02
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MZeroZeroPair
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstLarge
import Conjectures.Goldbach.LinnikThreeUnconditional.Residue01

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecPair
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace MR.First

private theorem combine_scaled {P Z A V W D α β : ℂ} {T Y R : ℝ} (hY : 0 ≤ Y)
    (hP : T^2 * ‖P - (Z+(Y:ℂ)*(A-star β*V-α*star W-D))‖ ≤ Y*R)
    (hZ : T^2 * ‖Z‖ ≤ Y*R) (hA : T^2 * ‖A‖ ≤ R)
    (hV : T^2 * (‖β‖ * ‖V‖) ≤ R)
    (hW : T^2 * (‖α‖ * ‖W‖) ≤ R)
    (hD : T^2 * ‖D‖ ≤ R) :
    T^2 * ‖P‖ ≤ 6 * Y * R := by
  have ht := sq_nonneg T
  have h₁ : T^2 * ‖A-star β*V-α*star W-D‖ ≤ R+R+R+R := by
    have h₁ := (norm_sub_le (A-star β*V-α*star W) D).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)) le_rfl)
    rw [norm_mul (star β),norm_mul α,norm_star,norm_star] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ ht).trans ?_
    simp only [mul_add]
    exact add_le_add (add_le_add (add_le_add hA hV) hW) hD
  let B := Z+(Y:ℂ)*(A-star β*V-α*star W-D)
  have hB : T^2 * ‖B‖ ≤ Y*R + Y*(R+R+R+R) := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) ht).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hY,mul_add,
      mul_left_comm (T^2) Y]
    exact add_le_add hZ (mul_le_mul_of_nonneg_left h₁ hY)
  calc
    _ ≤ T^2 * (‖P - B‖ + ‖B‖) := by
      apply mul_le_mul_of_nonneg_left _ ht
      simpa only [sub_add_cancel] using norm_add_le (P-B) B
    _ ≤ Y*R + (Y*R + Y*(R+R+R+R)) := by rw [mul_add]; exact add_le_add hP hB
    _ = _ := by ring

theorem Price.close_pair {H X F C K γ : ℕ} [hH : R6Large H] {B U T : ℝ}
    {P Z A V W D α β : ℂ} {v : ℝ}
    (hp : Price H X F C K γ B U T) (hu : 1 ≤ U)
    (hP : ‖P-(Z+((C:ℂ)/K)*(A-star β*V-α*star W-D))‖ ≤
      (1+|U*v|)^4 * (X:ℝ)^(-(10:ℝ)))
    (hZ : ‖Z‖ ≤ (1+|v|)^6 * (X:ℝ)^(1/100000:ℝ) * ((C:ℝ)/K) *
      F * ((C:ℝ)*(U*B)*γ/K+(U*B)^2))
    (hA : ‖A‖ ≤ (X:ℝ)^(1/4+7/100000:ℝ)*Real.sqrt U*F*K*Real.sqrt B*Real.sqrt γ)
    (hV : ‖β‖*‖V‖ ≤ (X:ℝ)^(1/4+4/100000:ℝ)*Real.sqrt K*F*B)
    (hW : ‖α‖*‖W‖ ≤ (X:ℝ)^(1/4+4/100000:ℝ)*Real.sqrt K*F*B)
    (hD : ‖D‖ ≤ (X:ℝ)^(1/10^8:ℝ)*F*K) :
    T^2 * ‖P‖ ≤ (1+|v|)^6 * (H:ℝ)^(-(1/50000:ℝ)) * ((C:ℝ)/K) * C * γ := by
  let R := (H:ℝ)^(-(3/100000:ℝ))*C*γ
  have hr : 0 ≤ R := by unfold R; positivity
  have hx : 1 ≤ 1+|v| := le_add_of_nonneg_right (abs_nonneg _)
  have hr' : R ≤ (1+|v|)^6*R := le_mul_of_one_le_left hr (one_le_pow₀ hx)
  have ht := sq_nonneg T
  have hy : 0 ≤ (C:ℝ)/K := by positivity
  have h₀ : 6*((C:ℝ)/K)*((1+|v|)^6 * R) ≤
      (1+|v|)^6 * (H:ℝ)^(-(1/50000:ℝ)) * ((C:ℝ)/K) * C * γ := by
    have h₆ : (6:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) :=
      (show (6:ℝ) ≤ 64 by norm_num).trans (hH.small.trans (r6_mono (by norm_num [r6ι])))
    rw [show -(1/50000:ℝ) = 1/100000 + -(3/100000) by norm_num, Real.rpow_add r6_pos]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆ hy)
      (by positivity : 0 ≤ (1+|v|)^6*R)).trans_eq ?_
    unfold R
    ring
  refine le_trans (combine_scaled (P:=P) (Z:=Z) (A:=A) (V:=V) (W:=W)
    (D:=D) (α:=α) (β:=β) hy ?_ ?_ ?_ ?_ ?_ ?_) h₀
  · push_cast
    have hu₀ := zero_lt_one.trans_le hu
    have h₁ : (1+|U*v|)^4 ≤ U^4*(1+|v|)^6 := by
      have hx' : 1+|U*v| ≤ U*(1+|v|) := by
        rw [abs_mul,abs_of_pos hu₀,mul_add,mul_one]
        exact add_le_add hu le_rfl
      refine (pow_le_pow_left₀ (by positivity) hx' 4).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)
    calc
      _ ≤ T^2*((U^4*(1+|v|)^6)*(X:ℝ)^(-(10:ℝ))) :=
        mul_le_mul_of_nonneg_left (hP.trans
          (mul_le_mul_of_nonneg_right h₁ (by positivity))) ht
      _ = (1+|v|)^6 * (T^2*(U^4*(X:ℝ)^(-(10:ℝ)))) := by ring
      _ ≤ (1+|v|)^6 * ((C:ℝ)/K*R) := mul_le_mul_of_nonneg_left hp.tail (by positivity)
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_left hZ ht).trans ?_
    rw [← mul_assoc ((C:ℝ)/K)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp.zero (by positivity))
    ring
  · exact (mul_le_mul_of_nonneg_left hA ht).trans (hp.full.trans hr')
  · exact (mul_le_mul_of_nonneg_left hV ht).trans (hp.mixed.trans hr')
  · exact (mul_le_mul_of_nonneg_left hW ht).trans (hp.mixed.trans hr')
  · exact (mul_le_mul_of_nonneg_left hD ht).trans (hp.both.trans hr')

end MR.First
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecFinal
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Finset Filter Goldbach.Dyadic2k.HighModulus
open private BB.First.gcd_total BB.First.absorb BB.First.combine from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstLarge

noncomputable section
namespace MR.First
open BB.First

private theorem window_pair :
    ∀ᶠ X : ℕ in atTop, ∀ {ε : ℝ} {H L F C K : ℕ} [R6Large H] {B U T : ℝ}
      {t : ℤ} {d d' : ℕ}, Window ε H X L T U → Physical ε H F C K B →
      (t = 1 ∨ t = -1) →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, T^2 * ‖pair L F C K t (U*v) (B/T) d d'‖ ≤
        (1+|v|)^6 * (H:ℝ)^(-(1/50000:ℝ)) * ((C:ℝ)/K) * C * (Nat.gcd d d':ℝ) := by
  filter_upwards [MR.First.full_bound,MR.First.mixed_bound,MR.First.m_zero,
    pair_complete,doubleZero_bound] with X hf hm hz hp hdd
  intro ε H L F C K _ B U T t d d' a p ht hd hd' v
  have s := a.scaled p
  have htt : |t| = 1 := by rcases ht with h|h <;> simp [h]
  have hg := Nat.gcd_pos_of_pos_left d' (s.kp.trans_le hd.1)
  exact (a.price p hg).close_pair a.u₀
    (hp (L:=L) (t:=t) (v:=U*v) s.fh₂ s.cp s.ch₂ s.kp s.kh₂ s.bp s.bh₂
      hd.1 hd.2.1 hd'.1 hd'.2.1)
    (hz s ht hd.1 hd.2.1 hd'.1 hd'.2.1 v)
    (hf s htt hd hd' (U*v))
    (hm s htt hd hd' (U*v)) (hm s htt hd' hd (U*v))
    (hdd s.cp s.ch₂ s.kp s.kh₂ _ (U*v) d d')

end MR.First

namespace MR.Rates
open MR.First

theorem scaledMoment (ε : ℝ) (he : 0 < ε) (he' : ε < 1/10) : ScaledMoment ε := by
  obtain ⟨X₀,hX⟩ := eventually_atTop.1 window_pair
  refine ⟨6, ?_⟩
  filter_upwards [r6_large,BB.First.absorb,windows he he',eventually_ge_atTop X₀]
    with H hH hlog hwin hbig
  intro M N Q R A K L h hl hu hB t ht T v v' hv S b hs hb
  obtain ⟨X,U,v₀,a,rfl,hv₀⟩ := hwin hl hu T v v' hv
  have p := physical he h hB
  have h₁ : N*R ≤ 4*(N*A)*K :=
    (Nat.mul_le_mul_left N h.ad.1).trans_eq (by ring)
  have h₂ : N*A*K ≤ 2*(N*R) := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left N h.ad.2).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left
    (BB.First.moment_le_pairs (Nat.mul_pos h.np h.rp) h.kp h₁ h₂ hb) (sq_nonneg T)).trans ?_
  simp only [mul_sum]
  refine (sum_le_sum fun d hd => sum_le_sum fun e he₁ =>
    hX X (hbig.trans a.xh) a p ht (hs d hd) (hs e he₁) v₀).trans ?_
  simp only [← mul_sum]
  have hs' : S ⊆ Icc 1 (2*K) :=
    fun d hd => mem_Icc.mpr ⟨h.kp.trans_le (hs d hd).1,(hs d hd).2.1⟩
  refine (mul_le_mul_of_nonneg_left (BB.First.gcd_total hs') (by positivity)).trans
    ((BB.First.combine r6_pos h.kp h₁ (by positivity) (hlog K h.kp p.kh)).trans ?_)
  gcongr

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSplit
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform
namespace MR

private def stepSize (i : ℕ) := 16 / (2:ℝ)^i
private def direction (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1
private def firstPair (i : ℕ) : Bool := decide (i / 2 = 0)

private theorem step_pos (i : ℕ) : 0 < stepSize i := by unfold stepSize; positivity

private theorem step_anti : Antitone stepSize := by
  intro i j h
  unfold stepSize
  gcongr
  norm_num

private theorem step_succ (i : ℕ) : stepSize (i+1) = stepSize i / 2 := by
  rw [stepSize, stepSize, pow_succ]
  ring_nf

private theorem min_step (k : ℕ) :
    ∃ j : ℕ, j ≤ k + 4 ∧ rho (2^k) ≤ stepSize j ∧ stepSize j < 2 * rho (2^k) := by
  let H := (2^k : ℕ)
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast Nat.two_pow_pos k
  have hp : 0 < (H:ℝ) := by linarith
  have hr₁ : (H:ℝ)⁻¹ ≤ rho H := by
    rw [← Real.rpow_neg_one, rho]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  have hr₂ : rho H ≤ 1 := by
    unfold rho
    exact (Real.rpow_le_rpow_of_exponent_le hh (by norm_num : -(1/10^18:ℝ) ≤ 0)).trans_eq
      (Real.rpow_zero _)
  have he : stepSize (k+4) = (H:ℝ)⁻¹ := by
    simp only [stepSize, H, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring_nf
  have hfin : stepSize (k+4) < 2*rho H := by
    rw [he]
    linarith [inv_pos.mpr hp]
  have hex : ∃ j : ℕ, stepSize j < 2*rho H := ⟨k+4,hfin⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hfin, ?_, Nat.find_spec hex⟩
  generalize hi : Nat.find hex = j
  cases j with
  | zero => exact hr₂.trans (by norm_num [stepSize])
  | succ j =>
    have hu := le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega))
    rw [step_succ]
    change rho H ≤ _
    linarith

private theorem count_bound {k : ℕ} (hk : 100 ≤ k) :
    2*((k:ℝ)+5) ≤ (Real.log ((2^k:ℕ):ℝ))^2 := by
  have hk' : (100:ℝ) ≤ k := by exact_mod_cast hk
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc
    _ ≤ ((k:ℝ) * (1/2))^2 := by nlinarith
    _ ≤ _ := by
      gcongr
      linarith [Real.log_two_gt_d9]

private def twoSides (a T : ℝ) := rising (a/T) + rising (-a/T)
private def piece (a : ℝ) (i : ℕ) :=
  mask (firstPair i) ((direction i:ℝ)*a/stepSize (i/2))

private theorem pair_add (a : ℝ) (j : ℕ) :
    piece a (2*j) + piece a (2*j+1) =
      (twoSides a (stepSize j) : ℂ) -
        (twoSides a (stepSize j * (if j = 0 then 10^8 else 2)) : ℂ) := by
  have h₁ : 2*j / 2 = j := by omega
  have h₂ : (2*j+1) / 2 = j := by omega
  have h₃ : (2*j+1) % 2 ≠ 0 := by omega
  have h₄ : 2*j % 2 = 0 := by omega
  simp only [piece, firstPair, h₁, h₂, direction, h₃, h₄, ite_false, ite_true,
    Int.cast_one, Int.cast_neg, one_mul, neg_mul, mask_apply, maskR, decide_eq_true_eq,
    twoSides, Complex.ofReal_add, Complex.ofReal_sub]
  ring_nf

private theorem telescope (a : ℝ) (ha : |a| ≤ 16*10^8) (j : ℕ) :
    ∑ i ∈ range (2*(j+1)), piece a i = (twoSides a (stepSize j) : ℂ) := by
  induction j with
  | zero =>
    change (∑ i ∈ range (1+1), piece a i) = _
    rw [sum_range_succ, sum_range_one, show 1 = 2*0+1 by decide, show 0 = 2*0 by decide,
      pair_add]
    have hz : twoSides a (stepSize 0 * (if 0 = 0 then 10^8 else 2)) = 0 := by
      simp only [twoSides, stepSize, pow_zero, div_one, ite_true]
      rw [rising_zero (by linarith [(abs_le.mp ha).2]),
        rising_zero (by linarith [(abs_le.mp ha).1]), add_zero]
    rw [hz, Complex.ofReal_zero, sub_zero]
  | succ j ih =>
    rw [show 2*(j+1+1) = 2*(j+1)+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, add_assoc, pair_add, ite_eq_right (Nat.succ_ne_zero j),
      show stepSize (j+1) * 2 = stepSize j by rw [step_succ]; ring_nf]
    ring_nf

private theorem sides_mem (a : ℝ) {T : ℝ} (ht : 0 < T) :
    twoSides a T ∈ Set.Icc (0:ℝ) 1 := by
  unfold twoSides
  constructor
  · exact add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  rcases le_total a 0 with h | h
  · rw [rising_zero ((div_nonpos_of_nonpos_of_nonneg h ht.le).trans zero_le_one), zero_add]
    exact Real.smoothTransition.le_one _
  · rw [rising_zero ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) ht.le).trans
      zero_le_one), add_zero]
    exact Real.smoothTransition.le_one _

private theorem sides_one {a T : ℝ} (ht : 0 < T) (h : 2*T < |a|) :
    twoSides a T = 1 := by
  unfold twoSides
  rcases lt_abs.mp h with h | h
  · rw [rising_one ((le_div_iff₀ ht).mpr h.le),
      rising_zero ((div_le_iff₀ ht).mpr (by linarith)), add_zero]
  · rw [rising_zero ((div_le_iff₀ ht).mpr (by linarith)),
      rising_one ((le_div_iff₀ ht).mpr (by linarith)), zero_add]

variable {H M N n : ℕ} {x : Shell}

private def retained (H M : ℕ) (x : Shell) (i : ℕ) :=
  layer H M x (stepSize (i/2)) (direction i) (firstPair i)

private theorem retained_admits (ha : x.L ≤ 16*H) {j i : ℕ} (hj : rho H ≤ stepSize j)
    (hi : i ∈ range (2*(j+1))) : FarLayer H M N x (retained H M x i) := by
  have hu : i / 2 ≤ j := by have := mem_range.mp hi; omega
  refine ⟨stepSize (i/2), direction i, firstPair i, ?_, rfl⟩
  refine ⟨step_pos _, ?_, fun _ => ⟨hj.trans (step_anti hu), ?_, ?_⟩, ?_⟩
  · unfold direction
    split <;> simp
  · exact (step_anti (Nat.zero_le _)).trans (by norm_num [stepSize])
  · intro he
    simp only [firstPair, decide_eq_true_eq] at he
    rw [he]
    norm_num [stepSize]
  · exact fun h => False.elim ((not_lt.mpr ha) h)

private def remain (H M : ℕ) (x : Shell) (j : ℕ) : Windows :=
  fun n => BB.Move.G - ∑ i ∈ range (2*(j+1)), retained H M x i n

private theorem remain_apply (ha : x.L ≤ 16*H) (hm : 0 < M) (hml : H ≤ 10000000*M*N)
    (hn : n ∈ Ioc N (2*N)) (j : ℕ) (y : ℝ) :
    remain H M x j n y = BB.Move.G y *
      (1 - (twoSides (y - tau x M n) (stepSize j) : ℂ)) := by
  have he (i : ℕ) : retained H M x i n y = BB.Move.G y * piece (y - tau x M n) i := by
    simp only [retained, layer, ite_eq_left ha, wind_apply, piece]
  simp only [remain, sub_apply, sum_apply, he, ← mul_sum]
  by_cases hy : BB.Move.G y = 0
  · simp [hy]
  have hg := BB.Move.G_support hy
  have hu := abs_le.mp (tau_small ha hm hml hn)
  have hb : |y - tau x M n| ≤ 16*10^8 := abs_le.mpr
    ⟨by linarith [hu.2,hg.1], by linarith [hu.1,hg.2]⟩
  rw [telescope _ hb, mul_sub, mul_one]

private theorem remain_narrow (ha : x.L ≤ 16*H) (hm : 0 < M) (hmu : M*N ≤ H)
    (hml : H ≤ 10000000*M*N) {j : ℕ} (hj : stepSize j < 2 * rho H) :
    Narrow H M N x (remain H M x j) := by
  intro n hn
  have ht := step_pos j
  have hb (y : ℝ) : ‖remain H M x j n y‖ ≤ 1 := by
    have hz := sides_mem (y - tau x M n) ht
    rw [remain_apply ha hm hml hn, norm_mul, BB.Move.G_apply, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (BB.Move.GReal_mem_unit y).1,
      Real.norm_of_nonneg (sub_nonneg.mpr hz.2)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hz.2) (BB.Move.GReal_mem_unit y).2).trans
      (sub_le_self _ hz.1)
  have hsup (y : ℝ) (hy : remain H M x j n y ≠ 0) :
      |y - tau x M n| ≤ 2 * stepSize j := by
    by_contra! h
    exact hy (by rw [remain_apply ha hm hml hn, sides_one ht h, Complex.ofReal_one,
      sub_self, mul_zero])
  constructor
  · have hpt (y : ℝ) (_ : y ∈ Set.Icc (tau x M n - 2*stepSize j)
        (tau x M n + 2*stepSize j)) : ‖remain H M x j n y‖ ≤ 1 := hb y
    have hi := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hpt
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, Real.volume_real_Icc_of_le
      (by linarith : tau x M n - 2*stepSize j ≤ tau x M n + 2*stepSize j)] at hi
    · have he : 𝓕 (remain H M x j n : ℝ → ℂ) 0 = ∫ y : ℝ, remain H M x j n y := by
        rw [Real.fourier_eq]
        simp
      rw [he]
      exact hi.trans (by linarith)
    · intro y hy
      by_contra h
      obtain ⟨hu,hv⟩ := abs_le.mp (hsup y h)
      exact hy ⟨by linarith,by linarith⟩
  · intro m _
    refine ⟨hb _, fun hz => ?_⟩
    have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
    have he : (m:ℝ)*n - x.a = ((m:ℝ)/M - tau x M n)*((M:ℝ)*n) := by
      rw [tau]
      field_simp
    have hu : (M:ℝ)*n ≤ 2*H := by
      exact_mod_cast (show M*n ≤ 2*H from calc
        _ ≤ M*(2*N) := Nat.mul_le_mul_left _ (mem_Ioc.mp hn).2
        _ = 2*(M*N) := by ring_nf
        _ ≤ 2*H := Nat.mul_le_mul_left _ hmu)
    rw [he, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ M*(n:ℝ))]
    refine (mul_le_mul (hsup _ hz) hu (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem empty_narrow (H M N : ℕ) (x : Shell) :
    Narrow H M N x (fun _ => 0) := by
  intro n _
  constructor
  · have hr : 0 ≤ rho H := by unfold rho; positivity
    simp [Real.fourier_eq]
    positivity
  · intro m _
    simp

private theorem large_admits {ε : ℝ} (hs : Site ε H x) (ha : 16*H < x.L) :
    FarLayer H M N x (fun _ => BB.Move.G) := by
  refine ⟨(x.L:ℝ)/H, -x.a.sign, false, ?_, ?_⟩
  · have hp : 0 < H := lt_of_lt_of_le (by decide) hs.big
    have hl : 0 < x.L := Nat.zero_lt_of_lt ha
    refine ⟨by positivity, ?_, fun h => False.elim ((not_le.mpr ha) h), fun _ => ⟨rfl,rfl⟩⟩
    rcases lt_or_gt_of_ne hs.ne with h | h
    · exact Or.inl (by rw [Int.sign_eq_neg_one_of_neg h, neg_neg])
    · exact Or.inr (by rw [Int.sign_eq_one_of_pos h])
  · funext n
    rw [layer, ite_eq_right (not_le.mpr ha)]

theorem cover (ε : ℝ) : Cover ε FarLayer := by
  filter_upwards [eventually_ge_atTop 100] with k hk
  intro H x hs M N hm _ hmu hml
  by_cases ha : x.L ≤ 16*H
  · obtain ⟨j,hj,hl,hu⟩ := min_step k
    refine ⟨remain H M x j, range (2*(j+1)), retained H M x,
      remain_narrow ha hm hmu hml hu, ?_, ?_, ?_⟩
    · rw [card_range]
      refine le_trans ?_ (count_bound hk)
      exact_mod_cast (show 2*(j+1) ≤ 2*(k+5) by omega)
    · exact fun _ hi => retained_admits ha hl hi
    · intro n _
      rw [remain, sub_add_cancel]
  · refine ⟨fun _ => 0, {0}, fun _ _ => BB.Move.G, empty_narrow H M N x, ?_, ?_, ?_⟩
    · refine le_trans ?_ (count_bound hk)
      rw [card_singleton, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · exact fun _ _ => large_admits hs (lt_of_not_ge ha)
    · intro n _
      rw [sum_singleton, zero_add]

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrStripScale
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Wang2.Pack (Weight)
open scoped Classical
namespace MR.Strip

variable {H M N Q R A K b n : ℕ} {ε T : ℝ} {x : Shell} {B α : Weight}

def price (H M N Q : ℕ) (T : ℝ) : ℝ :=
  rho H * (Real.log H)^2 * T^5 * ((M:ℝ) * N^2 / Q)

structure Small (H : ℕ) (T : ℝ) : Prop where
  large : 12 ≤ H
  one : 1 ≤ T
  tau : ∀ d : ℕ, 0 < d → d ≤ H^2 → (d.divisors.card:ℝ) ≤ T

theorem rho_nonneg (H : ℕ) : 0 ≤ rho H := by
  unfold rho
  positivity

theorem small_eventually (p : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∃ T : ℝ, Small H T ∧
    ∀ M N Q : ℕ, 0 < Q → 6000000800 * price H M N Q T ≤ r4V0 H M N Q 1 p := by
  let a : ℝ := 1/10^19
  have ha : 0 < a := by norm_num [a]
  obtain ⟨C,hC,hτ⟩ := divisors_completion_loss (by positivity : 0 < a/4)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 12,
    ht.eventually ((tendsto_rpow_atTop (by positivity : 0 < a/2)).eventually_ge_atTop C),
    ht.eventually (abl_eventually_logPower_mul_le_rpow (p+2) (C := 6000000800)
      (by norm_num) (η := 5*a) (by positivity))]
    with H hH hc hp
  have hh : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by omega)
  have h₀ := zero_lt_one.trans hh
  change C ≤ (H:ℝ)^(a/2) at hc
  change 6000000800 * (Real.log H)^(p+2) ≤ (H:ℝ)^(5*a) at hp
  refine ⟨(H:ℝ)^a, ⟨hH,Real.one_le_rpow hh.le ha.le,?_⟩,?_⟩
  · intro d hd hdH
    have hl := Real.log_natCast_nonneg d
    refine (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) _)
      (by linarith : 1 ≤ 3 + 2*Real.log d)).trans ((hτ d hd).trans ?_)
    refine (mul_le_mul hc (Real.rpow_le_rpow (by positivity)
      (show (d:ℝ) ≤ (H:ℝ)^2 by exact_mod_cast hdH)
      (by positivity : 0 ≤ a/4)) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add h₀]
    congr 1
    push_cast
    ring
  · intro M N Q hQ
    have hl := Real.log_pos hh
    have hpay : (6000000800 * (Real.log H)^(p+2)) * (rho H * ((H:ℝ)^a)^5) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right hp
        (mul_nonneg (rho_nonneg H) (by positivity))).trans_eq ?_
      rw [rho, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add h₀,
        ← Real.rpow_add h₀]
      norm_num [a]
    unfold r4V0 price
    rw [Nat.cast_one, mul_one, ← div_div, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
      (by positivity : 0 ≤ (M:ℝ) * N^2 / Q) hpay)
    rw [pow_add]
    ring

theorem bounded {ι : Type*} {s : Finset ι} {f : ι → ℝ} {u v : ℝ}
    (hu : (s.card:ℝ) ≤ u) (hv : 0 ≤ v) (hf : ∀ i ∈ s, f i ≤ v) :
    ∑ i ∈ s, f i ≤ u*v := by
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hu hv

theorem supported {ι : Type*} {s : Finset ι} {f : ι → ℝ} {u v : ℝ}
    (p : ι → Prop) [DecidablePred p] (hu : ((s.filter p).card:ℝ) ≤ u)
    (hv : 0 ≤ v) (hz : ∀ i ∈ s, ¬p i → f i = 0) (hf : ∀ i ∈ s, p i → f i ≤ v) :
    ∑ i ∈ s, f i ≤ u*v := by
  rw [← sum_filter_of_ne (p:=p) (fun i hi h => by_contra fun hn => h (hz i hi hn))]
  exact bounded hu hv (fun i hi => hf i (mem_filter.mp hi).1 (mem_filter.mp hi).2)

theorem near_card {s : Finset ℕ} (hs : s ⊆ Ioc N (2*N))
    (hq : 0 < Q) (hqn : Q ≤ N) (hb : Q ≤ b) (n : ℕ) :
    ((s.filter (fun v => v ≡ n [MOD b])).card:ℝ) ≤ 2*N/(Q:ℝ) := by
  refine le_trans ?_ (r5_bad_floor hq hb hqn)
  exact_mod_cast abl_card_modEq_fiber_interval_le (c := b) _
    ((filter_subset _ _).trans (hs.trans (r5_bad_interval N)))
    (fun _ hu _ hv => Nat.ModEq.trans (mem_filter.mp hu).2 (Nat.ModEq.symm (mem_filter.mp hv).2))

theorem band_card {S : Finset ℕ} {w : Rows} (hw : Family H Q R x S w) :
    (S.card:ℝ) ≤ Q := by
  have h := card_le_card (show S ⊆ Ico Q (2*Q) from fun b hb => hw.band b hb)
  rw [Nat.card_Ico] at h
  exact_mod_cast (show S.card ≤ Q by omega)

theorem short_card (N : ℕ) : ((Ioc N (2*N)).card:ℝ) = N := by
  rw [Nat.card_Ioc,show 2*N - N = N by omega]

theorem diameter {s : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i ∈ s, ∀ j ∈ s, (j:ℝ) - i ≤ D) : (s.card:ℝ) ≤ D + 1 := by
  by_cases h : s.Nonempty
  · have hs : s ⊆ Icc (s.min' h) (s.max' h) :=
      fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have hl := min'_le s _ (max'_mem s h)
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    refine (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith only [hd _ (min'_mem s h) _ (max'_mem s h)]
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

theorem long_enough (hx : Site ε H x) (hr : Rect H M N x B α) :
    1 ≤ 10000000 * rho H * M := by
  have hH : 1 ≤ (H:ℝ) := by
    have := hx.big
    exact_mod_cast (show 1 ≤ H by omega)
  have h₀ := zero_lt_one.trans_le hH
  have hρ := rho_nonneg H
  have hmn : (H:ℝ) ≤ 10000000*M*N := by exact_mod_cast hr.ml
  have hρn : (N:ℝ) ≤ rho H * H := by
    refine hr.phys.half.trans ?_
    rw [rho, ← Real.rpow_add_one h₀.ne']
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hN : 0 < (N:ℝ) := by
    have := hr.phys.short
    exact_mod_cast (show 0 < N by omega)
  apply le_of_mul_le_mul_right _ hN
  rw [one_mul]
  refine hρn.trans ((mul_le_mul_of_nonneg_left hmn hρ).trans_eq ?_)
  ring

private theorem separation {u v n a m h t : ℝ} (hn : 0 < n)
    (h₁ : h ≤ 10000000*m*n) (ht : 0 ≤ t)
    (hu : |u*n-a| ≤ 100*t*h) (hv : |v*n-a| ≤ 100*t*h) :
    v - u ≤ 2000000000 * t * m := by
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 200 * t * h := by linarith only [(abs_le.mp hu).1,(abs_le.mp hv).2]
    _ ≤ 200 * t * (10000000 * m * n) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

private theorem strip_width {m t : ℝ} (h : 1 ≤ 10000000 * t * m) :
    2000000000 * t * m + 1 ≤ 3000000000 * t * m := by
  linarith only [h]

theorem thin_card (hx : Site ε H x) (hr : Rect H M N x B α)
    (hn : n ∈ Ioc N (2*N)) (s : Finset ℕ)
    (hs : ∀ i ∈ s, |(i:ℝ)*n - x.a| ≤ 100 * rho H * H) :
    (s.card:ℝ) ≤ 3000000000 * rho H * M := by
  have hρ := rho_nonneg H
  have hone := long_enough hx hr
  have hn' := (mem_Ioc.mp hn).1
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn : (H:ℝ) ≤ 10000000*(M:ℝ)*(N:ℝ) := by exact_mod_cast hr.ml
  have hnn : (N:ℝ) ≤ n := by exact_mod_cast hn'.le
  refine (diameter (s:=s) (D := 2000000000 * rho H * M) (by positivity) ?_).trans (strip_width hone)
  intro i hi j hj
  exact separation hn₀ (hmn.trans (mul_le_mul_of_nonneg_left hnn (by positivity)))
    hρ (hs i hi) (hs j hj)

end MR.Strip
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrStripZero
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight)
open scoped Classical FourierTransform
namespace MR.Strip

variable {H M N Q R A K b : ℕ} {ε T : ℝ} {x : Shell} {B α : Weight} {F : Windows}
    {S : Finset ℕ} {w : Rows}

def sharpK (J M b : ℕ) (F : Windows) : Kernel := fun u v =>
  if r5IsGood u v then
    ∑ m ∈ r5MS M, F u.1 ((m:ℝ)/M) * (r5S J b m u * star (r5S J b m v))
  else 0

def zeroK (M b : ℕ) (F : Windows) : Kernel := fun u v =>
  if r5IsGood u v then
    if u.1 % b = v.1 % b then 𝓕 (F u.1 : ℝ → ℂ) 0 * M / (b:ℂ) else 0
  else 0

theorem win_le (H M N R : ℕ) (x : Shell) (α : Weight) (S : Finset ℕ) (w : Rows)
    (F : Windows) :
    winPart H M N R x α S w F ≤
      (∑ b ∈ S, ‖r5Pairs H N R b 1 1 α (w b) (sharpK x.J M b F)‖) +
       ∑ b ∈ S, ‖r5Pairs H N R b 1 1 α (w b) (zeroK M b F)‖ := by
  unfold winPart part
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h : winJJ x.J M b F =
      (fun u v => sharpK x.J M b F u v - zeroK M b F u v) := by
    funext u v
    by_cases hg : r5IsGood u v <;> simp only [winJJ,sharpK,zeroK,hg,ite_true,ite_false,sub_zero]
  dsimp only
  rw [h,← r5_pairs_sub]
  exact (Complex.re_le_norm _).trans (norm_sub_le _ _)

private theorem right_card (H R : ℕ) : ((r4Rs H R).card:ℝ) ≤ 2*R := by
  have h := card_le_card (r4_zero_r_sub H R)
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  exact_mod_cast h

private theorem count_coords (H N R b : ℕ) :
    ((r4ZeroCoords H N R b 1 1).card:ℝ) ≤ N * (2*(R:ℝ)) := by
  have hs : r4ZeroCoords H N R b 1 1 ⊆ Ioc N (2*N) ×ˢ r4Rs H R := filter_subset _ _
  refine (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul,short_card]
  exact mul_le_mul_of_nonneg_left (right_card H R) (by positivity)

private theorem count_near (hp : Params ε H M N Q R A K)
    (hb : Q ≤ b) (n : ℕ) :
    (((r4ZeroCoords H N R b 1 1).filter (fun v => v.1 ≡ n [MOD b])).card:ℝ) ≤
      (2*N/(Q:ℝ)) * (2*R) := by
  have hs : (r4ZeroCoords H N R b 1 1).filter (fun v => v.1 ≡ n [MOD b]) ⊆
      ((Ioc N (2*N)).filter (fun j => j ≡ n [MOD b])) ×ˢ r4Rs H R := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hv).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hn,he⟩,hr⟩
  refine (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul]
  have hq := hp.scale.qsmall
  exact mul_le_mul (near_card (s:=Ioc N (2*N)) (by exact subset_rfl) hp.fit.qp
    (by omega) hb n) (right_card H R) (by positivity) (by positivity)

private theorem coeff (ht : Small H T) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hb : b ∈ S) {u : ℕ × ℕ} (hu : u ∈ r4ZeroCoords H N R b 1 1) :
    ‖r4ZeroTerm (w b) (fun n => (α n:ℂ)) 1 u‖ ≤ Real.log H * T / R := by
  have hv := (mem_product.mp (mem_filter.mp hu).1).2
  obtain ⟨hr₀,hR,hr₂⟩ := r4_zero_r_range hv
  have hT := (hw.size b hb _ hv).trans
    (ht.tau _ hr₀ (hr₂.trans (hp.scale.cap.trans (Nat.le_self_pow (by decide) H))))
  have hL := Real.log_natCast_nonneg H
  have hRp : 0 < (R:ℝ) := by exact_mod_cast hp.fit.rp
  rw [r4ZeroTerm,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  exact div_le_div₀ (mul_nonneg hL (zero_le_one.trans ht.one))
    (mul_le_mul (hr.bound _) hT (norm_nonneg _) hL) hRp (Nat.cast_le.mpr hR)

private theorem kernel_bound (hF : Narrow H M N x F)
    (hq : 0 < Q) (hb : Q ≤ b) {u : ℕ × ℕ} (hu : u ∈ r4ZeroCoords H N R b 1 1)
    (v : ℕ × ℕ) : ‖zeroK M b F u v‖ ≤ 100 * rho H * M / Q := by
  have hn := (mem_product.mp (mem_filter.mp hu).1).1
  have hρ := rho_nonneg H
  unfold zeroK
  split_ifs
  · rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hF _ hn).1 (by positivity))
      (by exact_mod_cast hq) (Nat.cast_le.mpr hb)
  all_goals rw [norm_zero]; positivity

private theorem zero_row (ht : Small H T) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hb : b ∈ S) (hF : Narrow H M N x F) :
    ‖r5Pairs H N R b 1 1 α (w b) (zeroK M b F)‖ ≤
      (N * (2*(R:ℝ))) * (2*N/(Q:ℝ) * (2*R) *
        ((Real.log H * T / R)^2 * (100 * rho H * M / Q))) := by
  have hρ := rho_nonneg H
  have hbq := (mem_Ico.mp (hw.band b hb)).1
  have hL := Real.log_natCast_nonneg H
  have hT := zero_le_one.trans ht.one
  simp only [r5Pairs,Nat.mod_one,ite_true]
  refine (norm_sum_le _ _).trans (bounded (count_coords H N R b) (by positivity) ?_)
  intro u hu
  refine (norm_sum_le _ _).trans (supported (fun v => v.1 ≡ u.1 [MOD b])
    (count_near hp hbq u.1) (by positivity) ?_ ?_)
  · intro v _ hv
    have hne : ¬ u.1 % b = v.1 % b := fun h => hv (Eq.symm h)
    simp only [zeroK,hne,ite_false,ite_self,mul_zero,norm_zero]
  · intro v hv _
    rw [norm_mul,norm_mul,norm_star,sq]
    exact mul_le_mul (mul_le_mul (coeff ht hr hp hw hb hu)
      (coeff ht hr hp hw hb hv) (norm_nonneg _) (by positivity))
      (kernel_bound hF hp.fit.qp hbq hu v) (norm_nonneg _) (by positivity)

theorem zero_sum (ht : Small H T) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hF : Narrow H M N x F) :
    (∑ b ∈ S, ‖r5Pairs H N R b 1 1 α (w b) (zeroK M b F)‖) ≤
      800 * price H M N Q T := by
  have hρ := rho_nonneg H
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hp.fit.qp
  have hR : 0 < (R:ℝ) := by exact_mod_cast hp.fit.rp
  have hT := zero_le_one.trans ht.one
  have hL := Real.log_natCast_nonneg H
  refine (bounded (band_card hw) ?_ (fun _ hb => zero_row ht hr hp hw hb hF)).trans ?_
  · positivity
  unfold price
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht.one (by decide : 2 ≤ 5)) (by positivity))
      (by positivity)) (by positivity))
  field_simp
  ring

end MR.Strip
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrStrip
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight)
open scoped Classical
namespace MR
namespace Strip
open Sharp

variable {H M N Q R A K b m n : ℕ} {ε T : ℝ} {x : Shell} {B α : Weight} {F : Windows}
    {S : Finset ℕ} {w : Rows} {f : ℕ → ℕ → ℂ}

private def entry (H : ℕ) (x : Shell) (f : ℕ → ℕ → ℂ) (b m n v : ℕ) : ℝ :=
  if f n m ≠ 0 ∧ b ∣ shift x (m*n) ∧ b ∣ shift x (m*v) ∧ v ≡ n [MOD b] then
    U H x m n * U H x m v else 0

private theorem U_le (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hm : m ∈ r5MS M) (hn : n ∈ r5BadNs N α) :
    U H x m n ≤ Real.log H * T^2 := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (ht.tau _ (shift_pos hr m hn) (shift_le hx ht.large hr hm hn)) 2)
    (Real.log_natCast_nonneg H)

private theorem count_v (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hb : Q ≤ b)
    (hm : m ∈ r5MS M) (hn : n ∈ r5BadNs N α) :
    ∑ v ∈ r5BadNs N α, entry H x f b m n v ≤ 2*N/(Q:ℝ) * (Real.log H * T^2)^2 := by
  have hs : r5BadNs N α ⊆ Ioc N (2*N) := filter_subset _ _
  have hq := hp.scale.qsmall
  refine supported (fun v => v ≡ n [MOD b]) (near_card hs hp.fit.qp (by omega) hb n)
    (sq_nonneg _) ?_ ?_
  · intro v _ h
    simp only [entry,h,and_false,ite_false]
  · intro v hv _
    have hl := Real.log_natCast_nonneg H
    unfold entry
    split
    · rw [pow_two (Real.log H * T^2)]
      exact mul_le_mul (U_le ht hx hr hm hn) (U_le ht hx hr hm hv)
        (U_nonneg ..) (by positivity)
    · exact sq_nonneg _

private theorem count_b (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hm : m ∈ r5MS M) (hn : n ∈ r5BadNs N α) :
    ∑ b ∈ S, ∑ v ∈ r5BadNs N α, entry H x f b m n v ≤
      T * (2*N/(Q:ℝ) * (Real.log H * T^2)^2) := by
  have hs : S.filter (fun b => b ∣ shift x (m*n)) ⊆ (shift x (m*n)).divisors :=
    fun b hb => Nat.mem_divisors.mpr ⟨(mem_filter.mp hb).2,(shift_pos hr m hn).ne'⟩
  have hc := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans
    (ht.tau _ (shift_pos hr m hn) (shift_le hx ht.large hr hm hn))
  refine supported _ hc (by positivity) ?_ ?_
  · intro b _ h
    exact sum_eq_zero fun _ _ => by simp only [entry,h,false_and,and_false,ite_false]
  · intro b hb _
    exact count_v ht hx hr hp (mem_Ico.mp (hw.band b hb)).1 hm hn

private theorem count_m (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hf : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, f n m ≠ 0 →
      |(m:ℝ)*n - x.a| ≤ 100 * rho H * H) (hn : n ∈ r5BadNs N α) :
    ∑ m ∈ r5MS M, ∑ b ∈ S, ∑ v ∈ r5BadNs N α, entry H x f b m n v ≤
      3000000000 * rho H * M * (T * (2*N/(Q:ℝ) * (Real.log H * T^2)^2)) := by
  have hn' := (mem_filter.mp hn).1
  have hT := zero_le_one.trans ht.one
  have hc := thin_card hx hr hn' ((r5MS M).filter fun m => f n m ≠ 0)
    (fun m hm => hf n hn' m (mem_filter.mp hm).1 (mem_filter.mp hm).2)
  refine supported _ hc (by positivity) ?_ ?_
  · intro m _ h
    have hz := not_not.mp h
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
      simp only [entry,hz,ne_eq,not_true_eq_false,false_and,ite_false]
  · intro m hm _
    exact count_b ht hx hr hp hw hm hn

private theorem reorder (S I J : Finset ℕ) (g : ℕ → ℕ → ℕ → ℝ) :
    (∑ b ∈ S, ∑ m ∈ I, ∑ n ∈ J, g b m n) =
    ∑ n ∈ J, ∑ m ∈ I, ∑ b ∈ S, g b m n := by
  rw [sum_comm]
  simp_rw [sum_comm (s:=S) (t:=J)]
  exact sum_comm

private theorem sharp_sum (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hF : Narrow H M N x F) :
    (∑ b ∈ S, ‖r5Pairs H N R b 1 1 α (w b) (sharpK x.J M b F)‖) ≤
      6000000000 * price H M N Q T := by
  let f (n m : ℕ) := F n ((m:ℝ)/M)
  let I := r5BadNs N α
  let g (b m n : ℕ) := ∑ v ∈ I, entry H x f b m n v
  have h₁ (b : ℕ) (hb : b ∈ S) :
      ‖r5Pairs H N R b 1 1 α (w b) (sharpK x.J M b F)‖ ≤
      ∑ m ∈ r5MS M, ∑ n ∈ I, g b m n := by
    exact fiber hx hr hp hw hb f (fun n hn m hm => ((hF n hn).2 m hm).1) r5IsGood
  have h₂ (n : ℕ) (hn : n ∈ I) :=
    count_m ht hx hr hp hw (f:=f) (fun i hi m hm => ((hF i hi).2 m hm).2) hn
  have hc : (I.card:ℝ) ≤ N :=
    (Nat.cast_le.mpr (card_le_card (show I ⊆ Ioc N (2*N) from filter_subset _ _))).trans_eq
      (short_card N)
  have hρ := rho_nonneg H
  have hT := zero_le_one.trans ht.one
  refine (sum_le_sum h₁).trans ?_
  rw [reorder S (r5MS M) I g]
  refine (bounded hc ?_ h₂).trans_eq ?_
  · positivity
  unfold price
  ring

end Strip

theorem stripBound (ε : ℝ) : StripBound ε := by
  intro p
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [hdy.eventually (Strip.small_eventually p)]
    with k h H x hx M N B α hr Q R A K hp S w hw F hF
  obtain ⟨T,ht,hpay⟩ := h
  refine (Strip.win_le H M N R x α S w F).trans ?_
  refine (add_le_add (Strip.sharp_sum ht hx hr hp hw hF)
    (Strip.zero_sum ht hr hp hw hF)).trans ?_
  rw [← add_mul,show (6000000000:ℝ) + 800 = 6000000800 by norm_num]
  exact hpay M N Q hp.fit.qp

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrWindows
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical FourierTransform SchwartzMap
namespace MR

private theorem winJJ_add (J M b : ℕ) (F G : Windows) :
    winJJ J M b (F+G) = fun x y => winJJ J M b F x y + winJJ J M b G x y := by
  funext x y
  simp only [winJJ,Pi.add_apply,add_apply,add_mul,sum_add_distrib]
  by_cases h : r5IsGood x y
  · simp only [ite_eq_left h]
    split
    · rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
        ← SchwartzMap.fourier_coe, FourierTransform.fourier_add, add_apply]
      ring
    · ring
  · simp only [ite_eq_right h,add_zero]

private theorem winPart_add (H M N R : ℕ) (x : Shell) (α : ℕ → ℝ) (S : Finset ℕ)
    (w : Rows) (F G : Windows) :
    winPart H M N R x α S w (F+G) =
      winPart H M N R x α S w F + winPart H M N R x α S w G := by
  simp only [winPart,part,winJJ_add,r5_pairs_add,Complex.add_re,sum_add_distrib]

private theorem winPart_decomp (H M N R : ℕ) (x : Shell) (α : ℕ → ℝ) (S : Finset ℕ)
    (w : Rows) (F : Windows) (s : Finset ℕ) (G : ℕ → Windows)
    (h : ∀ n ∈ Ioc N (2*N), BB.Move.G = F n + ∑ i ∈ s, G i n) :
    part H N R α S w (BB.Move.goodJJ x.J M) =
      winPart H M N R x α S w F + ∑ i ∈ s, winPart H M N R x α S w (G i) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.sum_empty, add_zero] at h ⊢
    refine sum_congr rfl fun b _ => congrArg Complex.re ?_
    refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
    have hi' := (mem_product.mp (mem_filter.mp hi).1).1
    simp only [winJJ, ← h i.1 hi',BB.Move.goodJJ,BB.Move.jj,BB.Move.fourier_zero,
      BB.Move.G_apply, BB.Move.weight]
  | @insert i s hi ih =>
    have h' := ih (F+G i) (by
      intro n hn
      rw [h n hn, sum_insert hi, Pi.add_apply, add_assoc])
    rw [h',winPart_add,sum_insert hi,add_assoc]

private theorem cover_pay {H M N Q p : ℕ} {s : Finset ℕ}
    (hL : 2 ≤ Real.log H) (hc : (s.card:ℝ) ≤ (Real.log H)^2) :
    r4V0 H M N Q 1 (p+3) + ∑ _i ∈ s, r4V0 H M N Q 1 (p+3) ≤
      r4V0 H M N Q 1 p := by
  have hl : 0 < Real.log H := by linarith
  have hl' : (1:ℝ) + s.card ≤ (Real.log H)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log H))]
  rw [sum_const,nsmul_eq_mul,← one_add_mul]
  refine (mul_le_mul_of_nonneg_right hl' (by unfold r4V0; positivity)).trans_eq ?_
  unfold r4V0
  rw [pow_add, ← mul_assoc ((Q:ℝ)*_), ← div_div_eq_mul_div]
  field_simp

theorem good_of_windows {ε : ℝ} {P : Admits} (hc : Cover ε P) (hn : StripBound ε)
    (hf : FarBound ε P) : GoodBound ε := by
  intro p
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hc, hn (p+3), hf (p+3), hlog.eventually_ge_atTop 2] with k h₁ h₂ h₃ hl
  dsimp only
  intro x hx M N B α hr Q R A K hq S w hw hs
  obtain ⟨F,s,G,hF,hcard,hG,he⟩ := h₁ x hx M N hq.fit.mp hq.fit.np hq.fit.mu hr.ml
  rw [winPart_decomp _ _ _ _ _ _ _ _ F s G he]
  refine (add_le_add (h₂ x hx M N B α hr Q R A K hq S w hw F hF)
    (sum_le_sum fun i hi => h₃ x hx M N B α hr Q R A K hq S w hw hs (G i) (hG i hi))).trans ?_
  exact cover_pay hl hcard

end MR
end
end
