import Conjectures.Goldbach.LinnikThreeUnconditional.Residue01
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileArray
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixBound
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MoveMixed
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MZeroZeroPair
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSeparateIntegral
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentGood

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixBound
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
namespace MR.First
open Filter Finset BB.First
open private BB.First.mix_absorb from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixBound

private theorem mixed_finite :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K d d' M₀ Y₀ : ℕ} {B v U₀ : ℝ} {t : ℤ},
    MixedRange H L F C K d M₀ Y₀ B U₀ → d' ≤ 2*K → Odd d' → L.Coprime d' →
    |t| = 1 → ‖mixCut L F C K t v B d d' M₀ Y₀‖ ≤
      mixE H ^ 206 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,weighted_piece (MR.Profile.array_input _ (by norm_num))] with H he hpiece
  intro L F C K d d' M₀ Y₀ B v U₀ t h hku ho hc ht
  let S := d'.divisors.filter (fun s => d.Coprime s)
  have hs : (S.card:ℝ) ≤ mixE H :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (he.divisors h.kh₂ hku)
  let Z := mixE H ^ 204 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B
  have hz : 0 ≤ Z := by have := h.bp; unfold Z; positivity
  refine (mix_mobius L F C K t v B d d' M₀ Y₀ h.cp ho.pos).trans ?_
  refine le_trans (b:=∑ _ ∈ S, 4*Z) (sum_le_sum ?_) ?_
  · intro s hs
    obtain ⟨hd,hdc⟩ := mem_filter.mp hs
    have hv := (Nat.mem_divisors.mp hd).1
    have hsl := (Nat.le_of_dvd ho.pos hv).trans hku
    have hcs := hc.of_dvd_right hv
    have hos : Odd s := by
      obtain ⟨u,hu⟩ := hv
      rw [hu] at ho
      exact (Nat.odd_mul.mp ho).1
    exact mix_signs _ _ _ _ _ _ _ _ _ _ _ fun _ _ hτ hσ =>
      hpiece h hsl hos hcs hdc ht hτ hσ
  · rw [sum_const,nsmul_eq_mul]
    have h4 : 4 ≤ mixE H := le_trans (by norm_num) he.large
    exact (mul_le_mul hs (mul_le_mul_of_nonneg_right h4 hz) (by positivity)
      he.pos.le).trans_eq (by unfold Z; ring)

theorem mix_bound :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B U₀ : ℝ} {d d' : ℕ},
      Scales H L F C K B U₀ → (H:ℝ)^(-(1/10000000:ℝ)) ≤ B → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      ‖mixOpen L F C K t v B d d' M₀‖ ≤
        (1+|v|)^(40000000002:ℕ) * (H:ℝ)^(1/4+3/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,mixed_finite,mix_cut] with H he hf hcut
  intro L F C K t v B U₀ d d' h hb ht hd hd'
  let M₀ := ⌈mixE H * K⌉₊
  let Y₀ := ⌈mixE H * B⌉₊
  have hr := mixed_range he h hb hd
  have h₁ := hcut (L:=L) (d':=d') (v:=v) (t:=t) h.fh₂ h.cp h.ch₂ h.kp h.kh₂
    h.bp h.bh₂ hd.1 hd.2.1
  have h₂ := hf (v:=v) hr hd'.2.1 hd'.2.2.1 hd'.2.2.2.1 ht
  have hX : 1 ≤ (1+|v|)^(40000000002 : ℕ) :=
    one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  exact (norm_le_norm_sub_add (mixOpen L F C K t v B d d' M₀)
    (mixCut L F C K t v B d d' M₀ Y₀)).trans
    ((add_le_add h₁ h₂).trans (BB.First.mix_absorb he h.kp h.fp h.bp hr.Bo hX))

end MR.First
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixed
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open JointTenth.Variance (Physical Scale Mixed jt_bad_scale)
open BB.Move (weight mass mass_nonneg)
open scoped Classical
noncomputable section
namespace MR

variable {H M N Q R b J : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}

private theorem oneClass {d n : ℕ} (hm : 0 < M) (hd : 0 < d) (hn : n.Coprime d) (J : ℕ) :
    ‖(∑ m ∈ r5MS M, if m*n % d = J % d then (weight M m:ℂ) else 0) -
      (M:ℂ)*(mass:ℂ)/d‖ ≤ 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  let a := ((J:ZMod d) * (n:ZMod d)⁻¹).val
  have hu := (ZMod.isUnit_iff_coprime n d).mpr hn
  have ha : (a:ZMod d)*n = J := by
    rw [show (a:ZMod d) = _ from ZMod.natCast_zmod_val _, mul_assoc,
      ZMod.inv_mul_of_unit _ hu, mul_one]
  have he (m : ℕ) : m*n % d = J % d ↔ m % d = a % d := by
    rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul,
      ← ha, hu.mul_left_inj]
  have hz : ‖(((∑ m ∈ r5MS M, if m % d = a % d then weight M m else 0) -
      (M:ℝ)*mass/d : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact BB.Move.ap_count hm hd a
  simpa only [he,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_natCast,apply_ite Complex.ofReal,Complex.ofReal_zero] using hz

private theorem mixedSingle {r n : ℕ} (hm : 0 < M) (hb : 0 < b) (hr : 0 < r)
    (hn : n.Coprime (b*r)) (hc : J.Coprime b) :
    ‖BB.Move.mixedTerm J M b (n,r)‖ ≤ (r:ℝ)*(b.totient:ℝ)⁻¹ := by
  have he := oneClass hm (Nat.mul_pos hb hr) hn J
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht : (mass:ℂ)*M/(b:ℂ)*(b.totient:ℂ)⁻¹ =
      (r:ℂ)*(b.totient:ℂ)⁻¹*((M:ℂ)*(mass:ℂ)/(↑(b*r:ℕ):ℂ)) := by
    rw [Nat.cast_mul]
    field_simp
  rw [BB.Move.mixed_single hc,ht,← mul_sub,norm_mul,norm_mul,Complex.norm_natCast,
    norm_inv,Complex.norm_natCast,norm_sub_rev]
  exact mul_le_of_le_one_right (by positivity) he

private def SmallKernel (F : Term) : Prop :=
  ∀ {H N R M Q b J : ℕ}, 0 < M → 0 < Q → 0 < R → Q ≤ b → J.Coprime b →
  ∀ z ∈ r4ZeroCoords H N R b 1 1, ∀ y ∈ r4ZeroCoords H N R b 1 1,
    ‖F J M b z y‖ ≤ (b.divisors.card:ℝ)^2 * (2*(R:ℝ)/Q)

private theorem majorant (R : ℕ) (hQ : 0 < Q) (h : Q ≤ b) :
    (b.divisors.card:ℝ) * (2*R) * (b.totient:ℝ)⁻¹ ≤
      (b.divisors.card:ℝ)^2 * (2*(R:ℝ)/Q) := by
  have ht := (reciprocal_totient_le_divisor_card_div (hQ.trans_le h)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hQ : (0:ℝ) < Q)
      (by exact_mod_cast h))
  exact (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ (b.divisors.card:ℝ) * (2*R))).trans_eq (by ring)

private theorem ppSmall : SmallKernel ppK := by
  intro H N R M Q b J hm hQ hR h _ _ _ _ _
  have hb := hQ.trans_le h
  have ht : (1:ℝ) ≤ b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  have hr : (1:ℝ) ≤ 2*R := by exact_mod_cast (show 1 ≤ 2*R by omega)
  refine (BB.Move.pp_err hm hb).trans (le_trans ?_ (majorant R hQ h))
  rw [div_eq_mul_inv]
  exact mul_le_mul (le_mul_of_one_le_right (by positivity) hr)
    (inv_anti₀ (by positivity) (le_self_pow₀ ht (by decide))) (by positivity) (by positivity)

private theorem mixSmall : SmallKernel mixK := by
  intro H N R M Q b J hm hQ _ h hc z hz _ _
  have hb := hQ.trans_le h
  have hd : (1:ℝ) ≤ b.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hb.ne'⟩
  obtain ⟨hz,_,_,hn⟩ := mem_filter.mp hz
  obtain ⟨hr,hr'⟩ := mem_Ioc.mp (r4_zero_r_sub H R (mem_product.mp hz).2)
  rw [mul_one] at hn
  refine (mixedSingle hm hb hr hn hc).trans (le_trans ?_ (majorant R hQ h))
  exact mul_le_mul_of_nonneg_right ((by exact_mod_cast hr' : (z.2:ℝ) ≤ 2*R).trans
    (le_mul_of_one_le_left (by positivity) hd)) (by positivity)

private theorem rowBound {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ Real.log H) (N : ℕ) :
    (∑ u ∈ range 1, r5RowMass N α 1 u ^ 2) ≤ ((N:ℝ)*Real.log H)^2 := by
  rw [sum_range_one]
  refine pow_le_pow_left₀ (r5_row_mass_nonneg _ _ _ _) ?_ 2
  simp only [r5RowMass,Nat.mod_one,ite_true]
  refine (sum_le_sum (s := Ioc N (2*N)) (fun n _ => ha n)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*N-N=N by omega]

private theorem smallBound (ε : ℝ) {F : Term} (hf : SmallKernel F) : PartBound ε F := by
  intro p
  let t := r4EnergyPow 1 + (2+2*r4ZeroLoss 1) + 2
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (t+p) (C := 1)
      (η := 2*r6η) one_pos (mul_pos zero_lt_two r6_ηpos))]
    with k hl hpay H x hx M N B α hp Q R A K hs S w hw
  change 2 ≤ Real.log H at hl
  change 1 * (Real.log H)^(t+p) ≤ (H:ℝ)^(2*r6η) at hpay
  rw [one_mul] at hpay
  have hH : 0 < H := by have := hx.big; omega
  have hL : 0 < Real.log H := zero_lt_two.trans_le hl
  have hq := hs.scale.qpos
  have hR := hs.scale.rpos
  have hQ : 2*Q ≤ H := by have := (hs.scale.ranges hp.phys).2; omega
  have hsub : S ⊆ Ioc 0 (2*Q) := by
    intro b hb
    obtain ⟨h,h'⟩ := mem_Ico.mp (hw.band b hb)
    exact mem_Ioc.mpr ⟨hq.trans_le h,h'.le⟩
  have hτ := r4_L2 (j := 1) hq hQ hsub hl (fun b => (b.divisors.card:ℝ))
    (fun _ _ => by rw [pow_one]; exact le_mul_of_one_le_left (by positivity) (by linarith))
    (fun _ _ => by positivity)
  let L := Real.log H
  have hL' : 0 < L := hL
  have hb (b : ℕ) (h : b ∈ S) :
      |(r5Pairs H N R b 1 1 α (w b) (F x.J M b)).re| ≤
        (b.divisors.card:ℝ)^2 * (2*(R:ℝ)/Q) * L^(2+2*r4ZeroLoss 1) * ((N:ℝ)*L)^2 := by
    have hℓ : (∑ r ∈ r4Rs H R, ‖w b 1 r / (r:ℂ)‖)^2 ≤ L^(2+2*r4ZeroLoss 1) := by
      simpa using r5_lambda_l1_sq (hw.lambda h) hR hs.scale.cap (center_one hH) hl
    refine (Complex.abs_re_le_norm _).trans ((r5_pairs_le one_pos H N R b 1 α (w b)
      (F x.J M b) (by positivity) (hf hs.fit.mp hq hR (mem_Ico.mp (hw.band b h)).1
        (hw.unit b h))).trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hℓ (by positivity))
      (rowBound hp.bound N) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  rw [← sum_mul,← sum_mul,← sum_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hτ (by positivity)) (by positivity)) (by positivity)).trans ?_
  have hmix := hs.mixed
  unfold Mixed at hmix
  push_cast at hmix
  rw [mul_one] at hmix
  rw [r4V0,Nat.cast_one,mul_one,le_div_iff₀ (by positivity)]
  change ((Q:ℝ)*L^r4EnergyPow 1 * (2*R/Q) * L^(2+2*r4ZeroLoss 1) * (N*L)^2) *
    (Q*L^p) ≤ (M:ℝ)*N^2
  calc
    _ = (L^(t+p) * (2*Q*R)) * (N:ℝ)^2 := by
      unfold t
      rw [pow_add,pow_add,pow_add]
      field_simp
      ring
    _ ≤ (M:ℝ)*N^2 := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hmix) (sq_nonneg _)
      exact mul_le_mul hpay (by gcongr; norm_num) (by positivity) (by positivity)

theorem ppBound (ε : ℝ) : PartBound ε ppK := smallBound ε ppSmall

theorem mixedBound (ε : ℝ) : PartBound ε mixK := smallBound ε mixSmall

variable {a : ℕ} {B α : ℕ → ℝ}

private theorem badFiber {q d e D : ℕ} (h : R5BadScale H N Q D R a)
    (hp : Physical H 2 M N B α) (hle : r5Y H N Q D ≤ q*d*e)
    (x : ℕ × ℕ) (hx : x ∈ r5BadCoords H N R q d e α) :
    (((r5BadCoords H N R q d e α).filter (r5BadZRel (q*d) e x)).card:ℝ) ≤
      8*R*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹ := by
  let W := r5BadNear N (q*d) e x.1
  let U := W.filter fun n => ¬n.Coprime x.1
  let V := (r4Rs H R).filter fun r => ¬x.2.Coprime r
  have hsub : (r5BadCoords H N R q d e α).filter (r5BadZRel (q*d) e x) ⊆
      (U ×ˢ r4Rs H R) ∪ (W ×ˢ V) := by
    intro y hy
    obtain ⟨hy,hm,hb⟩ := mem_filter.mp hy
    obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1
    have hw : y.1 ∈ W := mem_filter.mpr ⟨hn,hm⟩
    by_cases hnc : y.1.Coprime x.1
    · exact mem_union_right _ (mem_product.mpr ⟨hw,mem_filter.mpr ⟨hr,fun hy =>
        hb ⟨hnc.symm,hy⟩⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hw,hnc⟩,hr⟩)
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hx,he₁,_,hc⟩ := mem_filter.mp hx
  have hc' : x.1.Coprime (q*d*e) :=
    Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp hc).1,he₁⟩
  have hr : ((r4Rs H R).card:ℝ) ≤ 2*R := by
    have hh := card_le_card (r4_zero_r_sub H R)
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact_mod_cast hh
  have h₀ := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product,card_product] at h₀
  refine (Nat.cast_le (α := ℝ) |>.mpr h₀).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  have hL := Real.log_natCast_nonneg H
  refine (add_le_add (mul_le_mul (h.jt_bad_n hp hle ha hc') hr (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul (h.near hle x.1) (h.bad_r (mem_product.mp hx).2)
      (Nat.cast_nonneg _) (by positivity))).trans_eq ?_
  ring

private theorem badMass (h : R5BadScale H N Q 1 R a) (hp : Physical H 2 M N B α)
    (hy : r5Y H N Q 1 = Q) (hb : Q ≤ b) (J : ℕ) (ell : Right) :
    ‖r5Pairs H N R b 1 1 α ell (badZK J M b)‖ ≤
      (mass*M/Q) * ((8*R*N/(Q:ℝ)*((Real.log H)^a)⁻¹) *
        ∑ x ∈ r5BadCoords H N R b 1 1 α, ‖r4ZeroTerm ell (fun n => (α n:ℂ)) 1 x‖^2) := by
  let T := r5BadCoords H N R b 1 1 α
  let w := fun x => ‖r4ZeroTerm ell (fun n => (α n:ℂ)) 1 x‖
  let C := mass*M/(Q:ℝ)
  let K := 8*R*N/(Q:ℝ)*((Real.log H)^a)⁻¹
  have hI := mass_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  have hnorm : ‖(mass:ℂ)*M/(b:ℂ)‖ ≤ C := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hI,
      Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h.hQ) (by exact_mod_cast hb)
  have hle : r5Y H N Q 1 ≤ b*1*1 := by rw [hy,mul_one,mul_one]; exact hb
  have hf := badFiber h hp hle
  rw [hy] at hf
  have hsym := r5_symmetric_mass T (r5BadZRel (b*1) 1) (r5_bad_z_symm _ _) w (fun _ => K) hf
  rw [← mul_sum] at hsym
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsym hC)
  rw [r5_bad_coords,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [sum_filter,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  have heq : y.1 ≡ x.1 [MOD b] ↔ x.1 % b = y.1 % b := Nat.ModEq.comm
  by_cases hg : r5IsGood x y
  · simp [r5BadZRel,badZK,hg]
  by_cases hm : x.1 % b = y.1 % b
  case neg => simp [r5BadZRel,badZK,heq,hm,hg]
  simp only [r5BadZRel,badZK,heq,hm,hg,Nat.mod_one,mul_one,not_false_eq_true,and_true,
    ite_true,ite_false,norm_mul,norm_star]
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (mul_comm _ _)

private theorem badPoint (h : R5BadScale H N Q 1 R a) (hp : Physical H 2 M N B α)
    (hs : Scale H N Q 1 R) (hb : Q ≤ b) (J : ℕ) {ell : Right} (hℓ : R4Lambda 1 1 R H ell) :
    |(r5Pairs H N R b 1 1 α ell (badZK J M b)).re| ≤
      16*mass*((M:ℝ)*N^2/(Q*Q)) * (Real.log H)^r5BadZPow 1 * ((Real.log H)^a)⁻¹ := by
  have hy : r5Y H N Q 1 = Q := by simp [r5Y,r4ZeroE,hs.smallE]
  have hI := mass_nonneg
  have hL := Real.log_natCast_nonneg H
  have hR := h.hR
  have hH : 0 < H := by have := h.hH; omega
  have hE := h.jt_z_energy hp hℓ (center_one hH) b 1
  simp only [Nat.divisors_one,card_singleton,Nat.cast_one,one_pow,mul_one] at hE
  refine (Complex.abs_re_le_norm _).trans ((badMass h hp hy hb J ell).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity))
      (by positivity)).trans_eq ?_))
  rw [r5BadZPow,pow_add (Real.log H) 527]
  field_simp
  ring

theorem badZeroBound (ε : ℝ) : PartBound ε badZK := by
  intro p
  let t := r5BadZPow 1
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (jt_bad_scale (t+(p+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop
      (16*mass)] with k hu hl H x _ M N B α hp Q R A K hs S w hw
  have h := hu 2 M N Q 1 R B α hp.phys hs.scale
  have hQ := h.hQ
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  have hI := mass_nonneg
  have hcard : (S.card:ℝ) ≤ Q := by
    have hsub : S ⊆ Ico Q (2*Q) := fun {_} hb => hw.band _ hb
    exact_mod_cast (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b hb =>
    badPoint h hp.phys hs.scale (mem_Ico.mp (hw.band b hb)).1 x.J (hw.lambda hb)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
    (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q 1 p hl hL))
  rw [r4V0,Nat.cast_one,mul_one,pow_add (Real.log H) t (p+1)]
  unfold t
  field_simp
  ring

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixedTiny
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Filter Finset BB BB.First BB.Second
open scoped FourierTransform SchwartzMap
noncomputable section
namespace MR.First

theorem hConst_decay (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {K d : ℕ}, 0 < K → K ≤ d → ∀ v : ℝ,
      ‖hConst K v d‖ * (1+|v|)^k ≤ D := by
  obtain ⟨D,hD,hψ⟩ := schwartz_decay Separate.ψ k
  refine ⟨D,hD,?_⟩
  intro K d hK hd v
  have hw : 1 ≤ (d:ℝ)/K := (one_le_div (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast hd)
  have hv : |v| ≤ |0-v*((d:ℝ)/K)| := by
    rw [zero_sub, abs_neg, abs_mul, abs_of_pos (zero_lt_one.trans_le hw)]
    exact le_mul_of_one_le_right (abs_nonneg _) hw
  rw [hConst, Separate.test_fourier]
  exact le_trans (by gcongr) (hψ (0-v*((d:ℝ)/K)))

private theorem small_modes (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c : ℕ} [NeZero c] {B : ℝ}, 0 < B →
      ∀ (x : (ZMod c)ˣ) (n : ℤ) (d : ℕ) (v w : ℝ), 1 ≤ w → w ≤ 2 →
        ‖hSum (Separate.test (v*w)) B n c x d‖ ≤ A*(1+|v|)^k*B^k := by
  let W := fun m : ℤ => (|(m:ℝ)|^2)⁻¹
  have hw (m : ℤ) : 0 ≤ W m := by unfold W; positivity
  have hw' : Summable W := summable_inv_sq
  have hwp : 0 ≤ ∑' m, W m := tsum_nonneg hw
  obtain ⟨A,hA,hdec⟩ := test_decay k
  refine ⟨(1+∑' m, W m)*A, by positivity, ?_⟩
  intro c _ B hB x n d v w hw₁ hw₂
  let f := fun m : ℤ => if m = 0 then (0 : ℂ) else
    𝓕 (Separate.test (v*w) : ℝ → ℂ) ((m:ℝ)/B) * Second.phase c (n*m) ((x.val.val:ℤ)*d)
  let D := A*(1+|v|)^k*B^k
  have hD : 0 ≤ D := by unfold D; positivity
  have hf (m : ℤ) : ‖f m‖ ≤ W m * D := by
    by_cases hm : m = 0
    · rw [show f m = 0 by simp [f,hm], norm_zero]
      exact mul_nonneg (hw m) hD
    have h1 : 1 ≤ |(m:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |m| by have := abs_pos.mpr hm; omega)
    have h2 : |(m:ℝ)|^2 ≤ (1+|(m:ℝ)/B|)^k*B^k := by
      refine (pow_le_pow_right₀ h1 hk).trans ?_
      rw [← mul_pow, abs_div, abs_of_pos hB, add_mul, div_mul_cancel₀ _ hB.ne']
      exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (by positivity)) _
    have he : ‖f m‖ = ‖𝓕 (Separate.test (v*w) : ℝ → ℂ) ((m:ℝ)/B)‖ := by
      simp [f, hm, Second.phase_eq, ZMod.stdAddChar_apply]
    rw [he, show W m = (|(m:ℝ)|^2)⁻¹ from rfl,
      le_inv_mul_iff₀ (by have := zero_lt_one.trans_le h1; positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdec v w hw₁ hw₂ ((m:ℝ)/B)) (by positivity)
  have hs := (hw'.mul_right D).of_nonneg_of_le (fun _ => norm_nonneg _) hf
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hf (hw'.mul_right D)).trans ?_)
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD).trans_eq
    (by unfold D; ring)

private theorem inner_small (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ {K c d : ℕ} {v B : ℝ}, 0 < K → 0 < B → K ≤ d → d ≤ 2*K →
      ∀ (L : ℕ) (t : ℤ) (f : ℕ) (m : ℤ), ‖mixInner L K t v B f c d m‖ ≤
        (c : ℝ) * (A*(1+|v|)^k*B^k) := by
  obtain ⟨A,hA,h⟩ := small_modes k hk
  refine ⟨A,hA,?_⟩
  intro K c d v B hK hB hd hd' L t f m
  by_cases hc : c = 0
  · simp [mixInner,hc]
  let : NeZero c := ⟨hc⟩
  have hw₁ : 1 ≤ (d:ℝ)/K := (one_le_div (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast hd)
  have hw₂ : (d:ℝ)/K ≤ 2 := (div_le_iff₀ (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast hd')
  simp only [mixInner, dite_eq_left hc]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => A*(1+|v|)^k*B^k) ?_).trans ?_)
  · intro x _
    rw [norm_mul, AddChar.norm_apply, one_mul]
    exact h hB x _ d v _ hw₁ hw₂
  rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le c) (by positivity)

private theorem nz_card (M : ℕ) : (nz M).card = 2*M := by
  rw [nz, card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]
  omega

private theorem open_small (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' M₀ : ℕ},
      0 < K → 0 < B → K ≤ d → d ≤ 2*K →
      ‖mixOpen L F C K t v B d d' M₀‖ ≤
        A*(1+|v|)^k*((F:ℝ)*C*M₀*B^k) := by
  obtain ⟨Ai,hAi,hi⟩ := inner_small k hk
  obtain ⟨Cg,hCg,hg⟩ := Wc_norm_bound
  refine ⟨16*Cg*Ai, by positivity, ?_⟩
  intro L F C K t v B d d' M₀ hK hB hd hd'
  let E := Ai*(1+|v|)^k*B^k
  have hE : 0 ≤ E := by unfold E; positivity
  unfold mixOpen
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
      (8*(C:ℝ))*((2*(M₀:ℝ))*(Cg*E))) ?_).trans ?_)
  · intro f _
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
        (2*(M₀:ℝ))*(Cg*E)) ?_).trans ?_)
    · intro c hc
      have hc0 : c ≠ 0 := by
        have := (mem_Icc.mp hc).1
        omega
      split_ifs
      · refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => Cg*E) ?_).trans ?_)
        · intro m _
          rw [norm_mul]
          refine (mul_le_mul (hg C K c m) (hi hK hB hd hd' L t f m)
            (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hc0)]
        · rw [sum_const, nsmul_eq_mul, nz_card, Nat.cast_mul, Nat.cast_ofNat]
      · rw [norm_zero]
        positivity
    · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_of_eq (by unfold E; ring)

private theorem tiny_of_exp (k : ℕ) (hk : 2 ≤ k) (he : (1/10000000:ℝ)*k = (6:ℝ)) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → B ≤ (H:ℝ)^(-(1/10000000:ℝ)) →
      K ≤ d → d ≤ 2*K → K ≤ d' → ∀ v : ℝ,
      ‖hConst K v d'‖ * ‖mixOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤ B := by
  obtain ⟨A,hA,hopen⟩ := open_small k hk
  obtain ⟨D,hD,hconst⟩ := hConst_decay k
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (D*A)] with H hH
  intro L F C K B U₀ t d d' s hB hd hd₁ hd' v
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast s.pos
  have hH₀ : (0:ℝ) < H := zero_lt_one.trans_le hH₁
  have hb := s.bp
  have hF : (F:ℝ) ≤ H := by exact_mod_cast s.fh
  have hC : (C:ℝ) ≤ H := by exact_mod_cast s.ch
  have hK : (K:ℝ) ≤ H := by exact_mod_cast s.kh
  let M := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
  have hM : (M:ℝ) ≤ (H:ℝ)^2 := by
    have hr : (H:ℝ)^(1/10^9:ℝ) ≤ H := Real.rpow_le_self_of_one_le hH₁ (by norm_num)
    have hm : M ≤ H^2 := Nat.ceil_le.mpr (by push_cast; rw [sq]; gcongr)
    exact_mod_cast hm
  have hpow : B^k ≤ ((H:ℝ)^6)⁻¹ := by
    refine (pow_le_pow_left₀ hb.le hB k).trans_eq ?_
    rw [← Real.rpow_mul_natCast hH₀.le, neg_mul, he, Real.rpow_neg hH₀.le,
      ← Real.rpow_natCast]
    norm_num
  have hmix := hopen (L:=L) (F:=F) (C:=C) (d':=d') (v:=v) (t:=t) (M₀:=M)
    s.kp s.bp hd hd₁
  refine (mul_le_mul_of_nonneg_left hmix (norm_nonneg _)).trans ?_
  calc
    _ = (‖hConst K v d'‖ * (1+|v|)^k) * A * ((F:ℝ)*C*M*B^k) := by ring
    _ ≤ D*A*((F:ℝ)*C*M*B^k) := by gcongr; exact hconst s.kp hd' v
    _ ≤ (H:ℝ) * ((H:ℝ)*H*(H:ℝ)^2*((H:ℝ)^6)⁻¹) := by gcongr
    _ = 1/(H:ℝ) := by field_simp
    _ ≤ B := (div_le_iff₀ hH₀).mpr (by rw [mul_comm]; exact s.xb)

theorem mixed_tiny :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → B ≤ (H:ℝ)^(-(1/10000000:ℝ)) →
      K ≤ d → d ≤ 2*K → K ≤ d' → ∀ v : ℝ,
      ‖hConst K v d'‖ * ‖mixOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤ B :=
  tiny_of_exp 60000000 (by decide) (by norm_num)

end MR.First
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixedFinal
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
namespace MR.First
open Filter Finset BB.First

theorem mixed_bound :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, ‖hConst K v d'‖ * ‖mixOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤
        (H:ℝ)^(1/4+4/100000:ℝ) * Real.sqrt K * F * B := by
  obtain ⟨D,hD,hdec⟩ := hConst_decay 40000000002
  have htend := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [mixed_tiny, MR.First.mix_bound, htend.eventually_ge_atTop D] with H hsmall hlarge hDH
  intro L F C K B U₀ t d d' s ht hd hd' v
  have hH : (1:ℝ) ≤ H := by exact_mod_cast s.pos
  have hH₀ := zero_lt_one.trans_le hH
  have hB := s.bp
  rcases le_total B ((H:ℝ)^(-(1/10000000:ℝ))) with hb|hb
  · refine (hsmall (t:=t) s hb hd.1 hd.2.1 hd'.1 v).trans (le_mul_of_one_le_left hB.le ?_)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hH (by norm_num))
        (Real.one_le_sqrt.mpr (by exact_mod_cast s.kp))) (by exact_mod_cast s.fp)
  have h₁ := hlarge (v:=v) s hb ht hd hd'
  have h₂ : ‖hConst K v d'‖ * (1+|v|)^(40000000002:ℕ) ≤ (H:ℝ)^(1/100000:ℝ) :=
    (hdec s.kp hd'.1 v).trans hDH
  refine (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have hsum : (H:ℝ)^(1/100000:ℝ) * (H:ℝ)^(1/4+3/100000:ℝ) =
      (H:ℝ)^(1/4+4/100000:ℝ) := by
    rw [← Real.rpow_add hH₀]
    norm_num
  rw [← hsum]
  gcongr

end MR.First
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrOuter
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset Real
open scoped Classical
noncomputable section
open BB.Rates (scene moment quota)
namespace MR.Rates

variable {ε : ℝ} {H M N Q R A K L m : ℕ} {t t' : ℤ} {S : Finset R3Outer} {U P : Finset ℕ}

private theorem weight_exp {T X Y D Z W : ℝ} (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hw : 1 ≤ W)
    (h : T ^ 2 * X ^ 2 ≤ Y * (D ^ 2 * (W * Z))) :
    T * X ≤ √(Y * (D ^ 2 * Z)) * W := by
  have hw' : 0 ≤ W := zero_le_one.trans hw
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  exact h.trans ((le_mul_of_one_le_right (by positivity) hw).trans_eq (by ring))

private theorem outer_sum_bound {ι : Type} (I : Finset ι) (a f g : ι → ℂ)
    {T α β B : ℝ} (hT : 0 < T) (hα : 0 ≤ α) (hβ : 0 < β)
    (ha : ∀ z ∈ I, ‖a z‖ ≤ α) (hid : ∀ z, f z = (β:ℂ)*g z)
    (hn : T * (∑ z ∈ I, ‖g z‖) ≤ B) :
    T * ‖∑ z ∈ I, a z * f z‖ ≤ α * β * B := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hT.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (mul_nonneg hα hβ.le))
  rw [mul_left_comm (α * β)]
  apply mul_le_mul_of_nonneg_left _ hT.le
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [hid,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ,mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha _ hz) (by positivity)

theorem outer_cs (h : Fit ε H M N Q R A K) (hL : 0 < L) (hl : (L:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ))
    (hM : FullMomentAt ε m H) (ht : t = 1 ∨ t = -1) (ht' : t' = 1 ∨ t' = -1)
    (hs : ∀ p ∈ S, R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q))
      (Ioc N (2*N)) (Icc R (2*R)) p)
    (hu : U ⊆ Icc A (2*A))
    (hn : ∀ n ∈ Ioc (N*A) (4*(N*A)), 0 < n ∧ n ≤ 4*H^2)
    (hc : ∀ c ∈ Icc (N*R) (4*(N*R)), 0 < c ∧ c ≤ 4*H^2)
    (hi : ∀ p ∈ S, ∀ u ∈ U,
      p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R)))
    (hp : ∀ d ∈ P, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d)
    (T v v' : ℝ) (hT : 0 < T)
    (hreg : (L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < L ∧ T = (L:ℝ)/H ∧ v' = T*v))
    {a : Outer → ℂ} {b : ℕ → ℂ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (ha : ∀ z ∈ S ×ˢ U, ‖a z‖ ≤ α) (hb : ∀ d ∈ P, ‖b d‖ ≤ β) :
    T * ‖∑ z ∈ S ×ˢ U, a z * scene L K t' v' ((Q:ℝ)*R^2/M/T) P b (index z)‖ ≤
      α * β * budget H N Q R A K * (1 + |v|)^m := by
  let b' : ℕ → ℂ := fun d => b d / (β:ℂ)
  have hb' : ∀ d ∈ P, ‖b' d‖ ≤ 1 := by
    intro d hd
    unfold b'
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ]
    exact (div_le_one hβ).2 (hb d hd)
  have ht0 : t ≠ 0 := by rcases ht with h | h <;> omega
  let F := scene L K t' v' ((Q:ℝ)*R^2/M/T) P b'
  have hid (i : Ind) : scene L K t' v' ((Q:ℝ)*R^2/M/T) P b i = (β:ℂ)*F i := by
    simp only [F,BB.Rates.scene,b',mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hβ.ne')]
  have hsum : T^2 * (∑ z ∈ S ×ˢ U, ‖F (index z)‖^2) ≤
      (r3Tau (4*H^2):ℝ)^2 * ((1+|v|)^m * quota H N R A K) := by
    refine (mul_le_mul_of_nonneg_left (group_index one_pos one_pos ht0 hs
      (fun _ h₀ => h.ap.trans_le (mem_Icc.mp (hu h₀)).1) hn hc hi F) (sq_nonneg T)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [moment,F,BB.Rates.scene,quota,mul_assoc] using hM h hL hl t' ht' T v v' hreg P b' hp hb'
  have hcard : ((S ×ˢ U).card:ℝ) ≤ ((Icc 1 (N/Q)).card:ℝ)*(Ico Q (2*Q)).card*
      (Ioc N (2*N)).card*(Icc R (2*R)).card*(Icc A (2*A)).card := by
    rw [card_product]
    exact_mod_cast Nat.mul_le_mul (r3_outer_count hs) (card_le_card hu)
  have hcs : (∑ z ∈ S ×ˢ U, ‖F (index z)‖)^2 ≤
      ((S ×ˢ U).card:ℝ) * ∑ z ∈ S ×ˢ U, ‖F (index z)‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (S ×ˢ U) (fun _ => (1:ℝ)) (fun z => ‖F (index z)‖)
  have hq : 0 ≤ quota H N R A K := by unfold quota; positivity
  have hcs' := mul_le_mul_of_nonneg_left hcs (sq_nonneg T)
  rw [mul_left_comm] at hcs'
  have hcs'' := hcs'.trans (mul_le_mul hcard hsum (by positivity) (by positivity))
  have hw : 1 ≤ (1+|v|)^m := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  rw [mul_assoc (α * β)]
  have hY := (Nat.cast_nonneg _).trans hcard
  have hall := weight_exp hY hq hw hcs''
  exact outer_sum_bound (S ×ˢ U) a (fun z => BB.Rates.scene L K t' v' ((Q:ℝ)*R^2/M/T) P b
    (index z)) (fun z => F (index z)) hT hα hβ ha
    (fun z => hid (index z)) hall

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPricePay
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus Filter Real Finset
noncomputable section
namespace MR.Rates

open BB.Rates (quota)
variable {ε : ℝ}

private lemma card_product_le {H M N Q R A K : ℕ} (h : Fit ε H M N Q R A K) :
    (Icc 1 (N/Q)).card * (Ico Q (2*Q)).card * (Ioc N (2*N)).card *
      (Icc R (2*R)).card * (Icc A (2*A)).card ≤ N * N * (2*R) * (2*A) := by
  have h1 : (Icc 1 (N/Q)).card * (Ico Q (2*Q)).card ≤ N := by
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.card_Ico,
      show 2*Q-Q = Q by omega]
    exact Nat.div_mul_le_self N Q
  have h2 : (Ioc N (2*N)).card ≤ N := by rw [Nat.card_Ioc]; omega
  have h3 : (Icc R (2*R)).card ≤ 2*R := by rw [Nat.card_Icc]; have := h.rp; omega
  have h4 : (Icc A (2*A)).card ≤ 2*A := by rw [Nat.card_Icc]; have := h.ap; omega
  gcongr

private lemma sqrt_mass_le {H M N Q R A K : ℕ} (h : Fit ε H M N Q R A K) :
    budget H N Q R A K ≤
      4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2 := by
  have hH : (0:ℝ) < H := by
    exact_mod_cast (Nat.mul_pos h.mp h.np).trans_le h.mu
  have hcard : ((Icc 1 (N/Q)).card : ℝ) * (Ico Q (2*Q)).card * (Ioc N (2*N)).card *
      (Icc R (2*R)).card * (Icc A (2*A)).card ≤ (N:ℝ) * N * (2*R) * (2*A) := by
    exact_mod_cast card_product_le h
  have hak : (A:ℝ) * K ≤ 2 * R := by exact_mod_cast h.ad.2
  have hpow : ((H:ℝ)^(-(1/200000:ℝ)))^2 = (H:ℝ)^(-(1/100000:ℝ)) := by
    rw [sq, ← Real.rpow_add hH]
    norm_num
  unfold budget
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  unfold JointTenth.Exchange.mass quota
  have hstep1 :
      ((Icc 1 (N/Q)).card : ℝ) * (Ico Q (2*Q)).card * (Ioc N (2*N)).card *
        (Icc R (2*R)).card * (Icc A (2*A)).card *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2)) ≤
      ((N:ℝ) * N * (2*R) * (2*A)) *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2)) := by
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine hstep1.trans ?_
  push_cast
  have hstep2 :
      (N:ℝ) * N * (2*R) * (2*A) *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * ((N:ℝ)*A) * ((N:ℝ)*R) * (K:ℝ)^2)) =
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * ((A:ℝ)*K)^2 := by
    ring
  rw [hstep2]
  have hstep3 :
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * ((A:ℝ)*K)^2 ≤
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * (2*(R:ℝ))^2 := by
    gcongr
  refine hstep3.trans_eq ?_
  rw [← hpow]
  ring

private lemma disp_uv_up {H k M N Q R A K : ℕ} [R6Large H]
    (h : Fit ε H M N Q R A K) (slow : R6Slow H k 1) :
    R6Up H (r5DispU H N) (9*r6ι) ∧ R6Up H (r5DispV 1 1 R) (3*r6ι) := by
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hN : R6Up H N 1 :=
    hH.of_le (Nat.cast_nonneg N) (by exact_mod_cast (Nat.le_mul_of_pos_left N h.mp).trans h.mu)
  have hR : R6Up H R 1 := (r6_up h.rp).raise (by linarith [h.total, h.nlo])
  have hn := slow.tau (2*N) (by
    push_cast; exact (h₂.times hN).raise (by norm_num [r6ι]))
  have hd := slow.tauJ (2*1) (by
    push_cast; exact h₂.raise (by norm_num [r6ι]))
  have hr := slow.tauJ (2*R) (by
    push_cast; exact (h₂.times hR).raise (by norm_num [r6ι]))
  exact ⟨((r6_unit H).plus ((slow.log.times hn).power 4)
    (by norm_num; linarith only [r6_ιpos]) le_rfl).raise (by norm_num; linarith),
    ((r6_unit H).plus (hd.times hr) (by linarith only [r6_ιpos]) le_rfl).raise (by linarith)⟩

private lemma price_pay_at {H k a M N Q R A K : ℕ} {D : ℝ} [hh : R6Large H]
    (hD : 0 ≤ D) (h : Fit ε H M N Q R A K) (slow : R6Slow H k 1)
    (hD_up : 960 * D ≤ (H:ℝ)^r6ι)
    (hlog_up : (Real.log H)^(a + 1) ≤ (H:ℝ)^r6ι) :
    (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H * price H M N Q R A K D)) ≤
      r4V0 H M N Q 1 a := by
  have hHpos : (0:ℝ) < H := r6_pos
  have hLpos : 0 < Real.log H := Real.log_pos hh.large
  have hMpos : (0:ℝ) < M := by exact_mod_cast h.mp
  have hQpos : (0:ℝ) < Q := by exact_mod_cast h.qp
  have hRpos : (0:ℝ) < R := by exact_mod_cast h.rp
  have hU_nn : 0 ≤ r5DispU H N := by unfold r5DispU; positivity
  have hV_nn : 0 ≤ r5DispV 1 1 R := by unfold r5DispV; positivity
  have h1 :
      (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H * price H M N Q R A K D)) ≤
      (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H *
        ((((Q:ℝ)*R^2/M)⁻¹) *
          ((r5DispU H N)^2 * (r5DispV 1 1 R)^2 * (r5DispV 1 1 R)^2 *
            (4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2) * D)))) := by
    unfold price
    have hsm := sqrt_mass_le h
    gcongr
  have h2 :
      (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H *
        ((((Q:ℝ)*R^2/M)⁻¹) *
          ((r5DispU H N)^2 * (r5DispV 1 1 R)^2 * (r5DispV 1 1 R)^2 *
            (4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2) * D)))) =
      ((M:ℝ) * (N:ℝ)^2 / (Q:ℝ)) *
        ((H:ℝ)^(0.000002 : ℝ) * (960 * D) * Real.log H * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
          (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ))) := by
    field_simp [hMpos.ne', hQpos.ne', hRpos.ne']
    ring
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have h₄ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hτH := slow.tau (4*H^2) (by
    push_cast; exact (h₄.times (hH.power 2)).raise (by norm_num [r6ι]))
  obtain ⟨hu, hv⟩ := disp_uv_up h slow
  have hDr : R6Up H (960 * D) r6ι := ⟨by positivity, hD_up⟩
  have hLr : R6Up H ((Real.log H)^(a + 1)) r6ι := ⟨pow_nonneg hLpos.le _, hlog_up⟩
  have hbig :
      (H:ℝ)^(0.000002 : ℝ) * (960 * D) * (Real.log H)^(a + 1) * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
        (r3Tau (4*H^2) : ℝ) ≤ (H:ℝ)^(1/200000:ℝ) := by
    have hc := ((r6_exact H (0.000002:ℝ)).times hDr).times hLr
    have hp := ((hc.times (hu.power 2)).times (hv.power 4)).times hτH
    exact (hp.raise (b := 1/200000) (by norm_num [r6ι])).le
  have hfac :
      (H:ℝ)^(0.000002 : ℝ) * (960 * D) * Real.log H * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
        (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) ≤ 1 / (Real.log H)^a := by
    rw [le_div_iff₀ (pow_pos hLpos a), Real.rpow_neg hHpos.le]
    have hmul :
        (H:ℝ)^(0.000002 : ℝ) * (960 * D) * Real.log H * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
          (r3Tau (4*H^2) : ℝ) * ((H:ℝ)^(1/200000:ℝ))⁻¹ * (Real.log H)^a =
        ((H:ℝ)^(0.000002 : ℝ) * (960 * D) * (Real.log H)^(a + 1) * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
          (r3Tau (4*H^2) : ℝ)) / (H:ℝ)^(1/200000:ℝ) := by
      rw [pow_add, div_eq_mul_inv]
      ring
    rw [hmul, div_le_one (Real.rpow_pos_of_pos hHpos _)]
    exact hbig
  refine (h1.trans_eq h2).trans ?_
  have hrhs : r4V0 H M N Q 1 a = ((M:ℝ) * (N:ℝ)^2 / (Q:ℝ)) * (1 / (Real.log H)^a) := by
    unfold r4V0
    rw [Nat.cast_one, mul_one, mul_one_div, div_div]
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hfac (by positivity)

theorem price_pay (a : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ {M N Q R A K : ℕ}, Fit ε H M N Q R A K →
        (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H * price H M N Q R A K D)) ≤
          r4V0 H M N Q 1 a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large, r6_slow 1,
    hu.eventually ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop (960 * D)),
    hu.eventually (abl_eventually_logPower_mul_le_rpow (a + 1) (C := 1) one_pos r6_ιpos)] with
    k h₀ h₁ h₂ h₃
  intro H M N Q R A K h
  have : R6Large H := h₀
  exact price_pay_at hD h h₁ h₂ (by simpa only [Function.comp_apply, one_mul] using h₃)

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPrice
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus Filter Finset
open scoped Classical
noncomputable section

namespace MR

private lemma selected_sum_le {H M N Q R A K : ℕ} {x : Shell} {α : ℕ → ℝ}
    {S : Finset ℕ} {w : Rows} {G : Windows} {C : ℝ}
    (hf : Family H Q R x S w) (hs : Selected H R A K x S w) (hc : 0 ≤ C)
    (hb : ∀ (T : Finset ℕ) (ell : Right), Family H Q R x T (fun _ => ell) →
      Split H R A K x ell → winPart H M N R x α T (fun _ => ell) G ≤ C) :
    winPart H M N R x α S w G ≤ (H:ℝ)^(0.000002 : ℝ) * C := by
  obtain ⟨I,pick,z,hI,hpick,hw,hz⟩ := hs
  let T (i : ℕ × ℕ) := S.filter (fun b => pick b = i)
  have same (i) (b) (h : b ∈ T i) : w b = z i := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact (hw b h₁).trans (congrArg z h₂)
  have fam (i) : Family H Q R x (T i) (fun _ => z i) := by
    refine ⟨fun b h => hf.band b (mem_filter.mp h).1,
      fun b h => hf.unit b (mem_filter.mp h).1, ?_, ?_⟩
    · intro b h
      rw [← same i b h]
      exact hf.right b (mem_filter.mp h).1
    · intro b h
      rw [← same i b h]
      exact hf.size b (mem_filter.mp h).1
  calc
    winPart H M N R x α S w G =
        ∑ i ∈ I, winPart H M N R x α (T i) (fun _ => z i) G := by
      unfold winPart part
      rw [← sum_fiberwise_of_maps_to hpick]
      refine sum_congr rfl fun i _ => sum_congr rfl fun b h => ?_
      rw [same i b h]
    _ ≤ ∑ _i ∈ I, C := sum_le_sum fun i hi => hb (T i) (z i) (fam i) (hz i hi)
    _ = (I.card : ℝ) * C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hI hc

open Rates

theorem far_of_entry {ε : ℝ} {W : Admits} (hm : FullMoment ε)
    (he : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ EnergyAt ε m D W)
    (hb : ∀ {m H M N Q R A K : ℕ} {D : ℝ} {x : Shell} {B α : Wang2.Pack.Weight}
      {S : Finset ℕ} {ell : Right} {G : Windows},
      0 ≤ D → EnergyAt ε m D W → FullMomentAt ε m H →
      Site ε H x → Rect H M N x B α → Params ε H M N Q R A K →
      2*R ≤ H → 1 ≤ Real.log H → Family H Q R x S (fun _ => ell) →
      Split H R A K x ell → W H M N x G →
      winPart H M N R x α S (fun _ => ell) G ≤
        2 * (120 * Real.log H * price H M N Q R A K D)) :
    FarBound ε W := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨D,hD,hE⟩ := he m
  intro p
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually hm, price_pay (ε := ε) p hD,
    (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop 1]
    with k hM hpay hlog H x h M N B α hr Q R A K hp S w hf hs G hg
  have hn := price_nn H M N Q R A K hD
  have hl : 0 < Real.log H := zero_lt_one.trans_le hlog
  refine le_trans (selected_sum_le hf hs ?_ ?_) (hpay hp.fit)
  · positivity
  · intro T ell hf' hs'
    exact hb hD hE hM h hr hp hp.scale.cap hlog hf' hs' hg

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSplitDefs
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset
open scoped ContDiff SchwartzMap
namespace MR

def rising (t : ℝ) := Real.smoothTransition (t - 1)

theorem rising_smooth : ContDiff ℝ ∞ rising :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem rising_zero {t : ℝ} (ht : t ≤ 1) : rising t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)

theorem rising_one {t : ℝ} (ht : 2 ≤ t) : rising t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def maskR (top : Bool) (t : ℝ) :=
  rising t - rising (t / (if top then 10^8 else 2))

theorem maskR_support (top : Bool) :
    Function.support (maskR top) ⊆ Set.Icc (1 : ℝ) (if top then 2*10^8 else 4) := by
  intro t ht
  change maskR top t ≠ 0 at ht
  constructor
  · by_contra! h
    apply ht
    rw [maskR, rising_zero h.le, rising_zero (by split <;> linarith), sub_zero]
  · by_contra! h
    apply ht
    cases top <;> simp only [maskR, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
      rw [rising_one (by linarith), rising_one (by linarith), sub_self]

theorem maskR_smooth (top : Bool) : ContDiff ℝ ∞ (maskR top) :=
  rising_smooth.sub (rising_smooth.comp (by fun_prop))

def mask (top : Bool) : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun t => (maskR top t : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ ht => maskR_support top (fun h => ht (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (maskR_smooth top))

theorem mask_apply (top : Bool) (t : ℝ) : mask top t = (maskR top t : ℂ) := rfl

def wind (τ T : ℝ) (σ : ℤ) (top : Bool) : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun y => BB.Move.G y * mask top ((σ:ℝ)*(y-τ)/T)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ hy => BB.Move.G_support (fun h => hy (by simp [h])))).toSchwartzMap
        ((BB.Move.G.smooth ⊤).mul (((mask top).smooth ⊤).comp (by fun_prop)))

theorem wind_apply (τ T : ℝ) (σ : ℤ) (top : Bool) (y : ℝ) :
    wind τ T σ top y = BB.Move.G y * mask top ((σ:ℝ)*(y-τ)/T) := rfl

def tau (x : Shell) (M n : ℕ) := (x.a:ℝ)/((M:ℝ)*n)

def layer (H M : ℕ) (x : Shell) (T : ℝ) (σ : ℤ) (top : Bool) : Windows :=
  fun n => if x.L ≤ 16*H then wind (tau x M n) T σ top else BB.Move.G

structure ScaleOK (H : ℕ) (x : Shell) (T : ℝ) (σ : ℤ) (top : Bool) : Prop where
  pos : 0 < T
  sign : σ = 1 ∨ σ = -1
  small : x.L ≤ 16*H → rho H ≤ T ∧ T ≤ 16 ∧ (top = true → T = 16)
  large : 16*H < x.L → T = (x.L:ℝ)/H ∧ σ = -x.a.sign

def FarLayer : Admits := fun H M _N x F =>
  ∃ (T : ℝ) (σ : ℤ) (top : Bool), ScaleOK H x T σ top ∧ F = layer H M x T σ top

theorem layer_sample_support {H M : ℕ} {x : Shell} {T : ℝ} {σ : ℤ} {top : Bool} {n : ℕ}
    (hM : 0 < M) (m : ℤ) (h : layer H M x T σ top n ((m:ℝ)/M) ≠ 0) :
    ∃ b ∈ r5MS M, m = b := by
  apply BB.Move.sample_support hM
  intro he
  apply h
  unfold layer
  split <;> simp [wind_apply, he]

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSeparate
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap
noncomputable section
namespace MR.Separate

def coeff : Option Bool → ℝ
  | none => 0
  | some _ => 1

private def extra : Option Bool → 𝓢(ℝ,ℂ)
  | none => BB.Separate.ψ
  | some top => MR.mask top

private def shift : Option Bool → ℝ
  | none => -1
  | some _ => 0

def amp (o : Option Bool) (σ : ℤ) (l τ : ℝ) (z : ℝ × ℝ) : ℂ :=
  weight BB.Move.G (-(σ:ℝ)*l) τ z.1 * weight (extra o) (-l) (shift o) z.2

theorem amp_decay (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (o : Option Bool) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    ∀ l ∈ Set.Icc (1/4:ℝ) 16, ∀ (τ : ℝ) (z : ℝ × ℝ),
      ‖amp o σ l τ z‖ ≤ C / ((1 + |z.1|)^k * (1 + |z.2|)^k) := by
  obtain ⟨C,hC,h⟩ := weight_decay BB.Move.G k
  choose D hD g using fun o : Option Bool => weight_decay (extra o) k
  obtain ⟨E,hE⟩ := Finite.exists_le D
  have hep := lt_of_lt_of_le (hD none) (hE none)
  refine ⟨C*E, by positivity, ?_⟩
  intro o σ hσ l hl τ z
  have hlp : 0 < l := by linarith [hl.1]
  have h₁ : |-(σ:ℝ)*l| = l := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos hlp]
  have h₂ : |-l| = l := by rw [abs_neg,abs_of_pos hlp]
  rw [amp,norm_mul,← div_mul_div_comm]
  apply mul_le_mul (h _ (h₁.symm ▸ hl) τ z.1) _ (norm_nonneg _) (by positivity)
  exact (g o _ (h₂.symm ▸ hl) (shift o) z.2).trans
    (div_le_div_of_nonneg_right (hE o) (by positivity))

variable {l τ d B T : ℝ} {σ : ℤ} {o : Option Bool} {F : 𝓢(ℝ,ℂ)}

def Form (F : 𝓢(ℝ,ℂ)) (o : Option Bool) (σ : ℤ) (τ T : ℝ) : Prop :=
  match o with
  | none => F = BB.Move.G
  | some top => F = MR.wind τ T σ top

theorem form_layer (H M : ℕ) (x : Shell) (T : ℝ) (σ : ℤ) (top : Bool) (n : ℕ) :
    Form (layer H M x T σ top n) (if x.L ≤ 16*H then some top else none) σ (tau x M n) T := by
  unfold layer
  split <;> rfl

private theorem signed_ne (hσ : σ = 1 ∨ σ = -1) (hl : 0 < l) : -(σ:ℝ)*l ≠ 0 := by
  rcases hσ with rfl | rfl <;> simp [hl.ne']

theorem separate_integrable (o : Option Bool) (hσ : σ = 1 ∨ σ = -1)
    (hl : 0 < l) (τ d B T : ℝ) (j : ℤ) :
    Integrable (fun z : ℝ × ℝ => amp o σ l τ z *
      𝓕 (BB.Separate.test ((T*z.1 + coeff o*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T))) :=
  pair_integrable BB.Move.G (extra o) (signed_ne hσ hl) (neg_ne_zero.mpr hl.ne')
    τ (shift o) T (coeff o) d ((j:ℝ)/(B/T))

private theorem window (hF : Form F o σ τ T) (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (l d z : ℝ) :
    BB.Move.G (-(σ:ℝ)*l*(T*d*z)+τ) * extra o (-l*(coeff o*d*z)+shift o) =
      F (τ - (σ:ℝ)*l*T*d*z) := by
  rw [show -(σ:ℝ)*l*(T*d*z)+τ = τ - (σ:ℝ)*l*T*d*z by ring]
  cases o with
  | none =>
    have hψ : BB.Separate.ψ (-1) = 1 :=
      BB.Separate.ψ_eq_one (by constructor <;> norm_num)
    change F = BB.Move.G at hF
    simp only [hF,extra,coeff,shift,zero_mul,mul_zero,zero_add,hψ,mul_one]
  | some top =>
    change F = MR.wind τ T σ top at hF
    rw [hF,wind_apply]
    simp only [extra,coeff,shift,one_mul,add_zero]
    congr 2
    rcases hσ with rfl | rfl <;> push_cast <;> field_simp <;> ring

private theorem window_integral (hF : Form F o σ τ T) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ z : ℝ, F (τ - (σ:ℝ)*l*T*d*z) ≠ 0 →
        z ∈ Set.Icc (-10^8 : ℝ) (-1/64000))
    (hl : 0 < l) (hT : 0 < T) (ξ : ℝ) :
    (∫ z : ℝ × ℝ, amp o σ l τ z *
      𝓕 (BB.Separate.test ((T*z.1 + coeff o*z.2)*d) : ℝ → ℂ) ξ) =
    ∫ t : ℝ, F (-(σ:ℝ)*l*T*d*t+τ) * crossCuspExp (-ξ*t) := by
  unfold amp
  rw [pair_integral BB.Move.G (extra o) (signed_ne hσ hl) (neg_ne_zero.mpr hl.ne')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [window hF hσ hT, show -(σ:ℝ)*l*T*d*t+τ = τ - (σ:ℝ)*l*T*d*t by ring]
  by_cases h : F (τ - (σ:ℝ)*l*T*d*t) = 0
  · rw [h,zero_mul]
  · rw [BB.Separate.ψ_eq_one (hs t h),mul_one]

theorem separate (hF : Form F o σ τ T) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ z : ℝ, F (τ - (σ:ℝ)*l*T*d*z) ≠ 0 →
        z ∈ Set.Icc (-10^8 : ℝ) (-1/64000))
    (hl : 0 < l) (hd : 0 < d) (hB : 0 < B) (hT : 0 < T) (j : ℤ) :
    (((B*l*d : ℝ)⁻¹ : ℝ) : ℂ) * 𝓕 (F : ℝ → ℂ) (((-σ*j:ℤ):ℝ)/(B*l*d)) *
      crossCuspExp (((-σ*j:ℤ):ℝ)*τ/(B*l*d)) =
    ((T/B : ℝ) : ℂ) * ∫ z : ℝ × ℝ, amp o σ l τ z *
      𝓕 (BB.Separate.test ((T*z.1 + coeff o*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T)) := by
  have hq := mul_ne_zero (mul_ne_zero (signed_ne hσ hl) hT.ne') hd.ne'
  have hq' : |-(σ:ℝ)*l*T*d| = l*T*d := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hl, abs_of_pos hd, abs_of_pos hT]
    rcases hσ with rfl | rfl <;> simp
  have he : (j:ℝ)/(B/T)/(-(σ:ℝ)*l*T*d) = ((-σ*j:ℤ):ℝ)/(B*l*d) := by
    rcases hσ with rfl | rfl <;> push_cast <;> field_simp
  have he' : (j:ℝ)/(B/T)*τ/(-(σ:ℝ)*l*T*d) = ((-σ*j:ℤ):ℝ)*τ/(B*l*d) := by
    rw [mul_div_right_comm, he, mul_div_right_comm]
  rw [window_integral hF hσ hs hl hT, ← signed_shift _ hq, hq', he, he',
    ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
    show T/B*(l*T*d)⁻¹ = (B*l*d)⁻¹ by field_simp]

end MR.Separate
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPulse
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus MeasureTheory Filter Finset
open scoped FourierTransform SchwartzMap
noncomputable section
namespace MR.Rates

def pulseKernel (z : ℝ × ℝ) : ℝ := ((1+|z.1|)^2)⁻¹ * ((1+|z.2|)^2)⁻¹

theorem pulseKernel_integrable : Integrable pulseKernel :=
  BB.Rates.kernel_integrable.mul_prod BB.Rates.kernel_integrable

lemma modulation_le {D T c : ℝ} (h : 1 ≤ D) (hT : |T| ≤ D) (hc : |c| ≤ D)
    (z : ℝ × ℝ) : 1 + |T*z.1 + c*z.2| ≤ D * (1+|z.1|) * (1+|z.2|) := by
  have ha := abs_add_le (T*z.1) (c*z.2)
  rw [abs_mul,abs_mul] at ha
  calc
    _ ≤ D + (D*|z.1| + D*|z.2|) := by
      refine add_le_add h (ha.trans ?_)
      gcongr
    _ ≤ _ := by
      have hD : 0 ≤ D := zero_le_one.trans h
      linarith [show 0 ≤ D*|z.1| * |z.2| by positivity]

private theorem weighted_tsum {W : ℤ → ℝ × ℝ → ℂ}
    (hW : ∀ j, Integrable (W j)) {D : ℝ}
    (hb : ∀ j x, ‖W j x‖ ≤ (|(j:ℝ)|^2)⁻¹ * (D * pulseKernel x)) :
    Integrable (fun v => ∑' j, W j v) ∧
      (∑' j, ∫ v, W j v) = ∫ v, ∑' j, W j v := by
  let f := fun j : ℤ => (|(j:ℝ)|^2)⁻¹
  have hs : Summable f := by
    convert Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2) using 1
    ext j
    unfold f
    rw [Real.rpow_neg (abs_nonneg _)]
    norm_cast
  let g := fun x : ℝ × ℝ => D * pulseKernel x
  have hm : ∀ j, AEStronglyMeasurable (W j) := fun j => (hW j).1
  have hn v : Summable fun j => ‖W j v‖ :=
    (hs.mul_right (g v)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb j v)
  have hi := (pulseKernel_integrable.const_mul D).const_mul (∑' j, f j)
  refine ⟨hi.mono' (.tsum hm) (Eventually.of_forall fun v => ?_),?_⟩
  · refine (norm_tsum_le_tsum_norm (hn v)).trans ?_
    exact ((hn v).tsum_le_tsum (fun j => hb j v) (hs.mul_right (g v))).trans_eq tsum_mul_right
  · refine (hasSum_integral_of_dominated_convergence (fun j v => f j * g v) hm
      (fun j => Eventually.of_forall (hb j)) (Eventually.of_forall fun v => hs.mul_right (g v))
      ?_ (Eventually.of_forall fun v => (hn v).of_norm.hasSum)).tsum_eq
    simp_rw [tsum_mul_right]
    exact hi

variable {l τ d B T c C : ℝ} {σ : ℤ} {a : ℝ × ℝ → ℂ}

private theorem pulse_integral (hd : d ∈ Set.Icc (1:ℝ) 2) (hB : 0 < B) (hT : 0 < T)
    (hC : 0 < C) (ha : ∀ z, ‖a z‖ ≤ C / ((1+|z.1|)^4 * (1+|z.2|)^4))
    (hi : ∀ j : ℤ, Integrable (fun z : ℝ × ℝ => a z *
      𝓕 (BB.Separate.test ((T*z.1+c*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T))))
    (w : ℤ → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    let F := fun j : ℤ => fun z : ℝ × ℝ =>
      if j = 0 then (0:ℂ) else a z *
        (𝓕 (BB.Separate.test ((T*z.1+c*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T)) * w j)
    Integrable (fun z => ∑' j, F j z) ∧
      (∑' j, ∫ z, F j z) = ∫ z, ∑' j, F j z := by
  obtain ⟨D,hD,g⟩ := BB.Separate.test_decay
  let Z := 1+|T|+|c|
  have hZ : 1 ≤ Z := by unfold Z; linarith [abs_nonneg T,abs_nonneg c]
  have hZt : |T| ≤ Z := by unfold Z; linarith [abs_nonneg c]
  have hZc : |c| ≤ Z := by unfold Z; linarith [abs_nonneg T]
  have hBT := div_pos hB hT
  intro F
  refine weighted_tsum (D:=C*D*Z^2*(B/T)^2) ?_ ?_
  · intro j
    by_cases hj : j = 0
    · simp [F,hj]
    simp only [F,ite_eq_right hj,← mul_assoc]
    exact (hi j).mul_const (w j)
  · intro j z
    by_cases hj : j = 0
    · rw [show F j z = 0 from ite_eq_left hj,norm_zero]
      unfold pulseKernel
      positivity
    have hp : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
    simp only [F,ite_eq_right hj]
    rw [norm_mul,norm_mul,hw,mul_one]
    refine (mul_le_mul (ha z) (g d hd.1 hd.2 (T*z.1+c*z.2) ((j:ℝ)/(B/T)))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [abs_div,abs_of_pos hBT]
    have hmod := modulation_le hZ hZt hZc z
    have hdiv : D*(1+|T*z.1+c*z.2|)^2/(1+|(j:ℝ)|/(B/T))^2 ≤
        D*(Z*(1+|z.1|)*(1+|z.2|))^2/(|(j:ℝ)|/(B/T))^2 := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    refine (mul_le_mul_of_nonneg_left hdiv
      (by positivity : 0 ≤ C / ((1+|z.1|)^4*(1+|z.2|)^4))).trans_eq ?_
    unfold pulseKernel
    field_simp

open Separate (amp coeff)

theorem pulse_transform {F : 𝓢(ℝ, ℂ)} {o : Option Bool}
    (hF : Separate.Form F o σ τ T) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ z : ℝ, F (τ - (σ:ℝ)*l*T*d*z) ≠ 0 →
        z ∈ Set.Icc (-10^8 : ℝ) (-1/64000))
    (hl : l ∈ Set.Icc (1/4:ℝ) 16) (hd : d ∈ Set.Icc (1:ℝ) 2)
    (hB : 0 < B) (hT : 0 < T) (w : ℤ → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    let W := fun z : ℝ × ℝ => amp o σ l τ z * (∑' j : ℤ, if j = 0 then 0 else
      𝓕 (BB.Separate.test ((T*z.1+coeff o*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T)) * w j)
    Integrable W ∧
      (∑' j : ℤ, if j = 0 then 0 else
        (((B*l*d : ℝ)⁻¹ : ℝ) : ℂ) * 𝓕 (F : ℝ → ℂ) (((-σ*j:ℤ):ℝ)/(B*l*d)) *
          (w j * crossCuspExp (((-σ*j:ℤ):ℝ)*τ/(B*l*d)))) =
      ((T/B : ℝ) : ℂ) * ∫ z, W z := by
  intro W
  obtain ⟨C,hC,ha⟩ := Separate.amp_decay 4
  have hl' : 0 < l := by linarith [hl.1]
  have h := pulse_integral hd hB hT hC (ha o σ hσ l hl τ)
    (Separate.separate_integrable o hσ hl' τ d B T) w hw
  let A := fun j : ℤ => fun z : ℝ × ℝ =>
    if j = 0 then (0:ℂ) else amp o σ l τ z *
      (𝓕 (BB.Separate.test ((T*z.1+coeff o*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T)) * w j)
  have hf : W = fun z => ∑' j, A j z := by
    funext z
    unfold W
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    by_cases hj : j = 0 <;> simp [hj,A]
  rw [hf]
  refine ⟨h.1,?_⟩
  have he : (∑' j, ∫ z, A j z) = ∫ z, ∑' j, A j z := h.2
  rw [← he,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases hj : j = 0
  · simp [A,hj]
  simp only [A,ite_eq_right hj]
  rw [mul_comm (w j),← mul_assoc,
    Separate.separate hF hσ hs hl' (zero_lt_one.trans_le hd.1) hB hT j]
  simp only [← mul_assoc,integral_mul_const]

lemma integrate_entries {ι κ : Type} (S : Finset ι) (P : Finset κ) (B : ℂ)
    (e : ι → κ → ℂ) (a : ι → ℂ) (b : κ → ℂ)
    (f : ι → ℝ × ℝ → ℂ) (g : ι → κ → ℝ × ℝ → ℂ)
    (h : ∀ z ∈ S, ∀ d ∈ P, Integrable (fun v => f z v * g z d v) ∧
      e z d = B * ∫ v, f z v * g z d v) :
    (∑ z ∈ S, a z * ∑ d ∈ P, b d * e z d) =
      B * ∫ v, ∑ z ∈ S, a z * f z v * ∑ d ∈ P, b d * g z d v := by
  let F := fun (z : ι) (d : κ) v => a z * b d * (f z v * g z d v)
  have hF (z) (hz : z ∈ S) (d) (hd : d ∈ P) : Integrable (F z d) :=
    (h z hz d hd).1.const_mul _
  have hh (z : ι) (v : ℝ × ℝ) :
      a z * f z v * (∑ d ∈ P, b d * g z d v) = ∑ d ∈ P, F z d v := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold F
    ring
  simp_rw [hh]
  rw [integral_finsetSum S (f := fun z v => ∑ d ∈ P, F z d v)
    (fun z hz => integrable_finsetSum P (hF z hz)), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [integral_finsetSum P (hF z hz), mul_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  unfold F
  rw [(h z hz d hd).2, integral_const_mul]
  ring

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSplitPhase
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset
namespace MR

variable {ε : ℝ} {H M N n : ℕ} {x : Shell} {T : ℝ} {σ : ℤ} {top : Bool}

private theorem character_eq (q : ℕ) [NeZero q] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod q) = crossCuspExp ((j:ℝ)/q) := by
  rw [ZMod.stdAddChar_coe, crossCuspExp, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast]
  congr 1
  ring

private theorem cross_rep (hs : Site ε H x) {q : ℕ} (hq : 0 < q) (hu : q ≤ H^10) (j : ℤ) :
    crossCuspExp ((x.J:ℝ)*j/q) = crossCuspExp ((j:ℝ)*x.a/q) := by
  let : NeZero q := ⟨hq.ne'⟩
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((hs.rep q hq hu).mul_right j)
  rw [show ((x.J:ℝ)*j) = (((x.J:ℤ)*j:ℤ):ℝ) by push_cast; rfl,
    mul_comm (j:ℝ), ← Int.cast_mul, ← character_eq, ← character_eq, he]

theorem phase_eq (hs : Site ε H x) {p : R3Outer} {u d : ℕ}
    (h₁ : 0 < p.n*p.w) (h₂ : p.n*p.w ≤ H^10)
    (h₃ : 0 < p.q*(u*d)*p.w*p.n) (h₄ : p.q*(u*d)*p.w*p.n ≤ H^10)
    (t ι j : ℤ) :
    r5Phase x.J 1 1 t p (u*d,1) (ι*j) =
      dispersionInversePhase (p.n*p.w) ((x.L:ℤ)*(ι*x.a.sign*t)*p.f*j) (p.b*u*d) *
      crossCuspExp (((ι*j:ℤ):ℝ)*x.a/((p.q:ℝ)*((u:ℝ)*d)*p.w*p.n)) := by
  let : NeZero (p.n*p.w) := ⟨h₁.ne'⟩
  simp only [r5Phase, R3Outer.v, mul_one, Nat.cast_one, ← mul_assoc p.b u d]
  apply congrArg₂ (· * ·)
  · have he := (((hs.rep _ h₁ h₂).mul_right t).mul_right (p.f:ℤ)).mul_right (ι*j)
    have ha : x.a*t*p.f*(ι*j) = (x.L:ℤ)*(ι*x.a.sign*t)*p.f*j := by
      calc
        _ = (x.a.sign * (x.L:ℤ))*t*p.f*(ι*j) := by rw [Shell.L, Int.sign_mul_natAbs]
        _ = _ := by ring
    rw [ha] at he
    rw [dispersionInversePhase_of_neZero, dispersionInversePhase_of_neZero,
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr he]
  · simpa only [Nat.cast_mul] using cross_rep hs h₃ h₄ (ι*j)

theorem tau_abs (x : Shell) (M n : ℕ) : |tau x M n| = (x.L:ℝ)/((M:ℝ)*n) := by
  rw [tau, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ M*(n:ℝ)), ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast, Shell.L]

theorem tau_small (ha : x.L ≤ 16*H) (hm : 0 < M) (hml : H ≤ 10000000*M*N)
    (hn : n ∈ Ioc N (2*N)) : |tau x M n| ≤ 16*10^7 := by
  have hn₀ := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  rw [tau_abs, div_le_iff₀ (by positivity)]
  have hv := hml.trans (Nat.mul_le_mul_left _ (mem_Ioc.mp hn).1.le)
  have h := ha.trans (Nat.mul_le_mul_left 16 hv)
  rw [← mul_assoc, ← mul_assoc] at h
  rw [← mul_assoc]
  norm_num
  exact_mod_cast h

private theorem large_ratio (hs : Site ε H x) (hm : 0 < M) (hmu : M*N ≤ H)
    (hml : H ≤ 10000000*M*N) (hn : n ∈ Ioc N (2*N)) (h : ScaleOK H x T σ top)
    (ha : 16*H < x.L) :
    16 < T ∧ -((σ:ℝ)*tau x M n)/T ∈ Set.Icc (1/2:ℝ) (10^7) := by
  have hp : 0 < H := lt_of_lt_of_le (by decide) hs.big
  have hp' : (0:ℝ) < H := by positivity
  have hl : 0 < x.L := Nat.zero_lt_of_lt ha
  have hn₀ := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  obtain ⟨ht, hσ⟩ := h.large ha
  have hT : 16 < T := by rw [ht, lt_div_iff₀ hp']; exact_mod_cast ha
  refine ⟨hT, ?_⟩
  have hsa : (σ:ℝ)*(x.a:ℝ) = -(x.L:ℝ) := by
    have he : σ*x.a = -(x.L:ℤ) := by
      rw [hσ, neg_mul, Shell.L, Int.sign_mul_self, Int.natCast_natAbs]
    exact_mod_cast he
  have he : -((σ:ℝ)*tau x M n)/T = (H:ℝ)/((M:ℝ)*n) := by
    rw [tau, ← mul_div_assoc, hsa, ht]
    field_simp
  rw [he]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm (H:ℝ)]
    have hu : M*n ≤ 2*H := calc
      _ ≤ M*(2*N) := Nat.mul_le_mul_left _ (mem_Ioc.mp hn).2
      _ = 2*(M*N) := by ring
      _ ≤ 2*H := Nat.mul_le_mul_left _ hmu
    exact_mod_cast hu
  · rw [div_le_iff₀ (by positivity), ← mul_assoc]
    norm_num
    exact_mod_cast hml.trans (Nat.mul_le_mul_left _ (mem_Ioc.mp hn).1.le)

private theorem signed_mem (hs : Site ε H x) (hm : 0 < M) (hmu : M*N ≤ H)
    (hml : H ≤ 10000000*M*N) (hn : n ∈ Ioc N (2*N)) (h : ScaleOK H x T σ top)
    {y : ℝ} (hy : layer H M x T σ top n y ≠ 0) :
    (σ:ℝ)*(y-tau x M n)/T ∈ Set.Icc (1/10:ℝ) (2*10^7) := by
  unfold layer at hy
  by_cases ha : x.L ≤ 16 * H
  · rw [ite_eq_left ha, wind_apply, mask_apply] at hy
    have hg := BB.Move.G_support (left_ne_zero_of_mul hy)
    have hr := maskR_support top (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hy))
    refine ⟨le_trans (by norm_num : (1:ℝ)/10 ≤ 1) hr.1, ?_⟩
    cases top
    · exact hr.2.trans (by norm_num)
    · rw [(h.small ha).2.2 rfl]
      have hu := abs_le.mp (tau_small ha hm hml hn)
      rcases h.sign with hσ | hσ <;> rw [hσ] <;> norm_num <;> linarith [hg.1, hg.2, hu.1, hu.2]
  · rw [ite_eq_right ha] at hy
    have hg := BB.Move.G_support hy
    obtain ⟨ht, hl, hu⟩ := large_ratio hs hm hmu hml hn h (lt_of_not_ge ha)
    have hb : (σ:ℝ)*y/T ∈ Set.Icc (-(1/4):ℝ) (1/4) := by
      constructor
      · rw [le_div_iff₀ h.pos]
        rcases h.sign with hσ | hσ <;> rw [hσ] <;> norm_num <;> linarith [hg.1, hg.2]
      · rw [div_le_iff₀ h.pos]
        rcases h.sign with hσ | hσ <;> rw [hσ] <;> norm_num <;> linarith [hg.1, hg.2]
    rw [mul_sub, sub_div, sub_eq_add_neg, ← neg_div]
    constructor <;> linarith [hb.1, hb.2]

theorem layer_support (hs : Site ε H x) (hm : 0 < M) (hmu : M*N ≤ H)
    (hml : H ≤ 10000000*M*N) (hn : n ∈ Ioc N (2*N)) (h : ScaleOK H x T σ top) :
    ∀ l ∈ Set.Icc (1/4:ℝ) 16, ∀ d ∈ Set.Icc (1:ℝ) 2, ∀ z : ℝ,
      layer H M x T σ top n (tau x M n - (σ:ℝ)*l*T*d*z) ≠ 0 →
      z ∈ Set.Icc (-10^8 : ℝ) (-1/64000) := by
  intro l hl d hd z hz
  have hy := signed_mem hs hm hmu hml hn h hz
  have ht := h.pos
  have he : (σ:ℝ)*(tau x M n - (σ:ℝ)*l*T*d*z - tau x M n)/T = -(l*d)*z := by
    rcases h.sign with hσ | hσ <;> rw [hσ] <;> push_cast <;> field_simp <;> ring
  rw [he] at hy
  have hld : 1/4 ≤ l*d := by
    have hv := mul_le_mul hl.1 hd.1 (by norm_num) (by linarith [hl.1])
    simpa only [mul_one] using hv
  have hud : l*d ≤ 32 := by
    have hv := mul_le_mul hl.2 hd.2 (by linarith [hd.1]) (by norm_num)
    norm_num at hv
    exact hv
  have hp : 0 < l*d := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith [hy.2]
  · apply le_of_mul_le_mul_left _ hp
    linarith [hy.1]

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPulseEnergy
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset MeasureTheory Filter
open scoped FourierTransform SchwartzMap
open BB.Rates (dil width pulse)
open MR.Separate (amp coeff)
noncomputable section
namespace MR.Rates

variable {ε : ℝ} {H M N Q R A K u d : ℕ} {p : R3Outer}
    {x : Shell} {t σ : ℤ} {T : ℝ} {top : Bool}

lemma width_pos (h : Fit ε H M N Q R A K) : 0 < width M Q R := by
  have := h.mp
  have := h.qp
  have := h.rp
  unfold width
  positivity

lemma dil_mem (h : Fit ε H M N Q R A K)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : u ∈ Icc A (2*A)) : dil Q R K p u ∈ Set.Icc (1/4:ℝ) 16 := by
  have hq := h.qp
  have hr := h.rp
  obtain ⟨hq₁,hq₂⟩ := mem_Ico.mp hp.hq
  obtain ⟨hw₁,hw₂⟩ := mem_Icc.mp hp.hw
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  unfold dil
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hh : Q*R^2 ≤ p.q*p.w*u*K*4 := by
      calc
        _ = Q*R*R := by ring
        _ ≤ p.q*p.w*(4*A*K) := Nat.mul_le_mul (Nat.mul_le_mul hq₁ hw₁) h.ad.1
        _ ≤ p.q*p.w*(4*u*K) := by gcongr
        _ = _ := by ring
    exact_mod_cast hh
  · rw [div_le_iff₀ (by positivity)]
    have hh : p.q*p.w*u*K ≤ 16*(Q*R^2) := by
      calc
        _ ≤ (2*Q)*(2*R)*(2*A)*K := by gcongr
        _ = 8*Q*R*(A*K) := by ring
        _ ≤ 8*Q*R*(2*R) := Nat.mul_le_mul_left _ h.ad.2
        _ = _ := by ring
    exact_mod_cast hh

private theorem sharp_eq (h : Fit ε H M N Q R A K)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : 0 < u) (hd : 0 < d) (hc : (p.n*p.w).Coprime (u*d)) :
    entry x.J M (layer H M x T σ top) p u d =
      ∑' j : ℤ, if j = 0 then 0 else r5First x.J 1 1 t (layer H M x T σ top p.n) M p (u*d,1) j := by
  have hq : 0 < p.q := h.qp.trans_le (mem_Ico.mp hp.hq).1
  have hpr := Nat.mul_pos hu hd
  have hm : 0 < (M:ℝ) := by exact_mod_cast h.mp
  have hx : 0 < r5Length 1 (M:ℝ) p (u*d, 1) := by
    have hw := hp.posw
    simp only [r5Length]
    positivity
  have hs : Summable (r5First x.J 1 1 t (layer H M x T σ top p.n) M p (u*d,1)) := by
    refine Summable.of_norm_bounded (summable_schwartz_fourier_scaled (layer H M x T σ top p.n) hx).norm ?_
    intro j
    simp only [r5First,norm_mul,r5_phase_norm,mul_one,le_refl]
  rw [entry,ite_eq_left hc,
    r5_sharp_joint hp one_pos one_pos hq x.J (u*d,1)
      ⟨hpr,one_pos,Nat.coprime_one_right _⟩ ⟨hc,Nat.coprime_one_right _⟩
      (layer H M x T σ top p.n) hm (r5MS M) (layer_sample_support h.mp),
    hs.tsum_eq_add_tsum_ite 0, r5_first_zero, add_sub_cancel_left]

private lemma phase_bounds (h : Params ε H M N Q R A K) (hs : Site ε H x)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
      (Icc R (2*R)) p) (hu : u ∈ Icc A (2*A)) (hd : K ≤ d ∧ d ≤ 2*K) :
    p.n*p.w ≤ H^10 ∧ p.q*(u*d)*p.w*p.n ≤ H^10 := by
  have hH := hs.big
  have hpos : 0 < H := by omega
  have hN := (Nat.le_mul_of_pos_left N h.fit.mp).trans h.fit.mu
  have hq := (mem_Ico.mp hp.hq).2.le.trans (h.scale.qsmall.trans hN)
  have hw := (mem_Icc.mp hp.hw).2.trans h.scale.cap
  have hn : p.n ≤ H^2 := calc
    _ ≤ 2*N := (mem_Ioc.mp hp.hn).2
    _ ≤ H*H := Nat.mul_le_mul (by omega) hN
    _ = _ := (sq H).symm
  have hud : u*d ≤ H^2 := calc
    _ ≤ (2*A)*(2*K) := Nat.mul_le_mul (mem_Icc.mp hu).2 hd.2
    _ = 4*(A*K) := by ring
    _ ≤ H*H := Nat.mul_le_mul (by omega) (h.fit.ad.2.trans h.scale.cap)
    _ = _ := (sq H).symm
  constructor
  · refine (Nat.mul_le_mul hn hw).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hpos (by decide)
  · refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq hud) hw) hn).trans ?_
    rw [show H*H^2*H*H^2 = H^6 by ring]
    exact Nat.pow_le_pow_right hpos (by decide)

private lemma signed_tsum (hσ : σ = 1 ∨ σ = -1) (f : ℤ → ℂ) :
    (∑' j : ℤ, if j = 0 then 0 else f j) =
      ∑' j : ℤ, if j = 0 then 0 else f (-σ*j) := by
  rcases hσ with rfl | rfl
  · simpa using ((Equiv.neg ℤ).tsum_eq (fun j => if j = 0 then 0 else f j)).symm
  · simp

private theorem entry_integral (h : Params ε H M N Q R A K) (hs : Site ε H x)
    (hT : ScaleOK H x T σ top)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : u ∈ Icc A (2*A)) (hd : K ≤ d ∧ d ≤ 2*K) :
    let o := if x.L ≤ 16*H then some top else none
    let W := fun z : ℝ × ℝ => amp o σ (dil Q R K p u) (tau x M p.n) z *
      pulse x.L K (-σ*x.a.sign*t) (T*z.1+coeff o*z.2) (width M Q R/T)
        p.f (p.b*u) (p.n*p.w) d
    Integrable W ∧ entry x.J M (layer H M x T σ top) p u d =
      ((T/width M Q R:ℝ):ℂ) * ∫ z, W z := by
  intro o W
  have hc : (p.b*u*d).Coprime (p.n*p.w) ↔ (p.n*p.w).Coprime (u*d) := by
    rw [Nat.coprime_comm,mul_assoc,Nat.coprime_mul_iff_right]
    exact and_iff_right (r3_outer_coprime hp)
  by_cases hz : (p.n*p.w).Coprime (u*d)
  swap
  · have hn := mt hc.mp hz
    simp [W,pulse,hn,entry,hz]
  have hk : (0:ℝ) < K := by exact_mod_cast h.fit.kp
  have hd' : (d:ℝ)/K ∈ Set.Icc (1:ℝ) 2 :=
    ⟨(one_le_div hk).2 (by exact_mod_cast hd.1),
      (div_le_iff₀ hk).2 (by exact_mod_cast hd.2)⟩
  let w : ℤ → ℂ := fun j =>
    dispersionInversePhase (p.n*p.w) ((x.L:ℤ)*(-σ*x.a.sign*t)*p.f*j) (p.b*u*d)
  have hl := dil_mem h.fit hp hu
  have hf := Separate.form_layer H M x T σ top p.n
  have htv := pulse_transform hf hT.sign
    (layer_support hs h.fit.mp h.fit.mu h.fit.ml hp.hn hT _ hl _ hd')
    hl hd' (width_pos h.fit) hT.pos w (fun _ => r3_norm_phase _ _ _)
  have hu' := h.fit.ap.trans_le (mem_Icc.mp hu).1
  have hd'' := h.fit.kp.trans_le hd.1
  simp only [W,pulse,ite_eq_left (hc.mpr hz)]
  refine ⟨htv.1,?_⟩
  rw [sharp_eq h.fit hp hu' hd'' hz, signed_tsum hT.sign]
  refine Eq.trans ?_ htv.2
  apply tsum_congr
  intro j
  have hq := h.fit.qp
  have hr := h.fit.rp
  have hm := h.fit.mp
  have hx : r5Length 1 (M:ℝ) p (u*d,1) =
      width M Q R * dil Q R K p u * ((d:ℝ)/K) := by
    simp only [r5Length,width,dil,Nat.cast_mul,Nat.cast_one]
    field_simp
  have hn := hp.posn
  have hpq : 0 < p.q := hq.trans_le (mem_Ico.mp hp.hq).1
  have hpw := hp.posw
  have hy : (((-σ*j:ℤ):ℝ)*tau x M p.n)/(width M Q R * dil Q R K p u * ((d:ℝ)/K)) =
      ((-σ*j:ℤ):ℝ)*x.a/((p.q:ℝ)*((u:ℝ)*d)*p.w*p.n) := by
    rw [← hx]
    simp only [r5Length,tau,Nat.cast_mul,Nat.cast_one]
    field_simp
  obtain ⟨h₁,h₂⟩ := phase_bounds h hs hp hu hd
  have he := phase_eq hs (Nat.mul_pos hn hpw) h₁ (by positivity) h₂ t (-σ) j
  simp only [r5First,hx,hy,he,w]

private lemma scale_rate (h : ScaleOK H x T σ top) (z : ℝ × ℝ) :
    let o := if x.L ≤ 16*H then some top else none
    let v' := T*z.1+coeff o*z.2
    ∃ v : ℝ, ((x.L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < x.L ∧ T = (x.L:ℝ)/H ∧ v' = T*v)) ∧
      1+|v| ≤ 16*(1+|z.1|)*(1+|z.2|) := by
  intro o v'
  by_cases hs : x.L ≤ 16*H
  · obtain ⟨h₁,h₂,_⟩ := h.small hs
    refine ⟨v',.inl ⟨hs,h₁,h₂,rfl⟩,?_⟩
    exact modulation_le (by norm_num) (by rw [abs_of_pos h.pos]; exact h₂)
      (by simp [o,hs,coeff]) z
  · have hl := lt_of_not_ge hs
    refine ⟨z.1,.inr ⟨hl,(h.large hl).1,by simp [v',o,hs,coeff]⟩,?_⟩
    simpa using modulation_le (D:=16) (T:=1) (c:=0)
      (by norm_num) (by norm_num) (by norm_num) z

private lemma absorb_amplitude {α β U C v : ℝ} (m : ℕ) (z : ℝ × ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hu : 0 ≤ U) (hC : 0 < C)
    (hv : 1+|v| ≤ 16*(1+|z.1|)*(1+|z.2|)) :
    α * (C / ((1+|z.1|)^(m+2) * (1+|z.2|)^(m+2))) * β * U * (1+|v|)^m ≤
      α * β * U * (C*16^m) * pulseKernel z := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv m)
    (by positivity : 0 ≤ α * (C / ((1+|z.1|)^(m+2) * (1+|z.2|)^(m+2))) * β * U)).trans_eq ?_
  unfold pulseKernel
  simp only [pow_add,mul_pow]
  field_simp

private lemma paid_integral {T B U C : ℝ} (hT : 0 < T) (hB : 0 < B) (f : ℝ × ℝ → ℂ)
    (h : ∀ z, T * ‖f z‖ ≤ U * C * pulseKernel z) :
    ‖((T/B:ℝ):ℂ) * ∫ z, f z‖ ≤ B⁻¹ * (U * (C * ∫ z, pulseKernel z)) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hT hB)]
  have hn : ∀ z, ‖f z‖ ≤ U*C/T * pulseKernel z := by
    intro z
    rw [div_mul_eq_mul_div,le_div_iff₀ hT,mul_comm]
    exact h z
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (pulseKernel_integrable.const_mul (U*C/T)) (Eventually.of_forall hn))
      (div_pos hT hB).le).trans_eq ?_
  rw [integral_const_mul]
  field_simp

private lemma signed_phase {a : ℤ} (ha : a ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (ht : t = 1 ∨ t = -1) : -σ*a.sign*t = 1 ∨ -σ*a.sign*t = -1 := by
  have hs : a.sign = 1 ∨ a.sign = -1 :=
    (lt_or_gt_of_ne ha).symm.imp Int.sign_eq_one_of_pos Int.sign_eq_neg_one_of_neg
  rcases hσ with rfl | rfl <;> rcases ht with rfl | rfl <;>
    rcases hs with h | h <;> norm_num [h]

theorem energy_at (ε : ℝ) (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ EnergyAt ε m D FarLayer := by
  obtain ⟨C,hC,hbnd⟩ := Separate.amp_decay (m+2)
  refine ⟨C*16^m * ∫ z, pulseKernel z,
    mul_nonneg (by positivity) (integral_nonneg fun _ => by unfold pulseKernel; positivity), ?_⟩
  intro H M N Q R A K x F t S U P h hs hF hM ht hS hu hn hc hi hp a b α β hα hβ ha hb
  obtain ⟨T,σ,top,hT,rfl⟩ := hF
  let o := if x.L ≤ 16*H then some top else none
  let f (z : Outer) := amp o σ (dil Q R K z.1 z.2) (tau x M z.1.n)
  let g (z : Outer) (d : ℕ) (v : ℝ × ℝ) :=
    pulse x.L K (-σ*x.a.sign*t) (T*v.1+coeff o*v.2) (width M Q R/T)
      z.1.f (z.1.b*z.2) (z.1.n*z.1.w) d
  have he (z : Outer) (hz : z ∈ S ×ˢ U) (d : ℕ) (hd : d ∈ P) :=
    entry_integral h hs hT (hS _ (mem_product.mp hz).1)
      (hu (mem_product.mp hz).2) (d := d) ⟨(hp d hd).1,(hp d hd).2.1⟩
  rw [integrate_entries (S ×ˢ U) P ((T/width M Q R:ℝ):ℂ)
    (fun z d => entry x.J M (layer H M x T σ top) z.1 z.2 d) a b f g he]
  apply paid_integral hT.pos (width_pos h.fit)
  intro v
  let a' := fun z => a z * f z v
  have ha' : ∀ z ∈ S ×ˢ U, ‖a' z‖ ≤ α * (C / ((1+|v.1|)^(m+2)*(1+|v.2|)^(m+2))) := by
    intro z hz
    rw [show a' z = a z * f z v from rfl,norm_mul]
    exact mul_le_mul (ha z hz) (hbnd o σ hT.sign _
      (dil_mem h.fit (hS _ (mem_product.mp hz).1) (hu (mem_product.mp hz).2)) _ _)
      (norm_nonneg _) hα
  obtain ⟨v₀,hreg,hv⟩ := scale_rate hT v
  have ht' := signed_phase hs.ne hT.sign ht
  have hL : 0 < x.L := Int.natAbs_pos.mpr hs.ne
  refine (outer_cs h.fit hL hs.size hM ht ht' hS hu hn hc hi hp T v₀
    (T*v.1+coeff o*v.2) hT.pos hreg (by positivity) hβ ha' hb).trans ?_
  exact absorb_amplitude m v hα hβ (by unfold budget; positivity) hC hv

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrRowsBase
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset FIGold
open Wang2.Pack (Weight)
open JointTenth.Variance (Physical Scale)
open scoped Classical

namespace MR.Row

variable {H M N Q R : ℕ} {x : Shell} {B α : Weight} {S : Finset ℕ} {w : Rows}

theorem ranges (hp : Physical H 2 M N B α) : 2*M ≤ H ∧ 2*N ≤ H := by
  have hn := hp.short
  have hm := hp.order
  exact ⟨((Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans_eq
    (Nat.mul_comm _ _)).trans hp.upper,
    (Nat.mul_le_mul_right N (show 2 ≤ M by omega)).trans hp.upper⟩

theorem rectangle (h : Rect H M N x B α) (q : ℕ) :
    centered H x.J q (α * B) = r4Rect x.J M N B α q := by
  obtain ⟨hM,hN⟩ := ranges h.phys
  have ho := h.short.odd (even_iff_two_dvd.mpr (dvd_mul_right 2 x.L))
  have hprod := h.phys.inside
  have hA := h.phys.right
  have hB := h.phys.left
  have hs : (Ioc M (2*M)).filter Odd ⊆ Ioc 0 H := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu.trans hM⟩
  have ht : Ioc N (2*N) ⊆ Ioc 0 H := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu.trans hN⟩
  let W (v : ℕ) := if v < H ∧ Odd v then hbKernel x.J q v else 0
  have he : centered H x.J q (B * α) = ∑ v ∈ Ioc 0 H, (B*α) v * W v := by
    unfold centered W
    simp only [mul_ite,mul_zero,← sum_filter]
    congr 1
    ext v
    simp only [mem_filter,mem_Ico,mem_Ioc,Nat.odd_iff]
    omega
  rw [mul_comm α B,he,hb_unfold H B α W (fun n hn => by simp [W,not_lt.mpr hn.le]),
    ← sum_subset hs]
  · refine sum_congr rfl fun m hm => ?_
    rw [← sum_subset ht]
    · refine sum_congr rfl fun n _ => ?_
      by_cases ha : α n = 0
      · simp [ha]
      by_cases hb : B m = 0
      · simp [hb]
      have hmn := Nat.odd_mul.mpr ⟨(mem_filter.mp hm).2,ho n ha⟩
      simp [W,hprod n m ha hb,hmn]
    · intro n _ hn
      have ha : α n = 0 := by_contra fun h => hn (hA n h)
      simp [ha]
  · intro m _ hm
    refine sum_eq_zero fun n _ => ?_
    by_cases hb : B m = 0
    · simp [hb]
    have hmo : ¬ Odd m := fun h => hm (mem_filter.mpr ⟨hB m hb,h⟩)
    simp [W,Nat.odd_mul,hmo]

def entry (H N R : ℕ) (x : Shell) (α : Weight) (w : Rows) (z : ℕ × ℕ) : ℂ :=
  moveInner H x.J N R α (w z.1) 1 0 z.2 z.1 1

def adjusted (H N R : ℕ) (x : Shell) (α : Weight) (w : Rows) (z : ℕ × ℕ) : ℂ :=
  moveInner5 H x.J N R α (w z.1) 1 0 z.2 z.1 1

theorem expand (h : Rect H M N x B α) (w : Rows) (b R : ℕ) :
    (∑ r ∈ r4Rs H R, w b 1 r * (centered H x.J (b*r) (α*B) : ℂ)) =
      ∑ m ∈ r4MS M, (B m : ℂ) * entry H N R x α w (b,m) := by
  simp only [rectangle h, r4Rect, Complex.ofReal_sum, Complex.ofReal_mul,
    r3_hbKernel_cast, mul_sum, entry, moveInner, Nat.mod_one,
    ite_true, mul_one, r4MS]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  rw [ite_eq_left (And.intro (Nat.coprime_one_right n) (Nat.coprime_one_right (b*r)))]
  ring

def outer (B : Weight) (z : ℕ × ℕ) := (z.1.divisors.card : ℝ)^2 * |B z.2|

theorem cauchy (h : Rect H M N x B α) (R : ℕ) (S : Finset ℕ) (w : Rows) :
    cellCost H R S w (fun q => centered H x.J q (α * B)) ^ 2 ≤
      (∑ z ∈ S ×ˢ r4MS M, outer B z ^ 2) *
      (∑ z ∈ S ×ˢ r4MS M, ‖entry H N R x α w z‖ ^ 2) := by
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq (S ×ˢ r4MS M)
    (outer B) (fun z => ‖entry H N R x α w z‖))
  unfold cellCost
  apply pow_le_pow_left₀ (sum_nonneg fun b _ => by positivity)
  rw [sum_product]
  refine sum_le_sum fun b _ => ?_
  rw [expand h w b R]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  rfl

end MR.Row
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrRows
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter FIGold
open Wang2.Pack (Weight save)
open JointTenth.Variance (Physical Scale)
open BB.Move (weight weight_nonneg weight_one)
open scoped Classical

namespace MR
namespace Row

variable {H M N Q R : ℕ} {x : Shell} {B α : Weight} {S : Finset ℕ} {w : Rows}

theorem divisor_energy (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H) (j : ℕ) :
    (∑ b ∈ S, ((b.divisors.card : ℝ)^j)^2) ≤
      (Q:ℝ) * (Real.log H)^r4EnergyPow j := by
  have hQ := hs.qsmall.trans ((Nat.le_mul_of_pos_left N
    (show 0 < M by have := h.phys.order; have := h.phys.short; omega)).trans h.phys.upper)
  have ht : S ⊆ Ioc 0 (2*Q) := by
    intro b hb
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hw.band b hb)
    exact mem_Ioc.mpr ⟨hs.qpos.trans_le h₁,h₂.le⟩
  exact r4_L2 (j := j) hs.qpos hQ ht hl (fun b => (b.divisors.card:ℝ)^j)
    (fun b _ => pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ Real.log H)) _)
    (fun _ _ => by positivity)

def price := r4EnergyPow 2 + r4EnergyPow 7

theorem outer_energy (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H) :
    (∑ z ∈ S ×ˢ r4MS M, outer B z ^ 2) ≤ (M:ℝ)*Q*(Real.log H)^price := by
  have hm := h.phys.short.trans h.phys.order
  have hms : r4MS M ⊆ Ioc 0 (2*M) :=
    (filter_subset _ _).trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hh := r4_L2 (j := 7) (by omega : 0 < M) (ranges h.phys).1 hms hl
    (fun m => |B m|) (fun m _ => h.phys.longWeight m) (fun _ _ => abs_nonneg _)
  have hq := divisor_energy h hs hw hl 2
  have hl₀ := Real.log_natCast_nonneg H
  refine le_trans ?_ ((mul_le_mul hq hh (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq ?_)
  · rw [sum_product, sum_mul_sum]
    exact le_of_eq (sum_congr rfl fun b _ => sum_congr rfl fun m _ => mul_pow _ _ _)
  · rw [price,pow_add]
    ring

theorem row_mass (h : Rect H M N x B α) :
    r5RowMass N α 1 0 ≤ (N:ℝ) * Real.log H := by
  simp only [r5RowMass,Nat.mod_one,ite_true]
  refine (sum_le_sum fun n _ => h.bound n).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*N-N=N by omega]

def LossAt (H p : ℕ) : Prop :=
  ∀ (R b m : ℕ) (ell : Right), R4Lambda 1 1 R H ell →
    0 < R → 2*R ≤ H → 0 < b → 0 < m → m ≤ H →
    r5Loss H R 1 b m ell ^ 2 ≤ ((Real.log H)^p)⁻¹

theorem eventually_loss (p : ℕ) : ∀ᶠ H : ℕ in atTop, LossAt H p := by
  filter_upwards [r5_loss_le 1 p,eventually_gt_atTop 0] with H ht hH R b m ell he hr hu hb hm hmH
  simpa using ht 1 R 1 b m ell he (center_one hH) hr hu hb hm hmH

theorem difference {p : ℕ} (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (ht : LossAt H p) {b m : ℕ} (hb : b ∈ S) (hm : m ∈ r4MS M) :
    ‖entry H N R x α w (b,m) - adjusted H N R x α w (b,m)‖^2 ≤
      ((N:ℝ)*Real.log H)^2 * ((Real.log H)^p)⁻¹ *
        ((b.divisors.card:ℝ)/(Q:ℝ))^2 := by
  have hQ := (mem_Ico.mp (hw.band b hb)).1
  have hb₀ := hs.qpos.trans_le hQ
  have hmH := (mem_Ioc.mp (mem_filter.mp hm).1).2.trans (ranges h.phys).1
  have he := ht R b m (w b) (hw.lambda hb) hs.rpos hs.cap hb₀ (mem_filter.mp hm).2.pos hmH
  have hφ : (b.totient:ℝ)⁻¹ ≤ (b.divisors.card:ℝ)/(Q:ℝ) :=
    (reciprocal_totient_le_divisor_card_div hb₀).trans
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hs.qpos)
        (by exact_mod_cast hQ))
  have hx := move_row_cancel H x.J N R α (w b) (⟨1,0⟩,m,b,1)
  change entry H N R x α w (b,m) - adjusted H N R x α w (b,m) =
    r4Inner H N R α (w b) 1 0 m b 1 - r5Inner H N R α (w b) 1 0 m b 1 at hx
  rw [hx]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (r5_row_error H N R α (w b) 1 0 m b 1 (by simpa using hb₀)) 2).trans ?_
  rw [mul_one,div_eq_mul_inv,mul_pow,mul_pow]
  have hl₀ := Real.log_natCast_nonneg H
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (r5_row_mass_nonneg _ _ _ _) (row_mass h) 2)
      he (sq_nonneg _) (sq_nonneg _))
    (pow_le_pow_left₀ (by positivity) hφ 2) (sq_nonneg _) (by positivity)

theorem difference_energy {p : ℕ} (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H)
    (ht : LossAt H (p + r4EnergyPow 1 + 2)) :
    (∑ z ∈ S ×ˢ r4MS M, ‖entry H N R x α w z - adjusted H N R x α w z‖^2) ≤
      r4V0 H M N Q 1 p := by
  let C := ((N:ℝ)*Real.log H)^2 * ((Real.log H)^(p + r4EnergyPow 1 + 2))⁻¹
  have hL : 0 < Real.log H := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hQ : (0:ℝ) < Q := by exact_mod_cast hs.qpos
  have hcard : ((r4MS M).card : ℝ) ≤ M := by
    have he : (r4MS M).card ≤ M := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc]
      omega
    exact_mod_cast he
  have hq := divisor_energy h hs hw hl 1
  simp only [pow_one] at hq
  calc
    _ ≤ ((r4MS M).card : ℝ) * C * (∑ b ∈ S, (b.divisors.card:ℝ)^2) / (Q:ℝ)^2 := by
      rw [sum_product,mul_sum,sum_div]
      refine sum_le_sum fun b hb => ?_
      refine (sum_le_sum fun m hm => difference h hs hw ht hb hm).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,div_pow]
      unfold C
      ring
    _ ≤ (M:ℝ) * C * ((Q:ℝ)*(Real.log H)^r4EnergyPow 1) / (Q:ℝ)^2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hcard hC) hq
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [r4V0,Nat.cast_one,mul_one]
      unfold C
      rw [pow_add,pow_add]
      field_simp

theorem adjusted_energy (H M N R : ℕ) (x : Shell) (α : Weight) (S : Finset ℕ) (w : Rows) :
    (∑ z ∈ S ×ˢ r4MS M, ‖adjusted H N R x α w z‖^2) ≤
      smoothCost H M N R x α S w := by
  have hs : r4MS M ⊆ r5MS M := fun m hm => by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  rw [sum_product]
  refine sum_le_sum fun b _ => ?_
  simp only [BB.Move.moveSmoothBlock,range_one,sum_singleton]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun m _ _ => mul_nonneg (weight_nonneg M m) (sq_nonneg _)))
  exact le_of_eq (sum_congr rfl fun m hm => by rw [weight_one hm,one_mul]; rfl)

theorem variance {p : ℕ} (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H)
    (ht : LossAt H (p + r4EnergyPow 1 + 2))
    (hg : smoothCost H M N R x α S w ≤ r4V0 H M N Q 1 p) :
    (∑ z ∈ S ×ˢ r4MS M, ‖entry H N R x α w z‖^2) ≤ 4*r4V0 H M N Q 1 p := by
  have ha := (adjusted_energy H M N R x α S w).trans hg
  have hb := difference_energy h hs hw hl ht
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  let u := entry H N R x α w z
  let v := adjusted H N R x α w z
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add u v) 2).trans
    (by nlinarith only [sq_nonneg (‖u-v‖-‖v‖)])

def target (p : ℕ) := price + 2*p + 2

theorem cost {p : ℕ} (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H)
    (ht : LossAt H (target p + r4EnergyPow 1 + 2))
    (hg : smoothCost H M N R x α S w ≤ r4V0 H M N Q 1 (target p)) :
    cellCost H R S w (fun q => centered H x.J q (α * B)) ≤ save H p := by
  have hL : 0 < Real.log H := by linarith
  have hQ : (0:ℝ) < Q := by exact_mod_cast hs.qpos
  apply le_of_sq_le_sq _ (by unfold save; positivity)
  refine (cauchy h R S w).trans ?_
  refine (mul_le_mul (outer_energy h hs hw hl) (variance h hs hw hl ht hg)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  have ha := r4_absorb hQ (show (0:ℝ) < 1 by norm_num) (Nat.cast_nonneg M)
    (Nat.cast_nonneg N) (by exact_mod_cast h.phys.upper : (M:ℝ)*N ≤ H) hl price p
  rw [mul_one] at ha
  rw [mul_left_comm _ (4:ℝ),r4V0,Nat.cast_one,target]
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by unfold save; ring)

end Row

theorem cell_of_smooth {ε : ℝ} (h : SmoothBound ε) : CellBound ε := by
  intro p
  obtain ⟨u, hu⟩ := h (Row.target p)
  refine ⟨u, ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hu,hlog.eventually_ge_atTop 2,
    ht.eventually (Row.eventually_loss (Row.target p + r4EnergyPow 1 + 2))]
    with k hg hl he H x hx M N B α hr hb Q R A K hp S w hw hz
  exact Row.cost hr hp.scale hw hl he (hg x hx M N B α hr hb Q R A K hp S w hw hz)

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecScale
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus Finset Filter
noncomputable section
namespace MR.First
open MR.Rates

structure Physical (ε : ℝ) (H F C K : ℕ) (B : ℝ) : Prop where
  fp : 0 < F
  fh : F ≤ H
  kp : 0 < K
  kh : K ≤ H
  cp : 0 < C
  ch : C ≤ H
  bp : 0 < B
  bk : B ≤ K
  lo : (H:ℝ)*F*B ≤ 10^7*(C:ℝ)^2
  hi : (C:ℝ)^2 ≤ 2*H*F*B
  eb : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B
  level : (2*(K:ℝ))^2 ≤ (H:ℝ)^(1/2:ℝ)
  diag : (H:ℝ)^(0.00014+0.60*ε:ℝ)*F*B ≤ K
  dual : (K:ℝ)*Real.sqrt F ≤ (H:ℝ)^(0.24694-0.675*ε:ℝ)
  cov : (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C
  clo : (H:ℝ)^(0.4998:ℝ) ≤ C

variable {ε : ℝ}

private theorem balance {H M N Q R A K : ℕ}
    (h : Fit ε H M N Q R A K) (hf : 0 < N/Q) :
    (H:ℝ)*(N/Q:ℕ)*((Q:ℝ)*R^2/M) ≤ 10^7*((N*R:ℕ):ℝ)^2 ∧
    ((N*R:ℕ):ℝ)^2 ≤ 2*H*(N/Q:ℕ)*((Q:ℝ)*R^2/M) := by
  have hm : (0:ℝ) < M := by exact_mod_cast h.mp
  have hf₁ : ((N/Q:ℕ):ℝ)*Q ≤ N := by exact_mod_cast Nat.div_mul_le_self N Q
  have hf₂ : (N:ℝ) ≤ 2*(N/Q:ℕ)*Q := by
    have h' := Nat.le_mul_of_pos_left Q hf
    have h'' := Nat.lt_div_mul_add (a:=N) h.qp
    exact_mod_cast (show N ≤ 2*(N/Q)*Q by rw [mul_assoc]; omega)
  have hl₁ : (H:ℝ) ≤ 10^7*M*N := by exact_mod_cast h.ml
  have hl₂ : (M:ℝ)*N ≤ H := by exact_mod_cast h.mu
  rw [← mul_div_assoc,div_le_iff₀ hm,← mul_div_assoc,le_div_iff₀ hm]
  push_cast
  constructor
  · calc
      _ = (H:ℝ)*(((N/Q:ℕ):ℝ)*Q)*(R:ℝ)^2 := by ring
      _ ≤ (10^7*(M:ℝ)*N)*N*(R:ℝ)^2 := by gcongr
      _ = _ := by ring
  · calc
      _ = ((M:ℝ)*N)*N*(R:ℝ)^2 := by ring
      _ ≤ (H:ℝ)*(2*(N/Q:ℕ)*Q)*(R:ℝ)^2 := by gcongr
      _ = _ := by ring

private theorem diag_gain {H M N Q R A K : ℕ} [R6Large H]
    (h : Fit ε H M N Q R A K) {F : ℕ} {B : ℝ} (hb : 0 < B)
    (hbal : (H:ℝ)*F*B ≤ 10^7*((N*R:ℕ):ℝ)^2) :
    (H:ℝ)^(0.00014+0.60*ε:ℝ)*F*B ≤ K := by
  have ht := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).of_le
    (by norm_num : (0:ℝ) ≤ 10^7) (by norm_num)
  have hc := (r6_up (H:=H) h.np).times (r6_up h.rp)
  have hu := (ht.times (hc.power 2)).of_le (show (0:ℝ) ≤ H*F*B by positivity)
    (by simpa only [Nat.cast_mul] using hbal)
  have hq : (H:ℝ)^(1:ℝ) ≤ H := by simp
  have ht' := ((r6_exact H (0.00014+0.60*ε)).times (hu.over hq)).raise
    (b:=r6Log H K) (by norm_num [r6ι]; linarith only [h.diag])
  have hpos : (0:ℝ) < H := r6_pos
  calc
    _ = (H:ℝ)^((0.00014+0.60*ε:ℝ))*((H:ℝ)*F*B/H) := by field_simp
    _ ≤ _ := ht'.le.trans_eq (r6_log_eq h.kp)

private theorem cov_gain {H C F : ℕ} [R6Large H] {B : ℝ} (hb : 0 < B)
    (hf : 0 < F) (hmin : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B)
    (hbal : (H:ℝ)*F*B ≤ 10^7*(C:ℝ)^2) :
    (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C ∧ (H:ℝ)^(0.4998:ℝ) ≤ C := by
  have ht := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).of_le
    (by norm_num : (0:ℝ) ≤ 10^7) (by norm_num)
  have hs : (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 10^7)
    have hu := (ht.times ((r6_exact H 0.4999).power 2)).raise
      (b:=1) (by norm_num [r6ι])
    calc
      _ = (10^7*((H:ℝ)^(0.4999:ℝ))^2) * (F*B) := by ring
      _ ≤ (H:ℝ) * (F*B) := mul_le_mul_of_nonneg_right
        (hu.le.trans_eq (Real.rpow_one _)) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact hbal
  have hmin' : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (F:ℝ)*B :=
    hmin.trans (le_mul_of_one_le_left hb.le (by exact_mod_cast hf))
  have hrt : (H:ℝ)^(-(0.0001:ℝ)) ≤ Real.sqrt ((F:ℝ)*B) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq,← Real.rpow_add r6_pos]
    exact (r6_mono (by norm_num : -(0.0001:ℝ)+ -0.0001 ≤ -(1/10000000))).trans hmin'
  refine ⟨hs,le_trans ?_ hs⟩
  rw [show (0.4998:ℝ) = 0.4999 + -0.0001 by norm_num,Real.rpow_add r6_pos]
  exact mul_le_mul_of_nonneg_left hrt (by positivity)

theorem physical {H M N Q R A K : ℕ} [hH : R6Large H]
    (he : 0 < ε) (h : Fit ε H M N Q R A K)
    (hB : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M) :
    Physical ε H (N/Q) (N*R) K ((Q:ℝ)*R^2/M) := by
  have hpos : (0:ℝ) < H := r6_pos
  have hq : Q ≤ N := by
    have hq' := r6_mono (H:=H) (show r6Log H Q ≤ r6Log H N by linarith only [h.qhi])
    rw [r6_log_eq h.qp,r6_log_eq h.np] at hq'
    exact_mod_cast hq'
  have hf := Nat.div_pos hq h.qp
  have hb : 0 < (Q:ℝ)*R^2/M := (Real.rpow_pos_of_pos hpos _).trans_le hB
  obtain ⟨hbal,hhi⟩ := balance h hf
  have hdiag := diag_gain h hb hbal
  have hcov := cov_gain hb hf hB hbal
  have hBK : (Q:ℝ)*R^2/M ≤ K := by
    apply le_trans _ hdiag
    exact le_mul_of_one_le_left hb.le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hH.large.le (by positivity)) (by exact_mod_cast hf))
  have hlev : r6Log H K ≤ 0.24694 := by linarith only [h.qhi,h.dual,he]
  have hku := (r6_up h.kp).raise (H:=H) hlev
  have hfu : R6Up H (N/Q:ℕ) (r6Log H N - r6Log H Q) := by
    refine ((r6_up h.np).over (r6_log_eq h.qp).le).of_le (by positivity) ?_
    rw [le_div_iff₀ (by exact_mod_cast h.qp : 0 < (Q:ℝ))]
    exact_mod_cast Nat.div_mul_le_self N Q
  have ht := (r6_up h.np).times (H:=H) (r6_up h.rp)
  refine ⟨hf,(Nat.div_le_self _ _).trans
      ((Nat.le_mul_of_pos_left _ h.mp).trans h.mu),h.kp,?_,Nat.mul_pos h.np h.rp,?_,
      hb,hBK,hbal,hhi,hB,?_,hdiag,?_,hcov.1,hcov.2⟩
  · exact_mod_cast (hku.raise (b:=1) (by norm_num)).le.trans_eq (Real.rpow_one _)
  · exact_mod_cast (ht.raise (b:=1) (by linarith only [h.total])).le.trans_eq (Real.rpow_one _)
  · have htwo := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
    exact (((htwo.times hku).power 2).raise (by norm_num [r6ι])).le
  · exact (((r6_up h.kp).times hfu.root).raise (by linarith only [h.dual])).le

structure Window (ε : ℝ) (H X L : ℕ) (T U : ℝ) : Prop where
  epos : 0 < ε
  esmall : ε < 1/10
  lp : 0 < L
  lh : L ≤ X
  xh : H ≤ X
  xu : (X:ℝ) = U*H
  u₀ : 1 ≤ U
  ub : R6Up H U (0.30*ε)
  tl : (H:ℝ)^(-(1/10^18:ℝ)) ≤ T
  tu : T ≤ U
  lo : (L:ℝ)*10^7 ≤ (X:ℝ)^(1/10^9:ℝ)*T*H

theorem windows (he : 0 < ε) (he' : ε < 1/10) :
    ∀ᶠ H : ℕ in atTop, ∀ {L : ℕ}, 0 < L → (L:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ) →
      ∀ (T v v' : ℝ),
      ((L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
        (16*H < L ∧ T = (L:ℝ)/H ∧ v' = T*v)) →
      ∃ (X : ℕ) (U v₀ : ℝ), Window ε H X L T U ∧ v' = U*v₀ ∧ |v₀| ≤ |v| := by
  have htmp (b : ℝ) (hb : 0 < b) (c : ℝ) :
      ∀ᶠ H : ℕ in atTop, c ≤ (H:ℝ)^b :=
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [r6_large,htmp _ (by positivity : (0:ℝ) < 0.30*ε) 16,
    htmp _ (by norm_num : (0:ℝ) < 1/10^10) (16*10^7)] with H hH hε hd
  intro L hl hL T v v' hw
  have hh : (0:ℝ) < H := r6_pos
  have hle {X : ℕ} (hx : H ≤ X) : (16:ℝ)*10^7 ≤
      (X:ℝ)^(1/10^9:ℝ)*(H:ℝ)^(-(1/10^18:ℝ)) := by
    refine hd.trans ((r6_mono (H:=H) (show (1:ℝ)/10^10 ≤ 1/10^9 + -(1/10^18) by
      norm_num)).trans ?_)
    rw [Real.rpow_add hh]
    gcongr
  rcases hw with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃⟩
  · refine ⟨16*H,16,v/16,⟨he,he',hl,h₁,by omega,by push_cast; ring,by norm_num,
      ⟨by norm_num,hε⟩,h₂,h₃,?_⟩,?_,?_⟩
    · calc
        _ ≤ 16*(H:ℝ)*10^7 := by gcongr; exact_mod_cast h₁
        _ = 16*10^7*(H:ℝ) := by ring
        _ ≤ ((16*H:ℕ):ℝ)^(1/10^9:ℝ)*(H:ℝ)^(-(1/10^18:ℝ))*H :=
          mul_le_mul_of_nonneg_right (hle (by omega)) hh.le
        _ ≤ _ := by gcongr
    · rw [h₄]; ring
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
      exact div_le_self (abs_nonneg _) (by norm_num)
  · have hLH : H ≤ L := by omega
    have hu : 1 ≤ T := by
      rw [h₂, one_le_div hh]
      exact_mod_cast hLH
    have hx : (L:ℝ) = T*H := by rw [h₂,div_mul_cancel₀ _ hh.ne']
    have hb : T ≤ (H:ℝ)^(0.30*ε:ℝ) := by
      rw [h₂,div_le_iff₀ hh,mul_comm]
      simpa only [Real.rpow_add hh,Real.rpow_one] using hL
    have h0 : (H:ℝ)^(-(1/10^18:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hH.large.le (by norm_num)
    refine ⟨L,T,v,⟨he,he',hl,le_rfl,hLH,hx,hu,⟨zero_le_one.trans hu,hb⟩,
      h0.trans hu,le_rfl,?_⟩,h₃,le_rfl⟩
    have hcap : (10:ℝ)^7 ≤ (L:ℝ)^(1/10^9:ℝ) := by
      refine (show (10:ℝ)^7 ≤ 16*10^7 by norm_num).trans ((hle hLH).trans ?_)
      exact mul_le_of_le_one_right (by positivity) h0
    calc
      _ = (10:ℝ)^7*T*H := by rw [hx]; ring
      _ ≤ _ := by gcongr

namespace Window
variable {H X L F C K : ℕ} {T U B : ℝ}
    (a : Window ε H X L T U)
include a

theorem up : 0 < U := zero_lt_one.trans_le a.u₀

theorem tp [R6Large H] : 0 < T := (Real.rpow_pos_of_pos r6_pos _).trans_le a.tl

theorem xu_bound [R6Large H] : R6Up H X (1+0.30*ε) := by
  have h : R6Up H (H:ℝ) 1 := ⟨by positivity, by simp⟩
  rw [a.xu, mul_comm]
  exact h.times a.ub

theorem xt [R6Large H] : U ≤ X := by
  rw [a.xu]
  exact le_mul_of_one_le_right a.up.le (R6Large.large (H:=H)).le

theorem scaled [hH : R6Large H] (p : Physical ε H F C K B) :
    Scales X L F C K (B/T) U := by
  have hh : (0:ℝ) < H := r6_pos
  have hx : (H:ℝ) ≤ X := by exact_mod_cast a.xh
  have hu := a.up
  have ht := a.tp
  have hb := p.bp
  have hbt : 0 < B/T := by positivity
  have hub : U*(B/T) ≤ K := by
    have hᵤ := (a.ub.over a.tl).raise (b:=0.00014+0.60*ε) (by linarith only [a.epos])
    calc
      _ = U/T*B := by ring
      _ ≤ (H:ℝ)^(0.00014+0.60*ε:ℝ)*B :=
        mul_le_mul_of_nonneg_right hᵤ.le hb.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (show (1:ℝ) ≤ F by exact_mod_cast p.fp)) hb.le).trans p.diag
  have hub' : B ≤ U*(B/T) := by
    rw [← mul_div_assoc,le_div_iff₀ ht,mul_comm U]
    exact mul_le_mul_of_nonneg_left a.tu hb.le
  refine ⟨a.lp,a.lh,p.fp,p.fh.trans a.xh,p.kp,p.kh.trans a.xh,p.cp,p.ch.trans a.xh,
    hbt,(le_mul_of_one_le_left hbt.le a.u₀).trans hub,?_,?_,?_,?_,a.u₀,a.xt,hub,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<10^7)
    calc
      _ = ((L:ℝ)*10^7)*F*B/T := by ring
      _ ≤ (((X:ℝ)^(1/10^9:ℝ)*T*H)*F*B)/T := by gcongr ?_ * (F:ℝ) * B / T; exact a.lo
      _ = (X:ℝ)^(1/10^9:ℝ)*((H:ℝ)*F*B) := by field_simp
      _ ≤ (X:ℝ)^(1/10^9:ℝ)*(10^7*(C:ℝ)^2) := mul_le_mul_of_nonneg_left p.lo (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ 2*(H:ℝ)*F*B := p.hi
      _ ≤ 2*(H:ℝ)*F*(U*(B/T)) := by gcongr
      _ = 2*(X:ℝ)*F*(B/T) := by rw [a.xu]; ring
      _ ≤ _ := by gcongr; norm_num
  · have heb := p.eb
    rw [Real.rpow_neg hh.le,inv_le_iff_one_le_mul₀' (by positivity)] at heb
    rw [mul_assoc,← Real.rpow_mul_natCast (by positivity)]
    refine heb.trans ?_
    norm_num
    gcongr
  · have heb := p.eb
    rw [Real.rpow_neg hh.le,inv_le_iff_one_le_mul₀' (by positivity)] at heb
    rw [a.xu,mul_comm U,mul_assoc]
    have hpow := (r6_mono (H:=H) (show (1:ℝ)/10000000 ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _)
    exact heb.trans (mul_le_mul hpow hub' hb.le hh.le)
  · have h₁ : 1 ≤ (X:ℝ)^(1/10^9:ℝ) * K :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (hH.large.le.trans hx) (by norm_num))
        (by exact_mod_cast p.kp)
    have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
    linarith only [h₁,h₂]
  · exact p.level.trans (Real.rpow_le_rpow hh.le hx (by norm_num))

end Window
end MR.First
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecPrice
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace MR.First

structure Price (H X F C K γ : ℕ) (b U T : ℝ) : Prop where
  zero : T^2 * ((X:ℝ)^(1/100000:ℝ)*F*((C:ℝ)*(U*b)*γ/K+(U*b)^2)) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  mixed : T^2 * ((X:ℝ)^(1/4+4/100000:ℝ)*Real.sqrt K*F*b) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  both : T^2 * ((X:ℝ)^(1/10^8:ℝ)*F*K) ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ
  full : T^2 * ((X:ℝ)^(1/4+7/100000:ℝ)*Real.sqrt U*F*K*Real.sqrt b*Real.sqrt γ) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  tail : T^2 * (U^4 * (X:ℝ)^(-(10:ℝ))) ≤
    (C:ℝ)/K*((H:ℝ)^(-(3/100000:ℝ))*C*γ)

variable {ε : ℝ} {H X L F C K γ : ℕ} {B T U : ℝ}
  [hH : R6Large H] (a : Window ε H X L T U) (p : Physical ε H F C K B)
include a p

private theorem small_terms {D δ : ℝ} (hg : 0 < γ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 7/100000)
    (h : D ≤ (C:ℝ)*B*γ/K + (K:ℝ)^2) :
    (X:ℝ)^δ * U^2 * F * D ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ := by
  have hk : (0:ℝ) < K := by exact_mod_cast p.kp
  have hγ : (1:ℝ) ≤ γ := by exact_mod_cast hg
  let cap := (H:ℝ)^(0.00014+0.60*ε:ℝ)
  have hc : 0 < cap := Real.rpow_pos_of_pos r6_pos _
  have hd : cap*F*((C:ℝ)*B*γ/K) ≤ (C:ℝ)*γ := by
    rw [← mul_div_assoc,div_le_iff₀ hk]
    calc
      _ = (cap*F*B) * ((C:ℝ)*γ) := by ring
      _ ≤ (K:ℝ) * ((C:ℝ)*γ) := mul_le_mul_of_nonneg_right p.diag (by positivity)
      _ = _ := by ring
  have hsq : cap*F*(K:ℝ)^2 ≤ (C:ℝ)*γ := by
    have hu : R6Up H ((K:ℝ)*Real.sqrt F) (0.24694-0.675*ε) := ⟨by positivity,p.dual⟩
    have ht := ((r6_exact H (0.00014+0.60*ε)).times (hu.power 2)).raise
      (b:=0.4998) (by norm_num; linarith only [a.epos])
    calc
      _ = cap*((K:ℝ)*Real.sqrt F)^2 := by
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        ring
      _ ≤ C := ht.le.trans p.clo
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hγ
  have ht : (X:ℝ)^δ*U^2*2 ≤ (H:ℝ)^(-(3/100000:ℝ))*cap := by
    unfold cap
    rw [← Real.rpow_add r6_pos]
    have hx := a.xu_bound.realPower hδ
    have htwo := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
    refine (((hx.times (a.ub.power 2)).times htwo).raise ?_).le
    have hv : (1+0.30*ε)*δ ≤ (1+0.30*ε)*(7/100000) :=
      mul_le_mul_of_nonneg_left hδ' (by linarith only [a.epos])
    norm_num [r6ι]
    linarith only [hv,a.esmall]
  have hsum : cap*F*D ≤ 2*((C:ℝ)*γ) := by
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ cap*F)).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add hd hsq
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = (X:ℝ)^δ*U^2*(cap*F*D) := by ring
    _ ≤ (X:ℝ)^δ*U^2*(2*((C:ℝ)*γ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (X:ℝ)^δ*U^2*2*((C:ℝ)*γ) := by ring
    _ ≤ (H:ℝ)^(-(3/100000:ℝ))*cap*((C:ℝ)*γ) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

private theorem root_term :
    T^2 * ((X:ℝ)^(1/4+7/100000:ℝ)*Real.sqrt U*F*K*Real.sqrt (B/T)) ≤
      (H:ℝ)^(-(3/100000:ℝ))*C := by
  have hu := a.up
  have ht := a.tp
  have hb := p.bp
  have htu := a.tu
  have hs : T^2 * (Real.sqrt U * Real.sqrt (B/T)) ≤ U^2 * Real.sqrt B := by
    have he : Real.sqrt B = Real.sqrt T * Real.sqrt (B/T) := by
      rw [← Real.sqrt_mul ht.le,mul_div_cancel₀ _ ht.ne']
    calc
      _ = T * Real.sqrt U * Real.sqrt T * Real.sqrt B := by
        rw [he]
        linear_combination -T * Real.sqrt U * Real.sqrt (B/T) * Real.sq_sqrt ht.le
      _ ≤ U * Real.sqrt U * Real.sqrt U * Real.sqrt B := by gcongr
      _ = _ := by rw [mul_assoc U,Real.mul_self_sqrt hu.le]; ring
  have hd : R6Up H ((K:ℝ)*Real.sqrt F) (0.24694-0.675*ε) := ⟨by positivity,p.dual⟩
  have he := a.xu_bound.realPower (by norm_num : (0:ℝ) ≤ 1/4+7/100000)
  have hmax := (((he.times (a.ub.power 2)).times hd).raise
    (b:= -(3/100000:ℝ)+0.4999) (by norm_num; linarith only [a.esmall])).le
  calc
    _ = (X:ℝ)^(1/4+7/100000:ℝ)*F*K*(T^2*(Real.sqrt U*Real.sqrt (B/T))) := by ring
    _ ≤ (X:ℝ)^(1/4+7/100000:ℝ)*F*K*(U^2*Real.sqrt B) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (X:ℝ)^(1/4+7/100000:ℝ)*U^2*((K:ℝ)*Real.sqrt F)*Real.sqrt ((F:ℝ)*B) := by
      rw [Real.sqrt_mul (by positivity)]
      linear_combination -((X:ℝ)^(1/4+7/100000:ℝ))*U^2*K*Real.sqrt B *
        Real.sq_sqrt (show (0:ℝ) ≤ F by positivity)
    _ ≤ (H:ℝ)^(-(3/100000:ℝ)+0.4999)*Real.sqrt ((F:ℝ)*B) :=
      mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Real.rpow_add r6_pos,mul_assoc]
      exact mul_le_mul_of_nonneg_left p.cov (by positivity)

private theorem price_tail (hg : 0 < γ) :
    T^2 * (U^4*(X:ℝ)^(-(10:ℝ))) ≤ (C:ℝ)/K*((H:ℝ)^(-(3/100000:ℝ))*C*γ) := by
  have hK : (0:ℝ) < K := by exact_mod_cast p.kp
  have hC : (1:ℝ) ≤ C := by exact_mod_cast p.cp
  have hG : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have hp : (0:ℝ) < H := r6_pos
  have h₁ : (H:ℝ)^(-(1:ℝ)) ≤ (C:ℝ)/K := by
    rw [Real.rpow_neg hp.le,Real.rpow_one,← one_div]
    exact (one_div_le_one_div_of_le hK (by exact_mod_cast p.kh)).trans
      (div_le_div_of_nonneg_right hC hK.le)
  have hx := Real.rpow_le_rpow_of_nonpos hp (show (H:ℝ) ≤ X by exact_mod_cast a.xh)
    (by norm_num : -(10:ℝ) ≤ 0)
  have ht := a.tp
  have hu := a.up
  have htu := a.tu
  have hv := ((a.ub.power 6).times (r6_exact H (-10))).raise
    (b:= -(1:ℝ)+ -(3/100000)) (by norm_num; linarith only [a.esmall])
  calc
    _ ≤ U^2 * (U^4*(H:ℝ)^(-(10:ℝ))) := by gcongr
    _ = U^6 * (H:ℝ)^(-(10:ℝ)) := by ring
    _ ≤ (H:ℝ)^(-(1:ℝ)+ -(3/100000)) := hv.le
    _ = (H:ℝ)^(-(1:ℝ))*((H:ℝ)^(-(3/100000:ℝ))*1*1) := by
      rw [Real.rpow_add hp,mul_one,mul_one]
    _ ≤ _ := by gcongr

theorem Window.price (hg : 0 < γ) : Price H X F C K γ (B/T) U T := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast p.kp
  have hγ : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have ht := a.tp
  have hu := a.up
  have hb := p.bp
  have htu := a.tu
  have hbk := p.bk
  have hbk' := (a.scaled p).bk
  have hroot := root_term a p
  refine ⟨?_,?_,?_,?_,price_tail a p hg⟩
  · have he : T^2 * ((X:ℝ)^(1/100000:ℝ)*F*((C:ℝ)*(U*(B/T))*γ/K+(U*(B/T))^2)) =
        (X:ℝ)^(1/100000:ℝ)*F*
          ((T*U)*((C:ℝ)*B*γ/K)+U^2*B^2) := by
      field_simp
    rw [he]
    calc
      _ ≤ (X:ℝ)^(1/100000:ℝ)*F*
          ((U*U)*((C:ℝ)*B*γ/K)+U^2*B^2) := by gcongr
      _ = (X:ℝ)^(1/100000:ℝ)*U^2*F*((C:ℝ)*B*γ/K+B^2) := by ring
      _ ≤ _ := small_terms a p hg (by norm_num) (by norm_num)
        (add_le_add le_rfl (pow_le_pow_left₀ hb.le hbk _))
  · have hrt : Real.sqrt K*(B/T) ≤ (K:ℝ)*Real.sqrt (B/T) := by
      calc
        _ = Real.sqrt K * Real.sqrt (B/T) * Real.sqrt (B/T) := by
          rw [mul_assoc,Real.mul_self_sqrt (by positivity)]
        _ ≤ Real.sqrt K * Real.sqrt K * Real.sqrt (B/T) := by gcongr
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
    have hx : 1 ≤ (X:ℝ) := hH.large.le.trans (by exact_mod_cast a.xh)
    have hp : (X:ℝ)^(1/4+4/100000:ℝ) ≤ (X:ℝ)^(1/4+7/100000:ℝ) * Real.sqrt U :=
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/4+4/100000 ≤ 1/4+7/100000)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr a.u₀))
    calc
      _ = T^2 * ((X:ℝ)^(1/4+4/100000:ℝ)*F*(Real.sqrt K*(B/T))) := by ring
      _ ≤ T^2 * ((X:ℝ)^(1/4+7/100000:ℝ)*Real.sqrt U*F*((K:ℝ)*Real.sqrt (B/T))) := by
        gcongr T ^ 2 * (?_ * (F:ℝ) * ?_)
      _ ≤ _ := by
        rw [← mul_assoc _ (K:ℝ)]
        exact hroot.trans (le_mul_of_one_le_right (by positivity) hγ)
  · calc
      _ ≤ U^2 * ((X:ℝ)^(1/10^8:ℝ)*F*K) := by gcongr
      _ = (X:ℝ)^(1/10^8:ℝ)*U^2*F*K := by ring
      _ ≤ _ := small_terms a p hg (by norm_num) (by norm_num)
        ((le_self_pow₀ hk (by decide : 2 ≠ 0)).trans
          (le_add_of_nonneg_left (by positivity)))
  · have hrt : Real.sqrt γ ≤ γ :=
      (Real.sqrt_le_left (by positivity)).mpr (le_self_pow₀ hγ (by decide))
    rw [← mul_assoc]
    exact mul_le_mul hroot hrt (by positivity) (by positivity)

end MR.First
end
end
