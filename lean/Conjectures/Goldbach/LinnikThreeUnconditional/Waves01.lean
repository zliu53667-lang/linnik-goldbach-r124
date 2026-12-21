import Conjectures.Goldbach.LinnikThreeUnconditional.Arcs02
import Conjectures.Goldbach.LinnikThreeUnconditional.Square01
import Conjectures.Goldbach.LinnikThreeUnconditional.Density01
import Conjectures.Goldbach.LinnikThreeUnconditional.Basic03

-- R124Port.FejerMass
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
def spectrum (U : ℕ) (R : ℝ → ℝ) := ∑ l ∈ box U, coeff R l

set_option maxHeartbeats 1150000 in
theorem compression {D U : ℕ} {I : Finset ℕ} (R : ℝ → ℝ)
    (p : ∀ n ∈ I, 0 < n) (size : ∀ n ∈ I, D*n ≤ U) :
    mass D I R ≤ (Det.ceiling U:ℝ) * spectrum U R := by
  let v := (box U).sigma (fun l => l.divisors)
  let addr := fun t : ℕ × ℕ => (⟨t.1*t.2,t.2⟩ : Σ _ : ℕ, ℕ)
  let w := fun t : Σ _ : ℕ, ℕ => coeff R t.1
  unfold mass spectrum
  rw [← sum_product',mul_sum]
  refine le_trans (b:=∑ t ∈ v, w t) ?_ ?_
  · refine sum_push addr ?_ ?_ ?_ (fun _ _ => norm_nonneg _)
    · rintro ⟨j,n⟩ h
      obtain ⟨a,b⟩ := mem_product.mp h
      obtain ⟨l,t⟩ := mem_Icc.mp a
      have u : 0 < j*n := Nat.mul_pos l (p _ b)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨u,(Nat.mul_le_mul_right n t).trans (size _ b)⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,u.ne'⟩⟩
    · rintro ⟨j,n⟩ h ⟨k,m⟩ _ e
      have a : j*n = k*m := congrArg Sigma.fst e
      have b : n = m := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) e
      subst m
      rw [Nat.eq_of_mul_eq_mul_right (p n (mem_product.mp h).2) a]
    · rintro ⟨j,n⟩ _
      simp only [w,addr,Nat.cast_mul,le_refl]
  · unfold v
    rw [sum_sigma]
    apply sum_le_sum
    intro l hl
    simp only [w,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_sup
      (f:=fun i : ℕ => #i.divisors) hl)) (norm_nonneg _)

set_option maxHeartbeats 1150000 in
theorem masked_zero {s : Set ℝ} (hs : MeasurableSet s) {F : ℝ → ℂ} (hf : Continuous F) :
    coeff (masked s F) 0 ≤ ∫ x, ‖F x‖^2 ∂circle := by
  rw [zero,masked,integral_indicator hs,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact setIntegral_le_integral (on_circle (hf.norm.pow 2))
    (Eventually.of_forall fun _ => sq_nonneg _)

set_option maxHeartbeats 1150000 in
theorem phase_integral {s : Set ℝ} (hs : MeasurableSet s) (F A : ℝ → ℂ) :
    ‖∫ x, test s F A x * A x ∂circle‖ = ∫ x in s, ‖F x‖ * ‖A x‖ ∂circle := by
  have e (x : ℝ) : test s F A x * A x =
      ↑(s.indicator (fun y => ‖F y‖ * ‖A y‖) x) := by
    by_cases hx : x ∈ s
    · rw [test,Set.indicator_of_mem hx,Set.indicator_of_mem hx,mul_assoc,phase_identity]
      simp
    · simp [hx,test]
  simp_rw [e]
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (Set.indicator_nonneg (fun _ _ => by positivity))),
    integral_indicator hs]

end
end R124.Paper.Fejer
end

-- R124Port.FejerRows
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
def dyad (Z : ℕ) := Ioc Z (2*Z)
set_option maxHeartbeats 1150000 in
def gap (y : ℝ) := |y-(round y:ℝ)|
set_option maxHeartbeats 1150000 in
def neighbourhood (j : ℕ) (u : ℝ) := {x : ℝ | gap (j*x) ≤ u}
set_option maxHeartbeats 1150000 in
def window (s : Set ℝ) (F : ℝ → ℂ) (j : ℕ) (u : ℝ) :=
  ∫ x in s ∩ neighbourhood j u, ‖F x‖^2 ∂circle

set_option maxHeartbeats 1150000 in
theorem meas_neighbourhood (j : ℕ) (u : ℝ) : MeasurableSet (neighbourhood j u) :=
  by
    have e : neighbourhood j u = ⋃ a : ℤ, {x : ℝ | |j*x-a| ≤ u} := by
      ext x;rw [Set.mem_iUnion]
      change |j*x-↑(round (j*x))| ≤ u ↔ ∃ a : ℤ, |j*x-a| ≤ u
      refine ⟨fun h => ⟨round (j*x),h⟩,?_⟩
      rintro ⟨a,h⟩
      exact (round_le ((j:ℝ)*x) a).trans h
    rw [e]
    apply MeasurableSet.iUnion
    intro a
    have ht : Continuous (fun x : ℝ => |j*x-a|) := by have r124Fact0 := @osc_cont; fun_prop
    exact measurableSet_le ht.measurable measurable_const

set_option maxHeartbeats 1150000 in
theorem dyad_card (Z : ℕ) : (dyad Z).card = Z := by rw [dyad,Nat.card_Ioc];omega

set_option maxHeartbeats 1150000 in
def geom (I : Finset ℕ) (j : ℤ) (x : ℝ) := ∑ n ∈ I, osc (j*n) x
set_option maxHeartbeats 1150000 in
theorem geom_cont (I : Finset ℕ) (j : ℤ) : Continuous (geom I j) := by
  unfold geom;have r124Fact0 := @osc_cont; fun_prop

set_option maxHeartbeats 1150000 in
theorem geom_dyad (Z j : ℕ) (x : ℝ) :
    ‖geom (dyad Z) j x‖ = ‖Major.dirichlet Z (j*x)‖ := by
  have eq : geom (dyad Z) j x =
      osc ((j:ℤ)*Z) x * Major.dirichlet Z (j*x) := by
    have a : (∑ n ∈ dyad Z, osc ((j:ℤ)*n) x) =
        ∑ n ∈ box Z, osc ((j:ℤ)*(↑(n+Z:ℕ))) x := by
      rw [dyad,Major.box_ioc,← Ico_add_one_add_one_eq_Ioc,← Ico_add_one_add_one_eq_Ioc,
         sum_Ico_add' (fun n : ℕ => osc ((j:ℤ)*n) x)]
      rw [show 0+1+Z = Z+1 by omega,show Z+1+Z = 2*Z+1 by omega]
    rw [geom,a,Major.dilation,mul_sum]
    apply sum_congr rfl;intro n _
    rw [Nat.cast_add,mul_add,osc_add,Nat.cast_mul,mul_comm]
  rw [eq,norm_mul,osc_norm,one_mul]

set_option maxHeartbeats 1150000 in
theorem geom_cap (Z j : ℕ) (x : ℝ) :
    ‖geom (dyad Z) j x‖ ≤ (Z:ℝ) ∧ 4*gap (j*x)*‖geom (dyad Z) j x‖ ≤ 2 := by
  constructor
  · apply (norm_sum_le _ _).trans
    simp only [osc_norm,sum_const,dyad_card,nsmul_eq_mul,mul_one,le_refl]
  · rw [geom_dyad];exact Major.dirichlet_bound _ _

set_option maxHeartbeats 1150000 in
theorem dyad_cover {Z j D : ℕ} (h : Z ≤ 2^D) (x : ℝ) :
    ‖geom (dyad Z) j x‖ ≤
      ∑ d ∈ range (D+1), (neighbourhood j ((2:ℝ)^d)⁻¹).indicator (fun _ => (2:ℝ)^d) x := by
  let s := (range (D+1)).filter fun d => gap (j*x) ≤ ((2:ℝ)^d)⁻¹
  have he : 0 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),by
    norm_num; exact (abs_sub_round _).trans (by norm_num)⟩
  have e : s.Nonempty := ⟨0,he⟩
  let d := s.max' e
  obtain ⟨dr,dx⟩ := mem_filter.mp (max'_mem s e)
  have d1 : d ≤ D := Nat.le_of_lt_succ (mem_range.mp dr)
  have y : ‖geom (dyad Z) j x‖ ≤ (2:ℝ)^d := by
    by_cases a : d = D
    · rw [a];exact (geom_cap Z j x).1.trans (by exact_mod_cast h)
    have ne : d+1 ∉ s := fun m => by
      have s1 : d+1 ≤ d := le_max' s _ m
      omega
    have gt : ((2:ℝ)^(d+1))⁻¹ < gap (j*x) := lt_of_not_ge fun m =>
      ne (mem_filter.mpr ⟨mem_range.mpr (by omega),m⟩)
    rw [inv_lt_iff_one_lt_mul₀ (by positivity),pow_succ] at gt
    have cp := (geom_cap Z j x).2
    linarith only [mul_le_mul_of_nonneg_left cp (by positivity : 0 ≤ (2:ℝ)^d),
      mul_le_mul_of_nonneg_right gt.le (norm_nonneg (geom (dyad Z) j x))]
  exact y.trans ((Set.indicator_of_mem (s:=neighbourhood j ((2:ℝ)^d)⁻¹)
    (a:=x) dx (fun _ => (2:ℝ)^d)).symm.le.trans
    (single_le_sum (f:=fun d => (neighbourhood j ((2:ℝ)^d)⁻¹).indicator (fun _ => (2:ℝ)^d) x)
     (fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _) dr))

end
end R124.Paper.Fejer
end

-- R124Port.FejerWindow
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
theorem band_le (I : Finset ℕ) (j : ℤ) {w : ℝ → ℝ} (hw : Integrable w circle)
    (p : ∀ x, 0 ≤ w x) :
    band I w j ≤ ∫ x, w x * ‖geom I j x‖ ∂circle := by
  have e : mode I (fun _ => 1) (lift w) j = ∫ x, lift w x * geom I j x ∂circle := by
    simp only [mode,one_mul,geom,mul_sum]
    rw [integral_finsetSum I (fun n _ => mul_circle (lift_int hw) (osc_cont _))]
    rfl
  rw [band,e]
  apply (norm_integral_le_integral_norm _).trans_eq
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [norm_mul,lift,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p x)])

set_option maxHeartbeats 1150000 in
def layer (s : Set ℝ) (F : ℝ → ℂ) (j d : ℕ) :=
  (s ∩ neighbourhood j ((2:ℝ)^d)⁻¹).indicator (fun x => (2:ℝ)^d * ‖F x‖^2)

set_option maxHeartbeats 1150000 in
theorem layer_int {s : Set ℝ} (hs : MeasurableSet s) {F : ℝ → ℂ} (hf : Continuous F) (j d : ℕ) :
    Integrable (layer s F j d) circle :=
  ((on_circle (hf.norm.pow 2)).const_mul _).indicator (hs.inter (meas_neighbourhood _ _))

set_option maxHeartbeats 1150000 in
theorem layer_integral {s : Set ℝ} (hs : MeasurableSet s) (F : ℝ → ℂ) (j d : ℕ) :
    (∫ x, layer s F j d x ∂circle) = (2:ℝ)^d * window s F j ((2:ℝ)^d)⁻¹ := by
  rw [layer,integral_indicator (hs.inter (meas_neighbourhood _ _)),integral_const_mul,window]

set_option maxHeartbeats 1150000 in
theorem band_windows {s : Set ℝ} (hs : MeasurableSet s) {F : ℝ → ℂ} (hf : Continuous F)
    {Z D : ℕ} (h : Z ≤ 2^D) (j : ℕ) :
    band (dyad Z) (masked s F) j ≤
      ∑ d ∈ range (D+1), (2:ℝ)^d * window s F j ((2:ℝ)^d)⁻¹ := by
  have hmi : Integrable (masked s F) circle := (on_circle (hf.norm.pow 2)).indicator hs
  have pm : ∀ x, 0 ≤ masked s F x := Set.indicator_nonneg fun _ _ => sq_nonneg _
  apply (band_le _ _ hmi pm).trans
  simp_rw [← layer_integral hs]
  rw [← integral_finsetSum _ (fun d _ => layer_int hs hf j d)]
  refine integral_mono (mul_circle hmi (geom_cont _ _).norm)
    (integrable_finsetSum _ (fun d _ => layer_int hs hf j d)) (fun x => ?_)
  apply (mul_le_mul_of_nonneg_left (dyad_cover h x) (pm x)).trans_eq
  rw [mul_sum]
  apply sum_congr rfl;intro d _
  by_cases a : x ∈ s <;> by_cases b : x ∈ neighbourhood j ((2:ℝ)^d)⁻¹ <;>
    simp [masked,layer,a,b,mul_comm]

set_option maxHeartbeats 1150000 in
theorem dyadic_cost {Z : ℕ} (p : 0 < Z) :
    ∑ d ∈ range (Nat.log 2 Z + 1 + 1), (2:ℝ)^d ≤ 4*Z := by
  have a : (2:ℝ)^(Nat.log 2 Z) ≤ Z := by exact_mod_cast Nat.pow_log_le_self 2 p.ne'
  have e := geom_sum_mul (2:ℝ) (Nat.log 2 Z + 1 + 1)
  rw [pow_succ,pow_succ] at e
  linarith only [a,e]

set_option maxHeartbeats 1150000 in
theorem band_from_local {s : Set ℝ} (hs : MeasurableSet s) {F : ℝ → ℂ} (hf : Continuous F)
    {Z : ℕ} (p : 0 < Z) {j : ℕ} {A B : ℝ} (pb : 0 ≤ B)
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 → window s F j u ≤ A*u + B) :
    band (dyad Z) (masked s F) j ≤ (Nat.log 2 Z + 2:ℝ)*A + 4*Z*B := by
  apply (band_windows hs hf (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Z).le j).trans
  refine le_trans (b:=∑ d ∈ range (Nat.log 2 Z+1+1), (A+(2:ℝ)^d * B)) ?_ ?_
  · apply sum_le_sum;intro d _
    have pd : 0 < (2:ℝ)^d := by positivity
    exact (mul_le_mul_of_nonneg_left (h _ (by positivity : 0 < ((2:ℝ)^d)⁻¹)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))) pd.le).trans_eq
      (by field_simp)
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← sum_mul]
    push_cast
    exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (dyadic_cost p) pb)

end
end R124.Paper.Fejer
end

-- R124Port.FejerTheorem
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
theorem bilinear_bound {s : Set ℝ} (hs : MeasurableSet s)
    {Z L : ℕ} (pz : 0 < Z) (pl : 0 < L) {K : Finset ℕ} (hk : K ⊆ box L)
    {a : ℕ → ℂ} (b : ℕ → ℂ) {A : ℝ} (pa : 0 ≤ A) (ha : ∀ n ∈ dyad Z, ‖a n‖ ≤ A)
    {F : ℝ → ℂ} (hf : Continuous F)
    {R : ℝ → ℝ} (hi : Integrable R circle) (p : ∀ x, 0 ≤ R x) (maj : ∀ x ∈ s, 1 ≤ R x)
    {C E : ℝ} (pc : 0 ≤ C) (pe : 0 ≤ E)
    (windows : ∀ j ∈ box (2*L), ∀ u : ℝ, 0 < u → u ≤ 1 → window s F j u ≤ C*u + E) :
    (∫ x in s, ‖F x‖ * ‖bilinear (dyad Z) K a b x‖ ∂circle)^2 ≤
      (∑ k ∈ K, ‖b k‖^2) *
      (2*A^2*((Z:ℝ)^2*(∫ x, ‖F x‖^2 ∂circle)*coeff R 0 +
        2*((Nat.log 2 Z+2:ℝ)*C+4*Z*E)*(Det.ceiling (4*L*Z)*spectrum (4*L*Z) R))) := by
  let B := (Nat.log 2 Z+2:ℝ)*C+4*Z*E
  have pb : 0 ≤ B := by unfold B;positivity
  have h := mask hs hf (bil_cont (dyad Z) K a b) hi p maj
  have m := h.dual pl hk _ b pa ha pb (fun j hj => band_from_local hs hf pz pe (windows j hj))
  rw [phase_integral hs,dyad_card] at m
  have z : 0 ≤ coeff R 0 := norm_nonneg _
  have ct : mass (2*L) (dyad Z) R ≤ Det.ceiling (4*L*Z)*spectrum (4*L*Z) R := by
    apply compression
    · intro n hn;exact pz.trans (mem_Ioc.mp hn).1
    · intro n hn
      exact (Nat.mul_le_mul_left _ (mem_Ioc.mp hn).2).trans_eq (by ring)
  have a₀ := masked_zero hs hf
  apply m.trans
  unfold B
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a₀
    (sq_nonneg _)) z) (mul_le_mul_of_nonneg_left ct (by positivity))

end
end R124.Paper.Fejer
end

-- R124Port.FejerPower
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
theorem absorb {N H G P T Z L : ℝ} (pn : 0 < N) (ph : 70 ≤ H)
    (pz : 0 < Z) (pl : 0 < L) (pt : 0 < T)
    (zl : Z*L ≤ N*H) (zp : Z ≤ P)
    (hg : H^20 ≤ G) (zt : Z*H^20 ≤ G*T) :
    (L*H^2) * (2*H^2*(Z^2*(N*H)*(H/(Z*G)) +
      2*(H*(N*H)+4*Z*(H*(2*L+N/P+N/T)))*(H*(H*Z/G)))) ≤ (N/H^5)^2 := by
  have p : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  have pg : 0 < G := (by positivity : 0 < H^20).trans_le hg
  have pp := pz.trans_le zp
  let D := G / H^20
  have d : 1 ≤ D := (one_le_div (by positivity)).mpr hg
  have dp : 0 < D := by linarith
  have zt' : Z/T ≤ D := by
    unfold D;rw [div_le_div_iff₀ pt (by positivity)];exact zt
  have c : H*(N*H)+4*Z*(H*(2*L+N/P+N/T)) ≤ 17*N*H^2*D := by
    have z1 := (div_le_one pp).mpr zp
    have m1 : Z*(N/P) ≤ N := by rw [mul_div_left_comm];exact mul_le_of_le_one_right pn.le z1
    have m2 : Z*(N/T) ≤ N*D := by rw [mul_div_left_comm];gcongr
    have y := mul_le_mul_of_nonneg_left d (show 0 ≤ N*H by positivity)
    have x := mul_le_mul_of_nonneg_right h1 (show 0 ≤ N by positivity)
    have w := mul_le_mul_of_nonneg_right h1 (show 0 ≤ N*D by positivity)
    have g : Z*(2*L+N/P+N/T) ≤ 4*N*H*D := by linarith only [m1,m2,zl,y,x,w]
    linarith only [mul_le_mul_of_nonneg_left g p.le,
      mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ N*H^2)]
  have k : Z^2*(N*H)*(H/(Z*G)) ≤ N*Z*H^4*D/G := by
    have e : 1 ≤ H^2*D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) d
    calc
      _ = (N*Z*H^2/G)*1 := by field_simp
      _ ≤ (N*Z*H^2/G)*(H^2*D) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (L*H^2) * (2*H^2*(N*Z*H^4*D/G + 2*(17*N*H^2*D)*(H*(H*Z/G)))) := by gcongr
    _ = 70*(Z*L)*N*H^8*D/G := by ring
    _ ≤ 70*(N*H)*N*H^8*D/G := by gcongr
    _ = 70*(N^2/H^11) := by unfold D;field_simp
    _ ≤ H*(N^2/H^11) := by gcongr
    _ = _ := by field_simp

end
end R124.Paper.Fejer
end

-- R124Port.FejerConditions
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
def η : ℝ := 1/10^18
set_option maxHeartbeats 1150000 in
def loss (N : ℕ) := (N:ℝ)^η
set_option maxHeartbeats 1150000 in
def windowCost (N L : ℕ) (P T : ℝ) := loss N * (2*L + (N:ℝ)/P + (N:ℝ)/T)

set_option maxHeartbeats 1150000 in
structure Input (N L Z : ℕ) (P T G : ℝ) (s : Set ℝ) (F : ℝ → ℂ) (R : ℝ → ℝ) : Prop where
  set : MeasurableSet s
  funCont : Continuous F
  intR : Integrable R circle
  nn : ∀ x, 0 ≤ R x
  major : ∀ x ∈ s, 1 ≤ R x
  x0 : coeff R 0 ≤ loss N / (Z*G)
  x1 : spectrum (4*L*Z) R ≤ loss N * Z / G
  total : (∫ x, ‖F x‖^2 ∂circle) ≤ N * loss N
  rows : ∀ j ∈ box (2*L), ∀ u : ℝ, 0 < u → u ≤ 1 →
    window s F j u ≤ N*loss N*u + windowCost N L P T

set_option maxHeartbeats 1150000 in
theorem Input.rate {N L Z : ℕ} {P T G : ℝ} {s : Set ℝ} {F : ℝ → ℂ} {R : ℝ → ℝ}
    (h : Input N L Z P T G s F R) (pn : 0 < N) (pl : 0 < L) (pz : 0 < Z)
    (pt : 0 < T) (zl : (Z:ℝ)*L ≤ N*loss N) (zp : (Z:ℝ) ≤ P)
    (hg : loss N^20 ≤ G) (zt : Z*loss N^20 ≤ G*T)
    (ph : 70 ≤ loss N) (lg : (Nat.log 2 Z+2:ℝ) ≤ loss N)
    (dc : (Det.ceiling (4*L*Z):ℝ) ≤ loss N)
    {K : Finset ℕ} (hk : K ⊆ box L) {a b : ℕ → ℂ}
    (ha : ∀ n ∈ dyad Z, ‖a n‖ ≤ loss N) (hb : ∀ k ∈ K, ‖b k‖ ≤ loss N) :
    (∫ x in s, ‖F x‖ * ‖bilinear (dyad Z) K a b x‖ ∂circle) ≤ (N:ℝ)/loss N^5 := by
  have lp : 0 < loss N := by linarith
  have pp := lt_of_lt_of_le (by positivity : 0 < (Z:ℝ)) zp
  have pg := lt_of_lt_of_le (by positivity : 0 < loss N^20) hg
  have cp : 0 ≤ windowCost N L P T := by unfold windowCost;positivity
  have cs : (∑ k ∈ K, ‖b k‖^2) ≤ L*loss N^2 := by
    apply (sum_le_card_nsmul _ _ _ (fun k h => pow_le_pow_left₀ (norm_nonneg _) (hb _ h) 2)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hk).trans (card_box _).le))
      (sq_nonneg _)
  have x0 := h.x0
  have x1 := h.x1
  have t := h.total
  have s0 : 0 ≤ coeff R 0 := norm_nonneg _
  have s1 : 0 ≤ spectrum (4*L*Z) R := sum_nonneg fun _ _ => norm_nonneg _
  have t0 : 0 ≤ (∫ x, ‖F x‖^2 ∂circle) := integral_nonneg fun _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  apply (bilinear_bound h.set pz pl hk b lp.le ha h.funCont h.intR h.nn h.major
    (by positivity : 0 ≤ (N:ℝ)*loss N) cp h.rows).trans
  apply le_trans _ (absorb (by positivity : 0 < (N:ℝ)) ph (by positivity : 0 < (Z:ℝ))
    (by positivity : 0 < (L:ℝ)) pt zl zp hg zt)
  unfold windowCost at *
  gcongr

end
end R124.Paper.Fejer
end

-- R124Port.FejerUniform
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Margins

set_option maxHeartbeats 1150000 in
theorem loss_large (C : ℝ) : ∀ᶠ N : ℕ in atTop, C ≤ loss N :=
  ((tendsto_rpow_atTop (show 0 < η by unfold η;positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C

set_option maxHeartbeats 1150000 in
theorem small_parameters :
    ∀ᶠ N : ℕ in atTop, ∀ Z L : ℕ, 0 < Z → Z ≤ N → L ≤ N →
    70 ≤ loss N ∧ (Nat.log 2 Z+2:ℝ) ≤ loss N ∧ (Det.ceiling (4*L*Z):ℝ) ≤ loss N := by
  have e : 0 < η := by unfold η;positivity
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4,loss_large 70,lt.eventually_ge_atTop 1,
    Dispersion.logSaving 1 e (show (0:ℝ) < 4 by norm_num),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (Det.ceiling_small 3 1 e)]
    with N n c h b u
  change 1 ≤ Real.log N at h
  rw [pow_one] at b
  intro Z L _ zn ln
  refine ⟨c,?_,?_⟩
  · have t := Major.logLength h
    push_cast at t
    have g : (Nat.log 2 Z:ℝ) ≤ Nat.log 2 N := by exact_mod_cast Nat.log_mono_right zn
    unfold loss;linarith
  · have m : 4*L*Z ≤ N^3 := by rw [pow_succ,sq];gcongr
    simpa only [pow_one,loss] using u (4*L*Z) (by exact_mod_cast m)

set_option maxHeartbeats 1150000 in
theorem gains (p : Rate) (hp : p ∈ rates) {N Z : ℕ} (n : 1 ≤ (N:ℝ)) (z : 0 < (Z:ℝ))
    (lo : (N:ℝ)^(r/2) ≤ Z) (hi : (Z:ℝ) ≤ (N:ℝ)^(t p+2*r)) :
    (Z:ℝ) ≤ (N:ℝ)^(0.48:ℝ) ∧ loss N^20 ≤ (Z:ℝ)^δ ∧
      Z*loss N^20 ≤ (Z:ℝ)^δ*(N:ℝ)^(t p) := by
  have e : 0 ≤ δ := by unfold δ;norm_num
  have u : δ ≤ 1 := by unfold δ;norm_num
  obtain ⟨a,b,_⟩ := row p hp
  have nn := zero_lt_one.trans_le n
  have h : loss N^20 = (N:ℝ)^(η*20) := by rw [loss,← Real.rpow_mul_natCast nn.le];norm_num
  rw [h]
  refine ⟨hi.trans (Real.rpow_le_rpow_of_exponent_le n (by unfold r;linarith)),?_,?_⟩
  · apply le_trans _ (Real.rpow_le_rpow (by positivity) lo e)
    rw [← Real.rpow_mul nn.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by unfold r η δ;norm_num)
  · have s : (Z:ℝ)^(1-δ) ≤ (N:ℝ)^((t p+2*r)*(1-δ)) := by
      rw [Real.rpow_mul nn.le]
      exact Real.rpow_le_rpow z.le hi (sub_nonneg.mpr u)
    have e₁ : (Z:ℝ) = (Z:ℝ)^δ * (Z:ℝ)^(1-δ) := by
      rw [← Real.rpow_add z,add_sub_cancel,Real.rpow_one]
    calc
      _ = (Z:ℝ)^δ * ((Z:ℝ)^(1-δ)*(N:ℝ)^(η*20)) := by
        rw [← mul_assoc,← e₁]
      _ ≤ (Z:ℝ)^δ * ((N:ℝ)^((t p+2*r)*(1-δ))*(N:ℝ)^(η*20)) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add nn]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n
          (by unfold r δ η;linarith only [a])) (by positivity)

set_option maxHeartbeats 1150000 in
theorem uniform :
    ∀ᶠ N : ℕ in atTop, ∀ (p : Rate), p ∈ rates →
    ∀ (Z L : ℕ), 0 < Z → 0 < L → L ≤ N → (Z:ℝ)*L ≤ N*loss N →
      (N:ℝ)^(r/2) ≤ Z → (Z:ℝ) ≤ (N:ℝ)^(t p+2*r) →
    ∀ (s : Set ℝ) (F : ℝ → ℂ) (R : ℝ → ℝ),
      Input N L Z ((N:ℝ)^(0.48:ℝ)) ((N:ℝ)^(t p)) ((Z:ℝ)^δ) s F R →
    ∀ (K : Finset ℕ), K ⊆ box L → ∀ (a b : ℕ → ℂ),
      (∀ n ∈ dyad Z, ‖a n‖ ≤ loss N) → (∀ k ∈ K, ‖b k‖ ≤ loss N) →
    (∫ x in s, ‖F x‖ * ‖bilinear (dyad Z) K a b x‖ ∂circle) ≤ (N:ℝ)^(1-5*η) := by
  filter_upwards [eventually_ge_atTop 1,small_parameters] with N n g
  intro p hp Z L pz pl ln zl lo hi s F R h K hk a b ha hb
  have e : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have pn : 0 < (N:ℝ) := zero_lt_one.trans_le e
  obtain ⟨zp,hg,zt⟩ := gains p hp e (show 0 < (Z:ℝ) by positivity) lo hi
  have zn : Z ≤ N := by
    have u := zp.trans (Real.rpow_le_rpow_of_exponent_le e (by norm_num : (0.48:ℝ) ≤ 1))
    rw [Real.rpow_one] at u;exact_mod_cast u
  obtain ⟨ph,lg,dc⟩ := g Z L pz zn ln
  apply (h.rate n pl pz (by positivity) zl zp hg zt ph lg dc hk ha hb).trans_eq
  rw [Real.rpow_sub pn,Real.rpow_one,loss,← Real.rpow_mul_natCast pn.le]
  norm_num [mul_comm]

end
end R124.Paper.Fejer
end

-- R124Port.MellinWeighted
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
theorem lead_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A t : ℝ), |t|^k * ‖(𝓕 (lead A)) t‖ ≤ C * (1+|A|)^k * (1+|A|) := by
  obtain ⟨B,p,b⟩ := frequency_decay k reduced
  obtain ⟨C,q,c⟩ := frequency_decay (k+1) reduced
  refine ⟨8*(B+C),by positivity,fun A t => ?_⟩
  rw [lead_transform,norm_mul]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (factor_bound t) (norm_nonneg ((𝓕 (oscill reduced A)) t)))
    (show 0 ≤ |t|^k by positivity)
  have z := c A t
  rw [pow_succ,pow_succ] at z
  linarith only [h,b A t,z,mul_nonneg (show 0 ≤ B * (1+|A|)^k by positivity) (abs_nonneg A)]

set_option maxHeartbeats 950000 in
theorem ramp_tail (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Weight) (A R W : ℝ), 1 ≤ R → 1+|A| ≤ W →
      ∀ hv : 0 < W*R, ‖((A:ℂ)*π*Complex.I) * μ (packet pos A) -
        (𝓕 (cut doubleWindow (ramp hv μ))) (-A)‖ ≤ C * (‖μ‖ * W) * W^2 / R^k := by
  obtain ⟨C,pc,c⟩ := lead_decay (k+2)
  let I := ∫ t : ℝ, (1+t^2)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  refine ⟨2*C*(I+1),by positivity,fun μ A R W hr ha hv => ?_⟩
  have pw : 0 < W := lt_of_lt_of_le (by positivity) ha
  let F := 𝓕 (lead A)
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
  have z (t : ℝ) : twistFactor t * transform μ t * (𝓕 (oscill reduced A)) t =
      transform μ t * F t := by dsimp only [F];rw [lead_transform];ring
  have w (t : ℝ) : ramp hv μ t * (𝓕 (oscill reduced A)) t = low hv μ t * F t := by
    dsimp only [F];rw [ramp_eq,lead_transform];ring
  rw [leadingMellin μ A,double_change]
  simp_rw [z,w]
  rw [← integral_sub fi li]
  refine (norm_integral_le_integral_norm _).trans ?_
  have rp := zero_lt_one.trans_le hr
  refine (integral_mono (fi.sub li).norm
    (integrable_inv_one_add_sq.const_mul (‖μ‖ * (2*(C*W)*W^2/R^k))) ?_).trans ?_
  · intro t
    change ‖transform μ t * F t - low hv μ t * F t‖ ≤ _
    rw [← sub_mul]
    by_cases ht : |t| ≤ W*R
    · rw [low_one hv μ t ht,sub_self,zero_mul,norm_zero]
      positivity
    dsimp only
    rw [norm_mul,mul_assoc ‖μ‖]
    have g := (c A t).trans (mul_le_mul_of_nonneg_left ha
      (by positivity : 0 ≤ C*(1+|A|)^(k+2)))
    rw [mul_right_comm C] at g
    exact mul_le_mul (high_bound hv μ t)
      (decay_at_scale (norm_nonneg _) (mul_pos pc pw) hr ha (le_of_not_ge ht) g)
      (norm_nonneg (F t)) (norm_nonneg μ)
  · rw [integral_const_mul]
    change ‖μ‖ * (2*(C*W)*W^2/R^k) * I ≤ _
    have r : 0 ≤ 2*C*(‖μ‖*W)*W^2/R^k := by positivity
    simp only [div_eq_mul_inv] at r ⊢
    linarith only [r]

set_option maxHeartbeats 950000 in
theorem weighted_transform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Weight) (M u R B : ℝ), 0 < M → 0 ≤ u → 1 ≤ R →
      (∀ t, |t| ≤ 2*((1+M*u)*R) → (1+|t|)*‖transform μ t‖ ≤ B) →
      (∫ x in Icc (-u) u, ‖(((M*x:ℝ):ℂ)*π*Complex.I) * μ (packet pos (M*x))‖^2) ≤
        16*((1+M*u)*R)*(8*B)^2/M + 4*u*(C * (‖μ‖*(1+M*u)) * (1+M*u)^2 / R^k)^2 := by
  obtain ⟨C,pc,h⟩ := ramp_tail k
  refine ⟨C,pc,fun μ M u R B hm hu hr hb => ?_⟩
  have pr := zero_lt_one.trans_le hr
  have hv : 0 < (1+M*u)*R := by positivity
  have z : Continuous (fun x => μ (packet pos (M*x))) :=
    μ.continuous.comp ((packet_smooth pos).continuous.comp (continuous_const.mul continuous_id))
  refine window_energy doubleWindow (ramp hv μ) hm hv.le hu (ramp_support hv μ)
    (ramp_bound hv μ hb) ?_ ?_
  · exact Continuous.mul (by fun_prop) z
  intro t ht
  have a : 1 + |M*t| ≤ 1+M*u := by
    rw [abs_mul,abs_of_pos hm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hm.le)
  rw [neg_mul]
  exact h μ (M*t) R (1+M*u) hr a hv

set_option maxHeartbeats 950000 in
theorem combined_window {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ (μ : Weight) (M u B : ℝ), 1 ≤ M → M ≤ N →
      0 ≤ u → u ≤ 1 → ‖μ‖ ≤ N^2 →
      (∀ t, |t| ≤ 2*((1+M*u)*N^ε) → (1+|t|)*‖transform μ t‖ ≤ B) →
      (∫ x in Icc (-u) u, (1+M*|x|)^2 * ‖μ (packet pos (M*x))‖^2) ≤
        2080*((1+M*u)*N^ε)*B^2/M + 4/N^100 := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((64:ℝ)/ε)
  rw [div_lt_iff₀ e,mul_comm _ ε] at hk
  obtain ⟨C,pc,h⟩ := from_transform k
  obtain ⟨D,pd,f⟩ := weighted_transform k
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (4*C),
    eventually_ge_atTop (4*D)] with N hn cn dn
  intro μ M u B pm mn hu u1 ma b
  have pn : 0 < N := by linarith
  have on : 1 ≤ N := by linarith
  have pm' := zero_lt_one.trans_le pm
  have hr := Real.one_le_rpow on e.le
  have o : N ≤ N^2 := le_self_pow₀ on (by decide)
  have l : N^2 ≤ N^4 := pow_le_pow_right₀ on (by decide)
  have bl : ‖μ‖ * (1+M*u) ≤ N^4 := by
    have r := mul_le_of_le_one_right pm'.le u1
    refine (mul_le_mul ma (show 1+M*u ≤ N^2 by nlinarith) (by positivity) (by positivity)).trans_eq ?_
    ring
  have h₁ := h μ M u (N^ε) B pm' hu hr (fun t ht =>
    (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg t])).trans (b t ht))
  have h₂ := f μ M u (N^ε) B pm' hu hr b
  have f₁ := noise pc hn cn pm' (mn.trans (o.trans l)) hu u1 (norm_nonneg μ) (ma.trans l)
    (by norm_num;exact hk.le : (↑(3*4+52 : ℕ):ℝ) ≤ ε*k)
  have f₂ := noise pd hn dn pm' (mn.trans (o.trans l)) hu u1 (by positivity : 0 ≤ ‖μ‖ * (1+M*u)) bl
    (by norm_num;exact hk.le : (↑(3*4+52 : ℕ):ℝ) ≤ ε*k)
  let A (x : ℝ) := μ (packet pos (M*x))
  let B' (x : ℝ) := (((M*x:ℝ):ℂ)*π*Complex.I) * A x
  have ca : Continuous A :=
    μ.continuous.comp ((packet_smooth pos).continuous.comp (continuous_const.mul continuous_id))
  have cb : Continuous B' := Continuous.mul (by fun_prop) ca
  calc
    _ ≤ ∫ x in Icc (-u) u, 2*‖A x‖^2 + 2*‖B' x‖^2 := by
      refine setIntegral_mono_on (Continuous.integrableOn_Icc (Continuous.mul (by fun_prop : Continuous (fun x : ℝ => (1+M*|x|)^2))
        (ca.norm.pow 2))) (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc ?_
      intro x _
      change (1+M*|x|)^2 * ‖A x‖^2 ≤ _
      simp only [B',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pm',
        abs_of_pos pi_pos,Complex.norm_I,mul_one]
      have z := le_mul_of_one_le_right (show 0 ≤ M*|x| by positivity)
        (show 1 ≤ π by linarith [Real.pi_gt_three])
      linarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) z 2) (sq_nonneg ‖A x‖),
        sq_nonneg ((1-M*|x|)*‖A x‖)]
    _ ≤ _ := by
      rw [integral_add (Continuous.integrableOn_Icc (by fun_prop))
          (Continuous.integrableOn_Icc (by fun_prop)),integral_const_mul,integral_const_mul]
      dsimp only [B',A]
      simp only [div_eq_mul_inv] at h₁ h₂ f₁ f₂ ⊢
      linarith only [h₁,h₂,f₁,f₂]

end
end R124.Paper.Scale
end

-- R124Port.MellinShell
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

variable {M U H K : ℝ} {f : ℝ → ℝ}

set_option maxHeartbeats 950000 in
def ShellControl (M U K : ℝ) (f : ℝ → ℝ) :=
  ∀ u : ℝ, 0 ≤ u → u ≤ U →
   (∫ x in Icc (-u) u, (1+M*|x|)^2 * f x) ≤ K*(1+M*u)*(M+(1+M*u)^2)

set_option maxHeartbeats 950000 in
theorem shell_single (mf : Continuous f) (nf : ∀ x, 0 ≤ f x)
    (m : 0 ≤ M) (p : 0 ≤ H) (k : 0 ≤ K) (s : Set ℝ) (ms : MeasurableSet s)
    (u : 0 ≤ U) (ss : s ⊆ Icc (-U) U)
    (v : ∀ x ∈ s, M ≤ H*(1+M*|x|)) (l : ∀ x ∈ s, 1+M*U ≤ 2*(1+M*|x|))
    (g : ShellControl M U K f) :
    (∫ x in s, f x) ≤ 4*K*(H+(1+M*U)) := by
  rcases s.eq_empty_or_nonempty with e|⟨a,ha⟩
  · rw [e,setIntegral_empty]; positivity
  have r := (v a ha).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.mpr (ss ha)) m)) p)
  let G := fun x : ℝ => (1+M*|x|)^2*f x
  have t : IntegrableOn G (Icc (-U) U) := Continuous.integrableOn_Icc (by unfold G;fun_prop)
  have j := setIntegral_mono_set t (Eventually.of_forall fun x => show 0 ≤ G x from
    mul_nonneg (sq_nonneg _) (nf x)) (Eventually.of_forall (fun _ hx => ss hx) :
      s ≤ᵐ[volume] Icc (-U) U)
  apply le_of_mul_le_mul_left _ (show 0 < (1+M*U)^2 by positivity)
  calc
    _ = ∫ x in s, (1+M*U)^2*f x := (integral_const_mul _ _).symm
    _ ≤ ∫ x in s, 4*G x := by
      refine setIntegral_mono_on (((mf.integrableOn_Icc).mono_set ss).const_mul _)
        ((t.mono_set ss).const_mul _) ms ?_
      intro x hx
      unfold G
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (l x hx) 2)
        (nf x)).trans_eq (by ring)
    _ ≤ 4*(K*(1+M*U)*(M+(1+M*U)^2)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (j.trans (g U u le_rfl)) (by norm_num)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 4*K*(1+M*U))]

set_option maxHeartbeats 950000 in
theorem shell_total (mf : Continuous f) (nf : ∀ x, 0 ≤ f x)
    (m : 0 ≤ M) (p : 0 ≤ H) (k : 0 ≤ K) (s : Set ℝ) (ms : MeasurableSet s)
    (u : 0 ≤ U) (ss : s ⊆ Icc (-U) U)
    (v : ∀ x ∈ s, M ≤ H*(1+M*|x|)) (g : ShellControl M U K f)
    (n : ℕ) (d : M*U ≤ 2^n) :
    (∫ x in s, f x) ≤ (n+1:ℝ)*(4*K*(H+(1+M*U))) := by
  induction n generalizing s U with
  | zero =>
    simp only [pow_zero] at d
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact shell_single mf nf m p k s ms u ss v (fun x _ =>
      by linarith only [d,mul_nonneg m (abs_nonneg x)]) g
  | succ n ih =>
    let I := Icc (-(U/2)) (U/2)
    have b : MeasurableSet I := measurableSet_Icc
    have i : IntegrableOn f s := mf.integrableOn_Icc.mono_set ss
    have z := setIntegral_union (Set.disjoint_sdiff_right.mono_left
      (Set.inter_subset_right (s:=s) (t:=I))) (ms.diff b)
      (i.mono_set inter_subset_left) (i.mono_set sdiff_subset)
    rw [inter_union_sdiff] at z
    have e := ih (s ∩ I) (ms.inter b) (show 0 ≤ U/2 by positivity)
      inter_subset_right (fun x hx => v x hx.1) (fun w a c =>
        g w a (by linarith)) (by rw [pow_succ] at d;linarith)
    have l (x : ℝ) (hx : x ∈ s \ I) : 1+M*U ≤ 2*(1+M*|x|) := by
      have a : U/2 < |x| := lt_of_not_ge (fun w => hx.2 (abs_le.mp w))
      linarith only [mul_le_mul_of_nonneg_left a.le m]
    have a := shell_single mf nf m p k _ (ms.diff b) u (sdiff_subset.trans ss)
      (fun x hx => v x hx.1) l g
    rw [z,Nat.cast_succ]
    linarith only [a,e,show 0 ≤ (n+1:ℝ)*K*M*U by positivity]

end
end R124.Paper.Scale
end

-- R124Port.MellinPrincipal
section
namespace R124.Paper.Scale
open MeasureTheory FourierTransform SchwartzMap Set Real Filter
open scoped SchwartzMap FourierTransform ContDiff Topology
noncomputable section

set_option maxHeartbeats 950000 in
theorem weighted_size {N R M A : ℝ} (n : 1 ≤ N) (r : 1 ≤ R) (m : 1 ≤ M) (a : 1 ≤ A) :
    2080*(A*R)*(R*(M+3*(A*R)*√M))^2/M + 4/N^100 ≤
      40000*R^5*A*(M+A^2) := by
  have p := zero_lt_one.trans_le m
  have s := zero_lt_one.trans_le a
  have t := zero_lt_one.trans_le r
  have e : (M+3*(A*R)*√M)^2 ≤ (18*R^2*M)*(M+A^2) := by
    have h : 1 ≤ R^2 := one_le_pow₀ r
    have z := sq_nonneg (M-3*(A*R)*√M)
    have d := congrArg (fun w => A^2*R^2*w) (Real.sq_sqrt p.le)
    linarith only [z,d,mul_le_mul_of_nonneg_left h (sq_nonneg M),sq_nonneg M]
  have h : 4/N^100 ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ n)
  have j : 1 ≤ R^5*A*(M+A^2) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r) a) (by linarith [sq_nonneg A])
  have b : 2080*(A*R)*(R*(M+3*(A*R)*√M))^2/M ≤ 37440*R^5*A*(M+A^2) := by
    rw [div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2080*(A*R)*R^2)]
  linarith only [b,h,j]

set_option maxHeartbeats 950000 in
theorem principal_window {ε : ℝ} (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ N : ℝ in atTop, ∀ (μ : Weight) (M U H : ℝ), 1 ≤ M → M ≤ N →
      0 ≤ U → U ≤ 1 → 0 ≤ H → ‖μ‖ ≤ N^2 →
      (∀ t, |t| ≤ N^4 → (1+|t|)*‖transform μ t‖ ≤ N^ε*(M+(1+|t|)*√M)) →
      ∀ s : Set ℝ, MeasurableSet s → s ⊆ Icc (-U) U →
        (∀ x ∈ s, M ≤ H*(1+M*|x|)) →
      ∀ n : ℕ, M*U ≤ 2^n →
      (∫ x in s, ‖μ (packet pos (M*x))‖^2) ≤
        (n+1:ℝ)*(4*(40000*(N^ε)^5)*(H+(1+M*U))) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),combined_window e] with N hn b
  intro μ M U H m mn u u1 h z f s ms ss v n d
  have on : 1 ≤ N := by linarith
  have pn : 0 < N := by linarith
  have p := zero_lt_one.trans_le m
  have r := Real.one_le_rpow on e.le
  have t : N^ε ≤ N := (Real.rpow_le_rpow_of_exponent_le on e1).trans_eq (Real.rpow_one _)
  have a : Continuous (fun x => μ (packet pos (M*x))) :=
    μ.continuous.comp ((packet_smooth pos).continuous.comp (continuous_const.mul continuous_id))
  refine shell_total (a.norm.pow 2) (fun x => sq_nonneg _) p.le h (by positivity) s ms
    u ss v ?_ n d
  intro y l g
  have y1 := g.trans u1
  have k : 1 ≤ 1+M*y := le_add_of_nonneg_right (by positivity)
  refine (b μ M y (N^ε*(M+3*((1+M*y)*N^ε)*√M)) m mn l y1 z ?_).trans
    (weighted_size on r m k)
  intro x hx
  have j : |x| ≤ N^4 := by
    refine hx.trans ?_
    have w : 1+M*y ≤ 2*N := by linarith only [mul_le_of_le_one_right p.le y1,mn,on]
    calc
      _ ≤ 2*(2*N*N) := by gcongr
      _ ≤ N^3 := by linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg N)]
      _ ≤ N^4 := pow_le_pow_right₀ on (by decide)
  exact (f x j).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith only [hx,one_le_mul_of_one_le_of_one_le k r])
      (Real.sqrt_nonneg _))) (by positivity))

end
end R124.Paper.Scale
end

-- R124Port.MinorTwists
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1200000 in
def capsule (b : Prop) (x v : ℝ) : ℝ :=
  Real.sqrt x + if b then x/(1+|v|) else 0

set_option maxHeartbeats 1200000 in
structure Twists (N : ℕ) (A : ℝ) (c : ℕ → ℂ) (b : Prop) : Prop where
  size : ∀ n ∈ Ioc 0 N, ‖c n‖ ≤ A
  sum : ∀ M t : ℕ, 2 ≤ M → M ≤ t → t ≤ 2*M → t ≤ N →
    ∀ v : ℝ, |v| ≤ (N:ℝ)^5 → ‖twistSum M t c v‖ ≤ A*capsule b M v

set_option maxHeartbeats 1200000 in
def cost (N : ℕ) (ε : ℝ) := (N:ℝ)^ε

variable {N M t : ℕ} {A z ε U H : ℝ} {c : ℕ → ℂ} {b : Prop}

set_option maxHeartbeats 1200000 in
theorem basic {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 8 ≤ N ∧ 160000 ≤ cost N ε ∧
      (Nat.log 2 N+2:ℝ) ≤ cost N ε := by
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 8,lt.eventually_ge_atTop 1,
    Dispersion.logSaving 1 e (by norm_num : (0:ℝ)<4),
    ((tendsto_rpow_atTop e).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 160000]
    with N n l h x
  change 1 ≤ Real.log N at l
  rw [pow_one] at h
  have y := logLength l
  push_cast at y
  exact ⟨n,x,by unfold cost;linarith⟩

set_option maxHeartbeats 1200000 in
theorem cost_le (n : 1 ≤ (N:ℝ)) (e : ε ≤ 1) : cost N ε ≤ N :=
  (Real.rpow_le_rpow_of_exponent_le n e).trans_eq (Real.rpow_one _)

set_option maxHeartbeats 1200000 in
theorem size_atoms (w : Twists N A c b) (p : 0 ≤ A) (d : A ≤ N) (k : t ≤ N) :
    ∑ n ∈ Ioc M t, ‖c n‖ ≤ (N:ℝ)^2 := by
  apply (sum_le_card_nsmul _ _ A (fun i hi => w.size i (mem_Ioc.mpr
    ⟨lt_of_le_of_lt (Nat.zero_le M) (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans k⟩))).trans
  rw [nsmul_eq_mul,Nat.card_Ioc,sq]
  exact mul_le_mul (Nat.cast_le.mpr ((Nat.sub_le _ _).trans k)) d p (by positivity)

set_option maxHeartbeats 1200000 in
theorem in_height (n : 8 ≤ N) (x : |z| ≤ (N:ℝ)^4) : |2*Real.pi*z| ≤ (N:ℝ)^5 := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi),pow_succ']
  have h : (8:ℝ) ≤ N := by exact_mod_cast n
  exact mul_le_mul (by linarith [Real.pi_lt_four]) x (abs_nonneg _) (by positivity)

set_option maxHeartbeats 1200000 in
theorem pole (n : 8 ≤ N) (p : 0 ≤ A) (w : Twists N A c True)
    (m : 2 ≤ M) (t₁ : M ≤ t) (t₂ : t ≤ 2*M) (tn : t ≤ N) (x : |z| ≤ (N:ℝ)^4) :
    (1+|z|)*‖Scale.transform (atoms M t c) z‖ ≤ A*(M+(1+|z|)*Real.sqrt M) := by
  have f := w.sum M t m t₁ t₂ tn _ (in_height n x)
  rw [capsule,ite_eq_left trivial] at f
  have e : 1+|z| ≤ 1+|2*Real.pi*z| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    nlinarith only [Real.pi_gt_three,abs_nonneg z]
  have d : (1+|z|)*((M:ℝ)/(1+|2*Real.pi*z|)) ≤ M :=
    (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (M:ℝ)/(1+|2*Real.pi*z|))).trans_eq
      (by field_simp)
  rw [atom_transform (by omega) t₂]
  exact (mul_le_mul_of_nonneg_left f (by positivity)).trans (by
    linarith only [mul_le_mul_of_nonneg_left d p])

end
end R124.Paper.Minor
end

-- R124Port.MinorBlocks
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1200000 in
def integralSq (s : Set ℝ) (f : ℝ → ℂ) := ∫ x in s, ‖f x‖^2

set_option maxHeartbeats 1200000 in
structure Admits (N : ℕ) (b : Prop) (s : Set ℝ) (U H : ℝ) : Prop where
  measurable : MeasurableSet s
  sub : s ⊆ Set.Icc (-U) U
  pu : 0 ≤ U
  cap : U ≤ 1
  ph : 0 ≤ H
  minor : b → ∀ x ∈ s, N ≤ H*(1+N*|x|)

variable {s : Set ℝ} {N M : ℕ} {U H A ε : ℝ} {b : Prop}

set_option maxHeartbeats 1200000 in
theorem Admits.descend (w : Admits N b s U H) (e : b) (n : 0 < N) (m : M ≤ N) :
    ∀ x ∈ s, (M:ℝ) ≤ H*(1+M*|x|) := by
  intro x hx
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  have u : (M:ℝ) ≤ N := by exact_mod_cast m
  linarith only [mul_le_mul_of_nonneg_left (w.minor e x hx) (Nat.cast_nonneg (α:=ℝ) M),
    mul_le_mul_of_nonneg_left u w.ph]

set_option maxHeartbeats 1200000 in
theorem test_mono {f : ℝ → ℂ} (c : Continuous f) (h : s ⊆ Set.Icc (-U) U) :
    integralSq s f ≤ Major.area U f :=
  setIntegral_mono_set (c.norm.pow 2).integrableOn_Icc
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ a => h a)

set_option maxHeartbeats 1200000 in
theorem test_sum {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℂ)
    (hf : ∀ i, Continuous (F i)) (h : s ⊆ Set.Icc (-U) U)
    (g : ∀ i ∈ I, integralSq s (F i) ≤ A) :
    integralSq s (fun x => ∑ i ∈ I, F i x) ≤ (I.card:ℝ)^2*A := by
  have a (i : ι) : IntegrableOn (fun x => ‖F i x‖^2) s volume :=
    ((hf i).norm.pow 2).integrableOn_Icc.mono_set h
  have t := continuous_finsetSum I (fun i _ => hf i)
  refine (integral_mono ((t.norm.pow 2).integrableOn_Icc.mono_set h)
    ((integrable_finsetSum _ (fun i _ => a i)).const_mul (I.card:ℝ))
    (fun x => square_sum I (fun i => F i x))).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => a i),sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum_le_card_nsmul I _ A g).trans_eq
    (by rw [nsmul_eq_mul])) (by positivity)

set_option maxHeartbeats 1200000 in
theorem block {ε : ℝ} (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (M t : ℕ) (c : ℕ → ℂ) (b : Prop) (s : Set ℝ) (U H : ℝ),
    2 ≤ M → M ≤ t → t ≤ 2*M → t ≤ N →
    Twists N (cost N ε) c b → Admits N b s U H →
    integralSq s (part M t c) ≤ cost N ε^7*(H+(1+N*U)) := by
  filter_upwards [basic e,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Scale.principal_window e e1),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Scale.polynomial_window 2 e e1)] with N pn p v
  intro M t c b s U H m d l k w h
  obtain ⟨n,a,y⟩ := pn
  have n' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have on : 1 ≤ cost N ε := by linarith
  have nn : 0 < N := by omega
  have r : 0 < M := by omega
  have pm : 1 ≤ (M:ℝ) := by exact_mod_cast r
  have mn : (M:ℝ) ≤ N := by exact_mod_cast d.trans k
  have z := (atoms_norm M t c).trans (size_atoms w (by linarith) (cost_le n' e1) k)
  have u := h.pu
  have j := h.ph
  have cl : (1+M*U:ℝ) ≤ 1+N*U := add_le_add le_rfl (mul_le_mul_of_nonneg_right mn u)
  unfold integralSq
  rw [show part M t c = (fun x => atoms M t c (Scale.packet Scale.pos (M*x))) from
    funext (fun x => (additive r l c x).symm)]
  by_cases i : b
  · rw [eq_true i] at w
    have g := p _ _ _ _ pm mn u h.cap j z (fun v hv => pole n (by positivity) w m d l k hv)
      s h.measurable h.sub (h.descend i nn (d.trans k)) (Nat.log 2 N+1) (by
        have t' : (N:ℝ) ≤ 2^(Nat.log 2 N+1) := by
          exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) N).le
        exact (mul_le_of_le_one_right (by positivity) h.cap).trans (mn.trans t'))
    rw [Nat.cast_add,Nat.cast_one,add_assoc (Nat.log 2 N:ℝ),show (1:ℝ)+1=2 by norm_num] at g
    refine g.trans ?_
    change (Nat.log 2 N+2:ℝ)*(4*(40000*cost N ε^5)*(H+_)) ≤ _
    calc
      _ ≤ cost N ε * (cost N ε * cost N ε^5 * (H+(1+N*U))) := by
        rw [← mul_assoc 4]; gcongr;norm_num;exact a
      _ = _ := by ring
  rw [eq_false i] at w
  have x (z' : ℝ) (hz : |z'| ≤ (N:ℝ)^(2+2:ℕ)) :
      ‖Scale.transform (atoms M t c) z'‖ ≤ cost N ε * Real.sqrt M := by
    rw [atom_transform r l]
    simpa only [capsule,ite_false,add_zero] using w.sum _ _ m d l k _ (in_height n hz)
  have g := v _ _ _ _ (by positivity : (0:ℝ) < M) (mn.trans (le_self_pow₀ n' (by decide)))
    u h.cap z x
  have z' : Continuous (fun x => atoms M t c (Scale.packet Scale.pos (M*x))) :=
    (atoms M t c).continuous.comp ((Scale.packet_smooth Scale.pos).continuous.comp
      (continuous_const.mul continuous_id))
  refine (test_mono z' h.sub).trans (g.trans ?_)
  rw [mul_pow,Real.sq_sqrt (by positivity),←mul_assoc,mul_div_cancel_right₀ _ (by positivity : (M:ℝ) ≠ 0)]
  have t' := one_le_pow₀ (n:=3) on
  have y' : 1/(N:ℝ)^100 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ n')
  change 16*((1+M*U)*cost N ε)*cost N ε^2+_ ≤ _
  have a' : 17*cost N ε^3 ≤ cost N ε^7 := by
    rw [show (7:ℕ)=4+3 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right ((show 17 ≤ cost N ε by linarith).trans
      (le_self_pow₀ on (by decide))) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right a' (show (0:ℝ) ≤ 1+M*U by positivity),
    mul_le_mul_of_nonneg_left (show (1+M*U:ℝ) ≤ H+(1+N*U) by linarith)
      (by positivity : 0 ≤ cost N ε^7), y',t',
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) u) (show 0 ≤ cost N ε^3 by positivity)]

set_option maxHeartbeats 1200000 in
theorem character {ε : ℝ} (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (c : ℕ → ℂ) (b : Prop) (s : Set ℝ) (U H : ℝ),
      Twists N (cost N ε) c b → Admits N b s U H →
      integralSq s (part 0 N c) ≤ cost N ε^9*(H+(1+N*U)) := by
  filter_upwards [basic e,block e e1] with N pn h
  intro c b s U H w v
  obtain ⟨n,a,y⟩ := pn
  have m : 2 ≤ N := by omega
  have u := v.pu
  have p := v.ph
  have t : 1 ≤ cost N ε := by linarith
  have j : 0 ≤ cost N ε := by linarith
  let f := fun j => part (Major.cut N j) (Major.cut N (j+1)) c
  have d (j : ℕ) (hj : j ∈ range (Nat.log 2 N+1)) :
      integralSq s (f j) ≤ cost N ε^7*(H+(1+N*U)) := by
    by_cases l : j = 0
    · subst j
      have eq : f 0 = part 0 2 c := by simp [f,Major.cut,min_eq_left m]
      rw [eq]
      have s0 := test_mono (continuous_part 0 2 c) v.sub
      have t' (x : ℝ) : ‖part 0 2 c x‖ ≤ 2*cost N ε := by
        apply (Major.part_bound _ _ _ _).trans
        refine (sum_le_card_nsmul _ _ (cost N ε) (fun i hi =>
          w.size i (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans m⟩))).trans_eq ?_
        rw [nsmul_eq_mul,Nat.card_Ioc];norm_num
      apply s0.trans
      apply (sq_const u (continuous_part 0 2 c) (fun x _ => t' x)).trans
      have v' := v.cap
      have g : 8*cost N ε^2 ≤ cost N ε^7 := by
        rw [show cost N ε^7 = cost N ε^5*cost N ε^2 by ring]
        exact mul_le_mul_of_nonneg_right ((show 8 ≤ cost N ε by linarith).trans
          (le_self_pow₀ t (by decide))) (sq_nonneg _)
      linarith only [g,mul_le_mul_of_nonneg_right v' (sq_nonneg (cost N ε)),
        mul_nonneg (by positivity : 0 ≤ cost N ε^7) (show 0 ≤ H+N*U by positivity)]
    have z : 2^j ≤ N := Nat.pow_le_of_le_log (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have r : 2 ≤ 2^j := by
      simpa using Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ j by omega)
    simp only [f,Major.cut,l,ite_false,Nat.add_one_ne_zero,min_eq_left z,pow_succ]
    exact h _ _ _ _ _ _ _ r (le_min (by omega) z) ((min_le_left _ _).trans (by omega))
      (min_le_right _ _) w v
  have eq : part 0 N c = fun x => ∑ j ∈ range (Nat.log 2 N + 1), f j x :=
    funext (sections m c)
  rw [eq]
  refine (test_sum _ f (fun _ => continuous_part _ _ _) v.sub d).trans ?_
  rw [card_range,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ cost N ε^2*(cost N ε^7*(H+(1+N*U))) := by gcongr;linarith only [y]
    _ = _ := by ring

end
end R124.Paper.Minor
end

-- R124Port.MinorWaves
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Goldbach GoldbachSmoothing
open Dispersion Moment

set_option maxHeartbeats 1200000 in
def tw {q : ℕ} (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (n : ℕ) := f n * χ n
set_option maxHeartbeats 1200000 in
def good (q : ℕ) (f : ℕ → ℂ) := tw f (1 : DirichletCharacter ℂ q)
set_option maxHeartbeats 1200000 in
def bad (q : ℕ) (f : ℕ → ℂ) := f - good q f
set_option maxHeartbeats 1200000 in
def atom (q : ℕ) (f : ℕ → ℂ) (x : ℝ) (n : ℕ) := good q f n * osc n x
set_option maxHeartbeats 1200000 in
def offset (N q : ℕ) (f : ℕ → ℂ) (x : ℝ) (i : ℕ) :=
  row (Ioc 0 N) (atom q f x) q i -
    (if i.Coprime q then part 0 N (good q f) x / (q.totient:ℂ) else 0)
set_option maxHeartbeats 1200000 in
def dev (N q k : ℕ) (f : ℕ → ℂ) (x : ℝ) :=
  part 0 N (good q f) ((k:ℝ)/q + x) - (ramCoeff q:ℂ) * part 0 N (good q f) x

set_option maxHeartbeats 1200000 in
theorem dev_cont (N q k : ℕ) (f : ℕ → ℂ) : Continuous (dev N q k f) := by
  unfold dev;have r124Fact0 := @continuous_part; fun_prop

set_option maxHeartbeats 1200000 in
theorem add_waves (N : ℕ) (f : ℕ → ℂ) {q k : ℕ} (p : 0 < q) (hk : k ∈ units q) (x : ℝ) :
    Dispersion.transform (range q) (offset N q f x) q k = dev N q k f x := by
  have t : ∑ i ∈ range q, row (Ioc 0 N) (atom q f x) q i * Dispersion.wave q k i =
      part 0 N (good q f) ((k:ℝ)/q+x) := by
    rw [← transform_rows _ _ p]
    simp only [part,Dispersion.transform,atom,Major.shift,mul_assoc]
  unfold Dispersion.transform offset dev
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  rw [t,← Finset.sum_filter]
  change _ - (∑ i ∈ units q, _ ) = _
  rw [← mul_sum,ram_at p hk,ramCoeff]
  push_cast;ring

set_option maxHeartbeats 1200000 in
theorem mult_waves (N : ℕ) (f : ℕ → ℂ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) :
    ∑ i ∈ units q, offset N q f x i * χ (i:ZMod q) = part 0 N (tw f χ) x - principalFlag χ * part 0 N (good q f) x := by
  have t : (∑ i ∈ units q, row (Ioc 0 N) (atom q f x) q i * χ (i:ZMod q)) =
      ∑ n ∈ Ioc 0 N, tw f χ n * osc n x := by
    have u : (∑ i ∈ units q, row (Ioc 0 N) (atom q f x) q i * χ (i:ZMod q)) =
        ∑ i ∈ range q, row (Ioc 0 N) (atom q f x) q i * χ (i:ZMod q) := by
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      have ne : ¬ IsUnit (i:ZMod q) := fun h => hn
        (unit_mem.mpr ⟨mem_range.mp hi,(ZMod.isUnit_iff_coprime _ _).mp h⟩)
      rw [χ.map_nonunit ne,mul_zero]
    rw [u]
    simp only [row,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    rw [sum_ite_eq _ (n % q) (fun i => atom q f x n * χ (i:ZMod q)),
       ite_eq_left (mem_range.mpr (Nat.mod_lt _ (NeZero.pos _))),ZMod.natCast_mod]
    change (good q f n * osc n x) * χ n = tw f χ n * osc n x
    unfold good tw
    have z : (1 : DirichletCharacter ℂ q) n * χ n = χ n := by
      by_cases i : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply i,one_mul]
      rw [χ.map_nonunit i,mul_zero]
    rw [mul_right_comm, mul_assoc _ ((1 : DirichletCharacter ℂ q) n),z]
  have a (i : ℕ) (hi : i ∈ units q) :
      offset N q f x i * χ (i:ZMod q) =
      row (Ioc 0 N) (atom q f x) q i * χ (i:ZMod q) -
      (part 0 N (good q f) x / (q.totient:ℂ)) * χ (i:ZMod q) := by
    rw [offset,ite_eq_left (unit_mem.mp hi).2,sub_mul]
  have nz : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [sum_congr rfl a,sum_sub_distrib,t,← mul_sum,char_mass,
    show part 0 N (good q f) x / (q.totient:ℂ) * (principalFlag χ * (q.totient:ℂ)) =
      principalFlag χ * part 0 N (good q f) x from by field_simp]
  rfl

end
end R124.Paper.Minor
end

-- R124Port.MinorUnits
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Goldbach GoldbachSmoothing
open Dispersion Moment

variable {N q : ℕ} {f : ℕ → ℂ}
set_option maxHeartbeats 1200000 in
theorem off_unit {n : ℕ} (h : ¬ Nat.Coprime n q) :
    good q f n = 0 := by
  have w : ¬IsUnit (n : ZMod q) := fun t => h ((ZMod.isUnit_iff_coprime _ _).mp t)
  rw [good,tw,MulChar.map_nonunit _ w,mul_zero]

set_option maxHeartbeats 1200000 in
theorem on_unit {n : ℕ} (h : Nat.Coprime n q) : good q f n = f n := by
  rw [good,tw,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h),mul_one]

set_option maxHeartbeats 1200000 in
theorem offset_unit {i : ℕ} (h : ¬ Nat.Coprime i q) (x : ℝ) : offset N q f x i = 0 := by
  rw [offset,ite_eq_right h,sub_zero,row]
  exact sum_eq_zero fun n _ => by
    split
    · rename_i m
      rw [atom,off_unit (fun r => h (m ▸ (coprime_transfer (Nat.mod_modEq n q)).mpr r)),zero_mul]
    rfl

set_option maxHeartbeats 1200000 in
def fluct (N : ℕ) (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  part 0 N (tw f χ) x - principalFlag χ * part 0 N (good q f) x

set_option maxHeartbeats 1200000 in
theorem fluct_cont (N : ℕ) (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    Continuous (fluct N f χ) := by unfold fluct;have r124Fact0 := @continuous_part; fun_prop

variable [NeZero q]

set_option maxHeartbeats 1200000 in
theorem centered_energy (N : ℕ) (f : ℕ → ℂ) (x : ℝ) :
    ∑ k ∈ units q, ‖dev N q k f x‖^2 ≤
      q * ((∑ χ : DirichletCharacter ℂ q, ‖fluct N f χ x‖^2) / q.totient) := by
  have hq : 0 < q := NeZero.pos _
  have nz : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have e := multiplicative_all q (offset N q f x)
  simp_rw [mult_waves] at e
  rw [sum_congr rfl (fun k hk => congrArg (fun z : ℂ => ‖z‖^2) (add_waves N f hq hk x).symm)]
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
  unfold fluct
  rw [additive_all hq,e,mul_div_cancel_left₀ _ nz]
  refine le_of_eq (congrArg (fun a : ℝ => (q:ℝ)*a) (sum_subset (filter_subset _ _) ?_).symm)
  intro i hi ni
  rw [offset_unit (fun c => ni (mem_filter.mpr ⟨hi,c⟩)),norm_zero]
  norm_num

set_option maxHeartbeats 1200000 in
def HasTwists (N q : ℕ) (R : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ χ : DirichletCharacter ℂ q, Twists N R (tw f χ) (χ = 1)

variable {R U : ℝ}

set_option maxHeartbeats 1200000 in
theorem dev_area (r₀ : 0 ≤ R) (h : HasTwists N q R f) (p : 0 ≤ U) (t : U ≤ 1)
    (b : ∀ (c : ℕ → ℂ) (e : Prop) (s : Set ℝ) (U H : ℝ),
      Twists N R c e → Admits N e s U H →
      integralSq s (part 0 N c) ≤ R^9*(H+(1+N*U))) :
    (∑ k ∈ units q, Major.area U (dev N q k f)) ≤ q * (R^9*(1+N*U)) := by
  have g (χ : DirichletCharacter ℂ q) :
      Major.area U (fluct N f χ) ≤ R^9*(1+N*U) := by
    by_cases x : χ = 1
    · subst χ
      have z : fluct N f (1 : DirichletCharacter ℂ q) = fun _ => 0 := by
        funext; simp [fluct,principalFlag,good]
      rw [z,Major.area]
      simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
      positivity
    have z : fluct N f χ = part 0 N (tw f χ) := by
      funext; simp [fluct,principalFlag,x]
    have a := b _ _ _ _ _ (h χ) (show Admits N (χ=1) (Set.Icc (-U) U) U 0 from
      ⟨measurableSet_Icc,Set.Subset.rfl,p,t,le_rfl,fun y => (x y).elim⟩)
    rw [z];rw [zero_add] at a;exact a
  have l := ave_integrable (units q) (fun k => dev N q k f) (by intros;have r124Fact0 := @dev_cont; have r124Fact1 := @fluct_cont; fun_prop) U
  have r := ave_integrable univ (fun χ : DirichletCharacter ℂ q => fluct N f χ)
    (by intros;have r124Fact0 := @dev_cont; have r124Fact1 := @fluct_cont; fun_prop) U
  have y := integral_mono l ((r.div_const (q.totient:ℝ)).const_mul (q:ℝ))
    (fun x => centered_energy N f x)
  rw [integral_const_mul,integral_div,
     ave_area (units q) (fun k => dev N q k f) (by intros;have r124Fact0 := @dev_cont; have r124Fact1 := @fluct_cont; fun_prop),
     ave_area univ (fun χ : DirichletCharacter ℂ q => fluct N f χ) (by intros;have r124Fact0 := @dev_cont; have r124Fact1 := @fluct_cont; fun_prop)] at y
  apply y.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)) : (0:ℝ)<_)]
  exact (sum_le_card_nsmul _ _ _ (fun χ _ => g χ)).trans_eq (by
    rw [nsmul_eq_mul,card_univ,chars_card,mul_comm])

end
end R124.Paper.Minor
end

-- R124Port.MinorPrincipal
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Goldbach GoldbachSmoothing
open Dispersion Moment

set_option maxHeartbeats 1200000 in
def strip (N q : ℕ) (Y U : ℝ) :=
  Set.Icc (-U) U ∩ {x : ℝ | (N:ℝ) ≤ Y*q*(1+N*|x|)}

set_option maxHeartbeats 1200000 in
theorem strip_m (N q : ℕ) (Y U : ℝ) : MeasurableSet (strip N q Y U) :=
  measurableSet_Icc.inter (isClosed_le continuous_const
    (show Continuous (fun x : ℝ => Y*q*(1+N*|x|)) by fun_prop)).measurableSet

set_option maxHeartbeats 1200000 in
theorem strip_sub (N q : ℕ) (Y U : ℝ) : strip N q Y U ⊆ Set.Icc (-U) U := Set.inter_subset_left

set_option maxHeartbeats 1200000 in
theorem projection_bound {q : ℕ} (p : 0 < q) {R U Y : ℝ} (r : 1 ≤ R)
    (t : (q:ℝ) ≤ R*q.totient) (u : 0 ≤ U) (y : 0 ≤ Y) :
    2*(q*(R^9*(1+U))) + q.totient*(2*‖(ramCoeff q:ℂ)‖^2*(R^9*(Y*q+(1+U)))) ≤
      4*R^10*(q*(1+U)+Y) := by
  have e : 1 ≤ (q.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr p)
  have a : 1 ≤ (q:ℝ) := by exact_mod_cast p
  have m : |mu q| ≤ 1 := by unfold mu; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=q)
  have f := zero_lt_one.trans_le e
  have g := zero_lt_one.trans_le r
  have b : ‖(ramCoeff q:ℂ)‖^2 ≤ (1/q.totient:ℝ)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Complex.norm_real,Real.norm_eq_abs,ramCoeff,abs_div,abs_of_pos f]
    exact div_le_div_of_nonneg_right m f.le
  have h : Y*q+(1+U) ≤ q*(Y+(1+U)) := by
    linarith only [le_mul_of_one_le_left (show 0 ≤ 1+U by positivity) a]
  calc
    _ ≤ 2*(q*(R^9*(1+U))) + q.totient*(2*(1/q.totient:ℝ)^2*(R^9*(q*(Y+(1+U))))) := by
      gcongr
    _ = 2*(q*(R^9*(1+U))) + (q/(q.totient:ℝ))*(2*R^9*(Y+(1+U))) := by field_simp
    _ ≤ 2*(q*(R^10*(1+U))) + R*(2*R^9*(Y+(1+U))) := by
      gcongr
      · decide
      exact (div_le_iff₀ f).mpr t
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R^10),
        mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ R^10*(1+U)),
        mul_nonneg (by positivity : 0 ≤ R^10) y]

set_option maxHeartbeats 1200000 in
theorem projected (N q k : ℕ) (f : ℕ → ℂ) {U Y : ℝ} :
    integralSq (strip N q Y U) (fun x => part 0 N (good q f) (k/(q:ℝ)+x)) ≤
      2*Major.area U (dev N q k f) +
      2*‖(ramCoeff q:ℂ)‖^2*integralSq (strip N q Y U) (part 0 N (good q f)) := by
  have s := strip_sub N q Y U
  have h := test_mono (dev_cont N q k f) s
  have a := ((dev_cont N q k f).norm.pow 2).integrableOn_Icc.mono_set
    (μ:=volume) s
  have b := ((continuous_part 0 N (good q f)).norm.pow 2).integrableOn_Icc.mono_set
    (μ:=volume) s
  let F (x : ℝ) := part 0 N (good q f) (k/(q:ℝ)+x)
  have e : Continuous F := by unfold F;have r124Fact0 := @continuous_part; fun_prop
  refine (integral_mono ((e.norm.pow 2).integrableOn_Icc.mono_set s)
    ((a.const_mul 2).add (b.const_mul (2*‖(ramCoeff q:ℂ)‖^2))) ?_).trans ?_
  · intro x
    have t := norm_sub_norm_le (F x) ((ramCoeff q:ℂ) * part 0 N (good q f) x)
    rw [norm_mul] at t
    change ‖F x‖ - _ ≤ ‖dev N q k f x‖ at t
    change ‖F x‖^2 ≤ 2*‖dev N q k f x‖^2+2*‖(ramCoeff q:ℂ)‖^2*‖part 0 N (good q f) x‖^2
    have u := sub_le_iff_le_add.mp t
    linarith only [pow_le_pow_left₀ (norm_nonneg _) u 2,
      sq_nonneg (‖dev N q k f x‖-‖(ramCoeff q:ℂ)‖*‖part 0 N (good q f) x‖)]
  · simp only [Pi.add_apply]
    rw [integral_add (a.const_mul _) (b.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl

set_option maxHeartbeats 1200000 in
theorem on_reduced {ε : ℝ} (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N →
    ∀ (f : ℕ → ℂ) (U Y : ℝ), HasTwists N q (cost N ε) f →
      0 ≤ U → U ≤ 1 → 0 ≤ Y →
    (∑ k ∈ units q, integralSq (strip N q Y U)
        (fun x => part 0 N (good q f) (k/(q:ℝ)+x))) ≤
      4*cost N ε^10*(q*(1+N*U)+Y) := by
  filter_upwards [character e e1, basic e,Center.totient_small (show (0:ℝ) < 1 by norm_num),
    Dispersion.logSaving 1 e zero_lt_one] with N b r a l
  intro q p v f U Y h u j y
  let _ : NeZero q := ⟨p.ne'⟩
  have c : 1 ≤ cost N ε := by linarith only [r.2.1]
  have z : (q:ℝ) ≤ cost N ε*q.totient := by
    rw [pow_one] at l
    exact (a q p v).trans (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))
  have s : Admits N ((1:DirichletCharacter ℂ q)=1) (strip N q Y U) U (Y*q) :=
    ⟨strip_m _ _ _ _,strip_sub _ _ _ _,u,j,by positivity,fun _ _ w => w.2⟩
  have d := b _ _ _ _ _ (h 1) s
  have m := dev_area (zero_le_one.trans c) h u j b
  refine (sum_le_sum (fun k (_ : k ∈ units q) => projected N q k f)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,unit_card]
  refine le_trans ?_ (projection_bound p c z (by positivity : (0:ℝ) ≤ N*U) y)
  exact add_le_add (mul_le_mul_of_nonneg_left m (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by positivity)) (by positivity))

end
end R124.Paper.Minor
end

-- R124Port.MinorTotal
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Goldbach GoldbachSmoothing
open Dispersion Moment

set_option maxHeartbeats 1200000 in
theorem full (N : ℕ) (c : ℕ → ℂ) :
    (∫ x, ‖part 0 N c x‖^2 ∂circle) = ∑ n ∈ Ioc 0 N, ‖c n‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  have e (x : ℝ) : (↑(‖part 0 N c x‖^2) : ℂ) =
      ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N, (c n * conj (c m)) * osc (n+ - (m:ℤ)) x := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',part]
    simp only [map_sum,map_mul,osc_conj,sum_mul_sum,osc_add]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun n _ => on_circle (by have r124Fact0 := @osc_cont; fun_prop))]
  refine sum_congr rfl fun n hn => ?_
  rw [integral_finsetSum _ (fun m _ => on_circle (by have r124Fact0 := @osc_cont; fun_prop))]
  simp_rw [integral_const_mul,ortho]
  rw [sum_eq_single_of_mem n hn]
  · simp [Complex.mul_conj']
  intro m _ h
  rw [ite_eq_right (show (n:ℤ)+ -(m:ℤ) ≠ 0 by omega),mul_zero]

variable {N q : ℕ} {A B : ℝ} {f : ℕ → ℂ}
set_option maxHeartbeats 1200000 in
def Bounded (N : ℕ) (A : ℝ) (f : ℕ → ℂ) := ∀ n ∈ Ioc 0 N, ‖f n‖ ≤ A
set_option maxHeartbeats 1200000 in
def Rough (N : ℕ) (B : ℝ) (f : ℕ → ℂ) :=
  ∀ n ∈ Ioc 0 N, f n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → B < p

set_option maxHeartbeats 1200000 in
theorem total (h : Bounded N A f) :
    (∫ x, ‖part 0 N f x‖^2 ∂circle) ≤ N*A^2 := by
  rw [full]
  exact (sum_le_card_nsmul _ _ _ (fun i hi => pow_le_pow_left₀ (norm_nonneg _)
    (h i hi) 2)).trans_eq (by simp [nsmul_eq_mul])

set_option maxHeartbeats 1200000 in
theorem multiple_size (N p : ℕ) :
    #((Ioc 0 N).filter (fun i => p ∣ i)) = N/p := by
  rw [← Nat.card_multiples]
  apply card_bij (fun i _ => i-1)
  · intro i hi
    obtain ⟨m,d⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := mem_Ioc.mp m
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel a]⟩
  · intro i hi j hj e
    obtain ⟨m,_⟩ := mem_Ioc.mp (mem_filter.mp hi).1
    obtain ⟨l,_⟩ := mem_Ioc.mp (mem_filter.mp hj).1
    omega
  intro i hi
  obtain ⟨m,l⟩ := mem_filter.mp hi
  have := mem_range.mp m
  exact ⟨i+1,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),l⟩,by simp⟩

set_option maxHeartbeats 1200000 in
theorem bad_norm (f : ℕ → ℂ) (q n : ℕ) :
    bad q f n = if n.Coprime q then 0 else f n := by
  rw [bad,Pi.sub_apply]
  split
  · rename_i h
    rw [on_unit h,sub_self]
  · rename_i h
    rw [off_unit h,sub_zero]

set_option maxHeartbeats 1200000 in
theorem bad_pays (p : 0 < q) (pb : 0 < B) (h : Bounded N A f) (g : Rough N B f) :
    (∫ x, ‖part 0 N (bad q f) x‖^2 ∂circle) ≤ #q.divisors * ((N:ℝ)/B*A^2) := by
  let D := q.divisors.filter (fun d : ℕ => B < (d:ℝ))
  have v (n : ℕ) (hn : n ∈ Ioc 0 N) :
      ‖bad q f n‖^2 ≤ ∑ d ∈ D, if d ∣ n then A^2 else 0 := by
    rw [bad_norm]
    have z : 0 ≤ ∑ d ∈ D, if d ∣ n then A^2 else 0 :=
      sum_nonneg fun i _ => by split <;> positivity
    split
    · simpa using z
    rename_i b
    by_cases e : f n = 0
    · simpa [e] using z
    obtain ⟨d,m,i,j⟩ := Nat.Prime.not_coprime_iff_dvd.mp b
    have u : d ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨j,p.ne'⟩,g n hn e d m i⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (h n hn) 2).trans
      (by simpa only [ite_eq_left i] using
        (single_le_sum (f:=fun r => if r ∣ n then A^2 else 0)
          (fun r _ => by split <;> positivity) u))
  rw [full]
  apply (sum_le_sum v).trans
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((N:ℝ)/B*A^2) ?_).trans ?_
  · intro d hd
    have e := (mem_filter.mp hd).2
    rw [← sum_filter,sum_const,nsmul_eq_mul,multiple_size]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) pb e.le)) (sq_nonneg _)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)

end
end R124.Paper.Minor
end

-- R124Port.MinorCover
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Goldbach GoldbachSmoothing
open Dispersion Moment

set_option maxHeartbeats 1200000 in
theorem fractionD {a q : ℕ} (hq : 0 < q) (ha : a ≤ 2*q) :
    ∃ d ∈ q.divisors, ∃ k ∈ units d, ∃ j ∈ range 3,
      (a:ℝ)/q = (k:ℝ)/d + j := by
  have r : a % q ∈ (freqSet q).image (expand q) := by
    rw [freq_image];exact mem_range.mpr (Nat.mod_lt a hq)
  obtain ⟨⟨d,k⟩,h,e⟩ := mem_image.mp r
  obtain ⟨hd,hk⟩ := mem_sigma.mp h
  have dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have p : 0 < d := Nat.pos_of_mem_divisors hd
  refine ⟨d,hd,k,hk,a/q,mem_range.mpr ?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul hq];omega
  have f : (↑(q/d:ℕ):ℝ)*k + (q:ℝ)*↑(a/q:ℕ) = a := by
    change (q/d)*k = a % q at e
    exact_mod_cast (show (q/d)*k+q*(a/q) = a by rw [e,Nat.mod_add_div])
  have b : (↑(q/d:ℕ):ℝ) * d = q := by exact_mod_cast Nat.div_mul_cancel dvd
  field_simp
  linarith only [congrArg (fun t : ℝ => t*(d:ℝ)) f,congrArg (fun t : ℝ => t*(k:ℝ)) b]

set_option maxHeartbeats 1200000 in
def sheet (N q k i : ℕ) (Y U : ℝ) := {x : ℝ | x - ((k:ℝ)/q+i) ∈ strip N q Y U}

set_option maxHeartbeats 1200000 in
theorem sheet_m (N q k i : ℕ) (Y U : ℝ) : MeasurableSet (sheet N q k i Y U) :=
  (strip_m N q Y U).preimage (show Measurable (fun x : ℝ => x - ((k:ℝ)/q+i))
    by fun_prop)

set_option maxHeartbeats 1200000 in
theorem cover_minor {N j : ℕ} {P x u : ℝ} (n : 0 < N) (p : 0 < P) (z : 0 < j)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (a : ¬Margins.arc N P x) (l : x ∈ Fejer.neighbourhood j u) :
    ∃ q ∈ j.divisors, ∃ k ∈ units q, ∃ i ∈ range 3, x ∈ sheet N q k i (N/P) (u/j) := by
  let b := round ((j:ℝ)*x)
  have e := abs_le.mp (abs_sub_round ((j:ℝ)*x))
  have r : 0 < (j:ℝ) := by positivity
  have bn : 0 ≤ b := by
    by_contra! g
    have w : (b:ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    linarith only [e.2,w,mul_pos r hx.1]
  have hi : (b.toNat:ℝ) = b := by rw [← Int.cast_natCast,Int.toNat_of_nonneg bn]
  have up : b.toNat ≤ 2*j := by
    by_contra! g
    have w : 2*(j:ℝ)+1 ≤ b.toNat := by exact_mod_cast (by omega : 2*j+1 ≤ b.toNat)
    linarith only [e.1,hi,w,r,mul_le_of_le_one_right r.le hx.2]
  obtain ⟨q,c,k,h,i,t,m⟩ := fractionD z up
  have qn := Nat.pos_of_mem_divisors c
  have qp : 0 < (q:ℝ) := by positivity
  have np : 0 < (N:ℝ) := by positivity
  let y := x - ((k:ℝ)/q+i)
  have s : |y| ≤ u/j := by
    dsimp only [y]
    rw [← m,hi,le_div_iff₀ r,mul_comm _ (j:ℝ),← abs_of_pos r,← abs_mul,abs_of_pos r,
      mul_sub,mul_div_cancel₀ _ r.ne']
    exact l
  refine ⟨q,c,k,h,i,t,abs_le.mp s,?_⟩
  change (N:ℝ) ≤ N/P*q*(1+N*|y|)
  by_cases w : (q:ℝ) ≤ P
  · have v : P < N * |(q:ℝ)*x - (↑((k:ℤ)+(q:ℤ)*(i:ℤ)):ℝ)| :=
      lt_of_not_ge (fun g => a ⟨q,qn,w,_,g⟩)
    push_cast at v
    rw [show (q:ℝ)*x-(k+q*(i:ℝ)) = q*y by dsimp only [y];field_simp,
      abs_mul,abs_of_pos qp] at v
    field_simp
    linarith
  have g : (N:ℝ) ≤ N/P*q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge w) np.le
  exact g.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

set_option maxHeartbeats 1200000 in
def tile (N q k i : ℕ) (Y U : ℝ) (f : ℕ → ℂ) :=
  (sheet N q k i Y U).indicator fun x => ‖part 0 N (good q f) x‖^2

set_option maxHeartbeats 1200000 in
theorem tile_int (N q k i : ℕ) (Y U : ℝ) (f : ℕ → ℂ) :
    Integrable (tile N q k i Y U f) volume := by
  refine (integrable_indicator_iff (sheet_m _ _ _ _ _ _)).mpr ?_
  apply (((continuous_part 0 N (good q f)).norm.pow 2).integrableOn_Icc
    (a:=k/(q:ℝ)+i-U) (b:=k/(q:ℝ)+i+U)).mono_set
  intro x hx
  have e := strip_sub _ _ _ _ (show x - ((k:ℝ)/q+i) ∈ strip N q Y U from hx)
  exact ⟨by linarith only [e.1],by linarith only [e.2]⟩

set_option maxHeartbeats 1200000 in
theorem tile_nn (N q k i : ℕ) (Y U : ℝ) (f : ℕ → ℂ) (x : ℝ) :
    0 ≤ tile N q k i Y U f x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

set_option maxHeartbeats 1200000 in
theorem tile_integral (N q k i : ℕ) (Y U : ℝ) (f : ℕ → ℂ) :
    (∫ x, tile N q k i Y U f x ∂circle) ≤ integralSq (strip N q Y U)
      (fun x => part 0 N (good q f) (k/(q:ℝ)+x)) := by
  refine (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall (tile_nn _ _ _ _ _ _ _)) (tile_int N q k i Y U f)).trans_eq ?_
  rw [← integral_add_left_eq_self (tile N q k i Y U f) (k/(q:ℝ)+i),
    integralSq,← integral_indicator (strip_m _ _ _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : k/(q:ℝ)+i+x ∈ sheet N q k i Y U ↔ x ∈ strip N q Y U := by
    simp [sheet]
  dsimp only
  by_cases h : x ∈ strip N q Y U
  · rw [tile,Set.indicator_of_mem (e.mpr h),Set.indicator_of_mem h]
    have t : (k:ℝ)/q+i+x = (↑(i:ℤ):ℝ)+((k:ℝ)/q+x) := by push_cast;ring
    simp only [t,part,osc_int_left]
  rw [tile,Set.indicator_of_notMem (e.not.mpr h),Set.indicator_of_notMem h]

end
end R124.Paper.Minor
end

-- R124Port.MinorEnvelope
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Goldbach GoldbachSmoothing
open Dispersion Moment

set_option maxHeartbeats 1200000 in
def control (N q : ℕ) (Y U : ℝ) (f : ℕ → ℂ) (x : ℝ) :=
  2*‖part 0 N (bad q f) x‖^2 + 2*∑ k ∈ units q, ∑ i ∈ range 3, tile N q k i Y U f x

set_option maxHeartbeats 1200000 in
theorem control_nn (N q : ℕ) (Y U : ℝ) (f : ℕ → ℂ) (x : ℝ) :
    0 ≤ control N q Y U f x := by
  have v := sum_nonneg (s:=units q) fun k _ =>
    sum_nonneg (s:=range 3) fun i _ => tile_nn N q k i Y U f x
  unfold control
  positivity

set_option maxHeartbeats 1200000 in
theorem control_int (N q : ℕ) (Y U : ℝ) (f : ℕ → ℂ) :
    Integrable (control N q Y U f) circle :=
  ((on_circle ((continuous_part 0 N (bad q f)).norm.pow 2)).const_mul _).add
    ((integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ =>
      (tile_int N q k i Y U f).restrict).const_mul _)

set_option maxHeartbeats 1200000 in
theorem control_at (N q : ℕ) (Y U : ℝ) (f : ℕ → ℂ) {k i : ℕ} {x : ℝ}
    (a : k ∈ units q) (b : i ∈ range 3) (h : x ∈ sheet N q k i Y U) :
    ‖part 0 N f x‖^2 ≤ control N q Y U f x := by
  have t := (single_le_sum (s:=range 3) (f:=fun j => tile N q k j Y U f x)
    (fun j _ => tile_nn _ _ _ _ _ _ _ _) b).trans (single_le_sum (s:=units q)
      (f:=fun l => ∑ j ∈ range 3, tile N q l j Y U f x) (fun l _ =>
        sum_nonneg fun j _ => tile_nn _ _ _ _ _ _ _ _) a)
  rw [tile,Set.indicator_of_mem h] at t
  have e : part 0 N f x = part 0 N (bad q f) x + part 0 N (good q f) x := by
    simp only [part,bad,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_add_cancel]
  rw [e,control]
  linarith only [t,pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le (part 0 N (bad q f) x) (part 0 N (good q f) x)) 2,
    sq_nonneg (‖part 0 N (bad q f) x‖-‖part 0 N (good q f) x‖)]

set_option maxHeartbeats 1200000 in
theorem control_sum (N q : ℕ) (Y U : ℝ) (f : ℕ → ℂ) :
    (∫ x, control N q Y U f x ∂circle) ≤
      2*(∫ x, ‖part 0 N (bad q f) x‖^2 ∂circle) +
      6*∑ k ∈ units q, integralSq (strip N q Y U)
        (fun x => part 0 N (good q f) (k/(q:ℝ)+x)) := by
  have a : Integrable (fun x => ‖part 0 N (bad q f) x‖^2) circle :=
    on_circle ((continuous_part _ _ _).norm.pow _)
  have t (k i : ℕ) : Integrable (tile N q k i Y U f) circle := (tile_int _ _ _ _ _ _ _).restrict
  have t' (k : ℕ) := integrable_finsetSum (range 3) (fun i _ => t k i)
  unfold control
  rw [integral_add (a.const_mul _) ((integrable_finsetSum (units q) (fun k _ => t' k)).const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun k _ => t' k)]
  apply add_le_add le_rfl
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [integral_finsetSum _ (fun i _ => t k i)]
  exact (mul_le_mul_of_nonneg_left
    (sum_le_card_nsmul _ _ _ fun i _ => tile_integral N q k i Y U f) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by rw [nsmul_eq_mul,card_range];push_cast;ring)

set_option maxHeartbeats 1200000 in
theorem window_majorant {N j : ℕ} {P u : ℝ} {s : Set ℝ} (n : 0 < N) (p : 0 < P)
    (z : 0 < j) (hs : MeasurableSet s) (h : ∀ x ∈ s, ¬Margins.arc N P x) (f : ℕ → ℂ) :
    Fejer.window s (part 0 N f) j u ≤
      ∑ q ∈ j.divisors, ∫ x, control N q (N/P) (u/j) f x ∂circle := by
  unfold Fejer.window
  have m := hs.inter (Fejer.meas_neighbourhood j u)
  have v := on_circle ((continuous_part 0 N f).norm.pow 2)
  have t (q : ℕ) := control_int N q (N/P) (u/j) f
  rw [← integral_finsetSum _ (fun q _ => t q),← integral_indicator m]
  refine integral_mono_ae (v.indicator m)
    (integrable_finsetSum _ (fun q _ => t q)) ?_
  filter_upwards [show ∀ᵐ x ∂circle, x ∈ Set.Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with x a
  by_cases e : x ∈ s ∩ Fejer.neighbourhood j u
  · obtain ⟨q,l,k,b,i,r,g⟩ := cover_minor n p z a (h x e.1) e.2
    rw [Set.indicator_of_mem e]
    exact (control_at N q _ _ f b r g).trans
      (single_le_sum (f:=fun q => control N q (N/P) (u/j) f x) (fun _ _ => control_nn _ _ _ _ _ _) l)
  rw [Set.indicator_of_notMem e]
  exact sum_nonneg fun _ _ => control_nn _ _ _ _ _ _

end
end R124.Paper.Minor
end

-- R124Port.MinorWindows
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Goldbach GoldbachSmoothing
open Dispersion Moment

variable {N j q : ℕ} {P B R u ε : ℝ} {f : ℕ → ℂ}

set_option maxHeartbeats 1200000 in
theorem card_d {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N → (#q.divisors:ℝ) ≤ cost N ε := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (Det.ceiling_small 1 1 e)]
    with N a
  intro q p n
  have b := a N (by simp)
  rw [pow_one] at b
  exact (Nat.cast_le.mpr (show #q.divisors ≤ Det.ceiling N from
    Finset.le_sup (f:=fun i : ℕ => #i.divisors) (mem_Icc.mpr ⟨p,n⟩))).trans b

set_option maxHeartbeats 1200000 in
theorem per_q (r : 1 ≤ R) (p : 0 < P) (a : 0 < B) (v : 0 ≤ u)
    (qn : 0 < q) (qj : q ≤ j) (c : (#q.divisors:ℝ) ≤ R)
    (h : Bounded N R f) (g : Rough N B f)
    (core : (∑ k ∈ units q, integralSq (strip N q (N/P) (u/j))
      (fun x => part 0 N (good q f) (k/(q:ℝ)+x))) ≤
        4*R^10*(q*(1+N*(u/j))+(N:ℝ)/P)) :
    (∫ x, control N q (N/P) (u/j) f x ∂circle) ≤
      26*R^10*(j+N*u+(N:ℝ)/P+(N:ℝ)/B) := by
  have s := zero_lt_one.trans_le r
  have m := qn.trans_le qj
  have d : q*(1+N*(u/j))+(N:ℝ)/P ≤ j+N*u+(N:ℝ)/P := by
    apply add_le_add _ le_rfl
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr qj) (by positivity :
      0 ≤ 1+N*(u/j))).trans_eq (by field_simp)
  have w : #q.divisors*((N:ℝ)/B*R^2) ≤ R^10*((N:ℝ)/B) := by
    refine (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (N:ℝ)/B*R^2)).trans ?_
    rw [show R*(N/B*R^2) = R^3*(N/B) by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r (by decide)) (by positivity)
  have b := (bad_pays qn a h g).trans w
  have t := core.trans (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 4*R^10))
  linarith only [control_sum N q (N/P) (u/j) f,b,t,
    mul_nonneg (show 0 ≤ R^10 by positivity) (by positivity : (0:ℝ) ≤ j+N*u+N/P),
    mul_nonneg (show 0 ≤ R^10 by positivity) (by positivity : (0:ℝ) ≤ N/B)]

set_option maxHeartbeats 1200000 in
def Complete (N : ℕ) (R B : ℝ) (f : ℕ → ℂ) : Prop :=
  Bounded N R f ∧ Rough N B f ∧ ∀ q : ℕ, 0 < q → q ≤ N → HasTwists N q R f

set_option maxHeartbeats 1200000 in
theorem restriction (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (f : ℕ → ℂ) (B P : ℝ) (s : Set ℝ),
    Complete N (cost N ε) B f → 0 < B → 0 < P → MeasurableSet s →
    (∀ x ∈ s, ¬Margins.arc N P x) → ∀ j : ℕ, 0 < j → j ≤ N →
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    Fejer.window s (part 0 N f) j u ≤ cost N ε^12*(j+N*u+(N:ℝ)/P+(N:ℝ)/B) := by
  filter_upwards [on_reduced e e1,card_d e,basic e] with N z c b
  intro f B P s h a p m l j d w u v t
  have n := d.trans_le w
  have r : 1 ≤ cost N ε := by linarith only [b.2.1]
  have b' := zero_lt_one.trans_le r
  have i : u/j ≤ 1 := div_le_one_of_le₀
    (t.trans (by exact_mod_cast d : (1:ℝ) ≤ j)) (by positivity)
  apply (window_majorant n p d m l f).trans
  have g (q : ℕ) (hq : q ∈ j.divisors) :=
    let d₀ := Nat.pos_of_mem_divisors hq
    let d₁ := Nat.le_of_dvd d (Nat.dvd_of_mem_divisors hq)
    let d₂ := d₁.trans w
    per_q r p a v d₀ d₁ (c q d₀ d₂) h.1 h.2.1 (z _ d₀ d₂ f _ _ (h.2.2 q d₀ d₂)
      (by positivity : 0 ≤ u/j) i (by positivity : 0 ≤ (N:ℝ)/P))
  apply (sum_le_card_nsmul _ _ _ g).trans
  rw [nsmul_eq_mul]
  calc
    _ ≤ cost N ε*(cost N ε*cost N ε^10*(j+N*u+N/P+N/B)) := by
      gcongr
      · exact c j d w
      · linarith only [b.2.1]
    _ = _ := by ring

end
end R124.Paper.Minor
end

-- R124Port.MinorFejer
section
namespace R124.Paper.Minor
open Center Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Margins

set_option maxHeartbeats 1200000 in
def small : ℝ := Fejer.η/12
set_option maxHeartbeats 1200000 in
theorem small_pos : 0 < small := by unfold small Fejer.η;norm_num
set_option maxHeartbeats 1200000 in
theorem small_one : small ≤ 1 := by unfold small Fejer.η;norm_num
set_option maxHeartbeats 1200000 in
theorem hand (N : ℕ) : cost N small ^ 12 = Fejer.loss N := by
  rw [cost,Fejer.loss,← Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ))]
  norm_num [small]

set_option maxHeartbeats 1200000 in
structure Cover (N L Z : ℕ) (s : Set ℝ) (R : ℝ → ℝ) : Prop where
  intR : Integrable R circle
  nn : ∀ x, 0 ≤ R x
  major : ∀ x ∈ s, 1 ≤ R x
  x0 : Fejer.coeff R 0 ≤ Fejer.loss N / (Z*(Z:ℝ)^δ)
  x1 : Fejer.spectrum (4*L*Z) R ≤ Fejer.loss N * Z / (Z:ℝ)^δ

set_option maxHeartbeats 1200000 in
theorem bridge :
    ∀ᶠ N : ℕ in atTop, ∀ (Z L : ℕ), 2*L ≤ N →
      ∀ (B P : ℝ), 0 < B → 0 < P →
      ∀ (f : ℕ → ℂ) (s : Set ℝ) (R : ℝ → ℝ), MeasurableSet s →
      (∀ x ∈ s, ¬Margins.arc N P x) →
      Complete N (cost N small) B f → Cover N L Z s R →
      Fejer.Input N L Z P B ((Z:ℝ)^δ) s (part 0 N f) R := by
  filter_upwards [basic small_pos,restriction small_pos small_one] with N n v
  intro Z L h B P b p f s R m a c w
  have k : 1 ≤ cost N small := by linarith only [n.2.1]
  refine ⟨m,continuous_part _ _ _,w.intR,w.nn,w.major,w.x0,w.x1,
    (total c.1).trans ?_,?_⟩
  · rw [← hand];gcongr;decide
  intro j hj u g e
  obtain ⟨d,l⟩ := mem_Icc.mp hj
  have t := v f B P s c b p m a j d (l.trans h) u g.le e
  rw [hand] at t
  apply t.trans
  have y : (j:ℝ) ≤ 2*L := by exact_mod_cast l
  have y' := mul_le_mul_of_nonneg_left y (by rw [← hand]; positivity : 0 ≤ Fejer.loss N)
  unfold Fejer.windowCost
  linarith only [y']

set_option maxHeartbeats 1200000 in
theorem length :
    ∀ᶠ N : ℕ in atTop, ∀ Z L : ℕ, (Z:ℝ)*L ≤ N*Fejer.loss N →
      (N:ℝ)^(r/2) ≤ Z → 2*L ≤ N := by
  filter_upwards [Major.power_lt 2 (show Fejer.η < r/2 by unfold Fejer.η r; norm_num),
    Fejer.loss_large 1] with N a b
  intro Z L d v
  have t := mul_le_mul_of_nonneg_right (a.le.trans v) (Nat.cast_nonneg (α:=ℝ) L)
  have n : 0 < Fejer.loss N := by linarith
  change 2*Fejer.loss N*L ≤ Z*L at t
  suffices (2:ℝ)*L ≤ N by exact_mod_cast this
  apply le_of_mul_le_mul_right _ n
  linarith only [d,t]

set_option maxHeartbeats 1200000 in
theorem bilinear :
    ∀ᶠ N : ℕ in atTop, ∀ (p : Rate), p ∈ rates →
    ∀ (Z L : ℕ), 0 < Z → 0 < L → (Z:ℝ)*L ≤ N*Fejer.loss N →
      (N:ℝ)^(r/2) ≤ Z → (Z:ℝ) ≤ (N:ℝ)^(t p+2*r) →
    ∀ (f : ℕ → ℂ) (s : Set ℝ) (R : ℝ → ℝ), MeasurableSet s →
      (∀ x ∈ s, ¬Margins.arc N ((N:ℝ)^(0.48:ℝ)) x) →
      Complete N (cost N small) ((N:ℝ)^(t p)) f → Cover N L Z s R →
    ∀ (K : Finset ℕ), K ⊆ box L → ∀ (a b : ℕ → ℂ),
      (∀ n ∈ Fejer.dyad Z, ‖a n‖ ≤ Fejer.loss N) → (∀ k ∈ K, ‖b k‖ ≤ Fejer.loss N) →
    (∫ x in s, ‖part 0 N f x‖ * ‖Fejer.bilinear (Fejer.dyad Z) K a b x‖ ∂circle)
      ≤ (N:ℝ)^(1-5*Fejer.η) := by
  filter_upwards [length,Fejer.uniform,bridge,eventually_gt_atTop 0] with N l v d n
  intro p hp Z L a b c u g f s R m y j w
  have t' := l _ _ c u
  exact v p hp Z L a b (by omega) c u g s (part 0 N f) R
    (d Z L t' _ _ (by positivity) (by positivity) f s R m y j w)

end
end R124.Paper.Minor
end

-- R124Port.WedgeGrid
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1050000 in
def ray (K : ℕ) (x : ℝ) := ∑ r ∈ range K, osc r x
set_option maxHeartbeats 1050000 in
def node (H j : ℕ) : ℝ := j / (2*H:ℝ)
set_option maxHeartbeats 1050000 in
def point (H j : ℕ) (x : ℝ) := ‖ray H (x - node H j)‖^2
set_option maxHeartbeats 1050000 in
def value (H K : ℕ) (x : ℝ) := (∑ j ∈ range K, point H j x)/(2*H^2:ℝ)
set_option maxHeartbeats 1050000 in
def coef (H K : ℕ) (m : ℤ) := ray K (-(m:ℝ)/(2*H:ℝ)) / (2*(H:ℂ)^2)

set_option maxHeartbeats 1050000 in
theorem ray_size (K : ℕ) (x : ℝ) : ‖ray K x‖ ≤ K :=
  (norm_sum_le _ _).trans_eq (by simp)

set_option maxHeartbeats 1050000 in
theorem ray_norm (K : ℕ) (x : ℝ) : ‖ray K x‖ = ‖Major.dirichlet K x‖ := by
  have e : ∑ j ∈ range K, osc (↑(j+1:ℕ)) x = Major.dirichlet K x := by
    rw [dirichlet_eq,box_ioc,← Ico_add_one_add_one_eq_Ioc,
      ← sum_Ico_add' (fun j : ℕ => osc j x),Nat.Ico_zero_eq_range]
  rw [← e]
  simp only [Nat.cast_add,Nat.cast_one,osc_add,← sum_mul,norm_mul,osc_norm,mul_one]
  rfl

set_option maxHeartbeats 1050000 in
theorem ray_bound (K : ℕ) (x : ℝ) : 4*Fejer.gap x*‖ray K x‖ ≤ 2 := by
  rw [ray_norm]
  exact dirichlet_bound _ _

set_option maxHeartbeats 1050000 in
theorem away {r x : ℝ} (a : r ≤ |x|) (l : |x| ≤ 1-r) : r ≤ Fejer.gap x := by
  let n := round x
  change r ≤ |x-(n:ℝ)|
  rcases lt_trichotomy n 0 with h|h|h
  · have u : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith only [u,(abs_le.mp l).1,le_abs_self (x-(n:ℝ))]
  · simpa only [h,Int.cast_zero,sub_zero] using a
  have u : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith only [u,(abs_le.mp l).2,neg_le_abs (x-(n:ℝ))]

set_option maxHeartbeats 1050000 in
theorem shift_ray (i : ℕ) (x y : ℝ) : osc i (x-y) = osc i x * conj (osc i y) := by
  rw [osc_conj,osc,osc,osc,← Complex.exp_add]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 1050000 in
theorem entry (H j : ℕ) (x : ℝ) :
    (point H j x : ℂ) = ∑ a ∈ range H, ∑ b ∈ range H,
      osc ((a:ℤ)-b) x * osc j (-((a:ℝ)-b)/(2*H:ℝ)) := by
  rw [point,Complex.ofReal_pow,← Complex.mul_conj',ray,map_sum,sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [osc_conj,← osc_add,← sub_eq_add_neg,osc,osc,osc,← Complex.exp_add,node]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 1050000 in
theorem series (H K : ℕ) (x : ℝ) :
    (value H K x : ℂ) = ∑ a ∈ range H, ∑ b ∈ range H,
      coef H K (a-b) * osc (a-b) x := by
  rw [value,Complex.ofReal_div,Complex.ofReal_sum]
  simp only [entry,← sum_product' (s:=range H) (t:=range H)]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun ab _ => ?_
  simp only [coef,ray,Int.cast_sub,Int.cast_natCast,← mul_sum,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_pow,Complex.ofReal_natCast]
  ring

set_option maxHeartbeats 1050000 in
theorem coef_full {H a b : ℕ} (p : 0 < H) (ha : a ∈ range H) (hb : b ∈ range H) :
    coef H (2*H) (a-b) = if a = b then 1/(H:ℂ) else 0 := by
  have e : ray (2*H) (-((↑a-↑b:ℤ):ℝ) / (2*H:ℝ)) =
      ∑ i ∈ range (2*H), Dispersion.wave (2*H) b i * conj (Dispersion.wave (2*H) a i) := by
    refine sum_congr rfl fun i _ => ?_
    have g (c : ℕ) : Dispersion.wave (2*H) c i = osc c (node H i) := by
      rw [Dispersion.wave,osc,node];push_cast;congr 1;ring
    rw [g,g,osc_conj,← osc_add,osc,osc,node]
    push_cast
    congr 1;ring
  have va := mem_range.mp ha
  have vb := mem_range.mp hb
  rw [coef,e,Dispersion.ortho_wave (by omega),Nat.mod_eq_of_lt (by omega : b < 2*H),
    Nat.mod_eq_of_lt (by omega : a < 2*H)]
  simp only [show b=a ↔ a=b from eq_comm]
  split
  · push_cast
    have z : (H:ℂ) ≠ 0 := by exact_mod_cast p.ne'
    field_simp
  rw [zero_div]

set_option maxHeartbeats 1050000 in
theorem exact_mass {H : ℕ} (p : 0 < H) (x : ℝ) : value H (2*H) x = 1 := by
  apply Complex.ofReal_injective
  rw [series,Complex.ofReal_one]
  have t (a : ℕ) (ha : a ∈ range H) :
      (∑ b ∈ range H, coef H (2*H) (a-b) * osc (a-b) x) = 1/(H:ℂ) := by
    rw [sum_eq_single_of_mem _ ha]
    · rw [coef_full p ha ha,ite_eq_left rfl,sub_self,osc_zero,mul_one]
    intro b hb ne
    rw [coef_full p ha hb,ite_eq_right (Ne.symm ne),zero_mul]
  rw [sum_congr rfl t,sum_const,card_range,nsmul_eq_mul]
  have z : (H:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  field_simp

end
end R124.Paper.Wedge
end

-- R124Port.WedgeApprox
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1050000 in
def cutoffAt (H : ℕ) (y : ℝ) : ℕ :=
  if 0 ≤ y then min (2*H) (⌊y*(2*H)⌋₊+1) else 0

set_option maxHeartbeats 1050000 in
theorem cutoff_le (H : ℕ) (y : ℝ) : cutoffAt H y ≤ 2*H := by
  unfold cutoffAt
  split
  · exact min_le_left _ _
  omega

variable {H K i j : ℕ} {x y r : ℝ}

set_option maxHeartbeats 1050000 in
theorem earlier (h : 0 < H) (k : j ∈ range (2*H)) (y : ℝ) :
    j ∈ range (cutoffAt H y) ↔ node H j ≤ y := by
  rw [node,div_le_iff₀ (by positivity),mem_range,cutoffAt]
  split
  · rename_i p
    rw [lt_min_iff,and_iff_right (mem_range.mp k),Nat.lt_succ_iff,
      Nat.le_floor_iff (by positivity)]
  rename_i p
  exact iff_of_false (by omega)
    (not_le.mpr ((mul_neg_of_neg_of_pos (lt_of_not_ge p)
      (by positivity : (0:ℝ)<2*H)).trans_le (by positivity)))

set_option maxHeartbeats 1050000 in
def step (x y : ℝ) : ℂ := if x ≤ y then 1 else 0

set_option maxHeartbeats 1050000 in
theorem small_point (h : 0 < H) (k : j ∈ range (2*H)) (p : 0 < r)
    (a : 1/4 ≤ x) (b : x ≤ 3/4) (t : r ≤ 1/4)
    (g : r ≤ |x-node H j|) : point H j x ≤ (1/r)^2 := by
  have n : 0 ≤ node H j := by unfold node;positivity
  have u : node H j ≤ 1 := by
    rw [node,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (mem_range.mp k).le
  have e := away g (by rw [abs_le];constructor <;>linarith)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [le_div_iff₀ p]
  linarith only [ray_bound H (x-node H j),
    mul_le_mul_of_nonneg_right e (norm_nonneg (ray H (x-node H j)))]

set_option maxHeartbeats 1050000 in
theorem approximation (h : 0 < H) (p : 0 < r) (a : 1/4 ≤ x) (b : x ≤ 3/4)
    (t : r ≤ 1/4) (g : r ≤ |x-y|) :
    ‖(value H (cutoffAt H y) x:ℂ) - step x y‖ ≤ 1/(H*r^2) := by
  have hp : 0 < (H:ℝ) := by positivity
  let C := fun j => if node H j ≤ y then point H j x else 0
  let D := fun j => if x ≤ y then point H j x else 0
  have c : ∑ j ∈ range (2*H), C j = ∑ j ∈ range (cutoffAt H y), point H j x := by
    unfold C
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    rw [mem_filter]
    by_cases hj : j ∈ range (2*H)
    · rw [and_iff_right hj,earlier h hj]
    exact iff_of_false (fun u => hj u.1) (fun u => hj (range_mono (cutoff_le H y) u))
  have d : (↑((∑ j ∈ range (2*H), D j)/(2*H^2:ℝ)):ℂ) = step x y := by
    unfold D step
    split
    · rw [show (∑ j ∈ range (2*H), point H j x)/(2*H^2:ℝ) = 1 from exact_mass h x]
      simp
    simp
  rw [← d,value,← c,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_div,
    abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*H^2),← sum_sub_distrib]
  have z (j : ℕ) (k : j ∈ range (2*H)) : |C j-D j| ≤ (1/r)^2 := by
    have e : 0 ≤ point H j x := sq_nonneg _
    dsimp only [C,D]
    split_ifs with f l l
    · rw [sub_self,abs_zero]; positivity
    · rw [sub_zero,abs_of_nonneg e]
      apply small_point h k p a b t
      rw [abs_of_pos (by linarith : 0 < x-y)] at g
      linarith [le_abs_self (x-node H j)]
    · rw [zero_sub,abs_neg,abs_of_nonneg e]
      apply small_point h k p a b t
      rw [abs_of_nonpos (sub_nonpos.mpr l)] at g
      linarith [neg_le_abs (x-node H j)]
    · rw [sub_self,abs_zero];positivity
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ _ z)) (by positivity : 0 ≤ (2*H^2:ℝ))).trans_eq ?_
  rw [nsmul_eq_mul,card_range]
  push_cast
  field_simp

set_option maxHeartbeats 1050000 in
theorem coef_bound (h : 0 < H) (k : K ≤ 2*H)
    (i₁ : i ∈ range H) (j₁ : j ∈ range H) :
    ‖coef H K (i-j)‖ ≤ 1/(H:ℝ) * (1+|(i:ℝ)-j|)⁻¹ := by
  have hp : 0 < (H:ℝ) := by positivity
  have x : |(i:ℝ)-j| < H := by
    have u : (i:ℝ)<H := by exact_mod_cast mem_range.mp i₁
    have v : (j:ℝ)<H := by exact_mod_cast mem_range.mp j₁
    rw [abs_lt];constructor <;>linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  let y := -((i:ℝ)-j)/(2*H)
  have z : |y| = |(i:ℝ)-j|/(2*H) := by
    unfold y; rw [abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ)<2*H)]
  have a : |y| ≤ 1/2 := by rw [z,div_le_iff₀ (by positivity)];linarith
  have e := away (le_refl |y|) (by linarith : |y| ≤ 1-|y|)
  have t := ray_bound K y
  rw [coef,norm_div,norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_natCast,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast]
  change ‖ray K y‖/(2*(H:ℝ)^2) ≤ _
  have w : ‖ray K y‖ ≤ 2*H := (ray_size K y).trans (by exact_mod_cast k)
  by_cases u : i = j
  · rw [u,sub_self,abs_zero,add_zero,inv_one,mul_one]
    field_simp
    linarith
  have l : (1:ℝ) ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne u with e|e
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast e
      linarith [neg_le_abs ((i:ℝ)-j)]
    have : (j:ℝ)+1 ≤ i := by exact_mod_cast e
    linarith [le_abs_self ((i:ℝ)-j)]
  have q : 4*(|(i:ℝ)-j|/(2*H))*‖ray K y‖ ≤ 2 := by
    rw [← z]
    linarith only [t,mul_le_mul_of_nonneg_right e (norm_nonneg (ray K y))]
  field_simp at q ⊢
  linarith only [q,mul_le_mul_of_nonneg_right l (norm_nonneg (ray K y))]

end
end R124.Paper.Wedge
end

-- R124Port.WedgeHarmonic
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1050000 in
def addr (l i : ℕ) := (decide (l ≤ i),((i:ℤ)-l).natAbs+1)

set_option maxHeartbeats 1050000 in
theorem addr_inj {l i j : ℕ} (e : addr l i = addr l j) : i=j := by
  simp only [addr,Prod.mk.injEq,decide_eq_decide] at e
  omega

set_option maxHeartbeats 1050000 in
theorem addr_mem {H l i : ℕ} (r : l ∈ range H) (s : i ∈ range H) :
    addr l i ∈ (univ : Finset Bool) ×ˢ box H := by
  have g := mem_range.mp r
  have w := mem_range.mp s
  simp only [mem_product,addr,mem_univ,box,mem_Icc,true_and]
  omega

set_option maxHeartbeats 1050000 in
theorem addr_size (l i : ℕ) : ((addr l i).2:ℝ) = |(i:ℝ)-l| + 1 := by
  simp only [addr,Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs,
    Int.cast_sub,Int.cast_natCast]

set_option maxHeartbeats 1050000 in
theorem separated {H : ℕ} (p : 0 < H) (t : ℕ → ℝ)
    (g : ∀ a b : ℕ, |(a:ℝ)-b| ≤ |t a-t b|) :
    ∑ i ∈ range H, (1+|t i|)⁻¹ ≤ 4*(1+Real.log H) := by
  obtain ⟨l,h,v⟩ := exists_min_image (range H) (fun i => |t i|) (nonempty_range_iff.mpr p.ne')
  let S := (univ : Finset Bool) ×ˢ box H
  let F (i : Bool × ℕ) := 2 * (i.2:ℝ)⁻¹
  have e (i : ℕ) (hi : i ∈ range H) : (1+|t i|)⁻¹ ≤ F (addr l i) := by
    have a := (g i l).trans (abs_sub _ _)
    have b : ((addr l i).2:ℝ) ≤ 2*(1+|t i|) := by
      rw [addr_size]
      linarith only [a,v i hi]
    have c : 0 < ((addr l i).2:ℝ) := by rw [addr_size];positivity
    unfold F
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) c,one_mul]
    exact b
  refine (sum_push (t:=S) (g:=F) (addr l) (fun _ w => addr_mem h w)
    (fun _ _ _ _ s => addr_inj s) e (fun _ _ => by unfold F;positivity)).trans ?_
  simp only [S,F,sum_product,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_bool,Nat.cast_ofNat]
  linarith only [TypeOne.harmonic H]

set_option maxHeartbeats 1050000 in
def hop (v : ℝ) (i j : ℕ) := v + Real.pi/2*((i:ℝ)-j)

set_option maxHeartbeats 1050000 in
theorem hop_sep (v : ℝ) (a i j : ℕ) : |(i:ℝ)-j| ≤ |hop v a i-hop v a j| := by
  rw [show hop v a i-hop v a j = -(Real.pi/2)*((i:ℝ)-j) by unfold hop;ring,abs_mul,
    abs_neg,abs_of_pos (by positivity : (0:ℝ) < Real.pi/2)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

set_option maxHeartbeats 1050000 in
theorem hop_one (v : ℝ) (i j : ℕ) :
    (1+|(i:ℝ)-j|)⁻¹ * (1+|hop v i j|)⁻¹ * (1+|v|) ≤
      (1+|(i:ℝ)-j|)⁻¹ + 2*(1+|hop v i j|)⁻¹ := by
  have b := abs_sub (hop v i j) (Real.pi/2*((i:ℝ)-j))
  rw [show hop v i j - Real.pi/2*((i:ℝ)-j)=v by unfold hop;ring,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < Real.pi/2)] at b
  field_simp
  linarith only [b,mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg ((i:ℝ)-j))]

set_option maxHeartbeats 1050000 in
theorem harmonic₁ {H : ℕ} (p : 0 < H) (i : ℕ) :
    ∑ j ∈ range H, (1+|(i:ℝ)-j|)⁻¹ ≤ 4*(1+Real.log H) :=
  separated p (fun j => (i:ℝ)-j) (by intro a b; rw [show (i:ℝ)-a-(i-b)= -((a:ℝ)-b) by ring,abs_neg])

set_option maxHeartbeats 1050000 in
theorem harmonic₂ {H : ℕ} (p : 0 < H) (v : ℝ) (i : ℕ) :
    ∑ j ∈ range H, (1+|(i:ℝ)-j|)⁻¹ * (1+|hop v i j|)⁻¹ ≤
      12*(1+Real.log H)*(1+|v|)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),sum_mul]
  apply (sum_le_sum fun j _ => hop_one v i j).trans
  rw [sum_add_distrib,← mul_sum]
  linarith only [harmonic₁ p i,separated p (hop v i) (hop_sep v i)]

set_option maxHeartbeats 1050000 in
theorem price {H K : ℕ} (p : 0 < H) (k : K ≤ 2*H) (v : ℝ)
    {A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) :
    ∑ i ∈ range H, ∑ j ∈ range H,
       ‖coef H K (i-j)‖ * (A+B*(1+|hop v i j|)⁻¹) ≤
         12*(1+Real.log H)*(A+B*(1+|v|)⁻¹) := by
  have h : ∀ i ∈ range H, (∑ j ∈ range H,
       ‖coef H K (i-j)‖ * (A+B*(1+|hop v i j|)⁻¹)) ≤
      1/(H:ℝ)*(A*(4*(1+Real.log H)) + B*(12*(1+Real.log H)*(1+|v|)⁻¹)) := by
    intro i hi
    refine le_trans (b:=1/(H:ℝ) * (A*(∑ j ∈ range H,(1+|(i:ℝ)-j|)⁻¹) +
      B*(∑ j ∈ range H, (1+|(i:ℝ)-j|)⁻¹*(1+|hop v i j|)⁻¹))) ?_ ?_
    · rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun j hj =>
        (mul_le_mul_of_nonneg_right (coef_bound p k hi hj) (by positivity :
          0 ≤ A+B*(1+|hop v i j|)⁻¹)).trans_eq (by ring)
    gcongr
    · exact harmonic₁ p i
    · exact harmonic₂ p v i
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul,card_range,← mul_assoc,mul_one_div_cancel (by positivity : (H:ℝ) ≠ 0),one_mul]
  linarith only [a,mul_nonneg a (Real.log_nonneg (by exact_mod_cast p : (1:ℝ) ≤ H))]

set_option maxHeartbeats 1050000 in
theorem total_price {H K : ℕ} (p : 0 < H) (k : K ≤ 2*H) :
    (∑ i ∈ range H, ∑ j ∈ range H, ‖coef H K (i-j)‖) ≤ 12*(1+Real.log H) := by
  simpa using price p k 0 zero_le_one le_rfl

end
end R124.Paper.Wedge
end

-- R124Port.WedgeLog
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1050000 in
def marker (M L : ℕ) (y : ℝ) : ℝ := 1/4+(Real.log y-Real.log M-Real.log L)/4
set_option maxHeartbeats 1050000 in
def slots (N : ℕ) := N^14
set_option maxHeartbeats 1050000 in
def limit (N M L t : ℕ) := cutoffAt (slots N) (marker M L (t+1/2))
set_option maxHeartbeats 1050000 in
def gate (N M L t d n : ℕ) := (value (slots N) (limit N M L t) (marker M L (d*(n:ℝ))):ℂ)

variable {N M L t d n : ℕ} {x y : ℝ}

set_option maxHeartbeats 1050000 in
theorem log_distance (_p : 0 < N) (h : 0 < x) (a : y ≤ 2*(N:ℝ)^2) (e : x+1/2 ≤ y) :
    1/(4*(N:ℝ)^2) ≤ Real.log y - Real.log x := by
  have q : 0 < y := by linarith
  have t := Real.log_le_sub_one_of_pos (div_pos h q)
  rw [Real.log_div h.ne' q.ne'] at t
  have z : 1/(4*(N:ℝ)^2) ≤ 1/2/y :=
    (one_div_le_one_div_of_le (by positivity) (by linarith : 2*y ≤ 4*(N:ℝ)^2)).trans_eq
      (by ring)
  apply z.trans
  have k : 1/2/y + x/y ≤ 1 := by rw [← add_div,div_le_iff₀ q];linarith
  linarith

set_option maxHeartbeats 1050000 in
theorem gap_nat (p : 0 < N) (e : t ≤ N) (u : 0 < d) (v : d ≤ N) (i : 0 < n) (j : n ≤ N) :
    1/(16*(N:ℝ)^2) ≤ |marker M L (d*(n:ℝ)) - marker M L (t+1/2)| := by
  have h : d*(n:ℝ) ≤ (N:ℝ)^2 := by rw [sq];gcongr
  have a : t+(1:ℝ)/2 ≤ 2*(N:ℝ)^2 := by
    have f : (t:ℝ) ≤ N := by exact_mod_cast e
    nlinarith [show 1 ≤ (N:ℝ) by exact_mod_cast p]
  rcases le_or_gt (d*n) t with k|k
  · have z := log_distance p (show (0:ℝ) < d*(n:ℝ) by positivity) a
      (add_le_add_left (show d*(n:ℝ) ≤ t by exact_mod_cast k) _)
    have w := neg_le_abs (marker M L (d*(n:ℝ)) - marker M L (t+1/2))
    unfold marker at *
    rw [show 1/(16*(N:ℝ)^2)=1/(4*(N:ℝ)^2)/4 by ring]
    linarith only [z,w]
  have z := log_distance p (show (0:ℝ) < t+1/2 by positivity)
    (h.trans (by nlinarith : (N:ℝ)^2 ≤ 2*(N:ℝ)^2))
    (by linarith [show (t:ℝ)+1 ≤ d*(n:ℝ) by exact_mod_cast k])
  have w := le_abs_self (marker M L (d*(n:ℝ)) - marker M L (t+1/2))
  unfold marker at *
  rw [show 1/(16*(N:ℝ)^2)=1/(4*(N:ℝ)^2)/4 by ring]
  linarith only [z,w]

set_option maxHeartbeats 1050000 in
theorem mark_range (m : 0 < M) (l : 0 < L)
    (u : M ≤ d) (v : d ≤ 2*M) (i : L ≤ n) (j : n ≤ 2*L) :
    1/4 ≤ marker M L (d*(n:ℝ)) ∧ marker M L (d*(n:ℝ)) ≤ 3/4 := by
  have a := m.trans_le u
  have b := l.trans_le i
  have g (s t : ℕ) (p : 0 < s) (h : s ≤ t) (k : t ≤ 2*s) :
      Real.log s ≤ Real.log t ∧ Real.log t ≤ Real.log s + 1 := by
    have _ := p.trans_le h
    have v := Real.log_le_log (by positivity : (0:ℝ) < t)
      (by exact_mod_cast k : (t:ℝ) ≤ 2*s)
    rw [Real.log_mul (by norm_num) (by positivity)] at v
    exact ⟨Real.log_le_log (by positivity) (by exact_mod_cast h),by linarith [Real.log_two_lt_d9]⟩
  rw [marker,Real.log_mul (by positivity) (by positivity)]
  constructor <;> linarith [(g M d m u v).1,(g M d m u v).2,(g L n l i j).1,(g L n l i j).2]

set_option maxHeartbeats 1050000 in
theorem step_marker (u : 0 < d) (v : 0 < n) :
    step (marker M L (d*(n:ℝ))) (marker M L (t+1/2)) = if d*n ≤ t then 1 else 0 := by
  have a : marker M L (d*(n:ℝ)) ≤ marker M L (t+1/2) ↔ d*n ≤ t := by
    have g := Real.log_le_log_iff (show (0:ℝ)<d*(n:ℝ) by positivity)
      (show (0:ℝ)<t+1/2 by positivity)
    constructor
    · intro h
      have q := g.mp (by unfold marker at h;linarith)
      by_contra! k
      linarith [show (t:ℝ)+1 ≤ d*(n:ℝ) by exact_mod_cast k]
    · intro h
      have q := g.mpr (by linarith [show d*(n:ℝ) ≤ t by exact_mod_cast h])
      unfold marker;linarith
  simp only [step,a]

set_option maxHeartbeats 1050000 in
theorem gate_error (p : 2 ≤ N) (e : t ≤ N) (m : 0 < M) (l : 0 < L)
    (u : M ≤ d) (v : d ≤ 2*M) (i : L ≤ n) (j : n ≤ 2*L) (x : d ≤ N) (y : n ≤ N) :
    ‖gate N M L t d n - (if d*n ≤ t then 1 else 0)‖ ≤ 256/(N:ℝ)^10 := by
  have pn := zero_lt_two.trans_le p
  have nn : 1 ≤ (N:ℝ) := by exact_mod_cast pn
  have h := mark_range m l u v i j
  have a := approximation (by unfold slots;positivity : 0 < slots N)
    (by positivity : (0:ℝ) < 1/(16*(N:ℝ)^2)) h.1 h.2
    (by rw [div_le_iff₀ (by positivity)];nlinarith)
    (gap_nat pn e (m.trans_le u) x (l.trans_le i) y (M:=M) (L:=L))
  rw [step_marker (m.trans_le u) (l.trans_le i)] at a
  refine a.trans_eq ?_
  unfold slots
  push_cast
  field_simp
  ring

end
end R124.Paper.Wedge
end

-- R124Port.WedgePhase
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1050000 in
def tone (v : ℝ) (n : ℕ) := (n:ℂ) ^ Twist.iv v
set_option maxHeartbeats 1050000 in
def cphase (M L i j : ℕ) :=
  osc (i-j) (1/4+(-Real.log M-Real.log L)/4)
set_option maxHeartbeats 1050000 in
def measureBlock (I : Finset ℕ) (f : ℕ → ℂ) (v : ℝ) :=
  ∑ n ∈ I, f n * tone v n

set_option maxHeartbeats 1050000 in
theorem tone_eq {n : ℕ} (p : 0 < n) (v : ℝ) :
    tone v n = Complex.exp (↑(Real.log n*v)*Complex.I) := by
  simpa only [Complex.ofReal_natCast,tone] using pure_phase (by positivity : 0 < (n:ℝ)) v

set_option maxHeartbeats 1050000 in
theorem tone_norm {n : ℕ} (p : 0 < n) (v : ℝ) : ‖tone v n‖ = 1 := by
  rw [tone_eq p,Complex.norm_exp_ofReal_mul_I]

set_option maxHeartbeats 1050000 in
theorem tone_mul {d n : ℕ} (p : 0 < d) (a : 0 < n) (v : ℝ) :
    tone v (d*n) = tone v d * tone v n := by
  rw [tone_eq (Nat.mul_pos p a),tone_eq p,tone_eq a,Nat.cast_mul,Real.log_mul
    (by positivity) (by positivity),← Complex.exp_add]
  push_cast; congr 1;ring

set_option maxHeartbeats 1050000 in
theorem change_v {d n : ℕ} (p : 0 < d) (a : 0 < n) (M L i j : ℕ) (v : ℝ) :
    osc (i-j) (marker M L (d*(n:ℝ))) * tone v (d*n) =
      cphase M L i j * (tone (hop v i j) d * tone (hop v i j) n) := by
  rw [tone_mul p a,tone_eq p,tone_eq p,tone_eq a,tone_eq a,marker,
    Real.log_mul (by positivity) (by positivity),hop,cphase,osc,osc]
  simp only [← Complex.exp_add]
  congr 1;push_cast;ring

set_option maxHeartbeats 1050000 in
def wedge (I J : Finset ℕ) (f g : ℕ → ℂ) (v : ℝ) (G : ℕ → ℕ → ℂ) :=
  ∑ d ∈ I, ∑ n ∈ J, G d n * (f d * g n) * tone v (d*n)

set_option maxHeartbeats 1050000 in
theorem factor (N M L t : ℕ) (I J : Finset ℕ)
    (s : ∀ d ∈ I, 0 < d) (r : ∀ n ∈ J, 0 < n)
    (f g : ℕ → ℂ) (v : ℝ) :
    wedge I J f g v (gate N M L t) =
    ∑ i ∈ range (slots N), ∑ j ∈ range (slots N),
      coef (slots N) (limit N M L t) (i-j) * cphase M L i j *
        (measureBlock I f (hop v i j) * measureBlock J g (hop v i j)) := by
  simp only [wedge,gate,series,measureBlock,sum_mul_sum]
  simp only [sum_mul,mul_sum]
  simp_rw [← sum_product' (s:=range (slots N)) (t:=range (slots N)),← sum_product' (s:=I) (t:=J)]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
  obtain ⟨d,n⟩ := b
  have u := s _ (mem_product.mp hb).1
  have w := r _ (mem_product.mp hb).2
  dsimp only
  linear_combination (coef (slots N) (limit N M L t) (a.1-a.2) * (f d*g n)) *
    (change_v u w M L a.1 a.2 v)

set_option maxHeartbeats 1050000 in
def cutPair (t d n : ℕ) : ℂ := if d*n ≤ t then 1 else 0

set_option maxHeartbeats 1050000 in
def GoodBox (N M : ℕ) (I : Finset ℕ) :=
  0 < M ∧ ∀ d ∈ I, M ≤ d ∧ d ≤ 2*M ∧ d ≤ N

variable {N M L t : ℕ} {I J : Finset ℕ}

set_option maxHeartbeats 1050000 in
theorem GoodBox.card (h : GoodBox N M I) : I.card ≤ N := by
  have g : I ⊆ box N := fun i hi => mem_Icc.mpr ⟨h.1.trans_le (h.2 _ hi).1,(h.2 _ hi).2.2⟩
  exact (card_le_card g).trans_eq (card_box _)

set_option maxHeartbeats 1050000 in
theorem GoodBox.mem (h : GoodBox N M I) {d : ℕ} (m : d ∈ I) :
    d ∈ Ioc 0 N := mem_Ioc.mpr ⟨h.1.trans_le (h.2 _ m).1,(h.2 _ m).2.2⟩

set_option maxHeartbeats 1050000 in
theorem square_err (p : 4 ≤ N) (e : t ≤ N) (s : GoodBox N M I) (r : GoodBox N L J)
    {f g : ℕ → ℂ} (w : Bounded N N f) (l : Bounded N N g) (v : ℝ) :
    ‖wedge I J f g v (gate N M L t) - wedge I J f g v (cutPair t)‖ ≤ 1 := by
  have nn : 0 < N := by omega
  have x : (4:ℝ) ≤ N := by exact_mod_cast p
  have a (d : ℕ) (hd : d ∈ I) (n : ℕ) (hn : n ∈ J) :
      ‖gate N M L t d n * (f d*g n) * tone v (d*n) -
       cutPair t d n * (f d*g n) * tone v (d*n)‖ ≤ 256/(N:ℝ)^10*(N*N:ℝ) := by
    obtain ⟨a,b,c⟩ := s.2 _ hd
    obtain ⟨a',b',c'⟩ := r.2 _ hn
    rw [← sub_mul,← sub_mul,norm_mul,norm_mul,norm_mul,
      tone_norm (Nat.mul_pos (s.1.trans_le a) (r.1.trans_le a')),mul_one]
    exact mul_le_mul (gate_error (by omega) e s.1 r.1 a b a' b' c c')
      (mul_le_mul (w _ (s.mem hd)) (l _ (r.mem hn)) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
  simp only [wedge,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
    (fun d hd => (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ (a d hd)))).trans ?_)
  simp only [nsmul_eq_mul]
  calc
    _ ≤ (N:ℝ)*(N*(256/(N:ℝ)^10*(N*N:ℝ))) := by gcongr; exact s.card;exact r.card
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (by norm_num) x 6
      field_simp
      norm_num at h
      linarith

end
end R124.Paper.Wedge
end

-- R124Port.WedgeCapsule
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {M L X v w : ℝ} {b : Prop}

set_option maxHeartbeats 1050000 in
theorem simple (s : ℝ) (v : ℝ) (p : 0 ≤ s) (b : Prop) : 0 ≤ capsule b s v := by
  unfold capsule
  split <;> positivity

set_option maxHeartbeats 1050000 in
theorem root_le (p : 0 ≤ X) (b : Prop) (v : ℝ) : √X ≤ capsule b X v := by
  refine le_add_of_nonneg_right ?_
  split <;> positivity

set_option maxHeartbeats 1050000 in
theorem at_least (p : 1 ≤ X) (b : Prop) (v : ℝ) : 1 ≤ capsule b X v :=
  (Real.one_le_sqrt.mpr p).trans (root_le (zero_le_one.trans p) b v)

set_option maxHeartbeats 1050000 in
theorem mono (_m : 0 ≤ M) (u : M ≤ X) (b : Prop) (v : ℝ) :
    capsule b M v ≤ capsule b X v := by
  unfold capsule
  split <;> gcongr

set_option maxHeartbeats 1050000 in
theorem twice (m : 0 ≤ M) (l : 0 ≤ L) (u : L ≤ 2*M) (b : Prop) (v : ℝ) :
    capsule b L v ≤ 2*capsule b M v := by
  have h : Real.sqrt L ≤ 2*√M := by
    have s := Real.sqrt_nonneg M
    nlinarith only [s,u,Real.sq_sqrt m,Real.sq_sqrt l,m]
  unfold capsule
  split
  · rw [mul_add,mul_div_assoc']
    exact add_le_add h (div_le_div_of_nonneg_right u (by positivity))
  simpa using h

set_option maxHeartbeats 1050000 in
theorem product (m : 1 ≤ M) (l : 1 ≤ L) (u : M*L ≤ X) (b : Prop) (v : ℝ) :
    capsule b M v * capsule b L v ≤ 3*capsule b X v := by
  have p := zero_lt_one.trans_le m
  have r := zero_lt_one.trans_le l
  have s : √M*√L ≤ √X := by rw [← Real.sqrt_mul p.le];exact Real.sqrt_le_sqrt u
  have z (a : ℝ) (d : 1 ≤ a) : √a ≤ a := by
    have h := zero_lt_one.trans_le d
    nlinarith only [Real.sq_sqrt h.le,one_le_pow₀ (n:=2) d,mul_le_mul_of_nonneg_right d h.le,d]
  unfold capsule
  split
  · have g : 0 ≤ (1+|v|)⁻¹ := by positivity
    have k : (1+|v|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg v))
    have d := mul_le_mul_of_nonneg_right u g
    simp only [div_eq_mul_inv]
    linarith only [s,Real.sqrt_nonneg X,d,
      mul_le_mul_of_nonneg_right (z M m) (show 0 ≤ L*(1+|v|)⁻¹ by positivity),
      mul_le_mul_of_nonneg_right (z L l) (show 0 ≤ M*(1+|v|)⁻¹ by positivity),
      mul_le_mul_of_nonneg_right k (show 0 ≤ M*L*(1+|v|)⁻¹ by positivity)]
  linarith only [s,Real.sqrt_nonneg X]

set_option maxHeartbeats 1050000 in
theorem geo {H K : ℕ} (p : 0 < H) (k : K ≤ 2*H) (v : ℝ) (b : Prop) (x : 0 ≤ X) :
    ∑ i ∈ range H, ∑ j ∈ range H, ‖coef H K (i-j)‖ * capsule b X (hop v i j) ≤
      12*(1+Real.log H) * capsule b X v := by
  by_cases w : b
  · simpa only [capsule,ite_eq_left w,div_eq_mul_inv] using price p k v (Real.sqrt_nonneg X) x
  simpa only [capsule,ite_eq_right w,zero_mul] using price p k v (Real.sqrt_nonneg X)
    (le_refl (0:ℝ))

set_option maxHeartbeats 1050000 in
theorem shifted {i j N k : ℕ} (p : 4 ≤ N) (v₁ : |v| ≤ (N:ℝ)^k)
    (a : i ∈ range (slots N)) (b : j ∈ range (slots N)) :
    |hop v i j| ≤ (N:ℝ)^(k+15) := by
  have n : 4 ≤ (N:ℝ) := by exact_mod_cast p
  have w : 1 ≤ (N:ℝ) := by linarith
  have s : |(i:ℝ)-j| ≤ (N:ℝ)^14 := by
    have h : (i:ℝ) ≤ (N:ℝ)^14 := by exact_mod_cast (mem_range.mp a).le
    have z : (j:ℝ) ≤ (N:ℝ)^14 := by exact_mod_cast (mem_range.mp b).le
    rw [abs_le];constructor <;>linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) i]
  apply (abs_add_le v _).trans
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < Real.pi/2)]
  have q := mul_le_mul (show Real.pi/2 ≤ 2 by linarith [Real.pi_lt_four]) s (by positivity) (by norm_num)
  have o : (N:ℝ)^14 ≤ (N:ℝ)^(k+14) := pow_le_pow_right₀ w (by omega)
  have i' : (N:ℝ)^k ≤ (N:ℝ)^(k+14) := pow_le_pow_right₀ w (by omega)
  rw [show (N:ℝ)^(k+15)=(N:ℝ)^(k+14)*N from pow_succ _ _]
  linarith only [v₁,q,o,i',mul_le_mul_of_nonneg_left n (by positivity : (0:ℝ) ≤ (N:ℝ)^(k+14)),
    show (0:ℝ) ≤ (N:ℝ)^(k+14) by positivity]

end
end R124.Paper.Wedge
end
