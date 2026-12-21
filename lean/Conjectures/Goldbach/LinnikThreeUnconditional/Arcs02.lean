import Conjectures.Goldbach.LinnikThreeUnconditional.Arcs01
import Conjectures.Goldbach.LinnikThreeUnconditional.Basic03
import Conjectures.Goldbach.LinnikThreeUnconditional.Basis
import Conjectures.Goldbach.LinnikThreeUnconditional.Basic02

-- R124Port.MajorEnergy
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Real

set_option maxHeartbeats 1150000 in
def area (u : ℝ) (f : ℝ → ℂ) := ∫ x in Set.Icc (-u) u, ‖f x‖^2

set_option maxHeartbeats 1150000 in
theorem sq_const {u B : ℝ} (hu : 0 ≤ u) {f : ℝ → ℂ} (hf : Continuous f)
    (b : ∀ x ∈ Set.Icc (-u) u, ‖f x‖ ≤ B) : area u f ≤ 2*u*B^2 := by
  apply (setIntegral_mono_on (hf.norm.pow 2).integrableOn_Icc
    (integrableOn_const (C:=B^2) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Icc (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (b x hx) 2)).trans_eq
  rw [setIntegral_const,volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
  ring

set_option maxHeartbeats 1150000 in
theorem square_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ s, c i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖c i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s c) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖c i‖)

set_option maxHeartbeats 1150000 in
theorem area_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) (u : ℝ) :
    area u (fun x => ∑ i ∈ s, f i x) ≤ s.card * ∑ i ∈ s, area u (f i) := by
  have h (i : ι) : IntegrableOn (fun x => ‖f i x‖^2) (Set.Icc (-u) u) volume :=
    ((hf i).norm.pow 2).integrableOn_Icc
  have g : Continuous (fun x => ∑ i ∈ s, f i x) := continuous_finsetSum s (fun i _ => hf i)
  refine (integral_mono ((g.norm.pow 2).integrableOn_Icc (a:=-u) (b:=u))
    ((integrable_finsetSum _ (fun i _ => h i)).const_mul (s.card:ℝ))
    (fun x => square_sum s (fun i => f i x))).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => h i)]
  rfl

set_option maxHeartbeats 1150000 in
theorem area_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) {u K : ℝ} (h : ∀ i ∈ s, area u (f i) ≤ K) :
    area u (fun x => ∑ i ∈ s, f i x) ≤ (s.card:ℝ)^2*K := by
  refine (area_sum s f hf u).trans ?_
  rw [sq,mul_assoc]
  simpa only [nsmul_eq_mul] using
    mul_le_mul_of_nonneg_left (sum_le_card_nsmul s _ K h) (Nat.cast_nonneg (α:=ℝ) s.card)

set_option maxHeartbeats 1150000 in
theorem continuous_part (s t : ℕ) (c : ℕ → ℂ) : Continuous (part s t c) := by
  unfold part; have r124Fact0 := @osc_cont; fun_prop

set_option maxHeartbeats 1150000 in
theorem part_bound (s t : ℕ) (c : ℕ → ℂ) (x : ℝ) :
    ‖part s t c x‖ ≤ ∑ n ∈ Ioc s t, ‖c n‖ := by
  apply (norm_sum_le _ _).trans_eq
  simp

set_option maxHeartbeats 1150000 in
def cut (N j : ℕ) := if j = 0 then 0 else min (2^j) N

set_option maxHeartbeats 1150000 in
theorem sections {N : ℕ} (_hN : 2 ≤ N) (c : ℕ → ℂ) (x : ℝ) :
    part 0 N c x = ∑ j ∈ range (Nat.log 2 N+1), part (cut N j) (cut N (j+1)) c x := by
  let C (k : ℕ) := ∑ n ∈ range (k+1), c n * osc n x
  have a (s t : ℕ) (h : s ≤ t) : part s t c x = C t - C s := by
    unfold C part
    rw [← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ h), Nat.succ_eq_add_one,Nat.succ_eq_add_one,Ico_add_one_add_one_eq_Ioc]
  have b (j : ℕ) : cut N j ≤ cut N (j+1) := by
    unfold cut
    simp only [Nat.add_one_ne_zero, ite_false]
    split_ifs
    · exact Nat.zero_le _
    · exact min_le_min (Nat.pow_le_pow_right (by decide) (by omega)) le_rfl
  rw [a _ _ (Nat.zero_le _)]
  simp_rw [fun j => a _ _ (b j)]
  rw [Finset.sum_range_sub (fun j => C (cut N j))]
  simp [cut,min_eq_right (Nat.lt_pow_succ_log_self (b:=2) (by decide) N).le]

end
end R124.Paper.Major
end

-- R124Port.MajorCharacter
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

set_option maxHeartbeats 1150000 in
theorem logLength {N : ℕ} (h : 1 ≤ Real.log N) :
    (↑(Nat.log 2 N + 1:ℕ):ℝ) ≤ 3*Real.log N := by
  have r := Real.natLog_le_logb N 2
  rw [Nat.cast_ofNat,Real.logb,le_div_iff₀ (by positivity)] at r
  push_cast
  linarith only [h,r,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
     (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)]

set_option maxHeartbeats 1150000 in
theorem character (hg : PrimitiveGRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (u : ℝ), q ≤ N → 0 ≤ u → N*u^2 ≤ 1 →
      area u (part 0 N (centered χ)) ≤ (1+N*u)*root N^6 := by
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lt.eventually_ge_atTop 1,eventually_ge_atTop 2,
    block hg,root_large 1,Dispersion.logSaving 2 (show (0:ℝ) < 0.001 by norm_num)
      (show (0:ℝ) < 585 by norm_num)] with N ln hn h hr logB
  intro q _ χ u qn hu hw
  change 1 ≤ Real.log N at ln
  change _ ≤ root N at logB
  have n : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have rp : 0 < root N := zero_lt_one.trans_le hr
  let f := fun j => part (cut N j) (cut N (j+1)) (centered χ)
  have b (j : ℕ) (hj : j ∈ range (Nat.log 2 N+1)) : area u (f j) ≤ 65*(1+N*u)*root N^5 := by
    by_cases e : j = 0
    · subst j
      have eq : f 0 = part 0 2 (centered χ) := by simp [f,cut,min_eq_left hn]
      rw [eq]
      have v := sq_const hu (continuous_part 0 2 (centered χ)) (B:=4)
        (fun x _ => (part_bound _ _ _ x).trans
          ((total_norm χ (le_refl 2)).trans (by norm_num)))
      have pay : 1 ≤ (1+N*u)*root N^5 :=
        one_le_mul_of_one_le_of_one_le (by simp; positivity) (one_le_pow₀ hr)
      have u1 : u ≤ 1 := by nlinarith [le_mul_of_one_le_left (sq_nonneg u) n]
      linarith only [u1,v,pay]
    have w : 2^j ≤ N := Nat.pow_le_of_le_log (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have a : 2 ≤ 2^j := by
      simpa using Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ j by omega)
    simp only [f,cut,e,ite_false,Nat.add_one_ne_zero,min_eq_left w,pow_succ]
    exact h q χ _ _ u qn a (le_min (by omega) w) ((min_le_left _ _).trans (by omega))
      (min_le_right _ _) hu hw
  have eq : part 0 N (centered χ) = fun x => ∑ j ∈ range (Nat.log 2 N + 1), f j x :=
    funext (sections hn (centered χ))
  rw [eq]
  apply (area_sum_le _ _ (fun _ => continuous_part _ _ _) b).trans
  rw [card_range]
  calc
    _ ≤ (3*Real.log N)^2*(65*(1+N*u)*root N^5) := by gcongr;exact logLength ln
    _ = (1+N*u)*root N^5*(585*Real.log N^2) := by ring
    _ ≤ (1+N*u)*root N^5*root N := by gcongr
    _ = _ := by ring

end
end R124.Paper.Major
end

-- R124Port.MajorParseval
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

set_option maxHeartbeats 1150000 in
theorem hilbert {α : Type*} (I : Finset ℕ) (J : Finset α)
    (w : α → ℕ → ℂ) (f : ℕ → ℂ) (m : ℕ)
    (h : ∀ i ∈ I, ∀ j ∈ I, ∑ a ∈ J, w a i * conj (w a j) =
      if j = i then (m:ℂ) else 0) :
    ∑ a ∈ J, ‖∑ i ∈ I, f i * w a i‖^2 = m * ∑ i ∈ I, ‖f i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    ← Complex.mul_conj',map_sum,map_mul,sum_mul_sum]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  calc
    _ = ∑ j ∈ I,(f i * conj (f j)) * (∑ a ∈ J, w a i * conj (w a j)) := by
      apply sum_congr rfl;intro j _
      rw [mul_sum];apply sum_congr rfl;intros;ring
    _ = _ := by
      rw [sum_congr rfl (fun j hj => congrArg (fun z => f i * conj (f j) * z) (h i hi j hj))]
      simp [hi,mul_comm]

set_option maxHeartbeats 1150000 in
theorem additive_all {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) :
    ∑ k ∈ range q, ‖Dispersion.transform (range q) f q k‖^2 =
      q * ∑ i ∈ range q, ‖f i‖^2 := by
  apply hilbert _ _ (Dispersion.wave q) _ q
  intro i hi j hj
  simp_rw [sym_wave q _ i,sym_wave q _ j]
  rw [ortho_wave hq,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)]
  simp only [show i = j ↔ j = i from eq_comm]

variable {q : ℕ}

set_option maxHeartbeats 1150000 in
theorem conj_inv (χ : DirichletCharacter ℂ q) {a : ZMod q} (ha : IsUnit a) :
    conj (χ a) = χ (a⁻¹) := by
  have t : ‖χ a‖ = 1 := by obtain ⟨u,rfl⟩ := ha;exact χ.unit_norm_eq_one u
  have n : χ a ≠ 0 := norm_ne_zero_iff.mp (by rw [t];norm_num)
  apply mul_left_cancel₀ n
  rw [Complex.mul_conj',t,← map_mul,ZMod.mul_inv_of_unit _ ha,map_one]
  norm_num

set_option maxHeartbeats 1150000 in
theorem multiplicative_all (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ i ∈ units q, f i * χ (i:ZMod q)‖^2 =
      q.totient * ∑ i ∈ units q, ‖f i‖^2 := by
  apply hilbert _ _ (fun (χ : DirichletCharacter ℂ q) i => χ (i:ZMod q)) _ q.totient
  intro i hi j hj
  obtain ⟨hu,hc⟩ := unit_mem.mp hj
  have hj' := (ZMod.isUnit_iff_coprime _ _).mpr hc
  have eq : (j:ZMod q) = ↑i ↔ j = i := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨fun m => m.eq_of_lt_of_lt hu (unit_mem.mp hi).1,fun h => h ▸ Nat.ModEq.refl _⟩
  simp only [← eq]
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hj']
  exact sum_congr rfl fun χ _ => by rw [conj_inv χ hj',mul_comm]

set_option maxHeartbeats 1150000 in
theorem chars_card (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

end
end R124.Paper.Major
end

-- R124Port.MajorRam
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

set_option maxHeartbeats 1150000 in
def ramOne (q : ℕ) : ℂ := ∑ j ∈ units q, Dispersion.wave q j 1

set_option maxHeartbeats 1150000 in
theorem total_ram {q : ℕ} (hq : 0 < q) :
    ∑ d ∈ q.divisors, ramOne d = ∑ d ∈ q.divisors, (mu d:ℂ) := by
  have a : ∑ d ∈ q.divisors, ramOne d =
      ∑ k ∈ range q, Dispersion.wave q k 1 := by
    rw [sum_reduce q (fun _ k => Dispersion.wave q k 1)]
    apply sum_congr rfl
    intro d hd
    simp only [ramOne, wave_reduce hq (Nat.dvd_of_mem_divisors hd)]
  have b := ortho_wave hq 1 0
  have z : ∀ x, Dispersion.wave q 0 x = 1 := by intro x;simp [Dispersion.wave]
  simp only [z,map_one,mul_one,Nat.zero_mod] at b
  simp_rw [a, sym_wave q _ 1]
  rw [b,← Complex.ofReal_sum,mob_total]
  by_cases hq' : q = 1
  · simp [hq']
  · simp [Nat.mod_eq_of_lt (show 1 < q by omega),hq']

set_option maxHeartbeats 1150000 in
theorem ram_one {q : ℕ} (hq : 0 < q) : ramOne q = (mu q:ℂ) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    have b := total_ram hq
    have mq : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hq.ne'⟩
    rw [← add_sum_erase _ _ mq,← add_sum_erase _ (fun d => (mu d:ℂ)) mq] at b
    have eq : ∑ d ∈ q.divisors.erase q, ramOne d = ∑ d ∈ q.divisors.erase q, (mu d:ℂ) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨ne,mem⟩ := mem_erase.mp hd
      exact ih _ (lt_of_le_of_ne (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors mem)) ne)
        (Nat.pos_of_mem_divisors mem)
    rw [eq] at b
    exact add_right_cancel b

set_option maxHeartbeats 1150000 in
theorem ram_at {q k : ℕ} (hq : 0 < q) (hk : k ∈ units q) :
    ∑ i ∈ units q, Dispersion.wave q k i = (mu q:ℂ) := by
  simp_rw [sym_wave q k]
  exact (unit_wave hq (unit_mem.mp hk).2).trans (ram_one hq)

set_option maxHeartbeats 1150000 in
theorem char_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ i ∈ units q, χ (i:ZMod q) = principalFlag χ * (q.totient:ℂ) := by
  by_cases e : χ = 1
  · have h (i : ℕ) (hi : i ∈ units q) : χ (i:ZMod q) = 1 := by
      rw [e];exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (unit_mem.mp hi).2)
    rw [sum_congr rfl h,sum_const,unit_card,nsmul_eq_mul,principalFlag,ite_eq_left e,mul_one,one_mul]
  have r : ∑ i ∈ units q, χ (i:ZMod q) = ∑ i ∈ range q, χ (i:ZMod q) := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    exact χ.map_nonunit (fun h => hn (unit_mem.mpr ⟨mem_range.mp hi,
      (ZMod.isUnit_iff_coprime _ _).mp h⟩))
  rw [r,← sum_val_complex (s:=q) (fun i => χ (i:ZMod q)),principalFlag,ite_eq_right e,zero_mul]
  simp only [ZMod.natCast_zmod_val]
  exact MulChar.sum_eq_zero_of_ne_one e

end
end R124.Paper.Major
end

-- R124Port.MajorRows
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

set_option maxHeartbeats 1150000 in
def linear (N : ℕ) (f : ℕ → ℝ) (x : ℝ) := part 0 N (fun n => (f n:ℂ)) x
set_option maxHeartbeats 1150000 in
def dirichlet (N : ℕ) (x : ℝ) := part 0 N (fun _ => 1) x
set_option maxHeartbeats 1150000 in
def mass (_N : ℕ) (x : ℝ) (n : ℕ) := (mang n:ℂ) * osc n x
set_option maxHeartbeats 1150000 in
def rowError (N q : ℕ) (x : ℝ) (i : ℕ) :=
  row (Ioc 0 N) (mass N x) q i - (if i.Coprime q then dirichlet N x / (q.totient:ℂ) else 0)
set_option maxHeartbeats 1150000 in
def discrepancy (N q k : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  linear N f ((k:ℝ)/q + x) - (ramCoeff q:ℂ) * dirichlet N x

set_option maxHeartbeats 1150000 in
theorem linear_cont (N : ℕ) (f : ℕ → ℝ) : Continuous (linear N f) :=
  continuous_part _ _ _

set_option maxHeartbeats 1150000 in
theorem discrepancy_cont (N q k : ℕ) (f : ℕ → ℝ) :
    Continuous (discrepancy N q k f) := by
  unfold discrepancy dirichlet;have r124Fact0 := @linear_cont; have r124Fact1 := @continuous_part; fun_prop

set_option maxHeartbeats 1150000 in
theorem shift (n k q : ℕ) (x : ℝ) :
    osc n ((k:ℝ)/q + x) = osc n x * Dispersion.wave q k n := by
  rw [osc,osc,Dispersion.wave,← Complex.exp_add];push_cast;congr 1;ring

set_option maxHeartbeats 1150000 in
theorem row_additive (N : ℕ) {q k : ℕ} (p : 0 < q) (hk : k ∈ units q) (x : ℝ) :
    Dispersion.transform (range q) (rowError N q x) q k = discrepancy N q k mang x := by
  have t : ∑ i ∈ range q, row (Ioc 0 N) (mass N x) q i * Dispersion.wave q k i =
      linear N mang ((k:ℝ)/q+x) := by
    rw [← transform_rows _ _ p]
    simp only [linear,part,Dispersion.transform,mass,shift,mul_assoc]
  unfold Dispersion.transform rowError discrepancy
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  rw [t,← Finset.sum_filter]
  change _ - (∑ i ∈ units q, _ ) = _
  rw [← mul_sum,ram_at p hk,ramCoeff]
  push_cast;ring

set_option maxHeartbeats 1150000 in
theorem row_multiplicative (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) :
    ∑ i ∈ units q, rowError N q x i * χ (i:ZMod q) = part 0 N (centered χ) x := by
  have t : (∑ i ∈ units q, row (Ioc 0 N) (mass N x) q i * χ (i:ZMod q)) =
      ∑ n ∈ Ioc 0 N, twistedCoefficient χ n * osc n x := by
    have u : (∑ i ∈ units q, row (Ioc 0 N) (mass N x) q i * χ (i:ZMod q)) =
        ∑ i ∈ range q, row (Ioc 0 N) (mass N x) q i * χ (i:ZMod q) := by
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
    rw [sum_ite_eq _ (n % q) (fun i => mass N x n * χ (i:ZMod q)),
       ite_eq_left (mem_range.mpr (Nat.mod_lt _ (NeZero.pos _))),ZMod.natCast_mod]
    change (Λ n:ℂ) * osc n x * χ n = χ n * (Λ n:ℂ) * osc n x
    ring
  have a (i : ℕ) (hi : i ∈ units q) :
      rowError N q x i * χ (i:ZMod q) =
      row (Ioc 0 N) (mass N x) q i * χ (i:ZMod q) -
      (dirichlet N x / (q.totient:ℂ)) * χ (i:ZMod q) := by
    rw [rowError,ite_eq_left (unit_mem.mp hi).2,sub_mul]
  have nz : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [sum_congr rfl a,sum_sub_distrib,t,← mul_sum,char_mass,
    show dirichlet N x / (q.totient:ℂ) * (principalFlag χ * (q.totient:ℂ)) =
      principalFlag χ * dirichlet N x from by field_simp]
  simp only [dirichlet,part,centered,sub_mul,sum_sub_distrib,one_mul,mul_sum]

end
end R124.Paper.Major
end

-- R124Port.MajorCompare
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

set_option maxHeartbeats 1150000 in
theorem nonunit_row {N q i : ℕ} (hn : 1 ≤ N) (hi : i ∈ range q)
    (nc : ¬ i.Coprime q) (x : ℝ) : ‖rowError N q x i‖ ≤ 2 * Real.log N ^ 2 := by
  rw [rowError,ite_eq_right nc,sub_zero,row,← Finset.sum_filter]
  apply (norm_sum_le _ _).trans
  have e (n : ℕ) : ‖mass N x n‖ = Λ n := by
    rw [mass,mang,norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  simp_rw [e]
  refine le_trans ?_ ((le_abs_self _).trans (nonunit nc (le_refl N) hn))
  rw [psi,Nat.mod_eq_of_lt (mem_range.mp hi)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro n h
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp
    (mem_filter.mp h).1).2),(mem_filter.mp h).2⟩

set_option maxHeartbeats 1150000 in
theorem all_rows {N q : ℕ} [NeZero q] (hn : 1 ≤ N) (x : ℝ) :
    ∑ i ∈ range q, ‖rowError N q x i‖^2 ≤
      (∑ χ : DirichletCharacter ℂ q, ‖part 0 N (centered χ) x‖^2) / q.totient +
      q * (2 * Real.log N ^ 2)^2 := by
  have t := multiplicative_all q (rowError N q x)
  simp_rw [row_multiplicative] at t
  have nz : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [t,mul_div_cancel_left₀ _ nz,← sum_filter_add_sum_filter_not _ (fun i => i.Coprime q)]
  refine add_le_add le_rfl ?_
  refine (sum_le_card_nsmul _ _ ((2 * Real.log N ^ 2)^2)
    (fun i hi => pow_le_pow_left₀ (norm_nonneg _)
      (nonunit_row hn (mem_filter.mp hi).1 (mem_filter.mp hi).2 x) 2)).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact (card_filter_le _ _).trans (card_range _).le

set_option maxHeartbeats 1150000 in
theorem comparison {N q : ℕ} [NeZero q] (hn : 1 ≤ N) (x : ℝ) :
    ∑ k ∈ units q, ‖discrepancy N q k mang x‖^2 ≤
      q * ((∑ χ : DirichletCharacter ℂ q, ‖part 0 N (centered χ) x‖^2) / q.totient +
      q * (2 * Real.log N ^ 2)^2) := by
  have hq : 0 < q := NeZero.pos _
  rw [sum_congr rfl (fun k hk => congrArg (fun z : ℂ => ‖z‖^2)
    (row_additive N hq hk x).symm)]
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
  rw [additive_all hq]
  exact mul_le_mul_of_nonneg_left (all_rows hn x) (Nat.cast_nonneg _)

set_option maxHeartbeats 1150000 in
theorem ave_integrable {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) (u : ℝ) :
    IntegrableOn (fun x => ∑ i ∈ s, ‖f i x‖^2) (Set.Icc (-u) u) volume :=
  integrable_finsetSum s fun i _ => ((hf i).norm.pow 2).integrableOn_Icc

set_option maxHeartbeats 1150000 in
theorem ave_area {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) (u : ℝ) :
    (∫ x in Set.Icc (-u) u, ∑ i ∈ s, ‖f i x‖^2) = ∑ i ∈ s, area u (f i) :=
  integral_finsetSum s fun i _ => ((hf i).norm.pow 2).integrableOn_Icc

set_option maxHeartbeats 1150000 in
theorem integral_comparison {N q : ℕ} [NeZero q] (hn : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    ∑ k ∈ units q, area u (discrepancy N q k mang) ≤
      q * ((∑ χ : DirichletCharacter ℂ q, area u (part 0 N (centered χ))) / q.totient +
      2*u*(q * (2 * Real.log N ^ 2)^2)) := by
  have l := ave_integrable (units q) (fun k => discrepancy N q k mang) (by intros;have r124Fact0 := @discrepancy_cont; have r124Fact1 := @continuous_part; fun_prop) u
  have r := ave_integrable univ (fun χ : DirichletCharacter ℂ q => part 0 N (centered χ))
    (by intros;have r124Fact0 := @discrepancy_cont; have r124Fact1 := @continuous_part; fun_prop) u
  have c : IntegrableOn (fun _ => (q:ℝ) * (2 * Real.log N ^ 2)^2) (Set.Icc (-u) u) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have y := integral_mono l (((r.div_const (q.totient:ℝ)).add c).const_mul (q:ℝ))
      (fun x => comparison hn x)
  simp only [Pi.add_apply] at y
  rw [integral_const_mul,integral_add (r.div_const _) c,integral_div,setIntegral_const,
     Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul,
     ave_area (units q) (fun k => discrepancy N q k mang) (by intros;have r124Fact0 := @discrepancy_cont; have r124Fact1 := @continuous_part; fun_prop),
     ave_area univ (fun χ : DirichletCharacter ℂ q => part 0 N (centered χ)) (by intros;have r124Fact0 := @discrepancy_cont; have r124Fact1 := @continuous_part; fun_prop),
     show u - -u = 2*u by ring] at y
  exact y

set_option maxHeartbeats 1150000 in
theorem mangoldt (hg : PrimitiveGRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) (u : ℝ), 0 < q → q ≤ N → 0 ≤ u → N*u^2 ≤ 1 →
    ∑ k ∈ units q, area u (discrepancy N q k mang) ≤ 2*q*(1+N*u)*root N^6 := by
  filter_upwards [eventually_ge_atTop 2,character hg,root_large 1,
    Dispersion.logSaving 4 (show (0:ℝ) < 0.001 by norm_num)
      (show (0:ℝ) < 8 by norm_num)] with N hn a r l
  change _ ≤ root N at l
  intro q u p qn hu hw
  let _ : NeZero q := ⟨p.ne'⟩
  have n : 1 ≤ N := by omega
  have hq := Nat.totient_pos.mpr p
  have y : (∑ χ : DirichletCharacter ℂ q, area u (part 0 N (centered χ))) / q.totient ≤
      (1+N*u)*root N^6 := by
    rw [div_le_iff₀ (by positivity)]
    exact (sum_le_card_nsmul _ _ ((1+N*u)*root N^6) (fun χ _ =>
      a q χ u qn hu hw)).trans_eq (by rw [nsmul_eq_mul,card_univ,chars_card,mul_comm])
  have z : 2*u*(q * (2 * Real.log N ^ 2)^2) ≤ (1+N*u)*root N^6 := by
    have g : 8*Real.log N^4 ≤ root N^6 := l.trans (le_self_pow₀ r (by decide))
    calc
      _ = q*u*(8*Real.log N^4) := by ring
      _ ≤ N*u*root N^6 := by gcongr
      _ ≤ (1+N*u)*root N^6 := by gcongr;linarith
  exact (integral_comparison n hu).trans
    ((mul_le_mul_of_nonneg_left (add_le_add y z) (Nat.cast_nonneg q)).trans_eq (by ring))

end
end R124.Paper.Major
end

-- R124Port.MajorProgression
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open TypeOne

set_option maxHeartbeats 1150000 in
theorem box_ioc (N : ℕ) : box N = Ioc 0 N := by
  ext n
  simp [box]
  omega

set_option maxHeartbeats 1150000 in
theorem dirichlet_eq (N : ℕ) (x : ℝ) :
    dirichlet N x = ∑ j ∈ box N, osc j x := by
  simp only [dirichlet,part,one_mul,box_ioc]

set_option maxHeartbeats 1150000 in
theorem dirichlet_append (n m : ℕ) (y : ℝ) :
    dirichlet (n+m) y = dirichlet n y + ∑ j ∈ box m, osc (↑(j+n:ℕ)) y := by
  rw [dirichlet_eq,dirichlet_eq,box_append]

set_option maxHeartbeats 1150000 in
theorem dirichlet_bound (m : ℕ) (y : ℝ) :
    4 * |y - round y| * ‖dirichlet m y‖ ≤ 2 := by
  have t := dirichlet_append 1 m y
  rw [add_comm 1 m,dirichlet_append] at t
  have s : (∑ j ∈ box m, osc (↑(j+1:ℕ)) y) = E y * dirichlet m y := by
    rw [dirichlet_eq,mul_sum]
    simp only [Nat.cast_add,Nat.cast_one,osc_add,E,mul_comm]
  rw [s,dirichlet_eq 1,show box 1 = {1} by simp [box],sum_singleton,sum_singleton] at t
  have eq : (E y-1)*dirichlet m y = osc (↑(1+m:ℕ)) y - osc (↑(1:ℕ)) y := by
    linear_combination -t
  refine (mul_le_mul_of_nonneg_right (chord _) (norm_nonneg _)).trans ?_
  rw [← norm_mul,eq]
  exact (norm_sub_le _ _).trans (by simp;norm_num)

set_option maxHeartbeats 1150000 in
theorem dilation (u m : ℕ) (x : ℝ) :
    dirichlet m (u*x) = ∑ j ∈ box m, osc (↑(u*j:ℕ)) x := by
  rw [dirichlet_eq]
  apply sum_congr rfl
  intro j _
  rw [osc,osc]
  push_cast;congr 1;ring

set_option maxHeartbeats 1150000 in
theorem ap_sum (N u : ℕ) (hu : 0 < u) (x : ℝ) :
    (∑ n ∈ box N with u ∣ n, osc n x) = dirichlet (N/u) (u*x) := by
  rw [dilation]
  symm
  refine sum_bij (fun j _ => u*j) ?_ ?_ ?_ (by intros; rfl)
  · intro j hj
    obtain ⟨l,h⟩ := mem_Icc.mp hj
    have t := (Nat.le_div_iff_mul_le hu).mp h
    rw [mul_comm] at t
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hu l,t⟩,dvd_mul_right _ _⟩
  · exact fun j _ k _ e => Nat.eq_of_mul_eq_mul_left hu e
  · intro n hn
    obtain ⟨h,d⟩ := mem_filter.mp hn
    obtain ⟨l,t⟩ := mem_Icc.mp h
    exact ⟨n/u,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l d) hu,
      Nat.div_le_div_right t⟩,Nat.mul_div_cancel' d⟩

set_option maxHeartbeats 1150000 in
theorem linear_g (N : ℕ) (x : ℝ) :
    linear N (truncation N) x =
      ∑ u ∈ box (radius N), (gain N u:ℂ) * dirichlet (N/u) (u*x) := by
  simp only [linear,part,div_expansion,Complex.ofReal_sum,apply_ite Complex.ofReal,
    Complex.ofReal_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,← box_ioc]
  apply sum_congr rfl
  intro u h
  rw [← sum_filter,← mul_sum,ap_sum _ _ (mem_Icc.mp h).1]

end
end R124.Paper.Major
end

-- R124Port.MajorGroup
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open TypeOne

set_option maxHeartbeats 1150000 in
def shift_sum (u : ℕ) (x : ℝ) := ∑ j ∈ box u, osc ((j:ℤ)-u) x

set_option maxHeartbeats 1150000 in
theorem grouped (u m : ℕ) (x : ℝ) :
    dirichlet (u*m) x = dirichlet m (u*x) * shift_sum u x := by
  induction m with
  | zero => simp [dirichlet_eq,box]
  | succ m ih =>
    rw [Nat.mul_succ,dirichlet_append,ih,dirichlet_append m 1,
      show box 1 = {1} by simp [box],sum_singleton,add_mul]
    congr 1
    unfold shift_sum
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [osc,osc,osc,← Complex.exp_add]
    push_cast;congr 1;ring

set_option maxHeartbeats 1150000 in
theorem short_phase (j : ℤ) (x : ℝ) :
    ‖osc j x - 1‖ ≤ 8 * |(j:ℝ)| * |x| := by
  have a : osc j x = Complex.exp (Complex.I * ↑(2 * Real.pi * j * x)) := by
    unfold osc
    push_cast;congr 1;ring
  rw [a]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  gcongr
  linarith [Real.pi_lt_four]

set_option maxHeartbeats 1150000 in
theorem shift_bound (u : ℕ) (x : ℝ) :
    ‖shift_sum u x - (u:ℂ)‖ ≤ u * (8*|u*x|) := by
  have a : shift_sum u x - (u:ℂ) = ∑ j ∈ box u, (osc ((j:ℤ)-u) x - 1) := by
    rw [sum_sub_distrib,sum_const,card_box,nsmul_eq_mul,mul_one,shift_sum]
  rw [a]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (8*|u*x|) (fun j hj => ?_)).trans_eq
    (by rw [nsmul_eq_mul,card_box])
  apply (short_phase _ _).trans
  rw [abs_mul (u:ℝ),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u),← mul_assoc]
  gcongr
  push_cast
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],
    by linarith [show (j:ℝ) ≤ u by exact_mod_cast (mem_Icc.mp hj).2,
      Nat.cast_nonneg (α:=ℝ) u]⟩

set_option maxHeartbeats 1150000 in
theorem full_groups (u m : ℕ) {x : ℝ} (h : |u*x| < 1/2) :
    ‖dirichlet (u*m) x - dirichlet m (u*x) * u‖ ≤ 4 * (u:ℝ) := by
  have e : round (u*x) = 0 := round_eq_zero_iff.mpr
    ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩
  have b := dirichlet_bound m (u*x)
  rw [e,Int.cast_zero,sub_zero] at b
  rw [grouped, ← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (shift_bound u x) (norm_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) u)]

set_option maxHeartbeats 1150000 in
theorem last_group (N u : ℕ) (p : 0 < u) (x : ℝ) :
    ‖dirichlet N x - dirichlet (u*(N/u)) x‖ ≤ (u:ℝ) := by
  have a := dirichlet_append (u*(N/u)) (N % u) x
  rw [Nat.div_add_mod] at a
  rw [a,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  simp only [osc_norm,sum_const,card_box,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt N p).le

set_option maxHeartbeats 1150000 in
theorem progression_error (N u : ℕ) (p : 0 < u) {x : ℝ} (h : |u*x| < 1/2) :
    ‖dirichlet (N/u) (u*x) - dirichlet N x / u‖ ≤ 5 := by
  have nz : (u:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [norm_sub_rev,div_sub' nz,mul_comm (u:ℂ) (dirichlet _ _),norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  rw [← sub_add_sub_cancel _ (dirichlet (u*(N/u)) x) _]
  apply (norm_add_le _ _).trans
  linarith only [full_groups u (N/u) h,last_group N u p x]

end
end R124.Paper.Major
end

-- R124Port.MajorOff
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open TypeOne

set_option maxHeartbeats 1150000 in
theorem rem_estimate {z : ℚ} {y : ℝ} {u R : ℕ} (ap : Close z y R)
    (hu : u ≤ R) (nz : rem z y u ≠ 0) (N : ℕ) :
    ‖dirichlet (N/u) (u*y)‖ ≤ (z.den:ℝ)*(↑(rem z y u).natAbs : ℝ)⁻¹ := by
  have r : (1:ℝ) ≤ ↑(rem z y u).natAbs := by
    exact_mod_cast (show 1 ≤ (rem z y u).natAbs from Int.natAbs_pos.mpr nz)
  have b : (↑(rem z y u).natAbs : ℝ) ≤ 2*z.den*|u*y-round (u*y)| := by
    linarith only [r,remainder_bound ap hu]
  rw [← div_eq_mul_inv,le_div_iff₀ (by linarith)]
  have u1 := mul_le_mul_of_nonneg_left b (norm_nonneg (dirichlet (N/u) (u*y)))
  have u2 := mul_le_mul_of_nonneg_left (dirichlet_bound (N/u) (u*y))
    (Nat.cast_nonneg (α:=ℝ) z.den)
  linarith only [u1,u2]

set_option maxHeartbeats 1150000 in
theorem off {R N : ℕ} {z : ℚ} {y : ℝ} (ap : Close z y R) (hi : z.den ≤ N) :
    ∑ u ∈ box R with ¬ z.den ∣ u, ‖dirichlet (N/u) (u*y)‖ ≤
      2*((R:ℝ)+z.den)*(1+Real.log N) := by
  let s := (univ : Finset Bool) ×ˢ (range (R/z.den+1) ×ˢ box N)
  let f := fun r : Bool × ℕ × ℕ => (z.den:ℝ)*(r.2.2:ℝ)⁻¹
  apply le_trans (b:=∑ r ∈ s, f r)
  · refine sum_push (addr z y) ?_ (fun _ _ _ _ e => addr_inj _ _ e) ?_
      (fun _ _ => by unfold f; positivity)
    · intro u hu
      obtain ⟨m,e⟩ := mem_filter.mp hu
      have t := (mem_Icc.mp m).2
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_iff.mpr (Nat.div_le_div_right t)),mem_Icc.mpr
          ⟨Int.natAbs_pos.mpr (mt (rem_zero z y) e),(rem_upper ap t).trans hi⟩⟩⟩
    · intro u hu
      exact rem_estimate ap (mem_Icc.mp (mem_filter.mp hu).1).2
        (mt (rem_zero z y) (mem_filter.mp hu).2) N
  simp only [s,f,sum_product,← mul_sum,sum_const,nsmul_eq_mul,card_range,card_univ,
    Fintype.card_bool,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  have h : ((↑(R/z.den:ℕ):ℝ)+1)*z.den ≤ (R:ℝ)+z.den := by
    rw [add_mul,one_mul]
    exact add_le_add_left (by exact_mod_cast Nat.div_mul_le_self R z.den) _
  have b : 0 ≤ 1+Real.log N := by
    have m : (1:ℝ) ≤ N := by exact_mod_cast z.pos.trans_le hi
    linarith [Real.log_nonneg m]
  have v := mul_le_mul_of_nonneg_left (harmonic N)
    (by positivity : (0:ℝ) ≤ 2*((↑(R/z.den:ℕ):ℝ)+1)*z.den)
  linarith only [v,mul_le_mul_of_nonneg_right h (show 0 ≤ 2*(1+Real.log N) by positivity)]

set_option maxHeartbeats 1150000 in
theorem off_reduced {R N q k : ℕ} (p : 0 < q) (hk : k ∈ units q)
    (hi : q ≤ N) {x : ℝ} (hx : R*(q*|x|) ≤ 1/2) :
    ∑ u ∈ box R with ¬ q ∣ u, ‖dirichlet (N/u) (u*((k:ℝ)/q + x))‖ ≤
      2*((R:ℝ)+q)*(1+Real.log N) := by
  let z := ((↑(k:ℤ):ℚ)/(↑(q:ℤ):ℚ))
  have b : (0:ℤ) < q := by exact_mod_cast p
  have cp : (k:ℤ).natAbs.Coprime (q:ℤ).natAbs := by simpa using (unit_mem.mp hk).2
  have zn : z.num = k := Rat.num_div_eq_of_coprime b cp
  have zd : z.den = q := Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime b cp)
  have a : Close z ((k:ℝ)/q + x) R := by
    rw [Close,zn,zd,Int.cast_natCast,mul_add,mul_div_cancel₀ _ (by positivity), add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
    exact hx
  simpa only [zd] using off a (zd.le.trans hi)

end
end R124.Paper.Major
end

-- R124Port.MajorOn
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open TypeOne

set_option maxHeartbeats 1150000 in
theorem osc_int_left (n k : ℤ) (x : ℝ) :
    osc n ((k:ℝ)+x) = osc n x := by
  rw [osc,Complex.ofReal_add,Complex.ofReal_intCast,mul_add,
    show (n:ℂ)*(2*Real.pi*Complex.I)*k = ↑(n*k:ℤ)*(2*Real.pi*Complex.I) by push_cast;ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]
  rfl

set_option maxHeartbeats 1150000 in
theorem dirichlet_resonant {q u : ℕ} (p : 0 < q) (d : q ∣ u)
    (m k : ℕ) (x : ℝ) :
    dirichlet m (u*((k:ℝ)/q+x)) = dirichlet m (u*x) := by
  obtain ⟨v,rfl⟩ := d
  have a : (↑(q*v:ℕ):ℝ)*(k/q+x) = ↑((v:ℤ)*k) + (↑(q*v:ℕ):ℝ)*x := by
    push_cast;field_simp
  simp only [a,dirichlet_eq,osc_int_left]

set_option maxHeartbeats 1150000 in
def pulse (N q k : ℕ) (x : ℝ) (u : ℕ) :=
  (gain N u:ℂ) * dirichlet (N/u) (u * ((k:ℝ)/q+x))

set_option maxHeartbeats 1150000 in
theorem on_resonance {N q : ℕ} (k : ℕ) (hq : q ∈ box (radius N))
    {x : ℝ} (hx : radius N*(q*|x|) < 1/2) :
    ‖(∑ u ∈ box (radius N) with q ∣ u, pulse N q k x u) -
      (ramCoeff q:ℂ) * dirichlet N x‖ ≤ cost N * 5 := by
  have hq' : 0 < q := (mem_Icc.mp hq).1
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq'
  rw [← dual_gain hq,dual,Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [cost,sum_mul]
  refine (sum_le_sum (g:=fun u => |gain N u| * 5) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  intro u hu
  obtain ⟨h,d⟩ := mem_filter.mp hu
  obtain ⟨a,b⟩ := mem_Icc.mp h
  have sm : |u*x| < 1/2 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u)]
    refine lt_of_le_of_lt ?_ hx
    exact mul_le_mul (Nat.cast_le.mpr b) (le_mul_of_one_le_left (abs_nonneg _) q1)
      (abs_nonneg _) (Nat.cast_nonneg _)
  rw [pulse,dirichlet_resonant hq' d,Complex.ofReal_div,Complex.ofReal_natCast,
    div_mul_eq_mul_div,mul_div_assoc,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (progression_error N u a sm) (abs_nonneg _)

set_option maxHeartbeats 1150000 in
theorem off_resonance {N q k : ℕ} (n : 1 ≤ N) (l : 1 ≤ Real.log N)
    (hq : q ∈ box (radius N)) (hk : k ∈ units q)
    {x : ℝ} (hx : radius N*(q*|x|) ≤ 1/2) :
    ‖∑ u ∈ box (radius N) with ¬ q ∣ u, pulse N q k x u‖ ≤
      48 * (radius N:ℝ) * Real.log N^3 := by
  obtain ⟨p,a⟩ := mem_Icc.mp hq
  have y := off_reduced p hk (a.trans (radius_le n)) hx
  have pos : 0 < Real.log N := by linarith
  have b (u : ℕ) : |gain N u| ≤ 6*Real.log N^2 := by
    have h : |gain N u| ≤ TypeOne.factor N * (1+Real.log N) :=
      (abs_sum_le_sum_abs _ _).trans (coeff_sum (radius_le n))
    exact h.trans ((mul_le_mul (factor_upper l) (by linarith : 1+Real.log N ≤ 2*Real.log N)
      (by positivity) (by positivity)).trans_eq (by ring))
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left y (show 0 ≤ 6*Real.log N^2 by positivity)).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro u _
    rw [pulse,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (b u) (norm_nonneg _)
  · have qa : (q:ℝ) ≤ radius N := by exact_mod_cast a
    calc
      _ ≤ 6 * Real.log N^2 * (2*((radius N:ℝ)+radius N)*(2*Real.log N)) := by gcongr;linarith
      _ = _ := by ring

end
end R124.Paper.Major
end

-- R124Port.MajorTruncation
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open TypeOne

set_option maxHeartbeats 1150000 in
theorem trunc_point {N q k : ℕ} (n : 1 ≤ N) (l : 1 ≤ Real.log N)
    (hq : q ∈ box (radius N)) (hk : k ∈ units q)
    {x : ℝ} (hx : radius N*(q*|x|) < 1/2) :
    ‖discrepancy N q k (truncation N) x‖ ≤
      78 * (N:ℝ)^(0.49999:ℝ) * Real.log N^3 := by
  have r : (radius N:ℝ) ≤ (N:ℝ)^(0.49999:ℝ) := by
    rw [show (0.49999:ℝ) = 49999/100000 by norm_num]
    exact Nat.floor_le (by positivity)
  have p : 0 < Real.log N := by linarith
  rw [discrepancy,linear_g,← sum_filter_add_sum_filter_not _ (fun d => q ∣ d),add_sub_right_comm]
  apply (norm_add_le _ _).trans
  apply (add_le_add (on_resonance k hq hx) (off_resonance n l hq hk hx.le)).trans
  refine (add_le_add (mul_le_mul_of_nonneg_right (cost_le n l) (by norm_num : (0:ℝ) ≤ 5))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 48))
      (by positivity : 0 ≤ Real.log N^3))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left l
    (by positivity : 0 ≤ (N:ℝ)^(0.49999:ℝ)*Real.log N^2)]

set_option maxHeartbeats 1150000 in
theorem trunc_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ (q k : ℕ) (x : ℝ), q ∈ box (radius N) → k ∈ units q →
    radius N*(q*|x|) < 1/2 → ‖discrepancy N q k (truncation N) x‖ ≤ Real.sqrt N := by
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,lt.eventually_ge_atTop 1,
    Dispersion.logSaving 3 (by norm_num : (0:ℝ) < 0.00001) (by norm_num : (0:ℝ)<78)]
    with N n l y
  intro q k x hq hk hx
  have p : 0 < (N:ℝ) := by exact_mod_cast n
  refine (trunc_point n l hq hk hx).trans ?_
  rw [Real.sqrt_eq_rpow,show (1:ℝ)/2 = 0.49999 + 0.00001 by norm_num,Real.rpow_add p]
  linarith only [mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (N:ℝ)^(0.49999:ℝ))]

set_option maxHeartbeats 1150000 in
theorem trunc_energy :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) (u : ℝ), q ∈ box (radius N) → 0 ≤ u →
    radius N*(q*u) < 1/2 →
    (∑ k ∈ units q, area u (discrepancy N q k (truncation N))) ≤ q * (2*u*N) := by
  filter_upwards [trunc_uniform] with N y
  intro q u hq hu hw
  refine le_trans (sum_le_card_nsmul _ _ (2*u*N) (fun k hk => ?_)) ?_
  · have b (x : ℝ) (h : x ∈ Set.Icc (-u) u) :
        ‖discrepancy N q k (truncation N) x‖ ≤ Real.sqrt N := by
      exact y q k x hq hk (lt_of_le_of_lt (by gcongr;exact abs_le.mpr h) hw)
    exact (sq_const hu (discrepancy_cont _ _ _ _) b).trans_eq
      (by rw [Real.sq_sqrt (Nat.cast_nonneg _)])
  · rw [nsmul_eq_mul,unit_card]
    gcongr
    exact Nat.totient_le _

end
end R124.Paper.Major
end

-- R124Port.MajorResidual
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

set_option maxHeartbeats 1150000 in
theorem square_sub (a b : ℂ) : ‖a-b‖^2 ≤ 2*‖a‖^2 + 2*‖b‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  linarith only [h,sq_nonneg (‖a‖-‖b‖)]

set_option maxHeartbeats 1150000 in
theorem area_sub (u : ℝ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    area u (fun x => f x - g x) ≤ 2*area u f + 2*area u g := by
  have a := ((hf.norm.pow 2).integrableOn_Icc (a:=-u) (b:=u) (μ:=volume)).const_mul (2:ℝ)
  have b := ((hg.norm.pow 2).integrableOn_Icc (a:=-u) (b:=u) (μ:=volume)).const_mul (2:ℝ)
  refine (integral_mono (((hf.sub hg).norm.pow 2).integrableOn_Icc (a:=-u) (b:=u))
    (a.add b) (fun x => square_sub _ _)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add a b,integral_const_mul,integral_const_mul]
  rfl

set_option maxHeartbeats 1150000 in
def near (N q k : ℕ) (x : ℝ) := linear N (residual N) ((k:ℝ)/q+x)

set_option maxHeartbeats 1150000 in
theorem near_cont (N q k : ℕ) : Continuous (near N q k) := by unfold near; have r124Fact0 := @linear_cont; fun_prop

set_option maxHeartbeats 1150000 in
theorem cancel (N q k : ℕ) :
    near N q k = fun x => discrepancy N q k mang x - discrepancy N q k (truncation N) x := by
  ext x
  simp only [near,discrepancy,sub_sub_sub_cancel_right,linear,part,residual,Complex.ofReal_sub,
    sub_mul,sum_sub_distrib]

set_option maxHeartbeats 1150000 in
theorem residual_energy (hg : PrimitiveGRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) (u : ℝ), q ∈ box (radius N) → 0 ≤ u →
      N*u^2 ≤ 1 → radius N*(q*u) < 1/2 →
      (∑ k ∈ units q, area u (near N q k)) ≤ 8*q*(1+N*u)*root N^6 := by
  filter_upwards [eventually_ge_atTop 1,mangoldt hg,trunc_energy,root_large 1]
    with N n a b hr
  intro q u hq hu hn h
  have z := a q u (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans (radius_le n)) hu hn
  have w := b q u hq hu h
  have r := one_le_pow₀ (n:=6) hr
  refine le_trans (sum_le_sum (s:=units q) (g:=fun k => 2*area u (discrepancy N q k mang) +
    2*area u (discrepancy N q k (truncation N))) (fun k _ => by
    rw [cancel];exact area_sub u (discrepancy_cont _ _ _ _) (discrepancy_cont _ _ _ _))) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have qp : 0 ≤ (q:ℝ)*N*u := by positivity
  have pp : 0 ≤ (q:ℝ) * root N^6 := by positivity
  linarith only [z,w,mul_le_mul_of_nonneg_left r qp,pp]

end
end R124.Paper.Major
end

-- R124Port.CircleMargins
section
namespace R124.Paper.Margins
noncomputable section

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def den (p : Rate) := if p.q = 0 then 3 else p.M
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def num (p : Rate) := if p.q = 0 then 1 else p.q
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def hd (p : Rate) := if p.q = 0 then 2 else p.M
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def hn (p : Rate) := if p.q = 0 then 1 else p.H
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def test (p : Rate) : Bool := decide (
  0 < den p ∧ 0 < hd p ∧
  3*den p < 50*num p ∧ 3*num p ≤ den p ∧
  100000000*num p + 12*den p ≤ p.T * den p ∧
  p.b+5000 ≤ p.T ∧ p.T ≤ 34000000 ∧
  2*100000000*hn p + 400*hd p ≤ (100000000+p.J)*hd p ∧
  9200000 ≤ p.J ∧ p.T ≤ p.J)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
theorem exactRows : rates.length = 150 ∧ rates.all test = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def t (p : Rate) : ℝ := (num p:ℝ)/den p
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def h (p : Rate) : ℝ := (hn p:ℝ)/hd p
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def T (p : Rate) : ℝ := (p.T:ℝ)/100000000
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def b (p : Rate) : ℝ := (p.b:ℝ)/100000000
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def J (p : Rate) : ℝ := (p.J:ℝ)/100000000
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def δ : ℝ := 1/10000000
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def r : ℝ := 1/1000000000
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def a₂ (p : Rate) := (T p + t p)/2
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
def σ (p : Rate) := T p - 1/20000000

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
theorem row (p : Rate) (hp : p ∈ rates) :
    3/50 < t p ∧ t p ≤ 1/3 ∧ t p + 12/100000000 ≤ T p ∧
    b p + 5000/100000000 ≤ T p ∧ T p ≤ 34/100 ∧
    2*h p + 400/100000000 ≤ 1+J p ∧ 92/1000 ≤ J p ∧ T p ≤ J p := by
  have g := List.all_eq_true.mp exactRows.2 p hp
  simp only [test,decide_eq_true_eq] at g
  obtain ⟨d,e,lt,le,u,v,w,x,y,z⟩ := g
  have dp : 0 < (den p:ℝ) := by exact_mod_cast d
  have ep : 0 < (hd p:ℝ) := by exact_mod_cast e
  have lt' : 3*(den p:ℝ) < 50*num p := by exact_mod_cast lt
  have le' : 3*(num p:ℝ) ≤ den p := by exact_mod_cast le
  have u' : 100000000*(num p:ℝ) + 12*den p ≤ (p.T:ℝ) * den p := by exact_mod_cast u
  have v' : (p.b:ℝ)+5000 ≤ p.T := by exact_mod_cast v
  have w' : (p.T:ℝ) ≤ 34000000 := by exact_mod_cast w
  have x' : 2*100000000*(hn p:ℝ) + 400*hd p ≤ (100000000+(p.J:ℝ))*hd p := by
    exact_mod_cast x
  have y' : 9200000 ≤ (p.J:ℝ) := by exact_mod_cast y
  have z' : (p.T:ℝ) ≤ p.J := by exact_mod_cast z
  unfold t h T b J
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals field_simp; linarith

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
theorem uniform (p : Rate) (hp : p ∈ rates) :
    0 < r ∧ r/2 < t p ∧ t p+r < a₂ p ∧ a₂ p < σ p ∧ σ p < T p ∧
    (1+δ)*σ p < T p ∧ b p < (1-δ)*σ p ∧ t p+r < 48/100 ∧
    3*r < δ*t p ∧ 2*(h p+r)-J p < 1-3/1000000 ∧
    104/100-J p < 1-3/1000000 ∧ T p ≤ J p := by
  obtain ⟨a,c,d,e,f,g,i,j⟩ := row p hp
  unfold a₂ σ δ r
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,j⟩ <;> linarith

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
theorem power (p : Rate) (hp : p ∈ rates) (z : ℝ)
    (hz : r/2 ≤ z) (hu : z ≤ t p+2*r) :
    1/10^18 < δ*z/6 ∧ 1/10^18 < δ*z/3 ∧
    1/10^18 < δ*z/3 - (z-48/100)/2 ∧
    1/10^18 < δ*z/3 - (z-t p)/2 := by
  obtain ⟨a,c,_⟩ := row p hp
  unfold δ
  unfold r at hz hu
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end
end R124.Paper.Margins
end

-- R124Port.CircleLink
section
namespace R124.Paper.Margins
open Local Model Arcs
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
def Matches (p : Rate) (u : Input) : Prop :=
  p.q = firstQ u ∧ p.M = u.M ∧ p.H = u.H ∧ 0 < p.q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
def lined : List Rate → List Input → Bool
  | [p], [] => decide (p.q = 0)
  | p::ps, u::us => decide (p.q = firstQ u ∧ p.M = u.M ∧ p.H = u.H ∧ 0 < p.q)
      && lined ps us
  | _,_ => false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem linked : lined rates models = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem uses_rate {ps : List Rate} {us : List Input} (h : lined ps us = true)
    {u : Input} (hu : u ∈ us) : ∃ p ∈ ps, Matches p u := by
  induction us generalizing ps with
  | nil => simp at hu
  | cons v vs ih =>
    cases ps with
    | nil => simp [lined] at h
    | cons p ps =>
      simp only [lined,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨p,List.mem_cons_self,h.1⟩
      obtain ⟨q,m,n⟩ := ih h.2 hu
      exact ⟨q,List.mem_cons_of_mem _ m,n⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem row_for_model {u : Input} (h : u ∈ models) :
    ∃ p ∈ rates, Matches p u ∧ t p = (firstQ u:ℝ)/u.M ∧
      Margins.h p = (u.H:ℝ)/u.M ∧ 3*r < δ*t p ∧
      2*(Margins.h p+r)-J p < 1-3/1000000 := by
  obtain ⟨p,m,x⟩ := uses_rate linked h
  obtain ⟨_,_,_,_,_,_,_,_,a,b,_⟩ := uniform p m
  refine ⟨p,m,x,?_,?_,a,b⟩
  · simp [t,den,num,x.1,x.2.1,show firstQ u ≠ 0 by rw [← x.1];exact x.2.2.2.ne']
  · simp [Margins.h,hd,hn,x.2.2.2.ne',x.2.1,x.2.2.1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
def arc (N : ℕ) (P x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ P ∧ ∃ a : ℤ, (N:ℝ)*|(q:ℝ)*x-a| ≤ P

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem shift {N : ℕ} {P x : ℝ} (h : arc N P x) (b : ℤ) :
    arc N (W*P) (x+(b:ℝ)/W) := by
  have w : 0 < (W:ℝ) := by exact_mod_cast W_pos
  obtain ⟨q,p,u,a,g⟩ := h
  refine ⟨W*q,Nat.mul_pos W_pos p,?_,(W:ℤ)*a+(q:ℤ)*b,?_⟩
  · rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left u w.le
  push_cast
  rw [show (W:ℝ)*q*(x+b/W)-(W*a+q*(b:ℝ)) = W*(q*x-(a:ℝ)) by field_simp;ring,
    abs_mul,abs_of_pos w,mul_left_comm]
  exact mul_le_mul_of_nonneg_left g w.le

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem minor_shift {N : ℕ} {x : ℝ} (h : x ∉ majors N) (b : ℤ) :
    ¬arc N ((N:ℝ)^((12:ℝ)/25)) (x+(b:ℝ)/W) := by
  intro g
  have t := shift g (-b)
  rw [Int.cast_neg,neg_div,add_neg_cancel_right] at t
  exact h t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem major_shift {N : ℕ} {x : ℝ} (h : x ∈ majors N) (b : ℤ) :
    arc N ((W:ℝ)*scale N) (x+(b:ℝ)/W) := shift h b

end
end R124.Paper.Margins
end

-- R124Port.MajorCover
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open Local

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
def width (N : ℕ) (P : ℝ) (q : ℕ) := P / ((N:ℝ)*q)
set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
def centre (q k j : ℕ) (s : ℝ) := (k:ℝ)/q + j - s
set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
def tube (N : ℕ) (P : ℝ) (q k j : ℕ) (s : ℝ) :=
  Set.Icc (centre q k j s - width N P q) (centre q k j s + width N P q)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem fraction {a q : ℕ} (hq : 0 < q) (ha : a ≤ 2*q) :
    ∃ d ∈ box q, ∃ k ∈ units d, ∃ j ∈ range 3,
      (a:ℝ)/q = (k:ℝ)/d + j := by
  have r : a % q ∈ (freqSet q).image (expand q) := by
    rw [freq_image];exact mem_range.mpr (Nat.mod_lt a hq)
  obtain ⟨⟨d,k⟩,h,e⟩ := mem_image.mp r
  obtain ⟨hd,hk⟩ := mem_sigma.mp h
  have dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have p : 0 < d := Nat.pos_of_mem_divisors hd
  have v : d ≤ q := Nat.le_of_dvd hq dvd
  refine ⟨d,mem_Icc.mpr ⟨p,v⟩,k,hk,a/q,mem_range.mpr ?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul hq];omega
  have f : (↑(q/d:ℕ):ℝ)*k + (q:ℝ)*↑(a/q:ℕ) = a := by
    change (q/d)*k = a % q at e
    exact_mod_cast (show (q/d)*k+q*(a/q) = a by rw [e,Nat.mod_add_div])
  have b : (↑(q/d:ℕ):ℝ) * d = q := by exact_mod_cast Nat.div_mul_cancel dvd
  field_simp
  linarith only [congrArg (fun t : ℝ => t*(d:ℝ)) f,congrArg (fun t : ℝ => t*(k:ℝ)) b]

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem cover {N : ℕ} {P x s : ℝ} (p : 0 ≤ P) (pn : P < N)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) (h : Margins.arc N P (x+s)) :
    ∃ d ∈ box ⌊P⌋₊, ∃ k ∈ units d, ∃ j ∈ range 3, x ∈ tube N P d k j s := by
  have n : 0 < (N:ℝ) := p.trans_lt pn
  obtain ⟨q,hq,qp,a,g⟩ := h
  have r : 0 < (q:ℝ) := by positivity
  have b : |q*(x+s)-a| < 1 := by
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using g.trans_lt pn) n.le
  have ai : 0 ≤ a := by
    by_contra! e
    have v : (a:ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
    linarith [mul_pos r (by linarith [hx.1,hs.1] : 0 < x+s),(abs_lt.mp b).2]
  have hi : (a.toNat:ℝ) = a := by rw [← Int.cast_natCast,Int.toNat_of_nonneg ai]
  have al : a.toNat ≤ 2*q := by
    by_contra! e
    have v : 2*(q:ℝ)+1 ≤ a.toNat := by exact_mod_cast (by omega : 2*q+1 ≤ a.toNat)
    linarith [mul_le_mul_of_nonneg_left (show x+s ≤ 2 by linarith [hx.2,hs.2]) r.le,(abs_lt.mp b).1]
  obtain ⟨d,hd,k,hk,j,hj,f⟩ := fraction hq al
  obtain ⟨lo,up⟩ := mem_Icc.mp hd
  have w : |x+s-(a.toNat:ℝ)/q| ≤ width N P d := by
    refine le_trans (b:=P/((N:ℝ)*q)) ?_ ?_
    · rw [le_div_iff₀ (by positivity),hi,mul_comm _ ((N:ℝ)*q),mul_assoc,
        ← abs_of_pos r,← abs_mul,abs_of_pos r,mul_sub,mul_div_cancel₀ _ r.ne']
      exact g
    · unfold width;gcongr
  rw [f] at w
  refine ⟨d,mem_Icc.mpr ⟨lo,up.trans (Nat.le_floor qp)⟩,k,hk,j,hj,?_⟩
  unfold tube centre
  exact ⟨by linarith [(abs_le.mp w).2,(abs_le.mp w).1],by linarith [(abs_le.mp w).2]⟩

end
end R124.Paper.Major
end

-- R124Port.MajorTubes
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open Local

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
def shifted (N : ℕ) (s x : ℝ) := ‖linear N (residual N) (x+s)‖^2
set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
def patch (N : ℕ) (P s : ℝ) (q k j : ℕ) :=
  (tube N P q k j s).indicator (shifted N s)
set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
def coverSum (N : ℕ) (P s x : ℝ) :=
  ∑ q ∈ box ⌊P⌋₊, ∑ k ∈ units q, ∑ j ∈ range 3, patch N P s q k j x

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem shifted_cont (N : ℕ) (s : ℝ) : Continuous (shifted N s) := by
  unfold shifted;have r124Fact0 := @linear_cont; fun_prop

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem patch_nn (N : ℕ) (P s : ℝ) (q k j : ℕ) (x : ℝ) :
    0 ≤ patch N P s q k j x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem patch_int (N : ℕ) (P s : ℝ) (q k j : ℕ) :
    Integrable (patch N P s q k j) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr (shifted_cont _ _).integrableOn_Icc

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem patch_circle (N : ℕ) (P s : ℝ) (q k j : ℕ) :
    Integrable (patch N P s q k j) circle := (patch_int N P s q k j).restrict

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem patch_measure (N : ℕ) (P s : ℝ) (q k j : ℕ) :
    (∫ x, patch N P s q k j x ∂circle) ≤ area (width N P q) (near N q k) := by
  refine (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall (patch_nn _ _ _ _ _ _)) (patch_int N P s q k j)).trans_eq ?_
  rw [← integral_add_left_eq_self (patch N P s q k j) (centre q k j s),
    area,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have e : centre q k j s + x ∈ tube N P q k j s ↔ x ∈ Set.Icc (-width N P q) (width N P q) := by
    simp only [tube,Set.mem_Icc]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  dsimp only
  by_cases h : x ∈ Set.Icc (-width N P q) (width N P q)
  · rw [patch,Set.indicator_of_mem (e.mpr h),Set.indicator_of_mem h,shifted]
    dsimp only [near]
    have t : centre q k j s + x + s = (↑(j:ℤ):ℝ) + ((k:ℝ)/q+x) := by
      unfold centre;push_cast;ring
    simp only [t,linear,part,osc_int_left]
  · rw [patch,Set.indicator_of_notMem (e.not.mpr h),Set.indicator_of_notMem h]

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem cover_point {N : ℕ} {P x s : ℝ} (p : 0 ≤ P) (pn : P < N)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) (h : Margins.arc N P (x+s)) :
    shifted N s x ≤ coverSum N P s x := by
  obtain ⟨q,hq,k,hk,j,hj,e⟩ := cover p pn hx hs h
  have nn (d a b : ℕ) := patch_nn N P s d a b x
  calc
    _ = patch N P s q k j x := (Set.indicator_of_mem e _).symm
    _ ≤ ∑ b ∈ range 3, patch N P s q k b x := single_le_sum (fun b _ => nn q k b) hj
    _ ≤ ∑ a ∈ units q, ∑ b ∈ range 3, patch N P s q a b x :=
      single_le_sum (fun a _ => sum_nonneg fun b _ => nn q a b) hk
    _ ≤ _ := single_le_sum (s:=box ⌊P⌋₊)
      (fun d _ => sum_nonneg fun a _ => sum_nonneg fun b _ => nn d a b) hq

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem cover_int (N : ℕ) (P s : ℝ) :
    Integrable (coverSum N P s) circle :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => patch_circle _ _ _ _ _ _

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem cover_integral (N : ℕ) (P s : ℝ) :
    (∫ x, coverSum N P s x ∂circle) ≤
      3 * ∑ q ∈ box ⌊P⌋₊, ∑ k ∈ units q, area (width N P q) (near N q k) := by
  rw [coverSum_def,integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => patch_circle _ _ _ _ _ _),mul_sum]
  apply sum_le_sum;intro q _
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
    patch_circle _ _ _ _ _ _),mul_sum]
  apply sum_le_sum;intro k _
  rw [integral_finsetSum _ (fun _ _ => patch_circle _ _ _ _ _ _)]
  exact (sum_le_card_nsmul _ _ _ (fun j _ => patch_measure N P s q k j)).trans_eq
    (by rw [nsmul_eq_mul,card_range];push_cast;rfl)
  where
    coverSum_def : coverSum N P s =
        fun x => ∑ q ∈ box ⌊P⌋₊, ∑ k ∈ units q, ∑ j ∈ range 3, patch N P s q k j x := rfl

end
end R124.Paper.Major
end

-- R124Port.MajorScale
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open Local

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
def span (N : ℕ) := (N:ℝ)^(0.49:ℝ)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem power_lt (C : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ N : ℕ in atTop, C*(N:ℝ)^a < (N:ℝ)^b := by
  have t := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,t.eventually_gt_atTop C] with N n c
  have p : 0 < (N:ℝ) := by exact_mod_cast n
  change C < (N:ℝ)^(b-a) at c
  rwa [Real.rpow_sub p,lt_div_iff₀ (by positivity)] at c

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
structure Scales (N : ℕ) (P : ℝ) : Prop where
  pos : 0 < (N:ℝ)
  nonneg : 0 ≤ P
  small : P < N
  square : P^2 ≤ N
  includeQ : ⌊P⌋₊ ≤ radius N
  joint : 2*radius N*P < N
  shift : (W:ℝ)*Arcs.scale N ≤ P

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem scales : ∀ᶠ N : ℕ in atTop, Scales N (span N) := by
  filter_upwards [eventually_ge_atTop 1,power_lt 1 (by norm_num : (0.49:ℝ)<1),
    power_lt 2 (by norm_num : (49999:ℝ)/100000+0.49 < 1),
    power_lt ((W:ℝ)^2) (by norm_num : (12:ℝ)/25 < 0.49)]
    with N n a b c
  have one : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have pn := zero_lt_one.trans_le one
  rw [one_mul,Real.rpow_one] at a
  rw [Real.rpow_one,Real.rpow_add pn,← mul_assoc] at b
  unfold span
  refine ⟨pn,by positivity,a,?_,Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (0.49:ℝ) ≤ 49999/100000)),?_,?_⟩
  · rw [← Real.rpow_mul_natCast (by positivity)]
    simpa using Real.rpow_le_rpow_of_exponent_le one
      (by norm_num : (0.49:ℝ)*(↑(2:ℕ):ℝ) ≤ 1)
  · apply lt_of_le_of_lt _ b
    gcongr
    exact Nat.floor_le (by positivity)
  · rw [Arcs.scale,← mul_assoc,← sq];exact c.le

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem Scales.per {N q : ℕ} {P : ℝ} (b : Scales N P) (hq : q ∈ box ⌊P⌋₊) :
    q ∈ box (radius N) ∧ 0 ≤ width N P q ∧ N*(width N P q)^2 ≤ 1 ∧
    radius N*(q*width N P q) < 1/2 ∧
    q*(1+N*width N P q) ≤ 2*P := by
  obtain ⟨p,h⟩ := mem_Icc.mp hq
  have n := b.pos
  have qp : (q:ℝ) ≤ P := (Nat.cast_le.mpr h).trans (Nat.floor_le b.nonneg)
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast p
  have pq : 0 < (q:ℝ) := zero_lt_one.trans_le q1
  have pn := b.nonneg
  have e : (q:ℝ)*width N P q = P/N := by unfold width;field_simp
  refine ⟨mem_Icc.mpr ⟨p,h.trans b.includeQ⟩,by unfold width;positivity,?_,?_,?_⟩
  · calc
      _ ≤ (N:ℝ)*(P/N)^2 := by
        rw [← e]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold width;positivity)
          (le_mul_of_one_le_left (by unfold width;positivity) q1) 2) n.le
      _ ≤ 1 := by rw [div_pow];field_simp;exact b.square
  · rw [e];field_simp;linarith only [b.joint]
  · rw [mul_add,mul_one,mul_left_comm (q:ℝ),e,mul_div_cancel₀ _ n.ne']
    linarith

end
end R124.Paper.Major
end

-- R124Port.MajorBound
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open Local

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem cover_nn (N : ℕ) (P s x : ℝ) : 0 ≤ coverSum N P s x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => patch_nn _ _ _ _ _ _ _

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem bound (hg : PrimitiveGRH) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℝ,
      (∫ x, coverSum N (span N) s x ∂circle) ≤ 48*(N:ℝ)^(0.986:ℝ) := by
  filter_upwards [scales,residual_energy hg,root_large 1] with N b y hr
  intro s
  have ps := b.nonneg
  have pn := b.pos
  have pr : 0 < root N := zero_lt_one.trans_le hr
  apply (cover_integral _ _ _).trans
  have e (q : ℕ) (hq : q ∈ box ⌊span N⌋₊) :
      (∑ k ∈ units q, area (width N (span N) q) (near N q k)) ≤ 16*span N*root N^6 := by
    obtain ⟨h,hu,a,d,c⟩ := b.per hq
    exact (y q _ h hu a d).trans
      (by linarith only [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ root N^6)])
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ e)
    (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [nsmul_eq_mul,card_box]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.floor_le ps)
    (by positivity : 0 ≤ 16*span N*root N^6)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  rw [show 3*(span N*(16*span N*root N^6)) = 48*(span N^2 * root N^6) by ring]
  rw [span,root,← Real.rpow_mul_natCast pn.le,← Real.rpow_mul_natCast pn.le,← Real.rpow_add pn]
  norm_num

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem from_shift {N h : ℕ} (b : Scales N (span N)) (hh : h ∈ range W)
    {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) (hm : x ∈ Arcs.majors N) :
    shifted N ((h:ℝ)/W) x ≤ coverSum N (span N) ((h:ℝ)/W) x := by
  have pw : 0 < (W:ℝ) := by exact_mod_cast W_pos
  have a : (h:ℝ)/W ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one pw).mpr
    (Nat.cast_le.mpr (mem_range.mp hh).le)⟩
  apply cover_point b.nonneg b.small hx a
  have t := Margins.major_shift hm h
  rw [Int.cast_natCast] at t
  obtain ⟨q,p,l,k,f⟩ := t
  exact ⟨q,p,l.trans b.shift,k,f.trans b.shift⟩

end
end R124.Paper.Major
end

-- R124Port.MajorWeight
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open Local

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
def packetSum (N a : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  ∑ n ∈ box N, ((f n * weight (n+a) : ℝ):ℂ) * osc (↑(n+a:ℕ)) x

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
def vector (f : ℕ → ℝ) (x : ℝ) (n : ℕ) := (f n:ℂ) * osc n x

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem repacket (N a : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    packetSum N a f x =
      (∑ i ∈ range W, ((weight (i+a):ℂ) * osc a x) *
        row (box N) (vector f x) W i) := by
  simp only [row,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  unfold packetSum
  apply sum_congr rfl
  intro n _
  rw [sum_ite_eq _ (n % W) (fun i => (weight (i+a):ℂ)*osc a x * vector f x n),
    ite_eq_left (mem_range.mpr (Nat.mod_lt _ W_pos)),
    weight_period ((Nat.mod_modEq n W).add_right a)]
  unfold vector
  rw [Complex.ofReal_mul,Nat.cast_add,osc_add]
  ring

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem spectrum (N : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    (W:ℝ) * ∑ i ∈ range W, ‖row (box N) (vector f x) W i‖^2 =
      ∑ h ∈ range W, ‖linear N f (x+(h:ℝ)/W)‖^2 := by
  rw [← additive_all W_pos]
  apply sum_congr rfl
  intro h _
  change ‖∑ i ∈ range W, row (box N) (vector f x) W i * Dispersion.wave W h i‖^2 = _
  rw [← transform_rows _ _ W_pos,add_comm x]
  simp only [linear,part,Dispersion.transform,vector,shift,mul_assoc,box_ioc]

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem single_packet (N a : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    ‖packetSum N a f x‖^2 ≤ 700^2 * ∑ h ∈ range W, ‖linear N f (x+(h:ℝ)/W)‖^2 := by
  rw [repacket,← spectrum]
  apply (square_sum _ _).trans
  rw [card_range,mul_left_comm (700^2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum;intro i _
  rw [norm_mul,norm_mul,osc_norm,mul_one,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [(actual_bounds (i+a)).1])]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [(actual_bounds (i+a)).1])
    (actual_bounds _).2 2) (sq_nonneg _)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem weighted (N L : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    ‖T N L weight f x‖^2 ≤ 700^2 * ∑ h ∈ range W, ‖linear N f (x+(h:ℝ)/W)‖^2 := by
  let y := 700^2 * ∑ h ∈ range W, ‖linear N f (x+(h:ℝ)/W)‖^2
  have eq : T N L weight f x = (∑ i ∈ box L, packetSum N (2^i) f x) / L := rfl
  rw [eq,norm_div,Complex.norm_natCast,div_pow]
  by_cases hl : L = 0
  · rw [hl];simp only [Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,div_zero]; positivity
  have p : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
  rw [div_le_iff₀ (by positivity)]
  apply (square_sum _ _).trans
  exact (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ y
    (fun i _ => single_packet N (2^i) f x)) (Nat.cast_nonneg (α:=ℝ) (box L).card)).trans_eq
    (by rw [nsmul_eq_mul,card_box];unfold y;ring)

end
end R124.Paper.Major
end

-- R124Port.MajorArcs
section
namespace R124.Paper.Major
open Center Finset Filter MeasureTheory Scale
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section

open Goldbach GoldbachSmoothing

open Dispersion Moment
open scoped ComplexConjugate Classical

open Local

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem point {N : ℕ} (b : Scales N (span N)) {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    (Arcs.majors N).indicator (Arcs.rho N (residual N)) x ≤
      700^2 * (∑ h ∈ range W, coverSum N (span N) ((h:ℝ)/W) x) / (2*N) := by
  by_cases hm : x ∈ Arcs.majors N
  · rw [Set.indicator_of_mem hm,Arcs.rho,density]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (weighted _ _ _ _).trans
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => from_shift b hh hx hm) (by norm_num)
  · rw [Set.indicator_of_notMem hm]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun h _ => cover_nn _ _ _ _))
      (by positivity)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem major_energy (hg : PrimitiveGRH) :
    ∀ᶠ N : ℕ in atTop, Arcs.massOn N (Arcs.majors N) (residual N) ≤
      700^2 * ((W:ℝ) * (48*(N:ℝ)^(0.986:ℝ))) / (2*N) := by
  filter_upwards [bound hg,scales] with N a b
  have t : ∀ᵐ x ∂circle, x ∈ Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have c := integrable_finsetSum (range W)
    (fun h _ => cover_int N (span N) ((h:ℝ)/W))
  refine (integral_mono_ae (Arcs.on_set _ (Arcs.meas_major _) _)
    ((c.const_mul (700^2:ℝ)).div_const (2*N:ℝ)) (t.mono (fun x hx => point b hx))).trans ?_
  rw [integral_div,integral_const_mul,integral_finsetSum (range W)
    (fun h _ => cover_int N (span N) ((h:ℝ)/W))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (sum_le_card_nsmul (range W) _ _ (fun h _ => a ((h:ℝ)/W))).trans_eq
    (by rw [card_range,nsmul_eq_mul])

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
theorem arcs (hg : PrimitiveGRH) : Arcs.majorSmall := by
  intro ε e
  apply Eventually.filter_mono (show EvenLarge ≤ atTop from inf_le_left)
  filter_upwards [eventually_ge_atTop 1,major_energy hg,
    power_lt ((700^2*(W:ℝ)*48)/(2*ε)) (by norm_num : (0.986:ℝ)<1)] with N n y z
  have pn : 0 < (N:ℝ) := by exact_mod_cast n
  rw [Real.rpow_one,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at z
  rw [zero_add]
  apply y.trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [z]

end
end R124.Paper.Major
end

-- R124Port.FejerSums
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
def moment (f : ℝ → ℂ) (v : ℤ) := ∫ x, f x * osc v x ∂circle
set_option maxHeartbeats 1150000 in
def lift (f : ℝ → ℝ) (x : ℝ) : ℂ := ↑(f x)

set_option maxHeartbeats 1150000 in
theorem mul_circle {F : Type*} [NormedRing F]
    [SecondCountableTopology F] {f g : ℝ → F} (hf : Integrable f circle) (hg : Continuous g) :
    Integrable (fun x => f x * g x) circle :=
  IntegrableOn.mul_continuousOn_of_subset hf hg.continuousOn measurableSet_Ioc
    isCompact_Icc Set.Ioc_subset_Icc_self

set_option maxHeartbeats 1150000 in
theorem lift_int {f : ℝ → ℝ} (hf : Integrable f circle) :
    Integrable (lift f) circle := hf.ofReal

set_option maxHeartbeats 1150000 in
def angle (n : ℕ) (i j : ℕ) : ℤ := (↑i-↑j)*(n:ℤ)
set_option maxHeartbeats 1150000 in
def kernel (D n m : ℕ) (x y : ℝ) :=
  ‖∑ r ∈ range D, conj (osc ((r:ℤ)*n) x) * osc ((r:ℤ)*m) y‖^2
set_option maxHeartbeats 1150000 in
def slice (D n m : ℕ) (g : ℝ → ℂ) (x : ℝ) :=
  ∫ y, g y * (kernel D n m x y:ℂ) ∂circle
set_option maxHeartbeats 1150000 in
def entry (D n m : ℕ) (f g : ℝ → ℂ) :=
  ∑ i ∈ range D, ∑ j ∈ range D, moment f (angle n i j) * conj (moment g (angle m i j))

set_option maxHeartbeats 1150000 in
theorem k_nn (D n m : ℕ) (x y : ℝ) : 0 ≤ kernel D n m x y := sq_nonneg _
set_option maxHeartbeats 1150000 in
theorem k_cont (D n m : ℕ) (x : ℝ) : Continuous (kernel D n m x) := by
  unfold kernel;have r124Fact0 := @osc_cont; fun_prop

set_option maxHeartbeats 1150000 in
theorem k_expand (D n m : ℕ) (x y : ℝ) :
    (kernel D n m x y:ℂ) = ∑ i ∈ range D, ∑ j ∈ range D,
       conj (osc (angle n i j) x) * osc (angle m i j) y := by
  rw [kernel,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  simp only [angle,sub_mul]
  simp only [sub_eq_add_neg,osc_add]
  simp only [map_mul,osc_conj,neg_neg]
  ring

set_option maxHeartbeats 1150000 in
theorem slice_eq (D n m : ℕ) {g : ℝ → ℂ} (hg : Integrable g circle) (x : ℝ) :
    slice D n m g x =
      ∑ i ∈ range D, ∑ j ∈ range D, conj (osc (angle n i j) x) * moment g (angle m i j) := by
  simp only [slice,k_expand,mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    mul_circle hg (by have r124Fact0 := @osc_cont; fun_prop))]
  apply sum_congr rfl;intro i _
  rw [integral_finsetSum _ (fun j _ => mul_circle hg (by have r124Fact0 := @osc_cont; fun_prop))]
  apply sum_congr rfl;intro j _
  rw [moment,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

set_option maxHeartbeats 1150000 in
theorem slice_cont (D n m : ℕ) {g : ℝ → ℂ} (hg : Integrable g circle) :
    Continuous (slice D n m g) := by
  simp_rw [show slice D n m g = _ from funext (slice_eq D n m hg)]
  have r124Fact0 := @osc_cont; fun_prop

set_option maxHeartbeats 1150000 in
theorem entry_eq (D n m : ℕ) {f g : ℝ → ℂ} (hf : Integrable f circle) (hg : Integrable g circle) :
    entry D n m f g = ∫ x, f x * conj (slice D n m g x) ∂circle := by
  simp only [slice_eq D n m hg,map_sum,map_mul,starRingEnd_self_apply,mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    mul_circle hf (by have r124Fact0 := @osc_cont; fun_prop))]
  unfold entry
  apply sum_congr rfl;intro i _
  rw [integral_finsetSum _ (fun j _ => mul_circle hf (by have r124Fact0 := @osc_cont; fun_prop))]
  apply sum_congr rfl;intro j _
  unfold moment
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

set_option maxHeartbeats 1150000 in
theorem entry_swap (D n m : ℕ) (f g : ℝ → ℂ) :
    entry D n m f g = conj (entry D m n g f) := by
  simp only [entry,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

end
end R124.Paper.Fejer
end

-- R124Port.FejerPositive
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
def action (D n m : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  ∫ y, g y * kernel D n m x y ∂circle

set_option maxHeartbeats 1150000 in
theorem slice_lift (D n m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    slice D n m (lift g) x = ↑(action D n m g x) := by
  simp only [slice,lift,action,← integral_complex_ofReal,Complex.ofReal_mul]

set_option maxHeartbeats 1150000 in
theorem action_cont (D n m : ℕ) {g : ℝ → ℝ} (hg : Integrable g circle) :
    Continuous (action D n m g) := by
  have h := Complex.continuous_re.comp (slice_cont D n m (lift_int hg))
  exact h.congr (fun x => by simp [Function.comp,slice_lift])

set_option maxHeartbeats 1150000 in
theorem action_int (D n m : ℕ) {f g : ℝ → ℝ} (hf : Integrable f circle)
    (hg : Integrable g circle) :
    Integrable (fun x => f x * action D n m g x) circle :=
  mul_circle hf (action_cont D n m hg)

set_option maxHeartbeats 1150000 in
theorem action_eq (D n m : ℕ) {f g : ℝ → ℝ} (hf : Integrable f circle)
    (hg : Integrable g circle) :
    (∫ x, f x * action D n m g x ∂circle) = (entry D n m (lift f) (lift g)).re := by
  rw [entry_eq _ _ _ (lift_int hf) (lift_int hg)]
  simp only [slice_lift,Complex.conj_ofReal]
  simp only [lift,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]

set_option maxHeartbeats 1150000 in
structure Mask (z : ℝ → ℂ) (w R : ℝ → ℝ) : Prop where
  zInt : Integrable z circle
  wInt : Integrable w circle
  rInt : Integrable R circle
  wPos : ∀ x, 0 ≤ w x
  rPos : ∀ x, 0 ≤ R x
  product : ∀ x, ‖z x‖^2 ≤ w x * R x

variable {z : ℝ → ℂ} {w R : ℝ → ℝ}

set_option maxHeartbeats 1150000 in
theorem Mask.amgm (h : Mask z w R) (x y : ℝ) :
    2*‖z x‖*‖z y‖ ≤ w x * R y + R x * w y := by
  have b := mul_le_mul (h.product x) (h.product y) (sq_nonneg _)
    (mul_nonneg (h.wPos x) (h.rPos x))
  have g : (2*‖z x‖*‖z y‖)^2 ≤ (w x * R y + R x * w y)^2 := by
    linarith only [b,sq_nonneg (w x * R y - R x * w y)]
  exact le_of_sq_le_sq g (add_nonneg (mul_nonneg (h.wPos x) (h.rPos y))
    (mul_nonneg (h.rPos x) (h.wPos y)))

set_option maxHeartbeats 1150000 in
theorem Mask.row (h : Mask z w R) (D n m : ℕ) (x : ℝ) :
    2*‖z x‖*‖slice D n m z x‖ ≤ w x * action D n m R x + R x * action D n m w x := by
  have k := k_cont D n m x
  have iz := mul_circle h.zInt.norm k
  have iw := mul_circle h.wInt k
  have ir := mul_circle h.rInt k
  have b : ‖slice D n m z x‖ ≤ action D n m (fun y => ‖z y‖) x := by
    unfold slice action
    apply (norm_integral_le_integral_norm _).trans_eq
    exact integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (k_nn _ _ _ _ _)])
  apply (mul_le_mul_of_nonneg_left b (by positivity)).trans
  unfold action
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (ir.const_mul _) (iw.const_mul _)]
  refine integral_mono (iz.const_mul _) ((ir.const_mul _).add (iw.const_mul _)) ?_
  intro y
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right (h.amgm x y) (k_nn D n m x y)]

set_option maxHeartbeats 1150000 in
theorem Mask.entry_bound (h : Mask z w R) (D n m : ℕ) :
    2*‖entry D n m z z‖ ≤
      (entry D n m (lift w) (lift R)).re + (entry D m n (lift w) (lift R)).re := by
  have a := action_int D n m h.wInt h.rInt
  have b := action_int D n m h.rInt h.wInt
  have i := mul_circle h.zInt (g:=fun x => conj (slice D n m z x))
    (by have c := slice_cont D n m h.zInt;fun_prop)
  rw [entry_eq _ _ _ h.zInt h.zInt]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num : (0:ℝ)≤2)).trans
  rw [entry_swap D m n,Complex.conj_re,← action_eq _ _ _ h.wInt h.rInt,
      ← action_eq _ _ _ h.rInt h.wInt,← integral_add a b,← integral_const_mul]
  refine integral_mono (i.norm.const_mul _) (a.add b) ?_
  intro x
  simp only [norm_mul,Complex.norm_conj]
  rw [← mul_assoc]
  exact h.row _ _ _ x

end
end R124.Paper.Fejer
end

-- R124Port.FejerGram
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
def mode (I : Finset ℕ) (a : ℕ → ℂ) (z : ℝ → ℂ) (v : ℤ) :=
  ∑ n ∈ I, a n * moment z (v*n)
set_option maxHeartbeats 1150000 in
def gram (D : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) (z : ℝ → ℂ) :=
  ∑ i ∈ range D, ∑ j ∈ range D, ‖mode I a z (↑i-↑j)‖^2

set_option maxHeartbeats 1150000 in
theorem gram_eq (D : ℕ) (I : Finset ℕ) (a b : ℕ → ℂ) (f g : ℝ → ℂ) :
    (∑ i ∈ range D, ∑ j ∈ range D,
      mode I a f (↑i-↑j) * conj (mode I b g (↑i-↑j))) =
    ∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) * entry D n m f g := by
  simp only [mode,map_sum,map_mul,sum_mul_sum]
  simp only [entry,mul_sum,angle]
  simp_rw [← sum_product' (s:=range D) (t:=range D),← sum_product' (s:=I) (t:=I)]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intros
  ring

set_option maxHeartbeats 1150000 in
theorem gram_bound {A : ℝ} (D : ℕ) (I : Finset ℕ) {a : ℕ → ℂ} (pa : 0 ≤ A)
    (ha : ∀ n ∈ I, ‖a n‖ ≤ A) (z : ℝ → ℂ) :
    gram D I a z ≤ A^2 * ∑ n ∈ I, ∑ m ∈ I, ‖entry D n m z z‖ := by
  have eq : (gram D I a z:ℂ) =
      ∑ n ∈ I, ∑ m ∈ I, (a n * conj (a m)) * entry D n m z z := by
    rw [← gram_eq]
    simp only [gram,Complex.ofReal_sum,Complex.ofReal_pow,Complex.mul_conj']
  have p : 0 ≤ gram D I a z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg p,← Real.norm_eq_abs,← Complex.norm_real,eq,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum;intro n hn
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum;intro m hm
  rw [norm_mul,norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ha n hn) (ha m hm) (norm_nonneg _) pa)
    (norm_nonneg _)

set_option maxHeartbeats 1150000 in
theorem Mask.total {z : ℝ → ℂ} {w R : ℝ → ℝ} (h : Mask z w R)
    (D : ℕ) (I : Finset ℕ) :
    (∑ n ∈ I, ∑ m ∈ I, ‖entry D n m z z‖) ≤
      (∑ n ∈ I, ∑ m ∈ I, entry D n m (lift w) (lift R)).re := by
  have g := sum_le_sum (s:=I) (fun n _ => sum_le_sum (s:=I) fun m _ => h.entry_bound D n m)
  simp only [← mul_sum,sum_add_distrib] at g
  have eq := sum_comm (s:=I) (t:=I)
    (f:=fun n m => (entry D m n (lift w) (lift R)).re)
  rw [eq] at g
  simp only [Complex.re_sum]
  linarith only [g]

set_option maxHeartbeats 1150000 in
theorem Mask.gram_bound {z : ℝ → ℂ} {w R : ℝ → ℝ} (h : Mask z w R)
    {A : ℝ} (D : ℕ) (I : Finset ℕ) {a : ℕ → ℂ} (pa : 0 ≤ A)
    (ha : ∀ n ∈ I, ‖a n‖ ≤ A) :
    gram D I a z ≤ A^2 * (∑ i ∈ range D, ∑ j ∈ range D,
       mode I (fun _ => 1) (lift w) (↑i-↑j) * conj (mode I (fun _ => 1) (lift R) (↑i-↑j))).re := by
  rw [gram_eq]
  simp only [map_one,one_mul]
  exact (Fejer.gram_bound D I pa ha z).trans (mul_le_mul_of_nonneg_left (h.total D I) (sq_nonneg _))

end
end R124.Paper.Fejer
end

-- R124Port.FejerAmplify
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
theorem amplify {L : ℕ} {K : Finset ℕ} (h : K ⊆ box L) (f : ℤ → ℝ)
    (p : ∀ j, 0 ≤ f j) :
    (L:ℝ) * ∑ k ∈ K, f k ≤ ∑ i ∈ range (2*L), ∑ j ∈ range (2*L), f ((i:ℤ)-j) := by
  rw [sum_comm]
  have b : (L:ℝ) * ∑ k ∈ K, f k = ∑ _j ∈ range L, ∑ k ∈ K, f k := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [b]
  refine le_trans (b:=∑ j ∈ range L, ∑ i ∈ range (2*L), f ((i:ℤ)-j)) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sum_nonneg fun _ _ => p _))
  apply sum_le_sum
  intro j hj
  have g := mem_range.mp hj
  refine sum_push (fun k => j+k) ?_ (fun _ _ _ _ e => by omega) ?_ (fun _ _ => p _)
  · intro k hk
    have y := (mem_Icc.mp (h hk)).2
    exact mem_range.mpr (by omega)
  · intro k _
    simp

set_option maxHeartbeats 1150000 in
theorem row_sum_bound {D j : ℕ} (hj : j ∈ range D) {f : ℤ → ℝ}
    (pos : ∀ x, 0 ≤ f x) (symm : ∀ x, f (-x) = f x) :
    (∑ i ∈ range D, f ((i:ℤ)-j)) ≤ f 0 + 2*∑ v ∈ box D, f v := by
  have a :
      (∑ i ∈ range D with j < i, f ((i:ℤ)-j)) ≤ ∑ v ∈ box D, f v := by
    refine sum_push (fun i => i-j) ?_ ?_ ?_ (fun _ _ => pos _)
    · intro i hi
      have ⟨h,l⟩ := mem_filter.mp hi
      have p := mem_range.mp h
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi k hk e
      have u := (mem_filter.mp hi).2
      have v := (mem_filter.mp hk).2
      omega
    · intro i hi
      rw [Nat.cast_sub (mem_filter.mp hi).2.le]
  have b :
      (∑ i ∈ range D with i < j, f ((i:ℤ)-j)) ≤ ∑ v ∈ box D, f v := by
    have g := mem_range.mp hj
    refine sum_push (fun i => j-i) ?_ ?_ ?_ (fun _ _ => pos _)
    · intro i hi
      have l := (mem_filter.mp hi).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi k hk e
      have u := (mem_filter.mp hi).2
      have v := (mem_filter.mp hk).2
      omega
    · intro i hi
      rw [Nat.cast_sub (mem_filter.mp hi).2.le,← neg_sub (i:ℤ) j,symm]
  have eq : ∑ i ∈ range D, f ((i:ℤ)-j) =
      (∑ i ∈ range D with j < i, f ((i:ℤ)-j)) +
      (∑ i ∈ range D with i < j, f ((i:ℤ)-j)) + f 0 := by
    conv_rhs => rhs;rw [← sub_self (j:ℤ),← sum_ite_eq' (range D) j
      (fun i => f ((i:ℤ)-j)) |>.trans (ite_eq_left hj)]
    simp only [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.ne,h.not_gt]
    · simp
    · simp [h,h.ne',h.not_gt]
  linarith only [eq,a,b]

set_option maxHeartbeats 1150000 in
theorem square_bound {D : ℕ} {f : ℤ → ℝ} (pos : ∀ x, 0 ≤ f x)
    (symm : ∀ x, f (-x) = f x) :
    (∑ i ∈ range D, ∑ j ∈ range D, f ((i:ℤ)-j)) ≤
    (D:ℝ)*(f 0 + 2*∑ v ∈ box D, f v) := by
  rw [sum_comm]
  exact (sum_le_card_nsmul _ _ _
    (fun _ h => row_sum_bound h pos symm)).trans_eq (by rw [card_range,nsmul_eq_mul])

end
end R124.Paper.Fejer
end

-- R124Port.FejerModes
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
def coeff (g : ℝ → ℝ) (v : ℤ) := ‖moment (lift g) v‖
set_option maxHeartbeats 1150000 in
def band (I : Finset ℕ) (g : ℝ → ℝ) (v : ℤ) :=
  ‖mode I (fun _ => 1) (lift g) v‖
set_option maxHeartbeats 1150000 in
def mass (D : ℕ) (I : Finset ℕ) (R : ℝ → ℝ) :=
  ∑ j ∈ box D, ∑ n ∈ I, coeff R ((j:ℤ)*n)

set_option maxHeartbeats 1150000 in
theorem moment_neg (g : ℝ → ℝ) (v : ℤ) :
    moment (lift g) (-v) = conj (moment (lift g) v) := by
  simp only [moment,lift,← integral_conj,map_mul,Complex.conj_ofReal,osc_conj]

set_option maxHeartbeats 1150000 in
theorem band_neg (I : Finset ℕ) (g : ℝ → ℝ) (v : ℤ) : band I g (-v) = band I g v := by
  simp only [band,mode,one_mul,neg_mul,moment_neg,← map_sum,Complex.norm_conj]

set_option maxHeartbeats 1150000 in
theorem zero (g : ℝ → ℝ) : coeff g 0 = |∫ x, g x ∂circle| := by
  simp only [coeff,moment,lift,osc_zero,mul_one,integral_complex_ofReal,Complex.norm_real,
    Real.norm_eq_abs]

set_option maxHeartbeats 1150000 in
theorem band_zero (I : Finset ℕ) (g : ℝ → ℝ) : band I g 0 = I.card * coeff g 0 := by
  simp only [band,mode,zero_mul,one_mul,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,
    coeff]

set_option maxHeartbeats 1150000 in
theorem band_bound (I : Finset ℕ) (g : ℝ → ℝ) (v : ℤ) :
    band I g v ≤ ∑ n ∈ I, coeff g (v*n) := by
  simp only [band,mode,one_mul,coeff]
  exact norm_sum_le _ _

set_option maxHeartbeats 1150000 in
theorem Mask.gram_modes {z : ℝ → ℂ} {w R : ℝ → ℝ} (h : Mask z w R)
    {A : ℝ} (D : ℕ) (I : Finset ℕ) {a : ℕ → ℂ} (pa : 0 ≤ A)
    (ha : ∀ n ∈ I, ‖a n‖ ≤ A) :
    gram D I a z ≤ A^2 * ((D:ℝ)*(I.card^2*coeff w 0*coeff R 0 +
      2*∑ j ∈ box D, band I w j * band I R j)) := by
  let f := fun j => band I w j * band I R j
  have pos (j) : 0 ≤ f j := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have symm (j) : f (-j) = f j := by simp only [f,band_neg]
  have eq : f 0 = (I.card:ℝ)^2 * coeff w 0 * coeff R 0 := by
    simp only [f,band_zero];ring
  apply (h.gram_bound D I pa ha).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← eq]
  apply le_trans _ (square_bound (D:=D) pos symm)
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply sum_le_sum;intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum;intro j _
  rw [norm_mul,Complex.norm_conj]
  exact le_rfl

set_option maxHeartbeats 1150000 in
theorem Mask.modes {z : ℝ → ℂ} {w R : ℝ → ℝ} (h : Mask z w R)
    {L : ℕ} (p : 0 < L) {K : Finset ℕ} (hk : K ⊆ box L) {A B : ℝ}
    (I : Finset ℕ) {a : ℕ → ℂ} (pa : 0 ≤ A) (ha : ∀ n ∈ I, ‖a n‖ ≤ A)
    (pb : 0 ≤ B) (hb : ∀ j ∈ box (2*L), band I w j ≤ B) :
    (∑ k ∈ K, ‖mode I a z k‖^2) ≤
      2*A^2*((I.card:ℝ)^2*coeff w 0*coeff R 0 + 2*B*mass (2*L) I R) := by
  have b := (amplify hk (fun j => ‖mode I a z j‖^2) (fun _ => sq_nonneg _)).trans
    (h.gram_modes (2*L) I pa ha)
  have c : (∑ j ∈ box (2*L), band I w j * band I R j) ≤ B*mass (2*L) I R := by
    rw [mass,mul_sum]
    exact sum_le_sum fun j hj =>
      mul_le_mul (hb _ hj) (band_bound I R _) (norm_nonneg _) pb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ))
  apply b.trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (L:ℝ)*A^2)]

end
end R124.Paper.Fejer
end

-- R124Port.FejerBilinear
section
namespace R124.Paper.Fejer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1150000 in
def bilinear (I K : Finset ℕ) (a b : ℕ → ℂ) (x : ℝ) :=
  ∑ k ∈ K, b k * ∑ n ∈ I, a n * osc ((k:ℤ)*n) x

set_option maxHeartbeats 1150000 in
theorem bil_cont (I K : Finset ℕ) (a b : ℕ → ℂ) :
    Continuous (bilinear I K a b) := by unfold bilinear; have r124Fact0 := @osc_cont; fun_prop

set_option maxHeartbeats 1150000 in
theorem cs {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ k ∈ s, a k * b k‖^2 ≤ (∑ k ∈ s, ‖a k‖^2) * ∑ k ∈ s, ‖b k‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

set_option maxHeartbeats 1150000 in
theorem tested (I K : Finset ℕ) (a b : ℕ → ℂ) {z : ℝ → ℂ} (hz : Integrable z circle) :
    (∫ x, z x * bilinear I K a b x ∂circle) = ∑ k ∈ K, b k * mode I a z k := by
  have i (k n : ℕ) := mul_circle hz (osc_cont ((k:ℤ)*n))
  have t (x : ℝ) : z x * bilinear I K a b x =
      ∑ k ∈ K, b k * ∑ n ∈ I, a n * (z x * osc ((k:ℤ)*n) x) := by
    simp only [bilinear,mul_sum,mul_left_comm]
  simp_rw [t]
  rw [integral_finsetSum _ (fun k _ => (integrable_finsetSum _
    (fun n _ => (i k n).const_mul (a n))).const_mul (b k))]
  apply sum_congr rfl;intro k _
  rw [integral_const_mul,integral_finsetSum _ (fun n _ => (i k n).const_mul (a n))]
  simp only [integral_const_mul,mode,moment]

set_option maxHeartbeats 1150000 in
theorem Mask.dual {z : ℝ → ℂ} {w R : ℝ → ℝ} (h : Mask z w R)
    {L : ℕ} (p : 0 < L) {K : Finset ℕ} (hk : K ⊆ box L) {A B : ℝ}
    (I : Finset ℕ) {a : ℕ → ℂ} (b : ℕ → ℂ) (pa : 0 ≤ A) (ha : ∀ n ∈ I, ‖a n‖ ≤ A)
    (pb : 0 ≤ B) (hb : ∀ j ∈ box (2*L), band I w j ≤ B) :
    ‖∫ x, z x * bilinear I K a b x ∂circle‖^2 ≤
      (∑ k ∈ K, ‖b k‖^2) *
      (2*A^2*((I.card:ℝ)^2*coeff w 0*coeff R 0 + 2*B*mass (2*L) I R)) := by
  rw [tested I K a b h.zInt]
  exact (cs K b (fun k => mode I a z k)).trans (mul_le_mul_of_nonneg_left
    (h.modes p hk I pa ha pb hb) (by positivity))

set_option maxHeartbeats 1150000 in
def phase (u : ℂ) : ℂ := conj u / (‖u‖:ℂ)
set_option maxHeartbeats 1150000 in
theorem phase_identity (u : ℂ) : phase u * u = (‖u‖:ℂ) := by
  by_cases h : u = 0
  · simp [h,phase]
  rw [phase,div_mul_eq_mul_div,mul_comm (conj u),Complex.mul_conj',sq]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr h))

set_option maxHeartbeats 1150000 in
theorem phase_bound (u : ℂ) : ‖phase u‖ ≤ 1 := by
  rw [phase,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg u)]
  by_cases h : u = 0
  · simp [h]
  · exact (div_self (norm_ne_zero_iff.mpr h)).le

set_option maxHeartbeats 1150000 in
def masked (s : Set ℝ) (F : ℝ → ℂ) := s.indicator (fun x => ‖F x‖^2)
set_option maxHeartbeats 1150000 in
def test (s : Set ℝ) (F A : ℝ → ℂ) :=
  s.indicator (fun x => (‖F x‖:ℂ)*phase (A x))

set_option maxHeartbeats 1150000 in
theorem mask {s : Set ℝ} (hs : MeasurableSet s) {F A : ℝ → ℂ}
    (hf : Continuous F) (ha : Continuous A) {R : ℝ → ℝ}
    (hi : Integrable R circle) (p : ∀ x, 0 ≤ R x) (maj : ∀ x ∈ s, 1 ≤ R x) :
    Mask (test s F A) (masked s F) R := by
  have h (x : ℝ) : ‖(‖F x‖:ℂ)*phase (A x)‖ ≤ ‖F x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (phase_bound _)
  have m : Measurable (fun x => (‖F x‖:ℂ)*phase (A x)) := by
    unfold phase;fun_prop
  refine ⟨((on_circle hf.norm).mono' m.aestronglyMeasurable (Eventually.of_forall h)).indicator hs,
    (on_circle (hf.norm.pow 2)).indicator hs,hi,Set.indicator_nonneg (fun _ _ => sq_nonneg _),
    p,?_⟩
  intro x
  by_cases hx : x ∈ s
  · rw [test,masked,Set.indicator_of_mem hx,Set.indicator_of_mem hx]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (maj x hx))
  · simp [test,masked,hx]

end
end R124.Paper.Fejer
end
