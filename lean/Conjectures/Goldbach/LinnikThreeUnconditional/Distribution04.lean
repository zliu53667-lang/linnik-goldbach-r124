import Conjectures.Goldbach.LinnikThreeUnconditional.Distribution03
import Conjectures.Goldbach.LinnikThreeUnconditional.WheelLogic
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs01
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs02
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs03
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs04
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs05
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs06
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs07
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs08
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs09
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs10
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs11
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs12
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs13
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs14
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs15
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs16
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs17
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs18
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs19
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs20
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs21
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs22
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs23
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs24
import Conjectures.Goldbach.LinnikThreeUnconditional.Costs25

-- R124Port.WavePeak
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def signal (k : ℕ) := entry W none 0 k

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem tip (f : ℕ → ℝ) :
    (∑ x : ZMod W, f x.val * air (x-1))/W = unitAverage (fun x : ZMod W => f x.val) 0 := by
  have e (x : ZMod W) :
      f x.val * air (x-1) =
        (if (x.val+W-1 % W).Coprime W then f x.val else 0) * cap W := by
    have h := shift_unit x 1
    rw [Nat.cast_one] at h
    unfold air
    by_cases w : IsUnit (x-1)
    · rw [ite_eq_left w,ite_eq_left (h.mpr w)]
    rw [ite_eq_right w,ite_eq_right (mt h.mp w),zero_mul,mul_zero]
  have r := sum_units (fun x : ZMod W => f x.val) 1
  rw [sum_congr rfl (fun x _ => e x),←sum_mul,r,unitAverage,pow_zero,Nat.cast_one,cap]
  have t : (0:ℝ) < W := Nat.cast_pos.mpr W_pos
  rw [←mul_div_assoc,div_right_comm,mul_div_cancel_right₀ _ t.ne']

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem squares :
    signal 0 = momentD W weight * cap W := by
  let f := fun n => weight n ^ 2
  have u (x : ZMod W) :
      col 0 x * col 0 (turn none x) =
        f x.val * air (x-1) * cap W := by
    simp only [f,col,turn,pow_zero,air];split <;> ring
  have e : unitAverage (fun x : ZMod W => f x.val) 0 = momentD W weight := by
    have p : ∀ {x y}, x ≡ y [MOD W] → f x = f y :=
      fun h => congrArg (fun t : ℝ => t^2) (weight_period h)
    have g (i x) : f (2^i*x) = f x := by unfold f;rw [weight,weight,Moment.raw_mul]
    exact (Moment.shift_one W_odd f p g 0).trans (Moment.collapse W_pos W_odd f p g).symm
  rw [signal,entry]
  simp only [u,←sum_mul]
  rw [mul_div_right_comm,tip f,e]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem height : signal 0 ≤ 7.94 := by
  rw [squares]
  exact (mul_le_mul Moment.diagonal upper_cap (cap_nn _) (by norm_num)).trans (by norm_num)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem fee_sum (e : extra S) (z : 0 < k)
    (g : ∀ p ∈ S, cutoffPrime < p) (d : ∀ p ∈ S, ord p ∣ k) :
    (∑ p ∈ S, fee p) ≤ (k:ℝ)/44040150 := by
  have h := count_large e (mpos z) (by decide : 0 < cutoffPrime)
    (fun p u => (mersenne _).mp (d p u)) g
  have b := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (mpos z))
    (Nat.cast_le.mpr (Nat.sub_le (2^k) 1))
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at b
  rw [show (cutoffPrime:ℝ) = 2^21 by norm_num [cutoffPrime],Real.log_pow] at h
  have t : (#S:ℝ)*21 ≤ k := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2))
    rw [mul_assoc]
    push_cast at h
    exact h.trans b
  calc
    _ ≤ ∑ _ ∈ S, (1/2097150:ℝ) := by
      apply sum_le_sum
      intro p u
      have y : (2097152:ℝ) < p := by exact_mod_cast (show 2097152 < p from g _ u)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];linarith only [t]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem large_short (e : extra S) (z : k ∈ box window)
    (g : ∀ p ∈ S, cutoffPrime < p) (d : ∀ p ∈ S, ord p ∣ k) :
    charge S ≤ correction k := by
  have p := mem_Icc.mp z
  have x : (k:ℝ) ≤ 65536 := by exact_mod_cast (show k ≤ 65536 from p.2)
  have t := (prod_one_add_le_exp S fee (fun p h => fee_nn (e p h).2.1)).trans
    (Real.exp_le_exp.mpr (fee_sum e p.1 g d))
  refine t.trans ((Real.exp_bound_div_one_sub_of_interval (by positivity)
    (by linarith only [x])).trans ?_)
  rw [correction,div_le_iff₀ (by linarith only [x])]
  nlinarith only [x,Nat.cast_nonneg (α:=ℝ) k,
    mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) k)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem short_le (e : extra S) (z : k ∈ box window) :
    marked S k ≤ short S k * correction k := by
  let D := S.filter (fun p => ord p ∣ k)
  have t : (S.filter (· ≤ cutoffPrime)).filter (fun p => ord p ∣ k) =
      D.filter (· ≤ cutoffPrime) := by ext; simp [D,and_assoc,and_comm]
  rw [short,marked,marked,t]
  have u : charge D = charge (D.filter (· ≤ cutoffPrime)) *
      charge (D.filter (fun p => ¬p ≤ cutoffPrime)) :=
    (prod_filter_mul_prod_filter_not D (· ≤ cutoffPrime) _).symm
  have f : extra D := e.sub (filter_subset _ _)
  refine u.le.trans (mul_le_mul_of_nonneg_left ?_ (charge_pos (f.sub (filter_subset _ _))).le)
  exact large_short (f.sub (filter_subset _ _)) z (fun p h => not_le.mp (mem_filter.mp h).2)
    (fun p h => (mem_filter.mp (mem_filter.mp h).1).2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def sampleSet := addons (cutoffPrime:ℝ)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def sampleProduct (k) := marked sampleSet k
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def sampleTotal := taper window (fun k => signal k*(sampleProduct k * correction k))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def SampleTest := sampleTotal ≤ 1.00839

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem sample_ge (e : extra S) (k) : short S k ≤ sampleProduct k := by
  have z : S.filter (· ≤ cutoffPrime) ⊆ sampleSet := by
    intro p h
    obtain ⟨u,v⟩ := mem_filter.mp h
    exact addons_mem.mpr ⟨(e p u).1,(e p u).2.1,(e p u).2.2,Nat.cast_le.mpr v⟩
  apply charged ((Tower.valid _).sub (filter_subset _ _))
  exact filter_subset_filter _ z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem sample_works (x : SampleTest) : Ceiling := by
  intro S e
  have h := compression e count_pos
  have g := budget height e (pref_growth e)
  have u : taper window (fun k => entry W none 0 k * marked S k) ≤ sampleTotal := by
    apply taper_mono
    intro k z
    refine mul_le_mul_of_nonneg_left ((short_le e z).trans ?_) (entry_nn _ _ _)
    exact mul_le_mul_of_nonneg_right (sample_ge e k) (by unfold correction;positivity)
  exact h.trans ((add_le_add g (u.trans x)).trans (by norm_num))

open Model
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem finish (hg : PrimitiveGRH) (h : SampleTest)
    (test : ∀ u ∈ models, Subtable.small u.pos = true → Rough.RangeTest u) : Existence :=
  Moment.finish hg (sample_works h) test

end
end R124.Paper.Wave
end

-- R124Port.WheelProof
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

open Capsule

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem branch (k h : ℕ) : tile k ∣ Capsule.expand h (k / 2^h) := by
  induction h with
  | zero => simp [Capsule.expand]
  | succ h ih =>
    rw [Capsule.expand,pow_succ,← Nat.div_div_eq_div_mul]
    rcases (show k / 2^h = 2*(k / 2^h / 2) ∨ k / 2^h = 2*(k / 2^h / 2)+1 by omega) with a|a
    · rw [a] at ih
      exact dvd_mul_of_dvd_left ih _
    rw [a] at ih
    exact dvd_mul_of_dvd_right ih _

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem sweep_covers (h : i < 256) : Capsule.expand 12 i ∣ tiles.prod := by
  have a := List.all_eq_true.mp (show (List.range 4).all _ = true from
    sweep_all (i:=i/4) (by omega)) (i % 4) (List.mem_range.mpr (by omega))
  change tileOK (i/4*4+i % 4) = true at a
  rw [show i/4*4+i % 4 = i by omega,tileOK,beq_iff_eq] at a
  have z : tiles.length = 256 := by decide +kernel
  rw [a,List.getD_eq_getElem _ _ (by omega)]
  exact List.dvd_prod (List.getElem_mem _)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem stock_covers (h : p.Prime) (u : 2 < p) (v : p ≤ 2097152)
    (a : ¬p ∣ 46410) : p ∣ stock := by
  by_cases hs : p ∣ seed
  · exact dvd_mul_of_dvd_left hs _
  have cop : p.Coprime wheel :=
    h.coprime_iff_not_dvd.mpr (fun t => (h.dvd_mul.mp t).elim a hs)
  have odd := h.mod_two_eq_one_iff_ne_two.mpr u.ne'
  have b : tile (p/2) = p := by
    rw [tile,show 2*(p/2)+1=p by omega,ite_eq_left (beq_iff_eq.mpr cop.gcd_eq_one)]
  have g := branch (p/2) 12
  rw [b] at g
  exact dvd_mul_of_dvd_right (g.trans (sweep_covers (by norm_num; omega))) _

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem primality (e : recognized p = true) : p.Prime ∧ 2 < p ∧ p ≤ 2097152 := by
  simp only [recognized,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨u,v⟩,g⟩ := e
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨u.le,?_⟩,u,v⟩
  intro r a b dv
  have sz := Nat.sqrt_lt.mpr (show p < 1451*1451 by omega)
  have check (j : ℕ) (y : j ≤ 1450) := List.all_eq_true.mp sieve_ok j
    (List.mem_range.mpr (show j < 1451 by omega))
  split at g
  next le =>
    have x := ((Bool.and_eq_true _ _).mp (check p le)).1
    simp only [g,Bool.not_true,Bool.false_or,trial,Bool.and_eq_true,List.all_eq_true] at x
    have q := x.2 (r-2) (List.mem_range.mpr (by
      have := Nat.sqrt_lt.mpr (show p < 39*39 by omega)
      omega))
    have lt := Nat.sqrt_lt_self (by omega : 1 < p)
    rw [Nat.sub_add_cancel a,Nat.mod_eq_zero_of_dvd dv] at q
    simp at q
    omega
  next =>
    have x := ((Bool.and_eq_true _ _).mp (check r (by omega))).2
    have hr := Nat.Coprime.of_dvd_left dv (Nat.coprime_iff_gcd_eq_one.mpr (beq_iff_eq.mp g))
    simp [hr.gcd_eq_one,not_lt.mpr a] at x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem list_covers {l : List ℕ} (h : p.Prime)
    (e : ∀ r ∈ l, recognized r = true) (d : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil => simp [h.ne_one] at d
  | cons x l ih =>
    rw [List.prod_cons] at d
    rcases h.dvd_mul.mp d with g|g
    · exact List.mem_cons.mpr (.inl (((Nat.dvd_prime (primality (e x (by simp))).1).mp g).resolve_left h.ne_one))
    exact List.mem_cons.mpr (.inr (ih (fun r z => e r (by simp [z])) g))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem charge_of_list {l : List ℕ} (e : ∀ r ∈ l, recognized r = true)
    (g : ∀ r ∈ S, r ∈ l) :
    0 < bottom l ∧ charge S * bottom l ≤ (top l:ℝ) := by
  induction l generalizing S with
  | nil =>
    have h : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun r z => by simpa using g r z)
    simp [h,charge,bottom,top]
  | cons x l ih =>
    have hx := (primality (e x (by simp))).2.1
    have z : 0 < x-2 := by omega
    obtain ⟨u,v⟩ := ih (S:=S.erase x) (fun r h => e r (by simp [h]))
      (fun r h => (List.mem_cons.mp (g r (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1)
    have a : charge S ≤ (1+fee x)*charge (S.erase x) := by
      by_cases h : x ∈ S
      · exact (mul_prod_erase S (fun p => 1+fee p) h).symm.le
      rw [erase_eq_of_notMem h]
      exact le_mul_of_one_le_left (prod_nonneg (fun p b => add_nonneg zero_le_one
        (fee_nn (primality (e p (g p b))).2.1))) (le_add_of_nonneg_right (fee_nn hx))
    have b : (1+fee x)*((x-2:ℕ):ℝ) = ((x-1:ℕ):ℝ) := by
      have y : (2:ℝ) < x := by exact_mod_cast hx
      rw [fee,Nat.cast_sub hx.le,Nat.cast_sub (by omega : 1 ≤ x),Nat.cast_one,Nat.cast_ofNat]
      have w : (x:ℝ)-2 ≠ 0 := by linarith
      field_simp
      ring
    rw [show bottom (x::l)=(x-2)*bottom l by simp [bottom],
        show top (x::l)=(x-1)*top l by simp [top],Nat.cast_mul,Nat.cast_mul]
    refine ⟨Nat.mul_pos z u,(mul_le_mul_of_nonneg_right a (by positivity)).trans ?_⟩
    rw [mul_mul_mul_comm,b]
    exact mul_le_mul_of_nonneg_left v (by positivity)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def free (k v : ℕ) := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2 < p ∧
    p ≤ 2097152 ∧ ¬ p ∣ 46410 ∧ ord p ∣ k) → (volume k : ℝ)*charge S ≤ v

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem cover_sound {l : List ℕ} (b : cover k n l = true) : free k n := by
  intro S e
  rw [cover] at b
  split at b
  next =>
    simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at b
    obtain ⟨⟨x,y⟩,z⟩ := b
    have c : ∀ p ∈ S, p ∈ l := by
      intro p a
      obtain ⟨h,u,v,d,g⟩ := e p a
      exact list_covers h x ((Nat.dvd_gcd (stock_covers h u v d) ((mersenne _).mp g)).trans
        (Nat.dvd_of_mod_eq_zero y))
    obtain ⟨u,w⟩ := charge_of_list x c
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr u)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)).trans (by exact_mod_cast z)
  next v =>
    rw [volume,Nat.sub_eq_zero_of_le (le_of_not_ge v),zero_mul,Nat.cast_zero,zero_mul]
    positivity

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def Certified (k n : ℕ) (vs : List ℕ) :=
  vs.length = n ∧ ∀ j < n, free (k+24*j) (vs.getD j 0)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem of_good {vs : List ℕ} {ls : List (List ℕ)} (a : goodList k vs ls = true) :
    ∀ j < vs.length, free (k+24*j) (vs.getD j 0) := by
  induction vs generalizing ls k with
  | nil => simp
  | cons v vs ih =>
    cases ls with
    | nil => simp [goodList] at a
    | cons l ls =>
      rw [goodList,Bool.and_eq_true] at a
      intro j z
      cases j with
      | zero => simpa using cover_sound a.1
      | succ j =>
        rw [List.getD_cons_succ,show k+24*(j+1) = k+24+24*j by omega]
        exact ih a.2 j (by simpa using z)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem of_checks {vs : List ℕ} {ls : List (List ℕ)} (a : checks k vs ls n = true) :
    Certified k n vs := by
  rw [checks,Bool.and_eq_true,beq_iff_eq] at a
  exact ⟨a.1,by rw [← a.1];exact of_good a.2⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem Certified.append {vs ws : List ℕ} (a : Certified k n vs) (b : Certified (k+24*n) m ws) :
    Certified k (n+m) (vs++ws) := by
  have x := a.1
  have y := b.1
  refine ⟨by simp [x,y],?_⟩
  intro j h
  rw [List.getD_eq_getElem _ _ (by simp [x,y,h])]
  by_cases u : j < n
  · have t := a.2 j u
    rw [List.getD_eq_getElem _ _ (by omega)] at t
    rw [List.getElem_append_left (by omega)]
    exact t
  have t := b.2 (j-vs.length) (by omega)
  rw [List.getD_eq_getElem _ _ (by omega),show k+24*n+24*(j-vs.length)=k+24*j by omega] at t
  rw [List.getElem_append_right (by omega)]
  exact t

end
end R124.Paper.Wave
end

-- R124Port.WheelJoin
section
namespace R124.Paper.Wave
open Finset Local
noncomputable section

open Capsule

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert1 : Certified 1 2816 lane1 :=
  ((of_checks cost1x0).append
     ((of_checks cost1x1).append
     ((of_checks cost1x2).append
     ((of_checks cost1x3).append
     ((of_checks cost1x4).append
     ((of_checks cost1x5).append
     ((of_checks cost1x6).append
     ((of_checks cost1x7).append
     ((of_checks cost1x8).append
     ((of_checks cost1x9).append
     (of_checks cost1x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert2 : Certified 2 2816 lane2 :=
  ((of_checks cost2x0).append
     ((of_checks cost2x1).append
     ((of_checks cost2x2).append
     ((of_checks cost2x3).append
     ((of_checks cost2x4).append
     ((of_checks cost2x5).append
     ((of_checks cost2x6).append
     ((of_checks cost2x7).append
     ((of_checks cost2x8).append
     ((of_checks cost2x9).append
     (of_checks cost2x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert3 : Certified 3 2816 lane3 :=
  ((of_checks cost3x0).append
     ((of_checks cost3x1).append
     ((of_checks cost3x2).append
     ((of_checks cost3x3).append
     ((of_checks cost3x4).append
     ((of_checks cost3x5).append
     ((of_checks cost3x6).append
     ((of_checks cost3x7).append
     ((of_checks cost3x8).append
     ((of_checks cost3x9).append
     (of_checks cost3x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert4 : Certified 4 2816 lane4 :=
  ((of_checks cost4x0).append
     ((of_checks cost4x1).append
     ((of_checks cost4x2).append
     ((of_checks cost4x3).append
     ((of_checks cost4x4).append
     ((of_checks cost4x5).append
     ((of_checks cost4x6).append
     ((of_checks cost4x7).append
     ((of_checks cost4x8).append
     ((of_checks cost4x9).append
     (of_checks cost4x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert5 : Certified 5 2816 lane5 :=
  ((of_checks cost5x0).append
     ((of_checks cost5x1).append
     ((of_checks cost5x2).append
     ((of_checks cost5x3).append
     ((of_checks cost5x4).append
     ((of_checks cost5x5).append
     ((of_checks cost5x6).append
     ((of_checks cost5x7).append
     ((of_checks cost5x8).append
     ((of_checks cost5x9).append
     (of_checks cost5x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert6 : Certified 6 2816 lane6 :=
  ((of_checks cost6x0).append
     ((of_checks cost6x1).append
     ((of_checks cost6x2).append
     ((of_checks cost6x3).append
     ((of_checks cost6x4).append
     ((of_checks cost6x5).append
     ((of_checks cost6x6).append
     ((of_checks cost6x7).append
     ((of_checks cost6x8).append
     ((of_checks cost6x9).append
     (of_checks cost6x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert7 : Certified 7 2816 lane7 :=
  ((of_checks cost7x0).append
     ((of_checks cost7x1).append
     ((of_checks cost7x2).append
     ((of_checks cost7x3).append
     ((of_checks cost7x4).append
     ((of_checks cost7x5).append
     ((of_checks cost7x6).append
     ((of_checks cost7x7).append
     ((of_checks cost7x8).append
     ((of_checks cost7x9).append
     (of_checks cost7x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert8 : Certified 8 2816 lane8 :=
  ((of_checks cost8x0).append
     ((of_checks cost8x1).append
     ((of_checks cost8x2).append
     ((of_checks cost8x3).append
     ((of_checks cost8x4).append
     ((of_checks cost8x5).append
     ((of_checks cost8x6).append
     ((of_checks cost8x7).append
     ((of_checks cost8x8).append
     ((of_checks cost8x9).append
     (of_checks cost8x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert9 : Certified 9 2816 lane9 :=
  ((of_checks cost9x0).append
     ((of_checks cost9x1).append
     ((of_checks cost9x2).append
     ((of_checks cost9x3).append
     ((of_checks cost9x4).append
     ((of_checks cost9x5).append
     ((of_checks cost9x6).append
     ((of_checks cost9x7).append
     ((of_checks cost9x8).append
     ((of_checks cost9x9).append
     (of_checks cost9x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert10 : Certified 10 2816 lane10 :=
  ((of_checks cost10x0).append
     ((of_checks cost10x1).append
     ((of_checks cost10x2).append
     ((of_checks cost10x3).append
     ((of_checks cost10x4).append
     ((of_checks cost10x5).append
     ((of_checks cost10x6).append
     ((of_checks cost10x7).append
     ((of_checks cost10x8).append
     ((of_checks cost10x9).append
     (of_checks cost10x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert11 : Certified 11 2816 lane11 :=
  ((of_checks cost11x0).append
     ((of_checks cost11x1).append
     ((of_checks cost11x2).append
     ((of_checks cost11x3).append
     ((of_checks cost11x4).append
     ((of_checks cost11x5).append
     ((of_checks cost11x6).append
     ((of_checks cost11x7).append
     ((of_checks cost11x8).append
     ((of_checks cost11x9).append
     (of_checks cost11x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert12 : Certified 12 2816 lane12 :=
  ((of_checks cost12x0).append
     ((of_checks cost12x1).append
     ((of_checks cost12x2).append
     ((of_checks cost12x3).append
     ((of_checks cost12x4).append
     ((of_checks cost12x5).append
     ((of_checks cost12x6).append
     ((of_checks cost12x7).append
     ((of_checks cost12x8).append
     ((of_checks cost12x9).append
     (of_checks cost12x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert13 : Certified 13 2816 lane13 :=
  ((of_checks cost13x0).append
     ((of_checks cost13x1).append
     ((of_checks cost13x2).append
     ((of_checks cost13x3).append
     ((of_checks cost13x4).append
     ((of_checks cost13x5).append
     ((of_checks cost13x6).append
     ((of_checks cost13x7).append
     ((of_checks cost13x8).append
     ((of_checks cost13x9).append
     (of_checks cost13x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert14 : Certified 14 2816 lane14 :=
  ((of_checks cost14x0).append
     ((of_checks cost14x1).append
     ((of_checks cost14x2).append
     ((of_checks cost14x3).append
     ((of_checks cost14x4).append
     ((of_checks cost14x5).append
     ((of_checks cost14x6).append
     ((of_checks cost14x7).append
     ((of_checks cost14x8).append
     ((of_checks cost14x9).append
     (of_checks cost14x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert15 : Certified 15 2816 lane15 :=
  ((of_checks cost15x0).append
     ((of_checks cost15x1).append
     ((of_checks cost15x2).append
     ((of_checks cost15x3).append
     ((of_checks cost15x4).append
     ((of_checks cost15x5).append
     ((of_checks cost15x6).append
     ((of_checks cost15x7).append
     ((of_checks cost15x8).append
     ((of_checks cost15x9).append
     (of_checks cost15x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert16 : Certified 16 2816 lane16 :=
  ((of_checks cost16x0).append
     ((of_checks cost16x1).append
     ((of_checks cost16x2).append
     ((of_checks cost16x3).append
     ((of_checks cost16x4).append
     ((of_checks cost16x5).append
     ((of_checks cost16x6).append
     ((of_checks cost16x7).append
     ((of_checks cost16x8).append
     ((of_checks cost16x9).append
     (of_checks cost16x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert17 : Certified 17 2816 lane17 :=
  ((of_checks cost17x0).append
     ((of_checks cost17x1).append
     ((of_checks cost17x2).append
     ((of_checks cost17x3).append
     ((of_checks cost17x4).append
     ((of_checks cost17x5).append
     ((of_checks cost17x6).append
     ((of_checks cost17x7).append
     ((of_checks cost17x8).append
     ((of_checks cost17x9).append
     (of_checks cost17x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert18 : Certified 18 2816 lane18 :=
  ((of_checks cost18x0).append
     ((of_checks cost18x1).append
     ((of_checks cost18x2).append
     ((of_checks cost18x3).append
     ((of_checks cost18x4).append
     ((of_checks cost18x5).append
     ((of_checks cost18x6).append
     ((of_checks cost18x7).append
     ((of_checks cost18x8).append
     ((of_checks cost18x9).append
     (of_checks cost18x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert19 : Certified 19 2816 lane19 :=
  ((of_checks cost19x0).append
     ((of_checks cost19x1).append
     ((of_checks cost19x2).append
     ((of_checks cost19x3).append
     ((of_checks cost19x4).append
     ((of_checks cost19x5).append
     ((of_checks cost19x6).append
     ((of_checks cost19x7).append
     ((of_checks cost19x8).append
     ((of_checks cost19x9).append
     (of_checks cost19x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert20 : Certified 20 2816 lane20 :=
  ((of_checks cost20x0).append
     ((of_checks cost20x1).append
     ((of_checks cost20x2).append
     ((of_checks cost20x3).append
     ((of_checks cost20x4).append
     ((of_checks cost20x5).append
     ((of_checks cost20x6).append
     ((of_checks cost20x7).append
     ((of_checks cost20x8).append
     ((of_checks cost20x9).append
     (of_checks cost20x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert21 : Certified 21 2816 lane21 :=
  ((of_checks cost21x0).append
     ((of_checks cost21x1).append
     ((of_checks cost21x2).append
     ((of_checks cost21x3).append
     ((of_checks cost21x4).append
     ((of_checks cost21x5).append
     ((of_checks cost21x6).append
     ((of_checks cost21x7).append
     ((of_checks cost21x8).append
     ((of_checks cost21x9).append
     (of_checks cost21x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert22 : Certified 22 2816 lane22 :=
  ((of_checks cost22x0).append
     ((of_checks cost22x1).append
     ((of_checks cost22x2).append
     ((of_checks cost22x3).append
     ((of_checks cost22x4).append
     ((of_checks cost22x5).append
     ((of_checks cost22x6).append
     ((of_checks cost22x7).append
     ((of_checks cost22x8).append
     ((of_checks cost22x9).append
     (of_checks cost22x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert23 : Certified 23 2816 lane23 :=
  ((of_checks cost23x0).append
     ((of_checks cost23x1).append
     ((of_checks cost23x2).append
     ((of_checks cost23x3).append
     ((of_checks cost23x4).append
     ((of_checks cost23x5).append
     ((of_checks cost23x6).append
     ((of_checks cost23x7).append
     ((of_checks cost23x8).append
     ((of_checks cost23x9).append
     (of_checks cost23x10)))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem cert24 : Certified 24 2816 lane24 :=
  ((of_checks cost24x0).append
     ((of_checks cost24x1).append
     ((of_checks cost24x2).append
     ((of_checks cost24x3).append
     ((of_checks cost24x4).append
     ((of_checks cost24x5).append
     ((of_checks cost24x6).append
     ((of_checks cost24x7).append
     ((of_checks cost24x8).append
     ((of_checks cost24x9).append
     (of_checks cost24x10)))))))))))

end
end R124.Paper.Wave
end
