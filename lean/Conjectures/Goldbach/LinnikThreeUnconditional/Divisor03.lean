import Conjectures.Goldbach.LinnikThreeUnconditional.Divisor02
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves09

-- R124Port.BadSquares
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X Y D j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}

namespace Block
set_option maxHeartbeats 950000 in
def factor (P : Block) := (P.U:ℝ)/(P.K*P.Z)

set_option maxHeartbeats 950000 in
def budget (P : Block) (m n : ℕ) := tau (m*n) + tau (rem P.a m n)

set_option maxHeartbeats 950000 in
theorem fnn (P : Block) : 0 ≤ P.factor := by unfold factor;positivity

set_option maxHeartbeats 950000 in
theorem large_piece (e : k ∈ P.ks) (pp : p ∈ P.primes) (m : ℕ) (b : Bool) :
    (∑ n ∈ P.event m k p b, 5*tau (rem P.a m n)^2)^2 ≤
    75*P.factor * ∑ n ∈ P.event m k p b, tau (rem P.a m n)^4 := by
  have q := sum_mul_sq_le_sq_mul_sq (P.event m k p b) (fun _ => (1:ℝ))
    (fun n => 5*tau (rem P.a m n)^2)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one,mul_pow,←pow_mul,←mul_sum] at q
  rw [← mul_sum,mul_pow]
  refine q.trans ?_
  have t := event_card e pp m b
  exact (mul_le_mul_of_nonneg_right t (by unfold tau;positivity)).trans_eq (by rw [factor];ring)

set_option maxHeartbeats 950000 in
theorem small_piece (e : k ∈ P.ks) (pp : p ∈ P.primes) (m : ℕ) :
    ((#(P.active m k):ℝ)*(8/p))^2 ≤
    192*P.factor*(1/p)*(#(P.active m k):ℝ) := by
  have h := active_card e m
  have l := (mem_filter.mp pp).2.2
  have x : 0 < p := P.zp'.trans_le l
  have k' := P.kp
  have z := P.zp'
  calc
    _ = 64*((#(P.active m k):ℝ)/p)*(1/p)*#(P.active m k) := by ring
    _ ≤ 64*(3*P.U/P.K/P.Z)*(1/p)*#(P.active m k) := by gcongr
    _ = _ := by rw [factor];ring

set_option maxHeartbeats 950000 in
theorem square_term (w : ¬ (m:ℤ) ∣ P.a) (e : k ∈ P.ks) (pp : p ∈ P.primes) (b : Bool) :
    (P.total m k p b)^2 ≤
      150*P.factor*(∑ n ∈ P.event m k p b, tau (rem P.a m n)^4) +
      384*P.factor*(1/p)*(#(P.active m k):ℝ) := by
  have c := (total_le P m k p b).trans (sum_le_sum (fun n hn =>
    rowMass_bound (b:=b) w hn (mem_filter.mp pp).2.1))
  have t : {n ∈ P.active m k | n ∈ P.event m k p b} = P.event m k p b := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [sum_add_distrib,← sum_filter,t,sum_const,nsmul_eq_mul] at c
  apply (pow_le_pow_left₀ (P.total_nn _ _ _ _) c 2).trans
  have a := large_piece e pp m b
  have d := small_piece e pp m
  nlinarith only [a,d,sq_nonneg
    ((∑ n ∈ P.event m k p b, 5*tau (rem P.a m n)^2)-(#(P.active m k):ℝ)*(8/p))]

set_option maxHeartbeats 950000 in
theorem sum_active (mp : 0 < m) (w : ¬ (m:ℤ) ∣ P.a) (k : ℕ) (b : Bool) :
    (∑ p ∈ P.primes, ∑ n ∈ P.event m k p b, tau (rem P.a m n)^4) ≤
      ∑ n ∈ P.active m k, (P.budget m n)^5 := by
  have eq (p : ℕ) :
      ∑ n ∈ P.event m k p b, tau (rem P.a m n)^4 =
      ∑ n ∈ P.active m k, if n ∈ P.event m k p b then tau (rem P.a m n)^4 else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩,fun h => (mem_filter.mp h).2⟩
  simp only [eq]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,pow_succ' (P.budget m n) 4,budget]
  exact mul_le_mul (events mp w b hn)
    (pow_le_pow_left₀ (tau_nn (rem P.a m n)) (le_add_of_nonneg_left (tau_nn (m*n))) 4)
    (by positivity) (add_nonneg (tau_nn _) (tau_nn _))

set_option maxHeartbeats 950000 in
theorem square_sum (mp : 0 < m) (w : ¬ (m:ℤ) ∣ P.a) (e : k ∈ P.ks) (b : Bool) :
    ∑ p ∈ P.primes, (P.total m k p b)^2 ≤
      534 * P.factor * ht P.Y * ∑ n ∈ P.active m k, (P.budget m n)^5 := by
  have r := P.fnn
  have h := ht_ge P.Y
  refine (sum_le_sum (fun p pp => square_term w e pp b)).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum]
  have f : ∑ p ∈ P.primes, 1/(p:ℝ) ≤ ht P.Y :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by positivity)).trans
      (by simpa only [one_div,ht] using TypeOne.harmonic P.Y)
  have d : (#(P.active m k):ℝ) ≤ ∑ n ∈ P.active m k, (P.budget m n)^5 := by
    rw [← mul_one (#(P.active m k):ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun n _ => one_le_pow₀ ((tau_ge (rem_pos w n)).trans (le_add_of_nonneg_left (tau_nn _)))
  have u := sum_active mp w k b
  have t := Nat.cast_nonneg (α:=ℝ) #(P.active m k)
  calc
    _ ≤ (150*P.factor)* (1 * (∑ n ∈ P.active m k, (P.budget m n)^5)) +
        384*P.factor*ht P.Y*(∑ n ∈ P.active m k, (P.budget m n)^5) := by
          rw [one_mul]; gcongr
    _ ≤ (150*P.factor)* (ht P.Y * (∑ n ∈ P.active m k, (P.budget m n)^5)) +
        384*P.factor*ht P.Y*(∑ n ∈ P.active m k, (P.budget m n)^5) := by
          have := t.trans d
          gcongr
    _ = _ := by ring
end Block

end
end R124.Paper.Bad
end

-- R124Port.BadGlobal
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X Y D j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}

namespace Block
set_option maxHeartbeats 950000 in
theorem budget_nn (P : Block) (m n : ℕ) : 0 ≤ P.budget m n := add_nonneg (tau_nn _) (tau_nn _)

set_option maxHeartbeats 950000 in
theorem active_sum (P : Block) (m : ℕ) (w : ¬ (m:ℤ) ∣ P.a) :
    (∑ k ∈ P.ks, ∑ n ∈ P.active m k, (P.budget m n)^5) ≤
      ∑ n ∈ P.ns, (P.budget m n)^6 := by
  simp only [active,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,pow_succ' (P.budget m n) 5]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (P.budget_nn _ _) _)
  have sub : {k ∈ P.ks | k ∣ rem P.a m n} ⊆ (rem P.a m n).divisors :=
    fun k hk => Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2,(rem_pos w _).ne'⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (le_add_of_nonneg_left (tau_nn _))

set_option maxHeartbeats 950000 in
theorem global_budget (p : j*d ≤ P.M) :
    (∑ m ∈ P.places d j, ∑ n ∈ P.ns, (P.budget m n)^6) ≤
      192 * P.Y * ht P.Y^128 := by
  have b (m : ℕ) (h : m ∈ P.places d j) (n : ℕ) (u : n ∈ P.ns) :
      m*n ∈ box (8*P.U*P.M) := by
    obtain ⟨q,t⟩ := mem_Icc.mp (mem_filter.mp h).1
    refine mem_Icc.mpr ⟨Nat.mul_pos q (np u),?_⟩
    calc
      _ ≤ (4*P.M)*(2*P.U) := Nat.mul_le_mul (by omega) (P.n n u).2.1
      _ = _ := by ring
  simp only [budget,rem_eq]
  exact (by_product b (fun t => (tau t+tau (distance P.a t))^6)
    (fun _ => by positivity)).trans (mixed _ (by unfold Y; omega))

set_option maxHeartbeats 950000 in
theorem prime_sum (p : j*d ≤ P.M) (b : Bool) :
    (∑ m ∈ P.places d j, ∑ k ∈ P.ks, ∑ l ∈ P.primes, (P.total m k l b)^2) ≤
      102528 * P.factor * P.Y * ht P.Y^129 := by
  have r := P.fnn
  have q := ht_ge P.Y
  have t : 0 ≤ 534*P.factor*ht P.Y := by positivity
  refine le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_left (global_budget p) t) (le_of_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨m',w⟩ := mem_filter.mp hm
  have mp := (mem_Icc.mp m').1
  refine (sum_le_sum (fun k hk => square_sum mp w hk b)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (active_sum P m w) t
end Block

set_option maxHeartbeats 950000 in
def compatible (i h : UnitRow) :=
  i.1.Coprime h.1 ∧ (value i.2).Coprime (value h.2)

set_option maxHeartbeats 950000 in
def conflict (P : Block) (k : ℕ) :=
  {v ∈ P.rows k ×ˢ P.rows k | ¬ compatible v.1 v.2}

set_option maxHeartbeats 950000 in
def shared (P : Block) (k p : ℕ) (b : Bool) :=
  {i ∈ P.rows k | p ∣ mark b i} ×ˢ {i ∈ P.rows k | p ∣ mark b i}

set_option maxHeartbeats 950000 in
theorem label_bound (t : i ∈ P.rows k) (b : Bool) :
    0 < mark b i ∧ mark b i ≤ P.Y ∧ large P.Z (mark b i) := by
  obtain ⟨n,h⟩ := mem_product.mp (mem_filter.mp t).1
  cases b
  · obtain ⟨l,r,v,_⟩ := Block.values (P:=P) h
    exact ⟨(Nat.mul_pos P.rp P.sp).trans_le l,
      r.trans (Nat.le_add_left _ _),v⟩
  · obtain ⟨_,u,z⟩ := P.n _ n
    refine ⟨Block.np n,u.trans ?_,z⟩
    unfold Block.Y
    have t := Nat.le_mul_of_pos_right (8*P.U) P.mp
    omega

set_option maxHeartbeats 950000 in
theorem conflict_prime {i h : UnitRow} (t : (i,h) ∈ conflict P k) :
    ∃ b : Bool, ∃ p ∈ P.primes, (i,h) ∈ shared P k p b := by
  obtain ⟨m,f⟩ := mem_filter.mp t
  obtain ⟨u,v⟩ := mem_product.mp m
  by_contra z
  apply f
  have good (b : Bool) : (mark b i).Coprime (mark b h) := by
    refine Nat.coprime_of_dvd fun p hp a c => ?_
    obtain ⟨q,r,g⟩ := label_bound u b
    have s : p ∈ P.primes := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd q a).trans r⟩,hp,g _ hp a⟩
    exact z ⟨b,p,s,mem_product.mpr ⟨mem_filter.mpr ⟨u,a⟩,mem_filter.mpr ⟨v,c⟩⟩⟩
  exact ⟨good true,good false⟩

set_option maxHeartbeats 950000 in
def fee (P : Block) (m k : ℕ) (v : UnitRow × UnitRow) : ℝ :=
  weight P.a m k v.1 * weight P.a m k v.2

set_option maxHeartbeats 950000 in
theorem fee_nn (P : Block) (m k : ℕ) (v : UnitRow × UnitRow) :
    0 ≤ fee P m k v := mul_nonneg (norm_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 950000 in
theorem shared_fee (P : Block) (m k p : ℕ) (b : Bool) :
    (∑ v ∈ shared P k p b, fee P m k v) = (P.total m k p b)^2 := by
  unfold fee
  rw [shared,sum_product,sq,Block.total,sum_mul_sum]

set_option maxHeartbeats 950000 in
theorem cover_sum {α β : Type} {I : Finset α} {J : Finset β}
    {T : β → Finset α} {f : α → ℝ} (h : ∀ i ∈ I, ∃ b ∈ J, i ∈ T b) (p : ∀ i, 0 ≤ f i) :
    ∑ i ∈ I, f i ≤ ∑ b ∈ J, ∑ i ∈ T b, f i := by
  rcases J.eq_empty_or_nonempty with e|⟨z,hz⟩
  · subst J
    have u : I = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by simpa using h i hi)
    simp [u]
  have s (i : α) : ∃ b, i ∈ I → b ∈ J ∧ i ∈ T b := by
    by_cases m : i ∈ I
    · obtain ⟨b,t,r⟩ := h i m
      exact ⟨b,fun _ => ⟨t,r⟩⟩
    exact ⟨z,fun e => (m e).elim⟩
  choose g q using s
  rw [← sum_fiberwise_of_maps_to (fun i hi => (q i hi).1) f]
  refine sum_le_sum fun b _ => sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => p i)
  intro i hi
  obtain ⟨m,e⟩ := mem_filter.mp hi
  rw [← e];exact (q i m).2

set_option maxHeartbeats 950000 in
theorem fee_bound (P : Block) (m k : ℕ) :
    ∑ i ∈ conflict P k, fee P m k i ≤
      (∑ p ∈ P.primes, (P.total m k p true)^2) + (∑ p ∈ P.primes, (P.total m k p false)^2) := by
  have h (i : UnitRow × UnitRow) (hi : i ∈ conflict P k) :
      ∃ z ∈ (univ : Finset Bool) ×ˢ P.primes, i ∈ shared P k z.2 z.1 := by
    obtain ⟨b,p,t,u⟩ := conflict_prime hi
    exact ⟨(b,p),mem_product.mpr ⟨mem_univ _,t⟩,u⟩
  refine le_trans (cover_sum (T:=fun z : Bool × ℕ => shared P k z.2 z.1) h (fee_nn P m k)) ?_
  rw [sum_product,Fintype.sum_bool]
  exact le_of_eq (congrArg₂ (· + ·) (sum_congr rfl fun p _ => shared_fee P m k p true)
    (sum_congr rfl fun p _ => shared_fee P m k p false))

set_option maxHeartbeats 950000 in
theorem exceptional (p : j*d ≤ P.M) :
    (∑ m ∈ P.places d j, ∑ k ∈ P.ks, ∑ i ∈ conflict P k, fee P m k i) ≤
      205056 * P.factor * P.Y * ht P.Y^129 := by
  refine (sum_le_sum fun m _ => sum_le_sum fun k _ => fee_bound P m k).trans ?_
  simp only [sum_add_distrib]
  exact (add_le_add (Block.prime_sum p true) (Block.prime_sum p false)).trans_eq (by ring)

end
end R124.Paper.Bad
end

-- R124Port.BadRestore
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X Y j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

namespace Block
set_option maxHeartbeats 950000 in
def D (P : Block) : ℝ := Det.ceiling P.Y
set_option maxHeartbeats 950000 in
theorem yp (P : Block) : 1 ≤ P.Y := by
  have t : 0 < 4*P.R*P.S := by have := P.rp; have := P.sp;positivity
  unfold Y;omega

set_option maxHeartbeats 950000 in
theorem tau_cap (p : 0 < n) (h : n ≤ P.Y) : tau n ≤ P.D := by
  exact Nat.cast_le.mpr (le_sup (f:=fun i : ℕ => #i.divisors) (mem_Icc.mpr ⟨p,h⟩))

set_option maxHeartbeats 950000 in
theorem Done (P : Block) : 1 ≤ P.D :=
  (tau_ge (show 0 < (1:ℕ) by decide)).trans (tau_cap (by decide) P.yp)

set_option maxHeartbeats 950000 in
theorem rem_cap (t : n ∈ P.ns) (h : m ≤ 4*P.M) :
    rem P.a m n ≤ P.Y := by
  refine (rem_le _ _ _).trans ?_
  have b := Nat.mul_le_mul h (P.n n t).2.1
  unfold Y
  exact (Nat.add_le_add_right (b.trans_eq (show 4*P.M*(2*P.U)=8*P.U*P.M by ring)) _).trans
    (Nat.le_add_right _ _)
set_option maxHeartbeats 950000 in
def portion (P : Block) (m k n : ℕ) :=
  ∑ z ∈ P.slots, weight P.a m k (n,z)

set_option maxHeartbeats 950000 in
theorem portion_nn (P : Block) (m k n : ℕ) : 0 ≤ P.portion m k n :=
  sum_nonneg fun _ _ => norm_nonneg _

set_option maxHeartbeats 950000 in
theorem portion_loose (P : Block) (m k n : ℕ) :
    P.portion m k n ≤ 8*(P.R:ℝ)*P.S := by
  refine (sum_le_card_nsmul _ _ 2 (fun z hz => ?_)).trans ?_
  · refine (pointwise _ _ _ _ _).trans ?_
    have v : (1:ℝ) ≤ value z := by
      exact_mod_cast (Nat.mul_pos P.rp P.sp).trans_le (values hz).1
    have x := one_div_le_one_div_of_le zero_lt_one v
    split <;> linarith
  · rw [nsmul_eq_mul]
    have t : (#P.slots:ℝ) ≤ 4*P.R*P.S := by exact_mod_cast P.slotCount
    linarith

set_option maxHeartbeats 950000 in
theorem portion_tight (u : n ∈ P.ns) (e : m ≤ 4*P.M) (p : 0 < rem P.a m n) (k : ℕ) :
    P.portion m k n ≤ 5*P.D^2 := by
  let X := rem P.a m n
  have cap := tau_cap p (rem_cap u e)
  have h : {z ∈ P.slots | k * value z ∣ X} ⊆ X.divisors ×ˢ X.divisors := by
    intro z hz
    have d := dvd_trans (dvd_mul_left (value z) k) (mem_filter.mp hz).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) d,p.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) d,p.ne'⟩⟩
  have c : (#{z ∈ P.slots | k * value z ∣ X}:ℝ) ≤ P.D^2 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card h)) ?_
    rw [card_product,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (tau_nn _) cap 2
  have b : ∑ z ∈ P.slots, 1/(value z:ℝ) ≤ 4 := by
    have r := P.rp
    have s := P.sp
    refine (sum_le_card_nsmul _ _ (1/((P.R:ℝ)*P.S))
      (fun z hz => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (values hz).1))).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (by exact_mod_cast P.slotCount : (#P.slots:ℝ) ≤ 4*P.R*P.S) (by positivity)).trans_eq ?_
    field_simp
  refine (sum_le_sum fun z _ => pointwise P.a m n k (value z)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (add_le_add c b).trans (by nlinarith [P.Done])

set_option maxHeartbeats 950000 in
def nonzero (P : Block) (m k : ℕ) :=
  ∑ n ∈ P.active m k with 0 < rem P.a m n, P.portion m k n
set_option maxHeartbeats 950000 in
def vanish (P : Block) (m k : ℕ) :=
  ∑ n ∈ P.ns with rem P.a m n = 0, P.portion m k n

set_option maxHeartbeats 950000 in
theorem vanish_cap (P : Block) (mp : 0 < m) (k : ℕ) :
    P.vanish m k ≤ 8*(P.R:ℝ)*P.S := by
  let J := {n ∈ P.ns | rem P.a m n = 0}
  have one : #J ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have e := (mem_filter.mp hu).2
    have f := (mem_filter.mp hv).2
    rw [rem,Int.natAbs_eq_zero,sub_eq_zero] at e f
    exact_mod_cast mul_right_cancel₀ (by positivity : (m:ℤ) ≠ 0) (e.trans f.symm)
  refine (sum_le_card_nsmul _ _ _ (fun n _ => P.portion_loose m k n)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast one)

set_option maxHeartbeats 950000 in
theorem nonzero_cap (P : Block) (e : m ≤ 4*P.M) (k : ℕ) :
    P.nonzero m k ≤ 10*(P.U:ℝ)*P.D^2 := by
  have c := all_card (I:=P.ns) (X:=2*P.U) (fun _ u => mem_Icc.mp (n_box u))
  unfold nonzero
  refine (sum_le_card_nsmul _ _ (5*P.D^2)
    (fun n hn => portion_tight (mem_filter.mp (mem_filter.mp hn).1).1 e (mem_filter.mp hn).2 k)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans c)) (by positivity)).trans_eq ?_
  push_cast
  ring
end Block

end
end R124.Paper.Bad
end

-- R124Port.BadReentry
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

namespace Block

set_option maxHeartbeats 950000 in
theorem nonzero_sum (P : Block) (e : m ≤ 4*P.M) :
    ∑ k ∈ P.ks, P.nonzero m k ≤ 10*(P.U:ℝ)*P.D^3 := by
  have c := all_card (I:=P.ns) (X:=2*P.U) (fun _ u => mem_Icc.mp (n_box u))
  have t (k : ℕ) :
      P.nonzero m k ≤ ∑ n ∈ P.ns, if k ∈ (rem P.a m n).divisors then 5*P.D^2 else 0 := by
    rw [← sum_filter,nonzero]
    have eq : {n ∈ P.active m k | 0 < rem P.a m n} =
        {n ∈ P.ns | k ∈ (rem P.a m n).divisors} := by
      ext n
      simp only [active,mem_filter,Nat.mem_divisors,Nat.pos_iff_ne_zero,and_assoc]
    rw [eq]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨u,v⟩ := mem_filter.mp hn
    exact portion_tight u e (Nat.pos_of_ne_zero (Nat.mem_divisors.mp v).2) k
  refine (sum_le_sum (fun k _ => t k)).trans ?_
  rw [sum_comm]
  have h := P.Done
  refine (sum_le_card_nsmul _ _ (P.D*(5*P.D^2)) ?_).trans ?_
  · intro n hn
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have v : tau (rem P.a m n) ≤ P.D := by
      rcases (Nat.zero_le (rem P.a m n)).eq_or_lt with z|q
      · rw [← z];simp [tau]; linarith
      · exact tau_cap q (rem_cap hn e)
    have y : {k ∈ P.ks | k ∈ (rem P.a m n).divisors} ⊆ (rem P.a m n).divisors :=
      fun k hm => (mem_filter.mp hm).2
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card y)).trans v) (by positivity)
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (by positivity)).trans_eq
      (by push_cast;ring)

set_option maxHeartbeats 950000 in
def regular (P : Block) (m k : ℕ) :=
  {i ∈ P.rows k | 0 < rem P.a m i.1}
set_option maxHeartbeats 950000 in
def singular (P : Block) (m k : ℕ) :=
  {i ∈ P.rows k | rem P.a m i.1 = 0}

set_option maxHeartbeats 950000 in
theorem row_sum_le {C : Finset UnitRow} {I : Finset ℕ}
    (sub : C ⊆ I ×ˢ P.slots) (k m : ℕ) :
    ∑ i ∈ C, weight P.a m k i ≤ ∑ n ∈ I, P.portion m k n := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => norm_nonneg _)) ?_
  rw [sum_product]
  exact le_rfl

set_option maxHeartbeats 950000 in
theorem singular_bound (P : Block) (mp : 0 < m) (k : ℕ) :
    ∑ i ∈ P.singular m k, weight P.a m k i ≤ 8*(P.R:ℝ)*P.S := by
  refine le_trans (row_sum_le ?_ k m) (P.vanish_cap mp k)
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨n,r⟩ := mem_product.mp (mem_filter.mp a).1
  exact mem_product.mpr ⟨mem_filter.mpr ⟨n,b⟩,r⟩

set_option maxHeartbeats 950000 in
theorem regular_bound (P : Block) (m k : ℕ) :
    ∑ i ∈ P.regular m k, weight P.a m k i ≤ P.nonzero m k := by
  let g := fun i : UnitRow => k ∣ rem P.a m i.1
  have eq : ∑ i ∈ P.regular m k, weight P.a m k i =
      ∑ i ∈ P.regular m k with g i, weight P.a m k i := by
    symm
    refine sum_subset (filter_subset _ _) fun i hi hn => ?_
    have d : ¬ k ∣ rem P.a m i.1 := fun t => hn (mem_filter.mpr ⟨hi,t⟩)
    rw [weight,hit_zero d,norm_zero]
  rw [eq,nonzero]
  refine row_sum_le ?_ k m
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨c,d⟩ := mem_filter.mp a
  obtain ⟨n,r⟩ := mem_product.mp (mem_filter.mp c).1
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨n,b⟩,d⟩,r⟩

set_option maxHeartbeats 950000 in
def fine (P : Block) (k : ℕ) :=
  {v ∈ P.rows k ×ˢ P.rows k | compatible v.1 v.2}

set_option maxHeartbeats 950000 in
theorem fine_ne (t : q ∈ P.fine k) : q.1.1 ≠ q.2.1 := by
  obtain ⟨u,v⟩ := mem_filter.mp t
  have a := (mem_product.mp (mem_filter.mp (mem_product.mp u).1).1).1
  intro e
  have c := v.1
  rw [← e,Nat.coprime_self] at c
  exact (P.up.trans_le (P.n _ a).1).ne c.symm

set_option maxHeartbeats 950000 in
theorem singular_unique (mp : 0 < m) (t : q ∈ P.fine k)
    (h : rem P.a m q.1.1 = 0) : 0 < rem P.a m q.2.1 := by
  apply Nat.pos_of_ne_zero
  intro g
  rw [rem,Int.natAbs_eq_zero,sub_eq_zero] at h g
  exact fine_ne t (by exact_mod_cast mul_right_cancel₀ (by positivity : (m:ℤ) ≠ 0) (h.trans g.symm))

set_option maxHeartbeats 950000 in
theorem cover (P : Block) (mp : 0 < m) (k : ℕ) :
    P.fine k ⊆ (P.regular m k ×ˢ P.regular m k) ∪
      (P.regular m k ×ˢ P.singular m k) ∪ (P.singular m k ×ˢ P.regular m k) := by
  intro i hi
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hi).1
  rcases (Nat.zero_le (rem P.a m i.1.1)).eq_or_lt with z|p
  · exact mem_union_right _
      (mem_product.mpr ⟨mem_filter.mpr ⟨a,z.symm⟩,mem_filter.mpr ⟨b,singular_unique mp hi z.symm⟩⟩)
  apply mem_union_left
  rcases (Nat.zero_le (rem P.a m i.2.1)).eq_or_lt with w|r
  · exact mem_union_right _
      (mem_product.mpr ⟨mem_filter.mpr ⟨a,p⟩,mem_filter.mpr ⟨b,w.symm⟩⟩)
  exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨a,p⟩,mem_filter.mpr ⟨b,r⟩⟩)
end Block

end
end R124.Paper.Bad
end

-- R124Port.BadReturned
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

namespace Block
set_option maxHeartbeats 950000 in
theorem union_fee (P : Block) (m k : ℕ) (A B : Finset (UnitRow × UnitRow)) :
    ∑ q ∈ A ∪ B, fee P m k q ≤ (∑ q ∈ A, fee P m k q) + ∑ q ∈ B, fee P m k q :=
  le_trans (le_add_of_nonneg_right (sum_nonneg (s:=A ∩ B) fun i _ => fee_nn P m k i))
    sum_union_inter.le

set_option maxHeartbeats 950000 in
theorem product_fee (P : Block) (m k : ℕ) (A B : Finset UnitRow) :
    ∑ q ∈ A ×ˢ B, fee P m k q =
    (∑ i ∈ A, weight P.a m k i) * ∑ i ∈ B, weight P.a m k i := by
  unfold fee
  rw [sum_product,sum_mul_sum]

set_option maxHeartbeats 950000 in
theorem bound_fine (P : Block) (mp : 0 < m) (h : m ≤ 4*P.M) (k : ℕ) :
    (∑ q ∈ P.fine k, fee P m k q) ≤
      P.nonzero m k * (10*P.U*P.D^2 + 16*P.R*P.S) := by
  have t := sum_le_sum_of_subset_of_nonneg (P.cover mp k) (fun i _ _ => fee_nn P m k i)
  refine (t.trans ((P.union_fee _ _ _ _).trans
    (add_le_add_left (P.union_fee _ _ _ _) _))).trans ?_
  rw [product_fee,product_fee,product_fee]
  have r := P.regular_bound m k
  have s := P.singular_bound mp k
  have a : 0 ≤ ∑ i ∈ P.regular m k, weight P.a m k i := sum_nonneg fun _ _ => norm_nonneg _
  have b : 0 ≤ ∑ i ∈ P.singular m k, weight P.a m k i := sum_nonneg fun _ _ => norm_nonneg _
  have e := P.nonzero_cap h k
  exact (add_le_add (add_le_add (mul_le_mul r (r.trans e) a (a.trans r))
    (mul_le_mul r s b (a.trans r))) (mul_le_mul s r a (b.trans s))).trans_eq (by ring)

set_option maxHeartbeats 950000 in
def lost (P : Block) (d j : ℕ) :=
  (domain P.M d j).filter fun (m : ℕ) => (m:ℤ) ∣ P.a

set_option maxHeartbeats 950000 in
theorem lost_card {P : Block} (a0 : P.a ≠ 0) (d j : ℕ) :
    (#(P.lost d j):ℝ) ≤ P.D := by
  have u : P.lost d j ⊆ P.a.natAbs.divisors := fun m hm => Nat.mem_divisors.mpr
    ⟨Int.ofNat_dvd_left.mp (mem_filter.mp hm).2,Int.natAbs_ne_zero.mpr a0⟩
  exact (Nat.cast_le.mpr (card_le_card u)).trans
    (tau_cap (Int.natAbs_pos.mpr a0) (by unfold Y;omega))

set_option maxHeartbeats 950000 in
def restore (P : Block) :=
  10*(P.U:ℝ)*P.D^4 * (10*P.U*P.D^2 + 16*P.R*P.S)

set_option maxHeartbeats 950000 in
theorem restore_nn (P : Block) : 0 ≤ P.restore := by
  unfold restore
  positivity

set_option maxHeartbeats 950000 in
theorem lost_bound (a0 : P.a ≠ 0) (p : j*d ≤ P.M) :
    (∑ m ∈ P.lost d j, ∑ k ∈ P.ks, ∑ q ∈ P.fine k, fee P m k q) ≤ P.restore := by
  let c := (10*P.U*P.D^2 + 16*P.R*P.S)
  have z := P.Done
  have cn : 0 ≤ c := by unfold c;positivity
  have h (m : ℕ) (hm : m ∈ P.lost d j) :
      ∑ k ∈ P.ks, ∑ q ∈ P.fine k, fee P m k q ≤ (10*P.U*P.D^3)*c := by
    obtain ⟨r,t⟩ := mem_Icc.mp (mem_filter.mp hm).1
    have s : m ≤ 4*P.M := by omega
    refine (sum_le_sum (fun k _ => P.bound_fine r s k)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (P.nonzero_sum s) cn
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (lost_card a0 d j) (by positivity)).trans_eq (by
    unfold restore c;ring)
end Block

end
end R124.Paper.Bad
end

-- R124Port.BadMatch
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}
variable {o : Outer} {pos : Bool} {σ : ℤ}

set_option maxHeartbeats 950000 in
abbrev Edge := Σ _ : ℕ, UnitRow × UnitRow
set_option maxHeartbeats 950000 in
def sign (b : Bool) : ℤ := if b then 1 else -1
set_option maxHeartbeats 950000 in
def path (P : Block) := P.ks.sigma (fun k => P.fine k)
set_option maxHeartbeats 950000 in
def orient (P : Block) (b : Bool) :=
  {z ∈ path P | (z.1:ℤ) ∣ (z.2.1.1:ℤ)-z.2.2.1 ∧
    (if b then z.2.2.1 < z.2.1.1 else z.2.1.1 < z.2.2.1)}

set_option maxHeartbeats 950000 in
def pack (z : Edge) : Outer :=
  ⟨z.2.1.1,z.2.2.1,z.2.1.2.1,z.2.2.2.1,z.2.2.2.2,z.1,((z.2.1.1:ℤ)-z.2.2.1).natAbs / z.1⟩

set_option maxHeartbeats 950000 in
def tails (P : Block) (b : Bool) := (orient P b).image pack

set_option maxHeartbeats 950000 in
def renew (o : Outer) (s : ℕ) : Edge :=
  ⟨o.k,(o.u,o.r,s),(o.v,o.t,o.s)⟩

set_option maxHeartbeats 950000 in
theorem renew_origin (q : Edge) : renew (pack q) q.2.1.2.2 = q := rfl

set_option maxHeartbeats 950000 in
theorem sign_valid (b : Bool) : (sign b).natAbs = 1 := by cases b <;> decide

set_option maxHeartbeats 950000 in
theorem orient_gap {u v k : ℕ} (p : 0 < k) (t : (k:ℤ) ∣ (u:ℤ)-v)
    (a : if b then v < u else u < v) :
    1 ≤ ((u:ℤ)-v).natAbs / k ∧
    (u:ℤ)-v = k*sign b * (↑(((u:ℤ)-v).natAbs / k):ℤ) := by
  have d := Int.ofNat_dvd_left.mp t
  have h : 0 < ((u:ℤ)-v).natAbs := by split at a <;> omega
  refine ⟨Nat.div_pos (Nat.le_of_dvd h d) p,?_⟩
  rw [mul_right_comm,← Nat.cast_mul,Nat.mul_div_cancel' d]
  cases b <;> simp [sign] <;> simp at a
  · rw [abs_of_neg (by omega : (u:ℤ)-v < 0),neg_neg]
  · rw [abs_of_pos (by omega : 0 < (u:ℤ)-v)]

variable {e : Edge}
set_option maxHeartbeats 950000 in
theorem match_ok (q : e ∈ orient P b) :
    Allowed P.U P.R P.S P.K (rangeF P.U P.K) (sign b) (pack e) := by
  rcases e with ⟨k,⟨u,r,s⟩,⟨v,t,w⟩⟩
  obtain ⟨m,d,a⟩ := mem_filter.mp q
  obtain ⟨hk,good⟩ := mem_sigma.mp m
  obtain ⟨rows,_⟩ := mem_filter.mp good
  obtain ⟨i,j⟩ := mem_product.mp rows
  obtain ⟨xi,cu⟩ := mem_filter.mp i
  obtain ⟨xj,cv⟩ := mem_filter.mp j
  obtain ⟨hu,hr,hs⟩ := (show u ∈ P.ns ∧ r ∈ P.rs ∧ s ∈ P.ss from by
    simpa only [mem_product] using xi)
  obtain ⟨hv,ht,hw⟩ := (show v ∈ P.ns ∧ t ∈ P.rs ∧ w ∈ P.ss from by
    simpa only [mem_product] using xj)
  have q := P.n u hu
  have z := P.n v hv
  have y := P.r r hr
  have y' := P.r t ht
  have l := P.s w hw
  have m := P.k k hk
  obtain ⟨fp,δ⟩ := orient_gap (b:=b) (Block.kp' hk) (u:=u) (v:=v) d a
  have fmax : ((u:ℤ)-v).natAbs/k ≤ 2*P.U/P.K := by
    have c := q.2.1
    have d := z.2.1
    exact (Nat.div_le_div_right (show ((u:ℤ)-v).natAbs ≤ 2*P.U by omega)).trans
      (Nat.div_le_div_left m.1 P.kp)
  have u' : u.Coprime (k*r) :=
    Nat.Coprime.of_dvd_right (Nat.mul_dvd_mul_left k (dvd_mul_right _ s)) cu
  exact ⟨⟨q.1,q.2.1,z.1,z.2.1,y.1,y.2.1,y'.1,y'.2.1,l.1,l.2.1,m.1,
    fp,fmax,sign_valid b,δ,(Block.ns_odd hv).mul (Block.rs_odd hr)⟩,u',cv,m.2.1⟩

set_option maxHeartbeats 950000 in
theorem regular (P : Block) (b : Bool) :
    Regular P.U P.R P.S P.K (sign b) (tails P b) := by
  intro o h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact match_ok he

set_option maxHeartbeats 950000 in
theorem mark_in (q : e ∈ orient P b) :
    e.2.1.2.2 ∈ P.ss ∧ e.2.1.2.2 ∈ permitted P.S (pack e) := by
  obtain ⟨_,good⟩ := mem_sigma.mp (mem_filter.mp q).1
  obtain ⟨rows,co⟩ := mem_filter.mp good
  obtain ⟨i,j⟩ := mem_product.mp rows
  obtain ⟨xi,cu⟩ := mem_filter.mp i
  have ss := (mem_product.mp (mem_product.mp xi).2).2
  obtain ⟨xj,cv⟩ := mem_filter.mp j
  have z := P.s _ ss
  refine ⟨ss,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨z.1,z.2.1⟩,Block.ss_odd ss⟩,?_⟩⟩
  rw [Outer.c,mul_assoc,Outer.b,mul_assoc]
  simp only [pack,compatible,value,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_left] at cu cv co ⊢
  grind [Nat.Coprime.symm]

end
end R124.Paper.Bad
end

-- R124Port.BadBijection
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}
variable {o : Outer} {pos : Bool} {σ : ℤ}

variable {e : Edge}
set_option maxHeartbeats 950000 in
def choices (P : Block) (o : Outer) := permitted P.S o ∩ P.ss

set_option maxHeartbeats 950000 in
theorem reenter (q : e ∈ orient P b) (t : s ∈ choices P (pack e)) :
    renew (pack e) s ∈ orient P b := by
  obtain ⟨m,d,a⟩ := mem_filter.mp q
  obtain ⟨hk,good⟩ := mem_sigma.mp m
  obtain ⟨rows,co⟩ := mem_filter.mp good
  obtain ⟨i,j⟩ := mem_product.mp rows
  obtain ⟨xi,cu⟩ := mem_filter.mp i
  obtain ⟨l,r⟩ := mem_product.mp xi
  have hr := (mem_product.mp r).1
  obtain ⟨hs,u⟩ := mem_inter.mp t
  have f := (mem_filter.mp hs).2
  obtain ⟨p,c⟩ := (match_ok q).unit f
  apply mem_filter.mpr
  refine ⟨mem_sigma.mpr ⟨hk,mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨l,mem_product.mpr ⟨hr,u⟩⟩,p⟩,j⟩,
      ⟨co.1,c⟩⟩⟩,d,a⟩

set_option maxHeartbeats 950000 in
theorem edge_sum (f : Edge → ℂ) (P : Block) (b : Bool) :
    ∑ e ∈ orient P b, f e =
    ∑ o ∈ tails P b, ∑ s ∈ choices P o, f (renew o s) := by
  have m (e : Edge) (he : e ∈ orient P b) : pack e ∈ tails P b :=
    mem_image_of_mem _ he
  rw [← sum_fiberwise_of_maps_to m f]
  refine sum_congr rfl fun o ho => ?_
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ho
  refine sum_bij (fun e _ => e.2.1.2.2) ?_ ?_ ?_ ?_
  · intro e h
    obtain ⟨q,x⟩ := mem_filter.mp h
    rw [← x]
    exact mem_inter.mpr (mark_in q).symm
  · intro e a r t z
    have f := (mem_filter.mp a).2.trans (mem_filter.mp t).2.symm
    rw [← renew_origin e,f,z,renew_origin]
  · intro s hs
    exact ⟨renew (pack u) s,mem_filter.mpr ⟨reenter hu hs,rfl⟩,rfl⟩
  · intro e h
    rw [← (mem_filter.mp h).2,renew_origin]

set_option maxHeartbeats 950000 in
structure Coeff where
  base : ℕ → ℂ
  middle : ℕ → ℕ → ℂ
  last : ℕ → ℂ
  h1 : ∀ n, ‖base n‖ ≤ 1
  h2 : ∀ k r, ‖middle k r‖ ≤ 1
  h3 : ∀ s, ‖last s‖ ≤ 1

namespace Coeff
set_option maxHeartbeats 950000 in
def combined (c : Coeff) (k : ℕ) (i : UnitRow) :=
  c.base i.1 * c.middle k i.2.1 * c.last i.2.2

set_option maxHeartbeats 950000 in
def head (c : Coeff) (o : Outer) :=
  c.base o.u * c.middle o.k o.r * conj (c.base o.v * c.middle o.k o.t * c.last o.s)
set_option maxHeartbeats 950000 in
def tail (c : Coeff) (P : Block) (s : ℕ) := if s ∈ P.ss then c.last s else 0

set_option maxHeartbeats 950000 in
theorem combined_le (c : Coeff) (k : ℕ) (i : UnitRow) : ‖c.combined k i‖ ≤ 1 := by
  simp only [combined,norm_mul]
  simpa using mul_le_mul (mul_le_mul (c.h1 i.1) (c.h2 k i.2.1) (norm_nonneg _) zero_le_one)
    (c.h3 i.2.2) (norm_nonneg _) (by norm_num)

set_option maxHeartbeats 950000 in
theorem head_le (c : Coeff) (o : Outer) : ‖c.head o‖ ≤ 1 := by
  rw [head,norm_mul,RCLike.norm_conj,norm_mul]
  have q := c.combined_le o.k (o.v,o.t,o.s)
  exact (mul_le_mul (mul_le_mul (c.h1 _) (c.h2 _ _) (norm_nonneg _) zero_le_one) q
    (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

set_option maxHeartbeats 950000 in
theorem tail_le (c : Coeff) (P : Block) (s : ℕ) : ‖c.tail P s‖ ≤ 1 := by
  unfold tail
  split
  · exact c.h3 _
  · simp

set_option maxHeartbeats 950000 in
def crossed (c : Coeff) (P : Block) (d j : ℕ) (e : Edge) :=
  c.combined e.1 e.2.1 * conj (c.combined e.1 e.2.2) *
    pair P.M d j e.2.1.1 e.2.2.1 e.1 (value e.2.1.2) (value e.2.2.2) P.a

set_option maxHeartbeats 950000 in
theorem group_eq (c : Coeff) (P : Block) (d j : ℕ) (o : Outer) :
    (∑ s ∈ choices P o, c.crossed P d j (renew o s)) =
      c.head o * group P.M d j P.S P.a (c.tail P) o := by
  have e : choices P o = {s ∈ permitted P.S o | s ∈ P.ss} := by
    ext s
    simp [choices]
  rw [e,sum_filter,group,mul_sum]
  apply sum_congr rfl
  intro s _
  by_cases z : s ∈ P.ss
  · simp only [tail,ite_eq_left z,crossed,renew,value,head,combined]
    ring
  · simp [z,tail]

set_option maxHeartbeats 950000 in
theorem oriented_le (c : Coeff) (P : Block) (d j : ℕ) (b : Bool) :
    ‖∑ e ∈ orient P b, c.crossed P d j e‖ ≤
      ∑ o ∈ tails P b, ‖group P.M d j P.S P.a (c.tail P) o‖ := by
  rw [edge_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun o _ => ?_)
  rw [group_eq,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (c.head_le o)
end Coeff

end
end R124.Paper.Bad
end

-- R124Port.BadTransfer
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

set_option maxHeartbeats 950000 in
theorem pair_zero (t : k ∈ P.ks) (e : ¬ (k:ℤ) ∣ (u:ℤ)-v) (d j r s : ℕ) :
    pair P.M d j u v k r s P.a = 0 := by
  refine sum_eq_zero fun m _ => ?_
  by_cases h : k ∣ rem P.a m u
  · have g : ¬ k ∣ rem P.a m v := by
      intro q
      exact e (Int.modEq_iff_dvd.mp
        (Int.natCast_modEq_iff.mpr (same_mod q h (P.k _ t).2.2)))
    rw [hit_zero g,map_zero,mul_zero,mul_zero]
  · rw [hit_zero h,zero_mul,mul_zero]

namespace Coeff
set_option maxHeartbeats 950000 in
def response (c : Coeff) (P : Block) (m k : ℕ) (i : UnitRow) :=
  c.combined k i * center i.1 k (value i.2) P.a m

set_option maxHeartbeats 950000 in
def joined (c : Coeff) (P : Block) (d j m k : ℕ) (q : UnitRow × UnitRow) :=
  (blend P.M d j m:ℂ) * (c.response P m k q.1 * conj (c.response P m k q.2))

set_option maxHeartbeats 950000 in
def good (c : Coeff) (P : Block) (d j : ℕ) :=
  ∑ m ∈ domain P.M d j, ∑ k ∈ P.ks, ∑ q ∈ P.fine k, c.joined P d j m k q

set_option maxHeartbeats 950000 in
def amplitude (c : Coeff) (P : Block) (m k : ℕ) :=
  ∑ i ∈ P.rows k, c.response P m k i

set_option maxHeartbeats 950000 in
theorem orient_eq (c : Coeff) (P : Block) (d j : ℕ) :
    c.good P d j = (∑ e ∈ orient P true, c.crossed P d j e) +
      ∑ e ∈ orient P false, c.crossed P d j e := by
  have e : c.good P d j = ∑ e ∈ path P, c.crossed P d j e := by
    rw [good,path,sum_sigma]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [crossed,pair,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [joined,response,response,map_mul]
    ring
  rw [e,orient,orient,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hk,a⟩ := mem_sigma.mp he
  by_cases d' : (e.1:ℤ) ∣ (e.2.1.1:ℤ)-e.2.2.1
  · rcases (Block.fine_ne a).lt_or_gt with h|h
    · simp [d',h,h.not_gt]
    · simp [d',h,h.not_gt]
  · simp [d',crossed,pair_zero hk d']

set_option maxHeartbeats 950000 in
theorem response_le (c : Coeff) (P : Block) (m k : ℕ) (i : UnitRow) :
    ‖c.response P m k i‖ ≤ weight P.a m k i := by
  rw [response,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (c.combined_le k i)

set_option maxHeartbeats 950000 in
theorem joined_le (c : Coeff) (P : Block) (dp : 0 < d) (j m k : ℕ)
    (q : UnitRow × UnitRow) :
    ‖c.joined P d j m k q‖ ≤ fee P m k q := by
  obtain ⟨a,b⟩ := blend_range dp P.M j m
  rw [joined,norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg a]
  exact (mul_le_of_le_one_left (by positivity) b).trans (mul_le_mul
    (c.response_le _ _ _ _) (c.response_le _ _ _ _) (norm_nonneg _) (norm_nonneg _))

set_option maxHeartbeats 950000 in
theorem square_eq (c : Coeff) (P : Block) (d j m k : ℕ) :
    (↑(blend P.M d j m * ‖c.amplitude P m k‖^2):ℂ) =
     (∑ q ∈ P.fine k, c.joined P d j m k q) +
     (∑ q ∈ conflict P k, c.joined P d j m k q) := by
  rw [Block.fine,conflict,sum_filter_add_sum_filter_not,Complex.ofReal_mul,Complex.sq_norm,
    ← Complex.mul_conj,amplitude,map_sum,sum_mul_sum,mul_sum,sum_product]
  simp only [joined,mul_sum]
end Coeff

set_option maxHeartbeats 950000 in
theorem good_bound (h : Input) (e : 0 < ε) (e' : ε ≤ 1) :
    ∃ j : ℕ, ∀ᶠ x : ℝ in atTop, ∀ P : Block, P.a ≠ 0 →
      Scale x (x^ε) (2*P.a.natAbs) P.U P.M P.K P.R P.S →
    ∀ c : Coeff, ‖c.good P (P.M/(j+1)) j‖ ≤ 6*P.M*P.U^2 / (P.K*(x^ε)^6) := by
  obtain ⟨j,f⟩ := cancellation h e e'
  refine ⟨j,?_⟩
  filter_upwards [f] with x t
  intro P a p c
  rw [Coeff.orient_eq]
  refine (norm_add_le _ _).trans ?_
  have y (b : Bool) := (c.oriented_le P (P.M/(j+1)) j b).trans
    (t P.a (sign b) P.U P.R P.K P.S P.M a (sign_valid b) p (tails P b) (regular P b)
      (c.tail P) (c.tail_le P))
  exact (add_le_add (y true) (y false)).trans_eq (by ring)

end
end R124.Paper.Bad
end

-- R124Port.BadEnergy
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

namespace Coeff
set_option maxHeartbeats 950000 in
def damage (c : Coeff) (P : Block) (d j : ℕ) :=
  ∑ m ∈ P.places d j, ∑ k ∈ P.ks, ∑ q ∈ conflict P k, c.joined P d j m k q
set_option maxHeartbeats 950000 in
def undo (c : Coeff) (P : Block) (d j : ℕ) :=
  ∑ m ∈ P.lost d j, ∑ k ∈ P.ks, ∑ q ∈ P.fine k, c.joined P d j m k q

set_option maxHeartbeats 950000 in
def energy (c : Coeff) (P : Block) (d j : ℕ) :=
  ∑ m ∈ P.places d j, ∑ k ∈ P.ks, blend P.M d j m * ‖c.amplitude P m k‖^2

set_option maxHeartbeats 950000 in
theorem total_eq (c : Coeff) (P : Block) (d j : ℕ) :
    (c.energy P d j:ℂ) = c.good P d j - c.undo P d j + c.damage P d j := by
  simp only [energy,Complex.ofReal_sum,square_eq,sum_add_distrib,damage]
  congr 1
  rw [eq_sub_iff_add_eq,add_comm,Block.places,undo,Block.lost,good]
  exact sum_filter_add_sum_filter_not _ _ _

set_option maxHeartbeats 950000 in
theorem undo_le (c : Coeff) (a : P.a ≠ 0) (dp : 0 < d) (e : j*d ≤ P.M) :
    ‖c.undo P d j‖ ≤ P.restore := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (Block.lost_bound a e))
  exact sum_le_sum fun _ _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun _ _ => c.joined_le _ dp _ _ _ _))

set_option maxHeartbeats 950000 in
theorem damage_le (c : Coeff) (P : Block) (dp : 0 < d) (e : j*d ≤ P.M) :
    ‖c.damage P d j‖ ≤ 205056 * P.factor * P.Y * ht P.Y^129 := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (exceptional e))
  exact sum_le_sum fun _ _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun _ _ => c.joined_le _ dp _ _ _ _))

set_option maxHeartbeats 950000 in
theorem energy_le (c : Coeff) (a : P.a ≠ 0) (dp : 0 < d) (e : j*d ≤ P.M) :
    c.energy P d j ≤ ‖c.good P d j‖ + P.restore + 205056 * P.factor * P.Y * ht P.Y^129 := by
  refine le_trans (b:=‖(c.energy P d j:ℂ)‖)
    (by rw [Complex.norm_real,Real.norm_eq_abs];exact le_abs_self _) ?_
  rw [total_eq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add_right (c.undo_le a dp e) _)) (c.damage_le P dp e))

set_option maxHeartbeats 950000 in
def keep (P : Block) := (Icc P.M (2*P.M)).filter fun (m : ℕ) => ¬ (m:ℤ) ∣ P.a

set_option maxHeartbeats 950000 in
theorem restricted (c : Coeff) (P : Block) (dp : 0 < d) (e : j*d < P.M) :
    (∑ m ∈ keep P, ∑ k ∈ P.ks, ‖c.amplitude P m k‖^2) ≤ c.energy P d j := by
  have q : keep P ⊆ P.places d j := by
    intro m hm
    obtain ⟨t,w⟩ := mem_filter.mp hm
    obtain ⟨v,l⟩ := mem_Icc.mp t
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨P.mp.trans_le v,by omega⟩,w⟩
  refine (le_of_eq ?_).trans (sum_le_sum_of_subset_of_nonneg q
    (f:=fun m => ∑ k ∈ P.ks, blend P.M d j m * ‖c.amplitude P m k‖^2)
    (fun m _ _ => sum_nonneg fun _ _ => mul_nonneg (blend_range dp _ _ _).1 (sq_nonneg _)))
  refine sum_congr rfl fun m hm => sum_congr rfl fun k hk => ?_
  obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hm).1
  rw [plateau dp (e.trans_le a) b,one_mul]

end Coeff

set_option maxHeartbeats 950000 in
def Bound (P : Block) (L : ℝ) :=
  6*(P.M:ℝ)*P.U^2 / (P.K*L^6) + P.restore + 205056 * P.factor * P.Y * ht P.Y^129

set_option maxHeartbeats 950000 in
theorem square_bound (h : Input) (e : 0 < ε) (e' : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Block, P.a ≠ 0 →
      Scale x (x^ε) (2*P.a.natAbs) P.U P.M P.K P.R P.S →
    ∀ c : Coeff, (∑ m ∈ Coeff.keep P, ∑ k ∈ P.ks, ‖c.amplitude P m k‖^2) ≤
      Bound P (x^ε) := by
  obtain ⟨j,f⟩ := good_bound h e e'
  filter_upwards [f,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop e).eventually (eventually_ge_atTop (j+1:ℝ))] with x t hx z
  intro P a p c
  have v : j+1 ≤ P.M := by exact_mod_cast z.trans p.mlarge
  have u : 0 < P.M/(j+1) := Nat.div_pos v (by omega)
  have b : j * (P.M/(j+1)) < P.M :=
    (Nat.mul_lt_mul_of_pos_right (by omega : j < j+1) u).trans_le (Nat.mul_div_le _ _)
  exact (c.restricted P u b).trans ((c.energy_le a u b.le).trans
    (add_le_add_left (add_le_add_left (t P a p c) _) _))

end
end R124.Paper.Bad
end

-- R124Port.BadCauchy
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

namespace Block
set_option maxHeartbeats 950000 in
theorem k_cap (h : k ∈ P.ks) : k ≤ P.Y := by
  have b := (P.k k h).2.1
  have c := P.size'
  have y := Nat.le_mul_of_pos_right (8*P.U) P.mp
  unfold Y
  omega

set_option maxHeartbeats 950000 in
theorem k_card (P : Block) : #P.ks ≤ 4*P.K :=
  all_card (fun _ h => ⟨kp' h,(P.k _ h).2.1⟩)
set_option maxHeartbeats 950000 in
theorem n_card (P : Block) : #P.ns ≤ 2*P.U :=
  all_card (fun _ h => mem_Icc.mp (n_box h))

set_option maxHeartbeats 950000 in
theorem tau_k (P : Block) :
    ∑ k ∈ P.ks, (tau k)^2 ≤ 4*P.K*ht P.Y^4 := by
  have sub : P.ks ⊆ box P.Y :=
    fun _ hk => mem_Icc.mpr ⟨kp' hk,k_cap hk⟩
  have e := (sum_le_sum_of_subset_of_nonneg sub (f:=harmonicWeight 2)
    (fun i _ _ => by unfold harmonicWeight;positivity)).trans (moment_tau P.Y 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ 4*(P.K:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have t := kp' hk
  rw [harmonicWeight,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  unfold tau
  have c := (P.k _ hk).2.1
  gcongr
  exact_mod_cast c
end Block

variable {β : ℕ → ℕ → ℂ}
set_option maxHeartbeats 950000 in
def Bounded (β : ℕ → ℕ → ℂ) := ∀ m k, ‖β m k‖ ≤ 1

set_option maxHeartbeats 950000 in
def term (P : Block) (c : Coeff) (β : ℕ → ℕ → ℂ) (m k : ℕ) :=
  (tau k:ℂ)*β m k*c.amplitude P m k

set_option maxHeartbeats 950000 in
def bilinear (P : Block) (c : Coeff) (β : ℕ → ℕ → ℂ) :=
  ∑ m ∈ Icc P.M (2*P.M), ∑ k ∈ P.ks, term P c β m k

set_option maxHeartbeats 950000 in
def main (P : Block) (c : Coeff) (β : ℕ → ℕ → ℂ) :=
  ∑ m ∈ Coeff.keep P, ∑ k ∈ P.ks, term P c β m k

set_option maxHeartbeats 950000 in
theorem term_bound (h : Bounded β) (P : Block) (c : Coeff) (m k : ℕ) :
    ‖term P c β m k‖ ≤ tau k*‖c.amplitude P m k‖ := by
  rw [term,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (tau_nn _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (tau_nn _) (h m k)) (norm_nonneg _)

set_option maxHeartbeats 950000 in
theorem amplitude_cap (c : Coeff) (P : Block) (m k : ℕ) :
    ‖c.amplitude P m k‖ ≤ 16*(P.U:ℝ)*P.R*P.S := by
  unfold Coeff.amplitude
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => c.response_le P m k i).trans ?_)
  refine (Block.row_sum_le (P:=P) (I:=P.ns) (filter_subset _ _) k m).trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun n _ => P.portion_loose m k n)).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.n_card) (by positivity)).trans_eq
    (by push_cast;ring)

set_option maxHeartbeats 950000 in
def initial (P : Block) := 64*P.D^2*P.K*P.U*P.R*P.S

set_option maxHeartbeats 950000 in
theorem initial_bound (h : Bounded β) (a0 : P.a ≠ 0) (c : Coeff) :
    ‖bilinear P c β - main P c β‖ ≤ initial P := by
  let T := (Icc P.M (2*P.M)).filter fun (m : ℕ) => (m:ℤ) ∣ P.a
  have z : (#T:ℝ) ≤ P.D := by
    have s : T ⊆ P.lost 1 0 := by
      intro m hm
      obtain ⟨a,b⟩ := mem_filter.mp hm
      obtain ⟨l,u⟩ := mem_Icc.mp a
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨P.mp.trans_le l,by omega⟩,b⟩
    exact (Nat.cast_le.mpr (card_le_card s)).trans (Block.lost_card a0 _ _)
  let V := P.D*(16*P.U*P.R*P.S)
  have r := P.Done
  have vp : 0 ≤ V := by unfold V; positivity
  have b (m : ℕ) : ‖∑ k ∈ P.ks, term P c β m k‖ ≤ 4*P.K*V := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ V ?_).trans ?_)
    · intro k hk
      have tk := Block.tau_cap (Block.kp' hk) (Block.k_cap hk)
      exact (term_bound h _ _ _ _).trans
        (mul_le_mul tk (amplitude_cap c _ _ _) (norm_nonneg _) (by positivity))
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.k_card) vp
  have y : bilinear P c β - main P c β =
      ∑ m ∈ T, ∑ k ∈ P.ks, term P c β m k := by
    rw [sub_eq_iff_eq_add,main,bilinear,Coeff.keep]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  rw [y]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun m _ => b m)).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right z (by positivity)).trans_eq (by unfold initial V;ring)

set_option maxHeartbeats 950000 in
theorem weighted_square (P : Block) :
    ∑ z ∈ Coeff.keep P ×ˢ P.ks, (tau z.2)^2 ≤
      8*P.M*P.K*ht P.Y^4 := by
  have n : #(Coeff.keep P) ≤ 2*P.M := by
    refine le_trans (card_le_card (filter_subset _ _)) ?_
    rw [Nat.card_Icc];have := P.mp;omega
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul]
  exact (mul_le_mul (Nat.cast_le.mpr n) P.tau_k (by positivity) (by positivity)).trans_eq
    (by push_cast;ring)

set_option maxHeartbeats 950000 in
theorem first (h : Bounded β) (P : Block) (c : Coeff) :
    ‖main P c β‖^2 ≤ 8*P.M*P.K*ht P.Y^4 *
      (∑ m ∈ Coeff.keep P, ∑ k ∈ P.ks, ‖c.amplitude P m k‖^2) := by
  rw [main,← sum_product' _ _ (term P c β),← sum_product' _ _
    (fun m k => ‖c.amplitude P m k‖^2)]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum (fun i _ => term_bound h P c i.1 i.2))) 2).trans ?_
  have q := sum_mul_sq_le_sq_mul_sq (Coeff.keep P ×ˢ P.ks) (fun i => tau i.2)
    (fun i => ‖c.amplitude P i.1 i.2‖)
  refine q.trans ?_
  exact mul_le_mul_of_nonneg_right (weighted_square P) (sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 950000 in
theorem centered (h : Input) (e : 0 < ε) (e' : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Block, P.a ≠ 0 →
      Scale x (x^ε) (2*P.a.natAbs) P.U P.M P.K P.R P.S →
    ∀ (c : Coeff) (β : ℕ → ℕ → ℂ), Bounded β →
    ‖bilinear P c β‖ ≤ initial P + Real.sqrt (8*P.M*P.K*ht P.Y^4 * Bound P (x^ε)) := by
  filter_upwards [square_bound h e e'] with x t
  intro P a y c β hβ
  refine (norm_le_norm_add_norm_sub (main P c β) (bilinear P c β)).trans ?_
  rw [norm_sub_rev,add_comm]
  exact add_le_add (initial_bound hβ a c)
    (Real.le_sqrt_of_sq_le ((first hβ P c).trans
      (mul_le_mul_of_nonneg_left (t P a y c) (by positivity))))

end
end R124.Paper.Bad
end

-- R124Port.BadScale
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}
set_option maxHeartbeats 950000 in
def Shaped (P : Block) (x L : ℝ) :=
  Spectral.Scale x L (2*P.a.natAbs) P.U P.M P.K P.R P.S

set_option maxHeartbeats 950000 in
theorem Block.xy (P : Block) :
    (P.U:ℝ)*P.M ≤ P.Y := by
  have e : P.U*P.M ≤ P.Y :=
    (show P.U*P.M ≤ 8*P.U*P.M by gcongr; omega).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact_mod_cast e

set_option maxHeartbeats 950000 in
theorem y_bound (p : Shaped P x L) : (P.Y:ℝ) ≤ x^3 := by
  have l := p.xl
  have v := p.xl'
  have ax := p.ax
  have m : 4*(P.R:ℝ)*P.S ≤ 4*x := by
    have u := p.unit.trans p.small
    calc
      _ ≤ 4*((P.U:ℝ)*P.R*P.S) := by
        rw [show 4*(P.R:ℝ)*P.S = 4*(1*P.R*P.S:ℝ) by ring]
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left p.product (by norm_num)
  unfold Block.Y
  push_cast
  have a : 2*(P.a.natAbs:ℝ) ≤ x*x := ax.trans (by gcongr;linarith)
  have t : 64*x^2 ≤ x^3 := by rw [pow_succ];nlinarith
  have id : 8*(P.U:ℝ)*P.M = 8*x := by rw [p.eq];ring
  nlinarith

set_option maxHeartbeats 950000 in
theorem small_divisors (e : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Block, Shaped P x (x^ε) → (P.Z:ℝ)^2 ≤ x^ε →
      P.D^6*P.Z ≤ x^ε := by
  filter_upwards [Det.ceiling_small 3 6 (half_pos e)] with x q
  intro P p z
  have h := p.xl
  have j := p.xl'
  have t : 0 < x := by linarith
  have a : (P.Z:ℝ) ≤ x^(ε/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq (x^_),← Real.rpow_add t,add_halves]
    exact z
  exact (mul_le_mul (q P.Y (y_bound p)) a (by positivity) (by positivity)).trans_eq
    (by rw [← Real.rpow_add t,add_halves])

set_option maxHeartbeats 950000 in
theorem initial_saved (p : Shaped P x L) (d : P.D^6*P.Z ≤ L) : initial P * P.Z ≤ 64*x := by
  have b := P.Done
  have v := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide : 2 ≤ 6))
    (Nat.cast_nonneg (α:=ℝ) P.Z)).trans d
  calc
    _ = 64*P.U*(P.K*P.R*P.S*(P.D^2*P.Z)) := by unfold initial;ring
    _ ≤ 64*P.U*(P.K*P.R*P.S*L) := by gcongr
    _ ≤ 64*(P.U:ℝ)*P.M := mul_le_mul_of_nonneg_left p.low (by positivity)
    _ = _ := by rw [p.eq];ring

set_option maxHeartbeats 950000 in
theorem saved_restore (p : Shaped P x L) (d : P.D^6*P.Z ≤ L) :
    P.restore * P.K * P.Z ≤ 260 * (P.U:ℝ) * P.Y := by
  have r := P.Done
  have s := p.r
  have t := p.s
  have v := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r (by decide : 4 ≤ 6))
    (Nat.cast_nonneg (α:=ℝ) P.Z)).trans d
  have u : P.K*(P.D^6*P.Z) ≤ P.M := by
    have k : (P.K:ℝ) ≤ P.K*P.R*P.S :=
      (le_mul_of_one_le_right (by positivity) s).trans (le_mul_of_one_le_right (by positivity) t)
    exact (mul_le_mul k d (by positivity) (by positivity)).trans p.low
  have w : P.K*P.R*P.S*(P.D^4*P.Z) ≤ P.M :=
    (mul_le_mul_of_nonneg_left v (by positivity)).trans p.low
  have y := P.xy
  have a := p.unit.trans p.small
  calc
    _ = 100*(P.U:ℝ)^2*(P.K*(P.D^6*P.Z)) + 160*P.U*(P.K*P.R*P.S*(P.D^4*P.Z)) := by
      unfold Block.restore;ring
    _ ≤ 100*(P.U:ℝ)^2*P.M + 160*P.U*P.M := by gcongr
    _ ≤ 100*(P.U:ℝ)^2*P.M + 160*P.U^2*P.M := by
      have h := le_self_pow₀ a (show (2:ℕ) ≠ 0 by decide)
      gcongr
    _ = 260*(P.U:ℝ)*(P.U*P.M:ℝ) := by ring
    _ ≤ _ := by gcongr

end
end R124.Paper.Bad
end

-- R124Port.BadResult
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}

set_option maxHeartbeats 950000 in
theorem centered_saved (p : Shaped P x L) (d : P.D^6*P.Z ≤ L) :
    Bound P L * P.K * P.Z ≤ 205322 * (P.U:ℝ) * P.Y * ht P.Y^129 := by
  have r := P.Done
  have k := P.kp
  have z := P.zp'
  have l := p.xl
  have t : 1 ≤ L := by linarith
  have z' : (P.Z:ℝ) ≤ L^6 :=
    (le_mul_of_one_le_left (Nat.cast_nonneg P.Z) (one_le_pow₀ r)).trans
      (d.trans (le_self_pow₀ t (by decide)))
  have h : 6*(P.M:ℝ)*P.U^2 / (P.K*L^6) * P.K * P.Z ≤ 6*(P.U:ℝ)*P.Y := by
    calc
      _ ≤ 6*(P.M:ℝ)*P.U^2 / (P.K*L^6) * P.K * L^6 := by gcongr
      _ = 6*(P.U:ℝ)*(P.U*P.M:ℝ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left P.xy (by positivity)
  have g := one_le_pow₀ (ht_ge P.Y) (n:=129)
  have q : 205056 * P.factor * P.Y * ht P.Y^129 * P.K * P.Z =
      205056 * (P.U:ℝ) * P.Y * ht P.Y^129 := by
    unfold Block.factor
    field_simp
  unfold Bound
  simp only [add_mul,q]
  refine (add_le_add_left (add_le_add h (saved_restore p d)) _).trans ?_
  have m := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 266 * (P.U:ℝ) * P.Y)
  linarith only [m]

set_option maxHeartbeats 950000 in
theorem initial_sq (p : Shaped P x L) (d : P.D^6*P.Z ≤ L) :
    initial P ^2 * P.Z ≤ 4096*x * P.Y * ht P.Y^133 := by
  have t : 1 ≤ (P.Z:ℝ) := by exact_mod_cast P.zp'
  have y : x ≤ P.Y := p.eq.le.trans P.xy
  have r : 0 ≤ initial P := by unfold initial;positivity
  have q := initial_saved p d
  have z : 0 ≤ x := by rw [p.eq];positivity
  calc
    _ ≤ (initial P*P.Z)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ t (by decide)) (sq_nonneg _)
    _ ≤ (64*x)^2 := by gcongr
    _ = 4096*x*x := by ring
    _ ≤ 4096*x * P.Y := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (ht_ge P.Y))

set_option maxHeartbeats 950000 in
theorem finish (p : Shaped P x L) (d : P.D^6*P.Z ≤ L)
    (e : ‖bilinear P c β‖ ≤ initial P + Real.sqrt (8*P.M*P.K*ht P.Y^4 * Bound P L)) :
    ‖bilinear P c β‖^2 * P.Z ≤ 4000000*x * P.Y * ht P.Y^133 := by
  have t := P.fnn
  have s := P.restore_nn
  have h := ht_ge P.Y
  have l := p.xl
  have z : 0 ≤ x := by rw [p.eq];positivity
  let E := 8*P.M*P.K*ht P.Y^4 * Bound P L
  have ep : 0 ≤ E := by unfold E Bound;positivity
  have b : E*P.Z ≤ 1642576*x * P.Y * ht P.Y^133 := by
    calc
      _ = 8*P.M*ht P.Y^4 * (Bound P L * P.K * P.Z) := by unfold E;ring
      _ ≤ 8*P.M*ht P.Y^4 * (205322 * (P.U:ℝ) * P.Y * ht P.Y^129) :=
        mul_le_mul_of_nonneg_left (centered_saved p d) (by positivity)
      _ = _ := by rw [p.eq];ring
  have a : ‖bilinear P c β‖^2 ≤ 2*(initial P)^2+2*E :=
    (pow_le_pow_left₀ (norm_nonneg _) e 2).trans
      (show (initial P + Real.sqrt E)^2 ≤ _ by
        nlinarith only [sq_nonneg (initial P - Real.sqrt E),Real.sq_sqrt ep])
  have f := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) P.Z)
  linarith only [f,b,initial_sq p d,show (0:ℝ) ≤ x*P.Y*ht P.Y^133 by positivity]

set_option maxHeartbeats 950000 in
theorem result (h : Input) (e : 0 < ε) (e' : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Block, P.a ≠ 0 → Shaped P x (x^ε) → (P.Z:ℝ)^2 ≤ x^ε →
    ∀ (c : Coeff) (β : ℕ → ℕ → ℂ), Bounded β →
    ‖bilinear P c β‖^2 * P.Z ≤ 4000000*x * P.Y * ht P.Y^133 := by
  filter_upwards [centered h e e',small_divisors e] with x w t
  intro P a p z c β hv
  exact finish p (t P p z) (w P a p c β hv)

end
end R124.Paper.Bad
end

-- R124Port.RecenterPhi
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}
variable {A B : ℕ}

set_option maxHeartbeats 950000 in
theorem prime_count (p : 0 < n) : (#n.primeFactors:ℝ)+1 ≤ tau n := by
  have h : insert 1 n.primeFactors ⊆ n.divisors := by
    intro a ha
    rcases mem_insert.mp ha with rfl|t
    · exact Nat.one_mem_divisors.mpr p.ne'
    · exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors t,p.ne'⟩
  have b := card_le_card h
  rw [card_insert_of_notMem (by exact fun h => Nat.not_prime_one (Nat.prime_of_mem_primeFactors h))] at b
  unfold tau
  exact_mod_cast b

set_option maxHeartbeats 950000 in
theorem phi_loss (p : 0 < n) : (n:ℝ) ≤ tau n * n.totient := by
  have lo (q : ℕ) (h : q ∈ n.primeFactors) : 2 ≤ q := (Nat.prime_of_mem_primeFactors h).two_le
  have b := Nat.mul_le_mul_left n.totient (TypeOne.product n.primeFactors lo)
  have t : 0 < ∏ q ∈ n.primeFactors, (q-1) := prod_pos (fun q h => by have := lo q h;omega)
  rw [Nat.totient_mul_prod_primeFactors,← mul_assoc,mul_comm n.totient] at b
  exact le_trans (by exact_mod_cast Nat.le_of_mul_le_mul_right b t)
    (mul_le_mul_of_nonneg_right (prime_count p) (Nat.cast_nonneg n.totient))

set_option maxHeartbeats 950000 in
theorem phi_upper (k t : ℕ) : (k*t).totient ≤ k.totient*t := by
  have a (v : ℕ) : #{x ∈ Ico 1 (1+k*v) | k.Coprime x} ≤ k.totient*v := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.mul_succ,Nat.mul_succ,← add_assoc]
      have h := Ico_subset_Ico_union_Ico (α:=ℕ) (a:=1) (b:=1+k*v) (c:=1+k*v+k)
      refine (card_le_card (filter_subset_filter (fun x => k.Coprime x) h)).trans ?_
      rw [filter_union]
      exact (card_union_le _ _).trans
        (Nat.add_le_add ih (Nat.filter_coprime_Ico_eq_totient _ _).le)
  rw [← Nat.filter_coprime_Ico_eq_totient _ 1]
  refine le_trans (card_le_card ?_) (a t)
  intro x hx
  obtain ⟨m,c⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨m,(Nat.coprime_mul_iff_left.mp c).1⟩

set_option maxHeartbeats 950000 in
theorem missing (h : ∀ n ∈ I, 0 < n ∧ n ≤ X) (p : 0 < t)
    (l : large Z t) (z : 0 < Z) :
    (#{n ∈ I | ¬t.Coprime n}:ℝ) ≤ tau t * X / Z := by
  have su : {n ∈ I | ¬t.Coprime n} ⊆
      t.primeFactors.biUnion (fun q => {n ∈ I | q ∣ n}) := by
    intro n hn
    obtain ⟨e,b⟩ := mem_filter.mp hn
    obtain ⟨q,v,r,s⟩ := Nat.Prime.not_coprime_iff_dvd.mp b
    exact mem_biUnion.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨v,r,p.ne'⟩,mem_filter.mpr ⟨e,s⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card su).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have e (q : ℕ) (hq : q ∈ t.primeFactors) :
      (#{n ∈ I | q ∣ n}:ℝ) ≤ X / (Z:ℝ) := by
    obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp hq
    exact (multiples h q hp.pos).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (Nat.cast_le.mpr (l q hp d)))
  refine (sum_le_card_nsmul _ _ _ e).trans ?_
  rw [nsmul_eq_mul,←mul_div_assoc]
  have w := prime_count p
  gcongr
  linarith

set_option maxHeartbeats 950000 in
theorem phi_difference (p : 0 < t) (l : large Z t) (z : 0 < Z) :
    (t:ℝ) - t.totient ≤ tau t * t / Z := by
  have t' : Ico 1 (1+t) = Icc 1 t := by ext;simp;omega
  have eq := card_filter_add_card_filter_not (s:=Icc 1 t) (fun j => t.Coprime j)
  rw [←t',Nat.filter_coprime_Ico_eq_totient,t',Nat.card_Icc,Nat.add_sub_cancel] at eq
  have e : (t:ℝ) = t.totient + (#{j ∈ Icc 1 t | ¬t.Coprime j}:ℝ) := by exact_mod_cast eq.symm
  have a : (t:ℝ) - t.totient = (#{j ∈ Icc 1 t | ¬t.Coprime j}:ℝ) := by linarith only [e]
  rw [a]
  exact missing (fun _ h => mem_Icc.mp h) p l z

set_option maxHeartbeats 950000 in
def tariff (k t : ℕ) := tau k * tau t / ((k:ℝ)*t)

set_option maxHeartbeats 950000 in
theorem tariff_nn (k t : ℕ) : 0 ≤ tariff k t := by unfold tariff tau; positivity

set_option maxHeartbeats 950000 in
theorem tariff_ge (v : 0 < k) (p : 0 < t) :
    1 / ((k:ℝ)*t) ≤ tariff k t := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact one_le_mul_of_one_le_of_one_le (tau_ge v) (tau_ge p)

set_option maxHeartbeats 950000 in
theorem charge_cap (v : 0 < k) (p : 0 < t) :
    1 / ((k*t).totient:ℝ) ≤ tariff k t := by
  have u := Nat.totient_pos.mpr (Nat.mul_pos v p)
  unfold tariff
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have d : tau (k*t) ≤ tau k * tau t := by unfold tau;exact_mod_cast tau_mul k t
  rw [←Nat.cast_mul]
  exact (phi_loss (Nat.mul_pos v p)).trans (mul_le_mul_of_nonneg_right d (by positivity))

set_option maxHeartbeats 950000 in
theorem charge_le (v : 0 < k) (p : 0 < t) :
    1 / ((k.totient:ℝ)*t) ≤ 1 / ((k*t).totient:ℝ) := by
  have u := Nat.totient_pos.mpr (Nat.mul_pos v p)
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast phi_upper k t)

set_option maxHeartbeats 950000 in
theorem charge_diff (v : 0 < k) (p : 0 < t) (l : large Z t) (z : 0 < Z) :
    1 / ((k*t).totient:ℝ) - 1 / ((k.totient:ℝ)*t) ≤
      tariff k t * (tau t/Z) := by
  have h := Nat.totient_pos.mpr v
  have j := Nat.totient_pos.mpr (Nat.mul_pos v p)
  have ee : ((k:ℕ).totient:ℝ) * t.totient ≤ ((k*t).totient:ℝ) := by
    exact_mod_cast Nat.totient_super_multiplicative k t
  calc
    _ ≤ 1 / ((k*t).totient:ℝ) * (((t:ℝ)-t.totient)/t) := by
      field_simp
      linarith
    _ ≤ tariff k t * (tau t/Z) := by
      have d : (0:ℝ) ≤ (t:ℝ)-t.totient := sub_nonneg.mpr (Nat.cast_le.mpr (Nat.totient_le t))
      apply mul_le_mul (charge_cap v p) _ (by positivity) (tariff_nn k t)
      rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div]
      exact phi_difference p l z

end
end R124.Paper.Bad
end

-- R124Port.RecenterPoint
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}
variable {A B : ℕ}

set_option maxHeartbeats 950000 in
def miss (t n : ℕ) : ℝ := if t.Coprime n then 0 else 1
set_option maxHeartbeats 950000 in
def pay (a : ℤ) (k t m n : ℕ) : ℝ :=
  if k ∣ rem a m n then 1/(t:ℝ) else 0
set_option maxHeartbeats 950000 in
def localCost (a : ℤ) (k t m n Z : ℕ) :=
  miss t n * pay a k t m n + tariff k t * (tau t/Z + miss t n + miss t m)

set_option maxHeartbeats 950000 in
def uniform (k m n : ℕ) : ℂ :=
  if m.Coprime k ∧ n.Coprime k then 1/(k.totient:ℂ) else 0
set_option maxHeartbeats 950000 in
def discrepancy (a : ℤ) (k m n : ℕ) : ℂ := hit n k a m - uniform k m n
set_option maxHeartbeats 950000 in
def centeredAt (a : ℤ) (k t m n : ℕ) : ℂ :=
  if n.Coprime (k*t) then center n k t a m else 0
set_option maxHeartbeats 950000 in
def mismatch (a : ℤ) (k t m n : ℕ) : ℂ :=
  discrepancy a (k*t) m n - centeredAt a k t m n - discrepancy a k m n / t

set_option maxHeartbeats 950000 in
theorem miss_nn (t n : ℕ) : 0 ≤ miss t n := by unfold miss;split <;> simp
set_option maxHeartbeats 950000 in
theorem pay_nn (a : ℤ) (k t m n : ℕ) : 0 ≤ pay a k t m n := by
  unfold pay;split <;> positivity

set_option maxHeartbeats 950000 in
theorem miss_cap (e : ¬(m.Coprime t ∧ n.Coprime t)) :
    1 ≤ tau t / Z + miss t n + miss t m := by
  have a : 0 ≤ tau t / Z := by unfold tau;positivity
  unfold miss
  rw [not_and_or] at e
  rcases e with b|b <;> rw [ite_eq_right (mt Nat.Coprime.symm b)] <;> split <;> linarith

set_option maxHeartbeats 950000 in
theorem norm_uniform (v : 0 < k) (p : 0 < t) (l : large Z t) (z : 0 < Z) (m n : ℕ) :
    ‖uniform k m n / t - uniform (k*t) m n‖ ≤
    tariff k t * (tau t/Z + miss t n + miss t m) := by
  have u := tariff_nn k t
  have e : 0 ≤ tau t/Z + miss t n + miss t m := add_nonneg (add_nonneg (div_nonneg (tau_nn _) (by positivity)) (miss_nn _ _)) (miss_nn _ _)
  have w : m.Coprime (k*t) ∧ n.Coprime (k*t) ↔
      (m.Coprime k ∧ n.Coprime k) ∧ (m.Coprime t ∧ n.Coprime t) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right];tauto
  simp only [uniform, w]
  by_cases h : m.Coprime k ∧ n.Coprime k
  · rw [ite_eq_left h]
    by_cases r : m.Coprime t ∧ n.Coprime t
    · rw [ite_eq_left ⟨h,r⟩]
      have b : (1:ℂ) / k.totient / t - 1/(k*t).totient =
          Complex.ofReal (1/((k.totient:ℝ)*t)-1/((k*t).totient:ℝ)) := by push_cast; ring
      rw [b,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (charge_le v p))]
      exact (charge_diff v p l z).trans
        (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (miss_nn _ _)).trans
          (le_add_of_nonneg_right (miss_nn _ _))) u)
    · rw [ite_eq_right (fun j => r j.2),sub_zero,norm_div,norm_div,norm_one,
        Complex.norm_natCast,Complex.norm_natCast,div_div]
      refine (charge_le v p).trans ((charge_cap v p).trans (le_mul_of_one_le_right u (miss_cap r)))
  · rw [ite_eq_right h,ite_eq_right (fun j => h j.1),zero_div,sub_zero,norm_zero]
    exact mul_nonneg u e

set_option maxHeartbeats 950000 in
theorem norm_center (c : k.Coprime a.natAbs) (d : t.Coprime a.natAbs) (m n : ℕ) :
    ‖hit n (k*t) a m - centeredAt a k t m n - hit n k a m / t‖ ≤
    miss t n * pay a k t m n := by
  by_cases q : n.Coprime (k*t)
  · rw [centeredAt,ite_eq_left q,center,sub_sub_cancel,sub_self,norm_zero]
    exact mul_nonneg (miss_nn _ _) (pay_nn _ _ _ _ _)
  have b : ¬(k*t:ℕ) ∣ rem a m n :=
    fun e => q (rem_unit e (Nat.coprime_mul_iff_left.mpr ⟨c,d⟩)).2
  simp only [centeredAt,ite_eq_right q,hit,←rem_dvd,ite_eq_right b,sub_zero,zero_sub,norm_neg,pay]
  split
  · rename_i h
    have r : ¬t.Coprime n := fun e =>
      q (Nat.coprime_mul_iff_right.mpr ⟨(rem_unit h c).2,e.symm⟩)
    rw [miss,ite_eq_right r,one_mul,norm_div,norm_one,Complex.norm_natCast]
  · simp

set_option maxHeartbeats 950000 in
theorem mismatch_le (c : k.Coprime a.natAbs) (d : t.Coprime a.natAbs)
    (v : 0 < k) (p : 0 < t) (l : large Z t) (z : 0 < Z) (m n : ℕ) :
    ‖mismatch a k t m n‖ ≤ localCost a k t m n Z := by
  have e : mismatch a k t m n =
      (hit n (k*t) a m - centeredAt a k t m n - hit n k a m / t) +
      (uniform k m n / t - uniform (k*t) m n) := by
    unfold mismatch discrepancy;ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_center c d m n) (norm_uniform v p l z m n))

end
end R124.Paper.Bad
end

-- R124Port.RecenterTotal
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}
variable {A B : ℕ}

set_option maxHeartbeats 950000 in
theorem sum_miss (h : ∀ n ∈ I, 0 < n ∧ n ≤ X) (p : 0 < t)
    (l : large Z t) (z : 0 < Z) :
    ∑ n ∈ I, miss t n ≤ (X:ℝ)*(tau t/Z) := by
  have eq (n : ℕ) : miss t n = (if ¬t.Coprime n then 1 else 0) := by
    simp [miss]
  simp_rw [eq]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,←mul_div_assoc,mul_comm (X:ℝ)]
  exact missing h p l z

set_option maxHeartbeats 950000 in
theorem sum_pay (b : ∀ m ∈ J, 0 < m ∧ m ≤ 2*M)
    (d : k.Coprime a.natAbs) (v : 0 < k) (e : k ≤ M) (t n : ℕ) :
    ∑ m ∈ J, pay a k t m n ≤ (3:ℝ)*M*tariff k t := by
  by_cases tp : 0 < t
  · have m (u : ℕ) (h : u ∈ {m ∈ J | k ∣ rem a m n}) : k ∣ rem a n u := by
      rw [rem_eq,mul_comm,←rem_eq]
      exact (mem_filter.mp h).2
    have c := Block.close_count (I:={m ∈ J | k ∣ rem a m n})
      (fun i h => (b i (mem_filter.mp h).1).2) (fun i h j r => same_mod (m i h) (m j r) d)
      v le_rfl e
    unfold pay
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right c (show 0 ≤ 1/(t:ℝ) by positivity)).trans ?_
    rw [show 3*(M:ℝ)/k * (1/t) = 3*(M:ℝ)*(1/(k*t)) by ring]
    exact mul_le_mul_of_nonneg_left (tariff_ge v tp) (by positivity)
  · simp [pay,show t=0 by omega,tariff]

set_option maxHeartbeats 950000 in
theorem miss_pay (h : ∀ n ∈ I, 0 < n ∧ n ≤ 2*U) (b : ∀ m ∈ J, 0 < m ∧ m ≤ 2*M)
    (d : k.Coprime a.natAbs) (v : 0 < k) (e : k ≤ M)
    (p : 0 < t) (l : large Z t) (z : 0 < Z) :
    ∑ m ∈ J, ∑ n ∈ I, miss t n * pay a k t m n ≤
      6*(U:ℝ)*M*tariff k t*(tau t/Z) := by
  rw [sum_comm]
  have f := tariff_nn k t
  have c := mul_le_mul_of_nonneg_right (sum_miss h p l z) (by positivity : 0 ≤ 3*M*tariff k t)
  refine le_trans ?_ (c.trans_eq (by push_cast;ring))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_pay b d v e t i) (miss_nn _ _)

set_option maxHeartbeats 950000 in
theorem miss_both (h : ∀ n ∈ I, 0 < n ∧ n ≤ X) (b : ∀ m ∈ J, 0 < m ∧ m ≤ A)
    (p : 0 < t) (l : large Z t) (z : 0 < Z) :
    ∑ m ∈ J, ∑ n ∈ I, (tau t/Z + miss t n + miss t m) ≤
      3*(X:ℝ)*A*(tau t/Z) := by
  have h1 : (#I:ℝ) ≤ X := Nat.cast_le.mpr (all_card h)
  have h2 : (#J:ℝ) ≤ A := Nat.cast_le.mpr (all_card b)
  have a : 0 ≤ tau t/Z := div_nonneg (tau_nn _) (by positivity)
  have d : 0 ≤ ∑ n ∈ I, miss t n := sum_nonneg fun _ _ => miss_nn _ _
  have r : 0 ≤ ∑ m ∈ J, miss t m := sum_nonneg fun _ _ => miss_nn _ _
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have i := mul_le_mul h1 (sum_miss b p l z) r (Nat.cast_nonneg X)
  have j := mul_le_mul h2 (sum_miss h p l z) d (Nat.cast_nonneg A)
  have w := mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 a) (by positivity) (Nat.cast_nonneg A)
  linarith only [i,j,w]

set_option maxHeartbeats 950000 in
theorem mismatch_total (h : ∀ n ∈ I, 0 < n ∧ n ≤ 2*U) (b : ∀ m ∈ J, 0 < m ∧ m ≤ 2*M)
    (d : k.Coprime a.natAbs) (c : t.Coprime a.natAbs) (v : 0 < k) (e : k ≤ M)
    (p : 0 < t) (l : large Z t) (z : 0 < Z) :
    ∑ m ∈ J, ∑ n ∈ I, ‖mismatch a k t m n‖ ≤
      18*(U:ℝ)*M*tariff k t*(tau t/Z) := by
  refine (sum_le_sum (fun m _ => sum_le_sum fun n _ => mismatch_le d c v p l z m n)).trans ?_
  simp only [localCost,sum_add_distrib,←mul_sum]
  have u := miss_pay h b d v e p l z
  have g := mul_le_mul_of_nonneg_left (miss_both h b p l z) (tariff_nn k t)
  simp only [sum_add_distrib] at g
  push_cast at g
  linarith only [u,g]

end
end R124.Paper.Bad
end

-- R124Port.RecenterVariance
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}
variable {A B : ℕ}
open Moment
variable {f : ℕ → ℂ}

set_option maxHeartbeats 950000 in
theorem as_class (v : 0 < k) (g : m.Coprime k) (d : k.Coprime a.natAbs) :
    ∃ r ∈ units k, ∀ n : ℕ, k ∣ rem a m n ↔ n % k=r := by
  obtain ⟨w,p⟩ := lift_one a v g
  have h (n : ℕ) : k ∣ rem a m n ↔ n % k=w % k := by
    rw [rem_dvd,mul_comm (n:ℤ),class_eq g p]
    exact Int.modEq_iff_dvd.symm.trans Int.natCast_modEq_iff
  have t : k ∣ rem a m (w % k) := (h _).mpr (Nat.mod_mod _ _)
  exact ⟨_,unit_mem.mpr ⟨Nat.mod_lt _ v,(rem_unit t d).2⟩,h⟩

set_option maxHeartbeats 950000 in
def single (I : Finset ℕ) (f : ℕ → ℂ) (a : ℤ) (k m : ℕ) :=
  ∑ n ∈ I, f n * discrepancy a k m n

set_option maxHeartbeats 950000 in
theorem norm_single (v : 0 < k) (d : k.Coprime a.natAbs) (m : ℕ) :
    ‖single I f a k m‖ ≤ ∑ r ∈ units k, if k ∣ rem a m r then
      ‖row I f k r - mean I f k‖ else 0 := by
  by_cases h : m.Coprime k
  · obtain ⟨r,p,b⟩ := as_class v h d
    have p' := (b r).mpr (Nat.mod_eq_of_lt (unit_mem.mp p).1)
    have e : single I f a k m = row I f k r - mean I f k := by
      rw [single,Dispersion.defect]
      refine sum_congr rfl fun n _ => ?_
      simp only [discrepancy,hit,←rem_dvd,b,uniform]
      by_cases t : n.Coprime k
      · rw [ite_eq_left (And.intro h t),ite_eq_left t]
      · rw [ite_eq_right (fun j : m.Coprime k ∧ n.Coprime k => t j.2),ite_eq_right t,zero_div]
    rw [e,←sum_filter]
    exact single_le_sum (f:=fun r => ‖row I f k r - mean I f k‖)
      (fun r _ => norm_nonneg _) (mem_filter.mpr ⟨p,p'⟩)
  · have e : single I f a k m = 0 := by
      refine sum_eq_zero fun n _ => ?_
      have t : ¬k ∣ rem a m n := fun q => h (rem_unit q d).1
      simp [discrepancy,uniform,hit,←rem_dvd,t,h]
    rw [e,norm_zero]
    exact sum_nonneg fun _ _ => by split <;> simp

set_option maxHeartbeats 950000 in
theorem sum_rows (I : Finset ℕ) (f : ℕ → ℂ) (k : ℕ) :
    (∑ r ∈ units k, ‖row I f k r - mean I f k‖) ≤ Real.sqrt k * Real.sqrt (variance I f k) := by
  have a := sum_mul_sq_le_sq_mul_sq (units k) (fun _ => (1:ℝ))
    (fun r => ‖row I f k r - mean I f k‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one,unit_card] at a
  rw [←Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (a.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.totient_le _)) (var_nonneg _ _ _)))

set_option maxHeartbeats 950000 in
theorem sum_single (b : ∀ m ∈ J, 0 < m ∧ m ≤ 2*M)
    (d : k.Coprime a.natAbs) (v : 0 < k) (e : k ≤ M) :
    ∑ m ∈ J, ‖single I f a k m‖ ≤
      3*(M:ℝ) * ((Real.sqrt k)⁻¹ * Real.sqrt (variance I f k)) := by
  refine (sum_le_sum fun m _ => norm_single v d m).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ r ∈ units k, 3*(M:ℝ)/k * ‖row I f k r - mean I f k‖ := by
      refine sum_le_sum fun r _ => ?_
      have m (u : ℕ) (h : u ∈ {m ∈ J | k ∣ rem a m r}) : k ∣ rem a r u := by
        rw [rem_eq,mul_comm,←rem_eq]
        exact (mem_filter.mp h).2
      have c := Block.close_count (I:={m ∈ J | k ∣ rem a m r})
        (fun i h => (b i (mem_filter.mp h).1).2) (fun i h j t => same_mod (m i h) (m j t) d)
        v le_rfl e
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right c (norm_nonneg _)
    _ ≤ 3*(M:ℝ)/k * (Real.sqrt k * Real.sqrt (variance I f k)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rows I f k) (by positivity)
    _ = _ := by
      have q : 0 < (k:ℝ) := by positivity
      field_simp
      rw [Real.sq_sqrt q.le]

end
end R124.Paper.Bad
end

-- R124Port.RecenterSpread
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}
variable {A B : ℕ}
open Moment
variable {f : ℕ → ℂ}

namespace Block

set_option maxHeartbeats 950000 in
def spread (P : Block) (f : ℕ → ℂ) := ∑ k ∈ P.ks, Dispersion.weighted P.ns f 2 k

set_option maxHeartbeats 950000 in
theorem spread_nn (P : Block) (f : ℕ → ℂ) : 0 ≤ P.spread f :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (var_nonneg _ _ _)

set_option maxHeartbeats 950000 in
theorem mu (h : m ∈ Icc P.M (2*P.M)) : 0 < m ∧ m ≤ 2*P.M :=
  ⟨P.mp.trans_le (mem_Icc.mp h).1,(mem_Icc.mp h).2⟩

set_option maxHeartbeats 950000 in
theorem k_small (h : Shaped P x L) (t : k ∈ P.ks) : k ≤ P.M := by
  have e : 4 ≤ L := le_trans (by norm_num) h.xl
  have l : 4*(P.K:ℝ) ≤ P.M := by
    calc
      _ = (P.K:ℝ)*1*1*4 := by ring
      _ ≤ (P.K:ℝ)*P.R*P.S*L := by gcongr; exact h.r; exact h.s
      _ ≤ _ := h.low
  exact (P.k _ t).2.1.trans (by exact_mod_cast l)

set_option maxHeartbeats 950000 in
theorem slot_pos (h : z ∈ P.slots) : 0 < value z :=
  (Nat.mul_pos P.rp P.sp).trans_le (values h).1

set_option maxHeartbeats 950000 in
theorem slot_harmonic (P : Block) : ∑ z ∈ P.slots, (value z : ℝ)⁻¹ ≤ 4 := by
  have r := P.rp
  have s := P.sp
  have t (z : Slot) (h : z ∈ P.slots) : (value z:ℝ)⁻¹ ≤ ((P.R:ℝ)*P.S)⁻¹ := by
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (values h).1)
  refine (sum_le_card_nsmul _ _ _ t).trans ?_
  rw [nsmul_eq_mul,←div_eq_mul_inv,div_le_iff₀ (by positivity),←mul_assoc]
  exact_mod_cast P.slotCount

set_option maxHeartbeats 950000 in
theorem k_harmonic (P : Block) : (∑ k ∈ P.ks, ((Real.sqrt k)⁻¹)^2) ≤ 4 := by
  have pos := P.kp
  have t (k : ℕ) (hk : k ∈ P.ks) : ((Real.sqrt k)⁻¹)^2 ≤ 1/(P.K:ℝ) := by
    rw [inv_pow,Real.sq_sqrt (by positivity),← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (P.k _ hk).1)
  refine (sum_le_card_nsmul _ _ _ t).trans ?_
  rw [nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact_mod_cast P.k_card

set_option maxHeartbeats 950000 in
theorem spread_le (P : Block) (f : ℕ → ℂ) :
    ∑ k ∈ P.ks, (Real.sqrt k)⁻¹ * (tau k * Real.sqrt (variance P.ns f k)) ≤
      2 * Real.sqrt (P.spread f) := by
  have t := sum_mul_sq_le_sq_mul_sq P.ks (fun k => (Real.sqrt k)⁻¹)
    (fun k => tau k * Real.sqrt (variance P.ns f k))
  simp only [mul_pow,Real.sq_sqrt (var_nonneg _ _ _)] at t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (P.spread_nn _)]
  exact t.trans (mul_le_mul_of_nonneg_right (P.k_harmonic.trans_eq (by norm_num))
    (P.spread_nn f))

set_option maxHeartbeats 950000 in
theorem spread_cost (h : Shaped P x L) (f : ℕ → ℂ) :
    ∑ k ∈ P.ks, tau k *
      (∑ m ∈ Icc P.M (2*P.M), ‖single P.ns f P.a k m‖) ≤
      6*P.M*Real.sqrt (P.spread f) := by
  have t := mul_le_mul_of_nonneg_left (P.spread_le f) (by positivity : 0 ≤ 3*(P.M:ℝ))
  refine le_trans ?_ (t.trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  exact (mul_le_mul_of_nonneg_left (sum_single (I:=P.ns) (f:=f) (fun _ m => mu m)
    (P.k _ hk).2.2 (kp' hk) (k_small h hk)) (tau_nn k)).trans_eq (by ring)
end Block

end
end R124.Paper.Bad
end

-- R124Port.RecenterBudget
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}
variable {A B : ℕ}
open Moment
variable {f : ℕ → ℂ}

set_option maxHeartbeats 950000 in
theorem harmonic_nonneg (k : ℕ) : 0 ≤ harmonicWeight 2 k := by
  unfold harmonicWeight;positivity

set_option maxHeartbeats 950000 in
theorem harmonic_le {Q : ℕ} (p : I ⊆ box Q) :
    (∑ k ∈ I, harmonicWeight 2 k) ≤ ht Q^4 :=
  (sum_le_sum_of_subset_of_nonneg p (fun _ _ _ => harmonic_nonneg _)).trans (moment_tau Q 2)

set_option maxHeartbeats 950000 in
theorem harmonic_mul (r s : ℕ) : harmonicWeight 2 (r*s) ≤ harmonicWeight 2 r * harmonicWeight 2 s := by
  unfold harmonicWeight
  rw [div_mul_div_comm,←mul_pow,Nat.cast_mul]
  gcongr
  exact_mod_cast tau_mul r s

namespace Block

set_option maxHeartbeats 950000 in
theorem small_slot (p : z ∈ P.slots) : value z ≤ P.Y :=
  (values p).2.1.trans (Nat.le_add_left _ _)

set_option maxHeartbeats 950000 in
theorem weighted_slots (P : Block) :
    ∑ z ∈ P.slots, harmonicWeight 2 (value z) ≤ ht P.Y^8 := by
  have r : P.rs ⊆ box P.Y := by
    intro j e
    have u := (P.r _ e).2.1
    have s := Nat.le_mul_of_pos_right (4*P.R) P.sp
    exact mem_Icc.mpr ⟨rp' e,(show j ≤ 4*P.R*P.S by omega).trans (Nat.le_add_left _ _)⟩
  have s : P.ss ⊆ box P.Y := by
    intro j e
    have u := (P.s _ e).2.1
    have t := Nat.mul_le_mul_right P.S (show 2 ≤ 4*P.R by have := P.rp;omega)
    exact mem_Icc.mpr ⟨sp' e,(u.trans t).trans (Nat.le_add_left _ _)⟩
  have w := mul_le_mul (harmonic_le r) (harmonic_le s)
    (sum_nonneg fun _ _ => harmonic_nonneg _) (by positivity)
  rw [←pow_add,sum_mul_sum] at w
  rw [slots,sum_product]
  exact (sum_le_sum fun i _ => sum_le_sum fun j _ => harmonic_mul i j).trans w

set_option maxHeartbeats 950000 in
theorem row_cost (h : Shaped P x L) (i : k ∈ P.ks) (j : z ∈ P.slots) :
    tau k * (∑ m ∈ Icc P.M (2*P.M), ∑ n ∈ P.ns, ‖mismatch P.a k (value z) m n‖) ≤
    18*(P.U:ℝ)*P.M/P.Z * (harmonicWeight 2 k * harmonicWeight 2 (value z)) := by
  have p := mismatch_total (U:=P.U) (fun _ q => mem_Icc.mp (n_box q)) (fun _ q => mu q)
    (P.k _ i).2.2 (values j).2.2.2 (kp' i) (k_small h i) (slot_pos j)
    (values j).2.2.1 P.zp'
  exact (mul_le_mul_of_nonneg_left p (tau_nn k)).trans_eq (by
    unfold tariff tau harmonicWeight;ring)

set_option maxHeartbeats 950000 in
theorem total_cost (h : Shaped P x L) :
    ∑ k ∈ P.ks, ∑ z ∈ P.slots,
      tau k * (∑ m ∈ Icc P.M (2*P.M), ∑ n ∈ P.ns, ‖mismatch P.a k (value z) m n‖) ≤
      18*x/P.Z * ht P.Y^12 := by
  have s : P.ks ⊆ box P.Y := fun i hi => mem_Icc.mpr ⟨kp' hi,k_cap hi⟩
  have w := mul_le_mul (harmonic_le s) P.weighted_slots
    (sum_nonneg fun _ _ => harmonic_nonneg _) (by positivity)
  rw [←pow_add,sum_mul_sum] at w
  rw [h.eq,←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  exact sum_le_sum fun j hj => row_cost h hi hj

end Block

end
end R124.Paper.Bad
end

-- R124Port.RecenterSum
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}
variable {A B : ℕ}
open Moment
variable {f : ℕ → ℂ}

set_option maxHeartbeats 950000 in
abbrev Kernel := ℕ → ℕ → ℕ → ℕ → ℂ
variable {H G : Kernel}

set_option maxHeartbeats 950000 in
def multTerm (c : Coeff) (β : ℕ → ℕ → ℂ) (k : ℕ) (z : Slot) (m : ℕ) :=
  (tau k:ℂ)*β m k*(c.middle k z.1*c.last z.2)

set_option maxHeartbeats 950000 in
def contract (P : Block) (c : Coeff) (β : ℕ → ℕ → ℂ) (H : Kernel) :=
  ∑ k ∈ P.ks, ∑ z ∈ P.slots, ∑ m ∈ Icc P.M (2*P.M),
    multTerm c β k z m * ∑ n ∈ P.ns, c.base n * H k (value z) m n

set_option maxHeartbeats 950000 in
def actual (P : Block) (c : Coeff) (β : ℕ → ℕ → ℂ) :=
  contract P c β (fun k t => discrepancy P.a (k*t))
set_option maxHeartbeats 950000 in
def coarse (a : ℤ) (k t m n : ℕ) := discrepancy a k m n / t

set_option maxHeartbeats 950000 in
theorem contract_sub (P : Block) (c : Coeff) (β : ℕ → ℕ → ℂ) (H G : Kernel) :
    contract P c β (fun k t m n => H k t m n - G k t m n) =
      contract P c β H - contract P c β G := by
  simp only [contract,mul_sub,sum_sub_distrib]

set_option maxHeartbeats 950000 in
theorem multTerm_cap (c : Coeff) (h : Bounded β) (k : ℕ) (z : Slot) (m : ℕ) :
    ‖multTerm c β k z m‖ ≤ tau k := by
  rw [multTerm,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (tau_nn _)]
  exact (mul_le_of_le_one_right (mul_nonneg (tau_nn _) (norm_nonneg _))
    ((mul_le_of_le_one_right (norm_nonneg _) (c.h3 _)).trans (c.h2 _ _))).trans
      (mul_le_of_le_one_right (tau_nn _) (h _ _))

set_option maxHeartbeats 950000 in
theorem norm_contract (P : Block) (c : Coeff) (h : Bounded β) (H : Kernel) :
    ‖contract P c β H‖ ≤ ∑ k ∈ P.ks, ∑ z ∈ P.slots, tau k *
      (∑ m ∈ Icc P.M (2*P.M), ‖∑ n ∈ P.ns, c.base n * H k (value z) m n‖) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => (norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (multTerm_cap c h _ _ _) (norm_nonneg _)

set_option maxHeartbeats 950000 in
theorem contract_mismatch (c : Coeff) (h : Bounded β) (q : Shaped P x L) :
    ‖contract P c β (mismatch P.a)‖ ≤ 18*x/P.Z * ht P.Y^12 := by
  refine (norm_contract P c h _).trans (le_trans ?_ (Block.total_cost q))
  refine sum_le_sum fun k _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (tau_nn _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (c.h1 n)

set_option maxHeartbeats 950000 in
theorem contract_coarse (c : Coeff) (h : Bounded β) (q : Shaped P x L) :
    ‖contract P c β (coarse P.a)‖ ≤ 24*P.M*Real.sqrt (P.spread c.base) := by
  have r := mul_le_mul_of_nonneg_right P.slot_harmonic
    (show 0 ≤ ∑ k ∈ P.ks, tau k * (∑ m ∈ Icc P.M (2*P.M),
      ‖single P.ns c.base P.a k m‖) from sum_nonneg fun _ _ =>
        mul_nonneg (tau_nn _) (sum_nonneg fun _ _ => norm_nonneg _))
  have u := mul_le_mul_of_nonneg_left (Block.spread_cost q c.base) (by norm_num : (0:ℝ) ≤ 4)
  refine (norm_contract P c h _).trans (le_trans ?_ (r.trans (u.trans_eq (by ring))))
  rw [sum_mul_sum,sum_comm (s:=P.slots)]
  refine sum_le_sum fun k _ => ?_
  refine sum_le_sum fun z _ => ?_
  simp only [coarse,←mul_div_assoc, ←sum_div, norm_div,Complex.norm_natCast, single]
  exact le_of_eq (by ring)

set_option maxHeartbeats 950000 in
theorem contract_center (P : Block) (c : Coeff) (β : ℕ → ℕ → ℂ) :
    contract P c β (centeredAt P.a) = bilinear P c β := by
  unfold contract bilinear
  rw [sum_comm (s:=Icc P.M (2*P.M))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [term,Coeff.amplitude,Block.rows,sum_filter,sum_product]
  rw [sum_comm (s:=P.ns)]
  simp only [mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun n _ => ?_
  simp only [Coeff.response,Coeff.combined,centeredAt,multTerm]
  unfold value
  by_cases e : n.Coprime (k*(z.1*z.2))
  · erw [ite_eq_left e,ite_eq_left e];ring
  · erw [ite_eq_right e,ite_eq_right e];ring

set_option maxHeartbeats 950000 in
theorem change_center (P : Block) (c : Coeff) (β : ℕ → ℕ → ℂ) :
    actual P c β - bilinear P c β = contract P c β (mismatch P.a) + contract P c β (coarse P.a) := by
  rw [actual,←contract_center,←contract_sub]
  exact (sub_add_cancel (contract P c β (fun k t m n =>
    discrepancy P.a (k*t) m n - centeredAt P.a k t m n)) (contract P c β (coarse P.a))).symm.trans
      (by rw [←contract_sub]; rfl)

end
end R124.Paper.Bad
end

-- R124Port.RecenterResult
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}
variable {q : UnitRow × UnitRow}

variable {β : ℕ → ℕ → ℂ} {c : Coeff}
variable {A B : ℕ}
open Moment
variable {f : ℕ → ℂ}

set_option maxHeartbeats 950000 in
theorem progression (h : Input) (e : 0 < ε) (e' : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Block, P.a ≠ 0 → Shaped P x (x^ε) → (P.Z:ℝ)^2 ≤ x^ε →
    ∀ (c : Coeff) (β : ℕ → ℕ → ℂ), Bounded β →
    ‖actual P c β‖ ≤ Real.sqrt (4000000*x * P.Y * ht P.Y^133 / P.Z)
      + 18*x/P.Z * ht P.Y^12 + 24*P.M*Real.sqrt (P.spread c.base) := by
  filter_upwards [result h e e'] with x w
  intro P a q z c β b
  have p := P.zp'
  have g := Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).mpr (w P a q z c β b))
  calc
    _ = ‖bilinear P c β + (actual P c β - bilinear P c β)‖ := by rw [add_sub_cancel]
    _ ≤ _ := by
      rw [change_center,add_assoc (Real.sqrt _)]
      exact (norm_add_le _ _).trans (add_le_add g ((norm_add_le _ _).trans
        (add_le_add (contract_mismatch c b q) (contract_coarse c b q))))

variable {D : ℝ}

set_option maxHeartbeats 950000 in
theorem budget_saving (q : Shaped P x L) (d : 1 ≤ D)
    (s : (P.Y:ℝ)*ht P.Y^133*D^2 ≤ x*P.Z)
    (v : P.spread f ≤ ((P.U:ℝ)/D)^2) :
    Real.sqrt (4000000*x * P.Y * ht P.Y^133 / P.Z)
      + 18*x/P.Z * ht P.Y^12 + 24*P.M*Real.sqrt (P.spread f) ≤ 2042*x/D := by
  have p := P.zp'
  have t := P.mp
  have u := P.up'
  have dx : 0 < x := by rw [q.eq];positivity
  have g : 0 < D := zero_lt_one.trans_le d
  have o : 1 ≤ ht P.Y := ht_ge _
  have a : Real.sqrt (4000000*x * P.Y * ht P.Y^133 / P.Z) ≤ 2000*x/D := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left s (show 0 ≤ x by positivity)]
  have h : ht P.Y^12*D ≤ (P.Z:ℝ) := by
    have y : x ≤ P.Y := q.eq.le.trans P.xy
    apply le_of_mul_le_mul_left _ dx
    refine le_trans ?_ s
    rw [←mul_assoc]
    exact mul_le_mul (mul_le_mul y (pow_le_pow_right₀ o (by decide)) (by positivity)
      (by positivity)) (le_self_pow₀ d (by decide)) g.le (by positivity)
  have b : 18*x/P.Z * ht P.Y^12 ≤ 18*x/D := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) g]
    linarith only [mul_le_mul_of_nonneg_left h dx.le]
  have c : 24*P.M*Real.sqrt (P.spread f) ≤ 24*x/D := by
    rw [q.eq]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,v⟩)
      (by positivity : 0 ≤ (24:ℝ)*P.M)).trans_eq (by ring)
  exact (add_le_add (add_le_add a b) c).trans_eq (by ring)

set_option maxHeartbeats 950000 in
theorem savings (h : Input) (e : 0 < ε) (e' : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Block, P.a ≠ 0 → Shaped P x (x^ε) → (P.Z:ℝ)^2 ≤ x^ε →
    ∀ (c : Coeff) (β : ℕ → ℕ → ℂ), Bounded β →
    ∀ D : ℝ, 1 ≤ D → (P.Y:ℝ)*ht P.Y^133*D^2 ≤ x*P.Z →
      P.spread c.base ≤ ((P.U:ℝ)/D)^2 → ‖actual P c β‖ ≤ 2042*x/D := by
  filter_upwards [progression h e e'] with x w
  intro P a q z c β b D d s v
  exact (w P a q z c β b).trans (budget_saving q d s v)

end
end R124.Paper.Bad
end

-- R124Port.CutWheel
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment Bad
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}

set_option maxHeartbeats 1200000 in
def LambdaBound (N k : ℕ) (C : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ N → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    ∀ v : ℝ, |v| ≤ (N:ℝ)^k →
      ∀ t : ℕ, t ≤ N → ‖initial (tw (Wedge.mangoldt N) χ) v t‖ ≤ C * Real.sqrt t

set_option maxHeartbeats 1200000 in
theorem lambda_bound (hg : Center.PrimitiveGRH) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, LambdaBound N k (C*(Real.log N)^2) := by
  obtain ⟨D,p,h⟩ := Twist.sharp hg
  refine ⟨D*(k+4:ℝ)^2,by positivity,?_⟩
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 8,lt.eventually_ge_atTop 1] with N y l
  change 1 ≤ Real.log N at l
  intro q pq qn χ r v hv t ht
  have w : extAtom (tw (Wedge.mangoldt N) χ) v = Twist.coeff χ v := by
    funext n
    by_cases z : 0 < n
    · simp only [extAtom,ite_eq_left z,tw,Wedge.mangoldt,tone,Twist.coeff,
        GoldbachSmoothing.twistedCoefficient,Pi.mul_apply]
      ring
    rw [extAtom,ite_eq_right z,exact_coeff χ v _ (by omega)]
  rw [to_range,w,startSum]
  by_cases a : t ≤ 1
  · rw [sum_eq_zero (fun i hi => exact_coeff χ v i (by have := mem_range.mp hi;omega)),norm_zero]
    positivity
  have _ : NeZero q := ⟨pq.ne'⟩
  have b := h _ χ v t (by omega)
  simp only [Goldbach.principalFlag,ite_eq_right r,zero_mul,sub_zero] at b
  have z := large_height y l qn hv (show 1 ≤ t by omega) ht
  have o := Twist.height_one q v (show 1 ≤ (t:ℝ) by exact_mod_cast (show 1 ≤ t by omega))
  refine b.trans ?_
  rw [show D*(k+4:ℝ)^2*Real.log N^2*Real.sqrt t =
    D*Real.sqrt t*((k+4:ℝ)*Real.log N)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans o) z 2)
    (by positivity)

set_option maxHeartbeats 1200000 in
theorem discrepancy_wheel (Z t : ℕ) :
    ∀ n ∈ box t, ‖wheel 1 1 Z n - bigWheel 1 1 Z n‖ ≤
      if n ∈ highPowers t then Real.log t else 0 := by
  intro n hn
  obtain ⟨p,b⟩ := mem_Icc.mp hn
  have c : 1 ≤ (t:ℝ) := by exact_mod_cast p.trans b
  have e := Real.log_nonneg c
  by_cases x : wheel 1 1 Z n = bigWheel 1 1 Z n
  · rw [x,sub_self,norm_zero]
    split <;> simp [e]
  have d : Λ n ≠ 0 := fun a => x (by simp [wheel,bigWheel,a])
  have r : ¬n.Prime := by
    intro pr
    have z : rough Z 1 1 n ↔ Z^1 < n^1 := by simp [rough,pr.ne_one,pr.pos,pr.minFac_eq]
    exact x (by simp [wheel,bigWheel,z])
  rw [ite_eq_left (mem_highPowers b (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp d) r)]
  have y := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
  have z := (ArithmeticFunction.vonMangoldt_le_log (n:=n)).trans
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr b))
  unfold wheel bigWheel
  split_ifs <;> simp [abs_of_nonneg y,e,z]

set_option maxHeartbeats 1200000 in
theorem powers_price (ht : t ≤ N) (l : 1 ≤ Real.log N) :
    (#(highPowers t) : ℝ)*Real.log N ≤ 2*Real.sqrt t*(Real.log N)^2 := by
  have o : #(highPowers t) ≤ Nat.sqrt t*Nat.log 2 t := by
    unfold highPowers;exact card_image_le.trans_eq (by rw [card_product,card_box,card_box])
  have u : (Nat.sqrt t : ℝ) ≤ Real.sqrt t := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [pow_two];exact_mod_cast Nat.sqrt_le t
  have b : (Nat.log 2 t:ℝ) ≤ 2*Real.log N := by
    refine le_trans (Nat.cast_le.mpr (Nat.log_mono_right ht)) ?_
    have r := Real.natLog_le_logb N 2
    rw [Nat.cast_ofNat,Real.logb,le_div_iff₀ (by positivity)] at r
    linarith only [r,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))]
  have g : (#(highPowers t):ℝ) ≤ (↑(Nat.sqrt t * Nat.log 2 t:ℕ):ℝ) := Nat.cast_le.mpr o
  rw [Nat.cast_mul] at g
  exact (mul_le_mul_of_nonneg_right (g.trans (mul_le_mul u b (by positivity)
    (by positivity))) (zero_le_one.trans l)).trans_eq (by ring)

end
end R124.Paper.Cut
end

-- R124Port.CutPrefix
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}

set_option maxHeartbeats 1200000 in
theorem big_eq (Z N t : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) :
    initial (tw (bigWheel 1 1 Z) χ) v t =
      initial (tw (Wedge.mangoldt N) χ) v t -
      initial (tw (Wedge.mangoldt N) χ) v (min Z t) := by
  have p : box (min Z t) = (box t).filter (fun i => i ≤ Z) := by
    ext i; simp [box,le_min_iff];tauto
  rw [initial,initial,initial,p,measureBlock,measureBlock,measureBlock,sum_filter,←sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases b : n ≤ Z
  · simp [tw,bigWheel,b,b.not_gt]
  simp [tw,bigWheel,b,lt_of_not_ge b,Wedge.mangoldt]

set_option maxHeartbeats 1200000 in
theorem wheel_extra (l : 1 ≤ Real.log N) (h : t ≤ N)
    (Z : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) :
    ‖initial (tw (wheel 1 1 Z) χ) v t - initial (tw (bigWheel 1 1 Z) χ) v t‖ ≤
      2*Real.sqrt t * Real.log N^2 := by
  simp only [initial,measureBlock,←sum_sub_distrib,tw,←sub_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ box t, if n ∈ highPowers t then Real.log N else 0 := by
      refine sum_le_sum fun n hn => ?_
      have p := (mem_Icc.mp hn).1
      have a := p.trans (mem_Icc.mp hn).2
      rw [norm_mul,tone_norm p,mul_one,norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
        ((discrepancy_wheel Z t _ hn).trans ?_)
      split
      · exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)
      exact le_rfl
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      refine le_trans ?_ (powers_price h l)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun _ hi => (mem_filter.mp hi).2))) (zero_le_one.trans l)

set_option maxHeartbeats 1200000 in
theorem wheel_bound (a : LambdaBound N k C) (p : 0 ≤ C)
    (l : 1 ≤ Real.log N) (h : t ≤ N) (h₀ : 0 < q) (h₁ : q ≤ N)
    (h₂ : χ ≠ 1) (y : |v| ≤ (N:ℝ)^k) (Z : ℕ) :
    ‖initial (tw (wheel 1 1 Z) χ) v t‖ ≤
      (2*C + 2*Real.log N^2)*Real.sqrt t := by
  have i := a q h₀ h₁ χ h₂ v y
  have j := (i _ ((min_le_right Z t).trans h)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_right _ _))) p)
  refine (norm_le_norm_sub_add _ (initial (tw (bigWheel 1 1 Z) χ) v t)).trans ?_
  have b : ‖initial (tw (bigWheel 1 1 Z) χ) v t‖ ≤ C*Real.sqrt t+C*Real.sqrt t := by
    rw [big_eq Z N]
    exact (norm_sub_le _ _).trans (add_le_add (i t h) j)
  exact (add_le_add (wheel_extra l h Z χ v) b).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem wheel_skip (h : t ≤ Z) (χ : DirichletCharacter ℂ q) (v : ℝ) :
    initial (tw (wheel 1 1 Z) χ) v t = 0 := by
  rw [initial,measureBlock]
  refine sum_eq_zero fun n hn => ?_
  have r : wheel 1 1 Z n = 0 := by
    by_cases u : n=1
    · simp [wheel,u]
    have y : ¬rough Z 1 1 n := by
      intro q
      have d := rough_big u q
      simp only [pow_one] at d
      exact d.not_ge ((mem_Icc.mp hn).2.trans h)
    simp [wheel,y]
  simp [tw,r]

set_option maxHeartbeats 1200000 in
theorem wheel_scaled (a : LambdaBound N k C) (p : 0 ≤ C)
    (l : 1 ≤ Real.log N) (h : t ≤ N) (h₀ : 0 < q) (h₁ : q ≤ N)
    (h₂ : χ ≠ 1) (y : |v| ≤ (N:ℝ)^k) (z : 0 < Z) :
    ‖initial (tw (wheel 1 1 Z) χ) v t‖ ≤
      ((2*C + 2*Real.log N^2)/Real.sqrt Z)*t := by
  by_cases u : t ≤ Z
  · rw [wheel_skip u,norm_zero];positivity
  refine (wheel_bound a p l h h₀ h₁ h₂ y Z).trans ?_
  have r : Real.sqrt Z ≤ Real.sqrt t :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_of_not_ge u))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left r
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))) (by positivity)

end
end R124.Paper.Cut
end

-- R124Port.CutLog
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}

variable {z : ℂ}

set_option maxHeartbeats 1200000 in
def mask (Z : ℕ) (f : ℕ → ℂ) := filtered 1 1 f Z
set_option maxHeartbeats 1200000 in
def logMul (f : ℕ → ℂ) (n : ℕ) := (Real.log n:ℂ)*f n

set_option maxHeartbeats 1200000 in
theorem log_identity (a : Law f z) (p : 0 < n) (Z : ℕ) :
    logMul (mask Z f) n = z * conv (wheel 1 1 Z) (mask Z f) n := by
  have q (d : ℕ) (hd : d ∈ n.divisors) :
      wheel 1 1 Z d * mask Z f (n/d) =
        if rough Z 1 1 n then (Λ d:ℂ)*f (n/d) else 0 := by
    simp only [split_factors p hd,wheel,mask,filtered]
    by_cases h : rough Z 1 1 d <;> simp [h,mul_ite]
  rw [conv,sum_congr rfl q]
  by_cases b : rough Z 1 1 n
  · simpa only [logMul,mask,filtered,ite_eq_left b] using a.2 n p
  simp [logMul,mask,filtered,b]

set_option maxHeartbeats 1200000 in
theorem boxes (f g : ℕ → ℂ) (v : ℝ) (t : ℕ) :
    initial (conv f g) v t =
    ∑ m ∈ box t, (g m*tone v m) * initial f v (t/m) := by
  rw [prefix_conv,wedge,sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have p := (mem_Icc.mp hm).1
  have e : box (t/m) = (box t).filter (fun d => d*m ≤ t) := by
    ext d
    simp only [mem_Icc,mem_filter,box,Nat.le_div_iff_mul_le p]
    have h := Nat.le_mul_of_pos_right d p
    omega
  rw [initial,measureBlock,e,sum_filter,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [tone_mul (mem_Icc.mp hd).1 p,cutPair]
  split <;> ring

set_option maxHeartbeats 1200000 in
theorem mask_bound (Z : ℕ) (h : ∀ n, ‖f n‖ ≤ 1) (m : ℕ) :
    ‖mask Z f m‖ ≤ 1 := by unfold mask filtered;split;exact h m;simp

set_option maxHeartbeats 1200000 in
theorem prices (a : LambdaBound N k C) (p : 0 ≤ C) (l : 1 ≤ Real.log N)
    (h : t ≤ N) (h₀ : 0 < q) (h₁ : q ≤ N) (h₂ : χ ≠ 1) (y : |v| ≤ (N:ℝ)^k)
    (u : 0 < Z) (b : ∀ n, ‖f n‖ ≤ 1) :
    ‖initial (tw (conv (wheel 1 1 Z) (mask Z f)) χ) v t‖ ≤
      (2*C+2*Real.log N^2)/Real.sqrt Z * t * (1+Real.log t) := by
  rw [tw_conv,boxes]
  let A := (2*C+2*Real.log N^2)/Real.sqrt Z
  have r : 0 ≤ A := by unfold A;positivity
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (TypeOne.harmonic t) (show 0 ≤ A*t by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have pm := (mem_Icc.mp hm).1
  rw [norm_mul,norm_mul,tone_norm pm,mul_one,tw,norm_mul]
  have f' := (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one (m:ZMod q))).trans
    (mask_bound Z b m)
  refine (mul_le_of_le_one_left (norm_nonneg _) f').trans ?_
  exact (wheel_scaled a p l ((Nat.div_le_self t m).trans h) h₀ h₁ h₂ y u).trans
    ((mul_le_mul_of_nonneg_left Nat.cast_div_le r).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
def price (C : ℝ) (N Z : ℕ) :=
  (2*C+2*Real.log N^2)/Real.sqrt Z * (1+Real.log N)
set_option maxHeartbeats 1200000 in
theorem price_nn (p : 0 ≤ C) (l : 1 ≤ Real.log N) (Z : ℕ) : 0 ≤ price C N Z := by
  unfold price;positivity

set_option maxHeartbeats 1200000 in
theorem log_bound (a : LambdaBound N k C) (p : 0 ≤ C) (l : 1 ≤ Real.log N)
    (h : t ≤ N) (h₀ : 0 < q) (h₁ : q ≤ N) (h₂ : χ ≠ 1) (y : |v| ≤ (N:ℝ)^k)
    (u : 0 < Z) (b : ∀ n, ‖f n‖ ≤ 1) (eq : Law f z) (z₁ : ‖z‖ ≤ 1) :
    ‖initial (tw (logMul (mask Z f)) χ) v t‖ ≤ price C N Z * t := by
  by_cases t₀ : t = 0
  · simp [t₀,initial,measureBlock,box]
  have e : initial (tw (logMul (mask Z f)) χ) v t =
      z * initial (tw (conv (wheel 1 1 Z) (mask Z f)) χ) v t := by
    rw [initial,measureBlock,initial,measureBlock,mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [tw,tw,log_identity eq (mem_Icc.mp hn).1]
    ring
  rw [e,norm_mul]
  refine ((mul_le_of_le_one_left (norm_nonneg _) z₁).trans
    (prices a p l h h₀ h₁ h₂ y u b)).trans ?_
  rw [price,mul_right_comm _ (t:ℝ)]
  have d : 0 < t := Nat.pos_of_ne_zero t₀
  gcongr

end
end R124.Paper.Cut
end

-- R124Port.CutWeight
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}
variable {z : ℂ} {u₀ : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
structure Data (f : ℕ → ℂ) (z : ℂ) : Prop where
  law : Law f z
  scalar : ‖z‖ ≤ 1
  cap : ∀ n, ‖f n‖ ≤ 1

set_option maxHeartbeats 1200000 in
theorem ones : Data (fun _ => 1) 1 :=
  ⟨simple_law, by simp, fun _ => by simp⟩

set_option maxHeartbeats 1200000 in
theorem signs : Data mob (-1) := by
  refine ⟨mob_law,by simp,fun n => ?_⟩
  rw [mob,Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

set_option maxHeartbeats 1200000 in
structure Attenuate (h : ℕ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ h n
  top : h 0 ≤ 2
  mono : Antitone h

set_option maxHeartbeats 1200000 in
theorem inverse : Attenuate ilWeight := ⟨ilWeight_pos,ilWeight_two,ilWeight_anti⟩
set_option maxHeartbeats 1200000 in
theorem constant (h : 0 ≤ L) (u : L ≤ 2) : Attenuate (fun _ => L) := ⟨fun _ => h,u,antitone_const⟩

set_option maxHeartbeats 1200000 in
def atom (Z : ℕ) (f : ℕ → ℂ) (u : ℕ → ℝ) (v : ℝ) (n : ℕ) :=
  tone v n * ((u n:ℂ) * logMul (mask Z f) n)
set_option maxHeartbeats 1200000 in
def part (s t : ℕ) (f : ℕ → ℂ) (n : ℕ) := if n ∈ Ioc s t then f n else 0

set_option maxHeartbeats 1200000 in
theorem scaled_sum (a : LambdaBound N k C) (p : 0 ≤ C) (l : 1 ≤ Real.log N)
    (h : t ≤ N) (h₀ : 0 < q) (h₁ : q ≤ N) (h₂ : χ ≠ 1) (y : |v| ≤ (N:ℝ)^k)
    (u : 0 < Z) (b : Data f z) (d : Attenuate u₀) :
    ‖∑ n ∈ box t, atom Z f u₀ v n * χ n‖ ≤ 2 * price C N Z * t := by
  let F := extAtom (tw (logMul (mask Z f)) χ) v
  have r := price_nn p l Z
  have c (j : ℕ) (hj : j ≤ t+1) : ‖startSum F j‖ ≤ price C N Z * t := by
    cases j with
    | zero => rw [startSum,range_zero,sum_empty,norm_zero];positivity
    | succ i =>
      have g : i ≤ t := by omega
      unfold F
      rw [←to_range]
      exact (log_bound a p l (g.trans h) h₀ h₁ h₂ y u b.cap b.law b.scalar).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g) r)
  have e := positive_sum F u₀ d.nn d.mono c
  have q₀ : (range (t+1)).filter (fun i => 0 < i) = box t := by
    ext i; simp only [mem_filter,mem_range,box,mem_Icc];omega
  have e₀ : (∑ n ∈ box t, atom Z f u₀ v n * χ n) =
      ∑ n ∈ range (t+1), (u₀ n:ℂ)*F n := by
    rw [←q₀,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [F,extAtom,tw,atom]
    split <;> ring
  rw [e₀,mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_right d.top (by positivity))

set_option maxHeartbeats 1200000 in
theorem segment (a : LambdaBound N k C) (p : 0 ≤ C) (l : 1 ≤ Real.log N)
    (h : t ≤ N) (h₀ : 0 < q) (h₁ : q ≤ N) (h₂ : χ ≠ 1) (y : |v| ≤ (N:ℝ)^k)
    (u : 0 < Z) (b : Data f z) (d : Attenuate u₀)
    (r : s ≤ t) (e : Ioc s t ⊆ I) :
    ‖∑ n ∈ I, part s t (atom Z f u₀ v) n * χ n‖ ≤ 4*price C N Z*N := by
  let F := atom Z f u₀ v
  have q₀ : I.filter (fun n => n ∈ Ioc s t) = Ioc s t := by
    ext i; exact mem_filter.trans (and_iff_right_of_imp (fun g => e g))
  have eq : (∑ n ∈ I, part s t F n * χ n) =
      (∑ n ∈ box t, F n*χ n) - ∑ n ∈ box s, F n*χ n := by
    simp only [part,ite_mul,zero_mul,←sum_filter,q₀,box_ioc]
    rw [eq_sub_iff_add_eq,add_comm,sum_Ioc_consecutive _ (Nat.zero_le _) r]
  rw [eq]
  have x := price_nn p l Z
  have w := scaled_sum a p l h h₀ h₁ h₂ y u b d
  have i := scaled_sum a p l (r.trans h) h₀ h₁ h₂ y u b d
  have v' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity : 0 ≤ 2*price C N Z)
  have j' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.trans h)) (by positivity : 0 ≤ 2*price C N Z)
  exact (norm_sub_le _ _).trans ((add_le_add (w.trans v') (i.trans j')).trans_eq (by ring))

end
end R124.Paper.Cut
end

-- R124Port.CutSmall
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}
variable {z : ℂ} {u₀ : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
theorem unit_row (h : 0 < q) (e : u ∈ units q) (p : 0 ≤ C)
    (b : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ n ∈ I, f n * χ n‖ ≤ C) :
    ‖row I f q u - Dispersion.mean I f q‖ ≤ C := by
  have _ : NeZero q := ⟨h.ne'⟩
  have d := Nat.totient_pos.mpr h
  apply le_of_mul_le_mul_left _ (show 0 < (q.totient:ℝ) by positivity)
  rw [←Complex.norm_natCast,←norm_mul,Roots.orthogonal e,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C ?_).trans ?_)
  · intro χ u
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (b χ (mem_erase.mp u).1)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card (erase_subset _ _)).trans_eq
    (card_univ.trans (chars_card _)))) p

set_option maxHeartbeats 1200000 in
theorem rough_support (n : ℕ) (pn : 0 < n)
    (a : atom Z f u₀ v n ≠ 0) : ∀ p, Nat.Prime p → p ∣ n → Z < p := by
  have h : rough Z 1 1 n := by
    by_contra e
    exact a (by simp [atom,logMul,mask,filtered,e])
  simpa only [pow_one] using (all_factors pn).mp h

set_option maxHeartbeats 1200000 in
theorem unit_of_hit (b : q ≤ Z) (p : 0 < q) (r : n ∈ Ioc s t)
    (a : atom Z f u₀ v n ≠ 0) (h : n % q=u) (y : u < q) : u.Coprime q := by
  have d : n ≡ u [MOD q] := h.trans (Nat.mod_eq_of_lt y).symm
  have w : n.Coprime q := by
    refine Nat.coprime_of_dvd fun j hj g e => ?_
    have c := rough_support n (show 0 < n by have := (mem_Ioc.mp r).1;omega) a j hj g
    exact c.not_ge ((Nat.le_of_dvd p e).trans b)
  exact d.gcd_eq.symm.trans w

set_option maxHeartbeats 1200000 in
theorem nonunit_row (b : q ≤ Z) (p : 0 < q)
    (h : ¬u.Coprime q) (y : u < q) :
    row I (part s t (atom Z f u₀ v)) q u = 0 := by
  unfold row
  refine sum_eq_zero fun n _ => ?_
  rw [part]
  split
  · rename_i e
    split
    · rename_i r
      exact by_contra fun a => h (unit_of_hit b p r a e y)
    exact rfl
  exact rfl

set_option maxHeartbeats 1200000 in
theorem small (a : LambdaBound N k C) (p : 0 ≤ C) (l : 1 ≤ Real.log N)
    (h : t ≤ N) (y : |v| ≤ (N:ℝ)^k) (u : 0 < Z)
    (b : Data f z) (d : Attenuate u₀)
    (r : s ≤ t) (e : Ioc s t ⊆ I) (c : B ≤ Z) (i : B ≤ N) :
    Small I (part s t (atom Z f u₀ v)) B (4*price C N Z*N)
      (Dispersion.mean I (part s t (atom Z f u₀ v))) := by
  have nn := price_nn p l Z
  refine ⟨by positivity,fun q h₀ h₁ x hx => ?_⟩
  by_cases g : x.Coprime q
  · rw [ite_eq_left g]
    exact unit_row h₀ (unit_mem.mpr ⟨hx,g⟩) (by positivity)
      (fun _ χ => segment a p l h h₀ (h₁.trans i) χ y u b d r e)
  rw [ite_eq_right g,nonunit_row (h₁.trans c) h₀ g hx,sub_zero,norm_zero]
  positivity

end
end R124.Paper.Cut
end
