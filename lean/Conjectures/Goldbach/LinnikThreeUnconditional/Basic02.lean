import Conjectures.Goldbach.LinnikThreeUnconditional.Basic01
import Conjectures.Goldbach.GrhProgressionError
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.LinnikThreeUnconditional.Models
import Conjectures.Goldbach.LinnikThreeUnconditional.Knot03
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic

-- R124Port.Doubling
section
namespace R124.Paper.Moment
open Local Finset
noncomputable section

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem step_lt (i : ℕ) : step i < 24 := Nat.mod_lt _ (by decide)

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem step_inj {i j : ℕ} (hi : i < 24) (hj : j < 24) (he : step i = step j) : i = j := by
  unfold step at he; omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem masks_move (x : ℕ) :
    lookup (x % 23205) = lookup ((2*x) % 23205) ∧
    ∀ i < 24, allowed (x % 23205) i = allowed ((2*x) % 23205) (step i) := by
  have e := rotation_all (x % 23205) (Nat.mod_lt _ (by decide))
  simp only [rotOK, Bool.and_eq_true, beq_iff_eq,List.all_eq_true,List.mem_range,
    Nat.mul_mod_mod] at e
  exact ⟨by unfold lookup; rw [e.1],e.2⟩

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem indices_move (x : ℕ) : indices (2*x) = (indices x).image step := by
  ext i
  simp only [indices,mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨hi,he⟩
    let j := (i+23) % 24
    have hj : j < 24 := by unfold j; omega
    have eq : step j = i := by unfold j step; omega
    exact ⟨j,⟨hj,by rwa [(masks_move x).2 j hj,eq]⟩,eq⟩
  · rintro ⟨j,⟨hj,h⟩,rfl⟩
    exact ⟨step_lt _,by rwa [← (masks_move x).2 j hj]⟩

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem step_on (x : ℕ) : Set.InjOn step ↑(indices x) := by
  intro i hi j hj
  exact step_inj (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

variable {a : Axis}

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem Good.double (h : Good a) {i : ℕ} (hi : i < 24) :
    points a (step i) = (points a i).image (fun y => (2*y) % a.p) := by
  have inj : Set.InjOn (fun y => (2*y) % a.p) ↑(points a i) := by
    intro x hx y hy e
    exact (Nat.ModEq.cancel_left_of_coprime h.odd.symm e).eq_of_lt_of_lt
      (mem_range.mp (h.sub i hx)) (mem_range.mp (h.sub i hy))
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn inj,h.size hi,h.size (step_lt i)])
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  rw [Nat.mul_mod_mod,← pow_succ']
  by_cases e : i = 23
  · rw [show i+24*k+1 = step i + 24*(k+1) by unfold step; omega]
    exact h.any _ _
  · rw [show i+24*k+1 = step i + 24*k by unfold step; omega]
    exact h.any _ _

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem Good.move_card (h : Good a) {i : ℕ} (hi : i < 24) (x : ℕ) :
    #(orbit a.p a.d (step i) (2*x)) = #(orbit a.p a.d i x) := by
  have m : (2*x) % a.p ∈ points a (step i) ↔ x % a.p ∈ points a i := by
    rw [h.double hi,mem_image]
    constructor
    · rintro ⟨y,hy,e⟩
      have z : y % a.p = x % a.p := Nat.ModEq.cancel_left_of_coprime h.odd.symm e
      rw [← z,Nat.mod_eq_of_lt (mem_range.mp (h.sub i hy))]
      exact hy
    · intro hx; exact ⟨x % a.p,hx,Nat.mul_mod_mod _ _ _⟩
  simp only [h.card hi,h.card (step_lt i),m]

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem Good.move_prob (h : Good a) (x : ℕ) :
    prob (indices (2*x)) a.p a.d (2*x) = prob (indices x) a.p a.d x := by
  rw [prob,indices_move,card_image_of_injOn (step_on x),sum_image (step_on x),prob]
  congr 2
  exact sum_congr rfl (fun i hi =>
    congrArg Nat.cast (h.move_card (mem_range.mp (mem_filter.mp hi).1) x))

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem contribution_move (x : ℕ) {rs : List Axis} (h : valid rs = true) (cs : List ℕ) :
    contribution (indices (2*x)) (2*x) (rs.map Axis.pair) cs =
    contribution (indices x) x (rs.map Axis.pair) cs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨ha,_,hr⟩ := valid_cons h
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [List.map_cons, Axis.pair,contribution,contribution,ha.move_prob,ih hr]

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem raw_double (x : ℕ) : w₀ (2*x) = w₀ x := by
  have t := contribution_move x axes_checked
  rw [axes_eq] at t
  unfold w₀
  rw [(masks_move x).1]
  split
  · rw [unscaled,unscaled,t]
  · rfl

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem raw_mul (i x : ℕ) : w₀ (2^i*x) = w₀ x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,raw_double,ih]

end
end R124.Paper.Moment
end

-- R124Port.Independent
section
namespace R124.Paper.Moment
open Finset Local
noncomputable section

set_option maxHeartbeats 600000 in
def units (n : ℕ) := (range n).filter (fun k => k.Coprime n)

set_option maxHeartbeats 600000 in
theorem unit_mem {n k : ℕ} : k ∈ units n ↔ k < n ∧ k.Coprime n := by
  simp only [units,mem_filter,mem_range]

set_option maxHeartbeats 600000 in
theorem unit_card (n : ℕ) : #(units n) = n.totient := by
  rw [Nat.totient_eq_card_coprime]
  unfold units
  exact congrArg Finset.card (filter_congr (fun _ _ => Nat.coprime_comm))

set_option maxHeartbeats 600000 in
def av (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ units n, f k) / n.totient

set_option maxHeartbeats 600000 in
theorem av_eq {f g : ℕ → ℝ} {n : ℕ} (e : ∀ k ∈ units n, f k = g k) :
    av n f = av n g := congrArg (fun z : ℝ => z / n.totient) (sum_congr rfl e)

set_option maxHeartbeats 600000 in
theorem av_const {n : ℕ} (h : 0 < n) (c : ℝ) : av n (fun _ => c) = c := by
  have hp : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr h
  rw [av,sum_const,nsmul_eq_mul,unit_card,mul_div_cancel_left₀ _ hp.ne']

set_option maxHeartbeats 600000 in
theorem av_add (n : ℕ) (f g : ℕ → ℝ) :
    av n (fun k => f k + g k) = av n f + av n g := by
  rw [av,sum_add_distrib,add_div,av,av]

set_option maxHeartbeats 600000 in
theorem av_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    av n (fun k => c * f k) = c * av n f := by rw [av,← mul_sum,mul_div_assoc,av]

set_option maxHeartbeats 600000 in
theorem av_div (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    av n (fun k => f k / c) = av n f / c := by rw [av,← sum_div,div_right_comm,av]

set_option maxHeartbeats 600000 in
theorem coprime_transfer {x y m : ℕ} (he : x ≡ y [MOD m]) :
    x.Coprime m ↔ y.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,he.gcd_eq]

set_option maxHeartbeats 600000 in
theorem av_crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n)
    (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (he : ∀ k, f k = g (k % m) (k % n)) :
    av (m*n) f = av m (fun i => av n (g i)) := by
  have eq : (∑ k ∈ units (m*n), f k) =
      ∑ v ∈ units m ×ˢ units n, g v.1 v.2 := by
    refine sum_bij (fun k _ => (k % m,k % n)) ?_ ?_ ?_ (fun k _ => he k)
    · intro k hk
      obtain ⟨a,b⟩ := Nat.coprime_mul_iff_right.mp (unit_mem.mp hk).2
      exact mem_product.mpr ⟨unit_mem.mpr ⟨Nat.mod_lt _ hm,
        (coprime_transfer (Nat.mod_modEq k m)).mpr a⟩,unit_mem.mpr ⟨Nat.mod_lt _ hn,
        (coprime_transfer (Nat.mod_modEq k n)).mpr b⟩⟩
    · intro x hx y hy e
      have h : x ≡ y [MOD m*n] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
        ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
      exact h.eq_of_lt_of_lt (unit_mem.mp hx).1 (unit_mem.mp hy).1
    · rintro ⟨i,j⟩ hv
      obtain ⟨hi,hj⟩ := mem_product.mp hv
      obtain ⟨hil,hic⟩ := unit_mem.mp hi
      obtain ⟨hjl,hjc⟩ := unit_mem.mp hj
      let x := Nat.chineseRemainder co i j
      refine ⟨x.val,unit_mem.mpr ⟨Nat.chineseRemainder_lt_mul co i j hm.ne' hn.ne',
        Nat.coprime_mul_iff_right.mpr ⟨(coprime_transfer x.property.1).mpr hic,
        (coprime_transfer x.property.2).mpr hjc⟩⟩,?_⟩
      exact Prod.ext ((show x.val % m = i % m from x.property.1).trans (Nat.mod_eq_of_lt hil))
        ((show x.val % n = j % n from x.property.2).trans (Nat.mod_eq_of_lt hjl))
  unfold av
  rw [eq,sum_product',Nat.totient_mul co,Nat.cast_mul,← sum_div,div_div,
    mul_comm]

set_option maxHeartbeats 600000 in
theorem modulus_cons (a : Axis) (rs : List Axis) : modulus (a::rs) = a.p * modulus rs := by
  rw [modulus,List.map_cons,List.prod_cons,modulus]

set_option maxHeartbeats 600000 in
theorem modulus_info {rs : List Axis} (h : valid rs = true) :
    0 < modulus rs ∧ Nat.Coprime 23205 (modulus rs) := by
  induction rs with
  | nil => simp [modulus]
  | cons a rs ih =>
    obtain ⟨ha,_,hr⟩ := valid_cons h
    obtain ⟨p,q⟩ := ih hr
    rw [modulus_cons]
    exact ⟨mul_pos ha.prime.pos p,Nat.coprime_mul_iff_right.mpr ⟨ha.core,q⟩⟩

set_option maxHeartbeats 600000 in
theorem prime_shift {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) (he : f p = f 0) :
    (∑ k ∈ units p, f (k+1)) + f 1 = ∑ k ∈ range p, f k := by
  have eq : units p = (range p).erase 0 := by
    ext i
    rw [unit_mem,mem_erase,mem_range,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    exact ⟨fun ⟨h,t⟩ => ⟨by rintro rfl; exact t (dvd_zero _),h⟩,fun ⟨e,t⟩ =>
      ⟨t,fun dv => (Nat.not_le_of_lt t) (Nat.le_of_dvd (Nat.pos_of_ne_zero e) dv)⟩⟩
  rw [eq]
  have hh := sum_erase_add _ (fun k => f (k+1)) (mem_range.mpr hp.pos)
  have t := sum_range_succ' f p
  rw [sum_range_succ,he] at t
  exact hh.trans (Nat.add_right_cancel t.symm)

end
end R124.Paper.Moment
end

-- R124Port.Progressions
section
namespace R124.Paper.Center
open Finset Filter
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

set_option maxHeartbeats 750000 in
def DirichletGRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

set_option maxHeartbeats 750000 in
def psi (q a X : ℕ) : ℝ :=
  ∑ k ∈ range (X+1) with k % q = a % q, Λ k

set_option maxHeartbeats 750000 in
def unitDensity (q a : ℕ) : ℝ := if a.Coprime q then 1 / (q.totient:ℝ) else 0

set_option maxHeartbeats 750000 in
theorem nonunit {q a X N : ℕ} (ha : ¬a.Coprime q) (hx : X ≤ N) (hn : 1 ≤ N) :
    |psi q a X| ≤ 2 * Real.log N ^ 2 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (Nat.coprime_iff_gcd_eq_one.not.mp ha)
  have h₁ := hd.trans (Nat.gcd_dvd_left a q)
  have h₂ := hd.trans (Nat.gcd_dvd_right a q)
  let B := (range (X+1)).filter (fun k => k % q = a % q)
  let S := B.filter (fun k => Λ k ≠ 0)
  have sub : S ⊆ (Icc 1 (Nat.log 2 N)).image (fun j => p^j) := by
    intro k hk
    obtain ⟨h,ne⟩ := mem_filter.mp hk
    obtain ⟨h,eq⟩ := mem_filter.mp h
    have kn := (Nat.le_of_lt_succ (mem_range.mp h)).trans hx
    have d := (Nat.ModEq.dvd_iff (show k ≡ a [MOD q] from eq) h₂).mpr h₁
    obtain ⟨r,j,hr,hj,rfl⟩ := (isPrimePow_nat_iff k).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp ne)
    have pr := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow d)
    subst r
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le j).trans kn)⟩,rfl⟩
  have bd : S.card ≤ Nat.log 2 N := by
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    simp
  have eq : psi q a X = ∑ k ∈ S, Λ k := by
    unfold psi
    symm
    apply sum_subset (filter_subset _ B)
    intro k hk ns
    by_contra h
    exact ns (mem_filter.mpr ⟨hk,h⟩)
  have l := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (N:ℝ))
  have lex : (Nat.log 2 N:ℝ) ≤ 2 * Real.log N := by
    have x := Real.natLog_le_logb N 2
    rw [Nat.cast_ofNat,Real.logb,le_div_iff₀ (by positivity)] at x
    linarith only [x,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)]
  rw [eq,abs_of_nonneg (sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  calc
    _ ≤ ∑ _k ∈ S, Real.log N := by
      apply sum_le_sum
      intro k hk
      obtain ⟨h,hk⟩ := mem_filter.mp hk
      have kn := (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)).trans hx
      have pk : 0 < k := by
        obtain ⟨r,j,hr,_,e⟩ := (isPrimePow_nat_iff k).mp
          (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hk)
        rw [← e]
        exact pow_pos hr.pos _
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast pk) (by exact_mod_cast kn))
    _ = (S.card:ℝ)*Real.log N := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*Real.log N)*Real.log N := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr bd).trans lex) l
    _ = _ := by ring

set_option maxHeartbeats 750000 in
theorem psi_tiny {q a X : ℕ} (hx : X < 2) : psi q a X = 0 := by
  apply sum_eq_zero
  intro k hk
  have t := mem_range.mp (mem_filter.mp hk).1
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp

set_option maxHeartbeats 750000 in
theorem prefix_bound (g : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q a X : ℕ, 0 < q → 2*q ≤ N^2 → X ≤ N →
      |psi q a X - X * unitDensity q a| ≤ C * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨C,hC,grh⟩ := Conjectures.Goldbach.GrhProgressionError g
  refine ⟨9*C+2,by positivity,?_⟩
  have t := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,t.eventually_ge_atTop 1] with N hn hl
  change 1 ≤ Real.log N at hl
  have rn : (1:ℝ) ≤ N := by exact_mod_cast hn
  have sq : 1 ≤ Real.sqrt (N:ℝ) := by simpa using Real.sqrt_le_sqrt rn
  have lo : 2 * Real.log N ^ 2 ≤ (9*C+2) * Real.sqrt N * Real.log N ^ 2 := by
    have s := mul_le_mul (show (2:ℝ) ≤ 9*C+2 by linarith) sq zero_le_one (by positivity)
    rw [mul_one] at s
    exact mul_le_mul_of_nonneg_right s (sq_nonneg _)
  intro q a X hq upper hx
  by_cases ha : a.Coprime q
  · rw [unitDensity,ite_eq_left ha]
    by_cases x : 2 ≤ X
    · rw [← mul_div_assoc,mul_one]
      refine (grh q a X hq ha x).trans ?_
      have u : 2*(q:ℝ)*X ≤ (N:ℝ)^3 := by
        have nn : (2:ℝ)*q ≤ (N:ℝ)^2 := by exact_mod_cast upper
        calc
          _ ≤ (N:ℝ)^2 * N := mul_le_mul nn (by exact_mod_cast hx) (by positivity) (sq_nonneg _)
          _ = _ := by ring
      have z : 1 ≤ 2*(q:ℝ)*X := by
        exact_mod_cast (show 1 ≤ 2*q*X from Nat.mul_pos (Nat.mul_pos (by decide) hq) (by omega))
      have l := Real.log_le_log (lt_of_lt_of_le zero_lt_one z) u
      rw [Real.log_pow,Nat.cast_ofNat] at l
      calc
        _ ≤ C * Real.sqrt N * (3*Real.log N)^2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hx)) hC.le)
            (pow_le_pow_left₀ (Real.log_nonneg z) l 2) (sq_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith only [mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (sq_nonneg (Real.log N))]
    · have ph : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
      have sm : (X:ℝ) ≤ 1 := by exact_mod_cast (show X ≤ 1 by omega)
      rw [psi_tiny (by omega),zero_sub,abs_neg,← mul_div_assoc,mul_one,abs_of_nonneg (by positivity)]
      apply le_trans _ lo
      exact ((div_le_one (by linarith)).mpr (sm.trans ph)).trans (by nlinarith)
  · rw [unitDensity,ite_eq_right ha,mul_zero,sub_zero]
    exact (nonunit ha hx hn).trans lo

end
end R124.Paper.Center
end

-- R124Port.Classes
section
namespace R124.Paper.Center
open Finset Filter
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
open Classical

def Single (P : ℕ → Prop) (q : ℕ) : Prop :=
  ∀ a, P a → ∀ k, P k ↔ k ≡ a [MOD q]

def residue (q a : ℕ) (k : ℕ) := k ≡ a [MOD q]

theorem single_res (q a : ℕ) : Single (residue q a) q := by
  intro b hb k
  unfold residue at *
  exact ⟨fun h => h.trans hb.symm,fun h => h.trans hb⟩

theorem Single.inter {P Q : ℕ → Prop} {q d : ℕ} (h : Single P q) (g : Single Q d) :
    Single (fun k => P k ∧ Q k) (q.lcm d) := by
  intro a ha k
  exact ((h a ha.1 k).and (g a ha.2 k)).trans Nat.modEq_and_modEq_iff_modEq_lcm

def sumOn (s t : ℕ) (P : ℕ → Prop) (f : ℕ → ℝ) :=
  ∑ k ∈ Ioc s t with P k, f k

def densityFor (d : ℕ → ℕ → ℝ) (q : ℕ) (P : ℕ → Prop) :=
  if h : ∃ a, P a then d q (choose h) else 0

def flat (q _a : ℕ) : ℝ := 1 / q

theorem sum_of_single {q s t : ℕ} {P : ℕ → Prop} (f : ℕ → ℝ)
    (hp : Single P q) {a : ℕ} (ha : P a) :
    sumOn s t P f = ∑ k ∈ Ioc s t with k ≡ a [MOD q], f k := by
  unfold sumOn
  exact sum_congr (filter_congr fun k _ => hp a ha k) (fun _ _ => rfl)

theorem no_class {s t : ℕ} {P : ℕ → Prop} (f : ℕ → ℝ) (h : ¬∃ a, P a) :
    sumOn s t P f = 0 := by
  apply sum_eq_zero
  intro i hi
  exact (h ⟨i,(mem_filter.mp hi).2⟩).elim

theorem interval_psi {q a s t : ℕ} (st : s ≤ t) :
    (∑ k ∈ Ioc s t with k ≡ a [MOD q], Λ k) = psi q a t - psi q a s := by
  have e : Ioc s t = Ico (s+1) (t+1) := by ext; simp
  unfold psi
  simp only [e, sum_filter, Nat.ModEq]
  exact sum_Ico_eq_sub (fun k => if k % q = a % q then Λ k else 0) (by omega)

theorem progression_error (g : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q s t : ℕ, ∀ P : ℕ → Prop,
    0 < q → 2*q ≤ N^2 → s ≤ t → t ≤ N → Single P q →
      |sumOn s t P (fun k => Λ k) - ((t:ℝ)-s) * densityFor unitDensity q P| ≤
        C * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨C,hC,bd⟩ := prefix_bound g
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [bd] with N h
  intro q s t P hq upper st tn hp
  by_cases ha : ∃ a, P a
  · rw [densityFor,dite_eq_left ha,sum_of_single _ hp (choose_spec ha),interval_psi st]
    have e := h q (choose ha) t hq upper tn
    have e' := h q (choose ha) s hq upper (st.trans tn)
    rw [abs_le] at e e' ⊢
    constructor <;> linarith only [e,e']
  · rw [densityFor,dite_eq_right ha,no_class _ ha,mul_zero,sub_zero,abs_zero]
    positivity

theorem count_error {q a s t : ℕ} (hq : 0 < q) (st : s ≤ t) :
    |(#{k ∈ Ioc s t | k ≡ a [MOD q]}:ℝ) - ((t:ℝ) - s) * (1/q)| ≤ 1 := by
  let x := ((t:ℚ)-a)/q
  let y := ((s:ℚ)-a)/q
  have hy : y ≤ x := by
    exact div_le_div_of_nonneg_right (sub_le_sub (by exact_mod_cast st : (s:ℚ) ≤ t) le_rfl) (by positivity)
  have eq := Nat.Ioc_filter_modEq_card s t hq a
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hy))] at eq
  have c : (#{k ∈ Ioc s t | k ≡ a [MOD q]}:ℚ) = (⌊x⌋:ℚ) - ⌊y⌋ := by
    exact_mod_cast eq
  have b : |(#{k ∈ Ioc s t | k ≡ a [MOD q]}:ℚ) - ((t:ℚ)-s)*(1/q)| ≤ 1 := by
    rw [c, show ((t:ℚ)-s)*(1/q) = x-y by unfold x y; ring,abs_le]
    constructor <;> linarith only [Int.floor_le x,Int.lt_floor_add_one x,
      Int.floor_le y,Int.lt_floor_add_one y]
  simpa using (Rat.cast_le (K:=ℝ)).mpr b

theorem integer_error {q s t : ℕ} {P : ℕ → Prop} (hq : 0 < q) (st : s ≤ t) (hp : Single P q) :
    |sumOn s t P (fun _ => 1) - ((t:ℝ) - s) * densityFor flat q P| ≤ 1 := by
  by_cases ha : ∃ a, P a
  · rw [densityFor,dite_eq_left ha,sum_of_single _ hp (choose_spec ha),sum_const,nsmul_eq_mul,mul_one]
    exact count_error hq st
  · simp [no_class _ ha,densityFor,ha]

end
end R124.Paper.Center
end

-- R124Port.Affine
section
namespace R124.Paper.Center
open Finset
noncomputable section

def Tracks (s t : ℕ) (F r : ℕ → ℕ) : Prop :=
  ∀ k ∈ Ioc s t, ∀ u : ℕ, 0 < u → (u ∣ F k ↔ residue u (r u) k)

def opposite (b u : ℕ) := u - b % u

theorem tracks_self (s t : ℕ) : Tracks s t id (fun _ => 0) := by
  intro k _ u _
  exact Nat.modEq_zero_iff_dvd.symm

theorem tracks_plus (s t b : ℕ) : Tracks s t (fun k => k+b) (opposite b) := by
  intro k _ u hu
  have a : opposite b u + b ≡ 0 [MOD u] := by
    have m : b ≡ b % u [MOD u] := by simp [Nat.ModEq]
    apply (m.add_left (opposite b u)).trans
    rw [opposite,Nat.sub_add_cancel (Nat.mod_lt b hu).le]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) (h.trans a.symm),
    fun h => ((show k ≡ opposite b u [MOD u] from h).add_right b).trans a⟩

theorem tracks_minus {s b : ℕ} (t : ℕ) (hb : b ≤ s+1) :
    Tracks s t (fun k => k-b) (fun _ => b) := by
  intro k hk u _
  have a := hb.trans (mem_Ioc.mp hk).1
  exact (Nat.modEq_iff_dvd' a).symm.trans ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem tracks_reflect {t b : ℕ} (s : ℕ) (hb : t ≤ b) :
    Tracks s t (fun k => b-k) (fun _ => b) := by
  intro k hk u _
  exact (Nat.modEq_iff_dvd' ((mem_Ioc.mp hk).2.trans hb)).symm

end
end R124.Paper.Center
end

-- R124Analysis.DoublingMoment
section
namespace R124.Paper.Orbit
open Finset MeasureTheory
noncomputable section

theorem split_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂circle) =
      ∫ x, (f (x/2)+f (x/2+1/2))/2 ∂circle := by
  rw [integral_div,integral_add (on_circle (by fun_prop)) (on_circle (by fun_prop))]
  have e (g : ℝ → ℝ) : (∫ x, g x ∂circle) = ∫ x in (0:ℝ)..1, g x :=
    (intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)).symm
  rw [e,e,e,intervalIntegral.integral_comp_div f (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_div_add f (by norm_num : (2:ℝ) ≠ 0)]
  rw [zero_div,zero_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num,smul_eq_mul,smul_eq_mul]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (0:ℝ) (1/2) (μ:=volume)) (hf.intervalIntegrable _ 1)
  linarith only [h]

theorem osc_period (k : ℤ) (x : ℝ) : osc k (x+1) = osc k x := by
  simp only [osc,Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I]

def face (c : ℂ) (x : ℝ) := (c * osc 1 x).re

theorem opposite (c : ℂ) (x : ℝ) : face c (x/2+1/2) = -face c (x/2) := by
  have a : osc 1 (x/2+1/2) = -osc 1 (x/2) := by
    unfold osc
    rw [Complex.ofReal_add,mul_add,Complex.exp_add]
    have h : (↑(1:ℤ):ℂ) * (2 * Real.pi * Complex.I) * ↑((1:ℝ)/2) =
        (Real.pi:ℂ) * Complex.I := by push_cast; ring
    rw [h,Complex.exp_pi_mul_I,mul_neg_one]
  rw [face,face,a,mul_neg,Complex.neg_re]

def S (c : ℂ) (m : ℕ) (x : ℝ) :=
  ∑ j ∈ range m, (c * osc (↑(2^j:ℕ)) x).re

theorem S_cont (c : ℂ) (m : ℕ) : Continuous (S c m) := by
  unfold S
  have r124Fact0 := @osc_cont; fun_prop

theorem S_period (c : ℂ) (m : ℕ) (x : ℝ) : S c m (x+1) = S c m x := by
  simp only [S,osc_period]

theorem osc_double (j : ℕ) (x : ℝ) :
    osc (↑(2^(j+1):ℕ)) x = osc (↑(2^j:ℕ)) (2*x) := by
  unfold osc
  congr 1
  push_cast
  ring

theorem S_succ (c : ℂ) (m : ℕ) (x : ℝ) :
    S c (m+1) x = S c m (2*x) + face c x := by
  unfold S face
  rw [sum_range_succ']
  simp only [osc_double,pow_zero,Nat.cast_one]

theorem two_branches (c : ℂ) (hc : ‖c‖ = 1) (m : ℕ) (t x : ℝ) :
    (Real.exp (t * S c (m+1) (x/2)) + Real.exp (t * S c (m+1) (x/2+1/2)))/2 ≤
      Real.exp (t^2/2) * Real.exp (t * S c m x) := by
  have h : |face c (x/2)| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq
    (by rw [norm_mul,hc,osc_norm,mul_one])
  have u : (t*face c (x/2))^2 ≤ t^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr h)
  rw [S_succ,S_succ,show 2*(x/2) = x by ring,show 2*(x/2+1/2) = x+1 by ring,
    S_period,opposite,mul_add,mul_add,mul_neg,Real.exp_add,Real.exp_add]
  have b := (Real.cosh_le_exp_half_sq (t*face c (x/2))).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right u (by norm_num)))
  rw [Real.cosh_eq] at b
  linarith only [mul_le_mul_of_nonneg_right b (Real.exp_pos (t*S c m x)).le]

theorem moment (c : ℂ) (hc : ‖c‖ = 1) (t : ℝ) (m : ℕ) :
    (∫ x, Real.exp (t*S c m x) ∂circle) ≤ Real.exp (m*(t^2/2)) := by
  induction m with
  | zero =>
    simp [S,circle,Measure.real,Real.volume_Ioc]
  | succ m ih =>
    rw [split_integral (f := fun x => Real.exp (t * S c (m+1) x)) (by have r124Fact0 := @S_cont; fun_prop)]
    refine (integral_mono (on_circle (by have r124Fact0 := @S_cont; fun_prop)) (on_circle (by have r124Fact0 := @S_cont; fun_prop))
      (two_branches c hc m t)).trans ?_
    rw [integral_const_mul,Nat.cast_succ,add_mul,one_mul,add_comm,Real.exp_add]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

theorem normalized (c : ℂ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    S c m (2*x) = m * (c * z m x).re := by
  have p : (0:ℝ) < m := by exact_mod_cast hm
  have h := Local.box_as_range (fun k => (c * osc (↑(2^k:ℕ)) x).re) m
  simp_rw [show ∀ j : ℕ, 1+j=j+1 by omega,osc_double] at h
  unfold z
  rw [← mul_div_assoc,← Complex.ofReal_natCast,Complex.div_ofReal_re,mul_sum,
    Complex.re_sum,h,mul_div_cancel₀ _ p.ne']
  rfl

theorem actual_moment (c : ℂ) (hc : ‖c‖ = 1) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    (∫ x, Real.exp (t*(m * (c * z m x).re)) ∂circle) ≤ Real.exp (m*(t^2/2)) := by
  simp_rw [← normalized c hm]
  rw [split_integral (f:=fun x => Real.exp (t * S c m (2*x))) (by have r124Fact0 := @S_cont; fun_prop)]
  have e (x : ℝ) : 2*(x/2+1/2) = x+1 := by ring
  have d (x : ℝ) : 2*(x/2) = x := by ring
  simp_rw [e,d,S_period,add_self_div_two]
  exact moment c hc t m

end
end R124.Paper.Orbit
end

-- R124Analysis.PrimeVariance
section
namespace R124.Paper
open Finset Filter
noncomputable section

def gapLog (N n : ℕ) : ℝ := Real.log N - Real.log n
def primesTo (N : ℕ) := (box N).filter Nat.Prime

theorem gap_fourth {N n : ℕ} (hn : 0 < n) (hu : n ≤ N) :
    gapLog N n ^ 4 ≤ 4096 * Real.sqrt N / Real.sqrt n := by
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have b : (0:ℝ) < N := by exact_mod_cast (hn.trans_le hu)
  have v : 0 ≤ gapLog N n := sub_nonneg.mpr (Real.log_le_log a (by exact_mod_cast hu))
  have e : 0 ≤ (N:ℝ)/n := by positivity
  have h := Real.log_le_rpow_div e (by norm_num : (0:ℝ) < 1/8)
  rw [Real.log_div b.ne' a.ne'] at h
  refine (pow_le_pow_left₀ v h 4).trans_eq ?_
  rw [div_pow,← Real.rpow_mul_natCast e,show (1:ℝ)/8 * ↑(4:ℕ) = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow,Real.sqrt_div b.le]
  ring

theorem sqrt_increment (j : ℕ) :
    1 / Real.sqrt (↑(1+j:ℕ)) ≤ 2 * (Real.sqrt (↑(j+1:ℕ)) - Real.sqrt j) := by
  rw [add_comm 1 j]
  have p : (0:ℝ) < ↑(j+1:ℕ) := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.2 p)]
  have u := sq_nonneg (Real.sqrt (↑(j+1:ℕ)) - Real.sqrt j)
  have a := Real.sq_sqrt p.le
  have b := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) j)
  rw [Nat.cast_add,Nat.cast_one] at u a ⊢
  linarith only [a,b,u]

theorem sum_fourth (N : ℕ) :
    ∑ n ∈ box N, gapLog N n ^ 4 ≤ 8192 * N := by
  rw [Local.box_as_range]
  have bound (j : ℕ) (hj : j ∈ range N) :
      gapLog N (1+j) ^ 4 ≤ (8192 * Real.sqrt N) *
        (Real.sqrt (↑(j+1:ℕ)) - Real.sqrt j) := by
    apply (gap_fourth (by omega) (by have := mem_range.mp hj; omega)).trans
    have h := mul_le_mul_of_nonneg_left (sqrt_increment j)
      (by positivity : 0 ≤ 4096*Real.sqrt N)
    rw [← mul_div_assoc,mul_one] at h
    linarith only [h]
  refine (sum_le_sum bound).trans_eq ?_
  rw [← mul_sum, sum_range_sub (fun j : ℕ => Real.sqrt j), Nat.cast_zero,
    Real.sqrt_zero,sub_zero,mul_assoc,← sq,Real.sq_sqrt (by positivity)]

theorem primes_fourth (N : ℕ) :
    ∑ p ∈ primesTo N, gapLog N p ^ 4 ≤ 8192 * N :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    (sum_fourth _)

theorem prime_log_count (N : ℕ) : (primesTo N).card * Real.log N ≤ 8196 * N := by
  have h : (∑ p ∈ primesTo N, Real.log p) ≤ (N:ℝ)*Real.log 4 := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (theta N)
    · intro a ha
      obtain ⟨hm,pr⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Icc.mp hm).2),pr⟩
    · intro a ha _
      exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp ha).2.one_lt.le)
  have t : ((primesTo N).card:ℝ) ≤ N := by
    exact_mod_cast (card_le_card (filter_subset Nat.Prime (box N))).trans_eq (card_box N)
  have u : (∑ _p ∈ primesTo N, Real.log N) ≤
      ∑ p ∈ primesTo N, (Real.log p + 1 + gapLog N p ^ 4) := by
    refine sum_le_sum (fun p _ => ?_)
    have k := sq_nonneg (gapLog N p-1/2)
    have l := sq_nonneg (gapLog N p^2-1/2)
    unfold gapLog at *
    linarith only [k,l]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at u
  have z : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [u,h,t,primes_fourth N,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) N)]

theorem prime_loss (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∑ p ∈ primesTo N, gapLog N p ^ 2 ≤ ε * N := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually_ge_atTop (8196*8192/ε^2)] with N h
  change 8196*8192/ε^2 ≤ Real.log N at h
  have k : (primesTo N).card * (8196*8192/ε^2) ≤ 8196 * N :=
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (prime_log_count N)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at k
  have u := sum_mul_sq_le_sq_mul_sq (primesTo N) (fun _ => (1:ℝ)) (fun p => gapLog N p ^ 2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← pow_mul] at u
  have c := u.trans (mul_le_mul_of_nonneg_left (primes_fourth N) (Nat.cast_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [c,mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) N)]

end
end R124.Paper
end

-- R124Analysis.Parseval
section
namespace R124.Paper
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem osc_conj (k : ℤ) (x : ℝ) : conj (osc k x) = osc (-k) x := by
  unfold osc
  rw [← Complex.exp_conj]
  simp [map_mul, map_ofNat]

def meets (ij a : Pair) := a.1 + 2^ij.1 = a.2 + 2^ij.2
instance meetsDec (ij a : Pair) : Decidable (meets ij a) := by unfold meets; infer_instance

def coincident (N : ℕ) (ij : Pair) := (square N).filter (meets ij)
def gap (ij a : Pair) : ℤ := ((a.1 + 2^ij.1 : ℕ) : ℤ) - ((a.2 + 2^ij.2 : ℕ) : ℤ)

def inner (N : ℕ) (w b : ℕ → ℝ) (ij : Pair) : ℝ :=
  ∑ a ∈ coincident N ij, pairWt N w b ij a

def energy (N L : ℕ) (w b : ℕ → ℝ) : ℝ :=
  (∑ ij ∈ square L, inner N w b ij) / (L:ℝ)^2

theorem density_expand (N L : ℕ) (w b : ℕ → ℝ) (x : ℝ) :
    (density N L w b x:ℂ) =
    (∑ ij ∈ square L, ∑ a ∈ square N, (pairWt N w b ij a:ℂ) * osc (gap ij a) x) /
      (L:ℂ)^2 := by
  rw [density, Complex.ofReal_div, Complex.ofReal_pow,← Complex.mul_conj']
  unfold T
  rw [map_div₀, map_natCast,div_mul_div_comm,← sq]
  simp only [map_sum,map_mul,Complex.conj_ofReal,osc_conj,square,sum_product,sum_mul_sum]
  simp only [sum_div]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ =>
    sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => ?_))))
  unfold gap
  rw [sub_eq_add_neg,osc_add]
  simp only [pairWt, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Complex.ofReal_inv, div_eq_mul_inv]
  ring

theorem parseval (N L : ℕ) (w b : ℕ → ℝ) :
    (∫ x, density N L w b x ∂circle) = energy N L w b := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [density_expand]
  rw [integral_div, integral_finsetSum _ (fun _ _ => on_circle (by have r124Fact0 := @osc_cont; fun_prop)),
    energy, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl (fun ij _ => ?_)
  rw [integral_finsetSum _ (fun _ _ => on_circle (by have r124Fact0 := @osc_cont; fun_prop)), inner, coincident,
    sum_filter, Complex.ofReal_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [integral_const_mul,ortho]
  have h : gap ij a = 0 ↔ meets ij a := by unfold gap meets; omega
  by_cases e : meets ij a <;> simp [h,e]

theorem pair_meets {ij a : Pair} (h : meets ij a) (N : ℕ) (w b : ℕ → ℝ) :
    pairWt N w b ij a = w (a.1 + 2^ij.1)^2 * (b a.1 * b a.2) / (2*N) := by
  unfold pairWt
  unfold meets at h
  rw [← h]
  ring

theorem tail_full (N L : ℕ) (w b : ℕ → ℝ) (a : ℝ) :
    tailMass (density N L w b) (fun x => ‖Q L x‖) a ≤ energy N L w b := by
  rw [← parseval]
  refine integral_mono (tail_integrable (density_cont _ _ _ _) (Q_cont _).norm a)
    (on_circle (density_cont N L w b)) ?_
  intro x
  dsimp only
  split
  · exact le_rfl
  · unfold density; positivity

end
end R124.Paper
end

-- R124Analysis.PrimeApprox
section
namespace R124.Paper
open Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def primeError (keep : ℕ → ℕ → Bool) (N n : ℕ) :=
  mang n - if n.Prime ∧ keep N n = true then Real.log N else 0

def KeepsLarge (keep : ℕ → ℕ → Bool) : Prop :=
  ∀ N n : ℕ, n.Prime → N < n*n → keep N n = true

theorem small_in_cover {N n : ℕ} (hn : 2 ≤ N) (p : n.Prime) (h : n*n ≤ N) :
    n ∈ highPowers N := by
  have b : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  exact mem_image.mpr ⟨(n,1),mem_product.mpr ⟨mem_Icc.mpr ⟨p.pos,Nat.le_sqrt.mpr h⟩,
    mem_Icc.mpr ⟨le_rfl,b⟩⟩,pow_one _⟩

theorem error_terms {keep : ℕ → ℕ → Bool} (h : KeepsLarge keep) {N n : ℕ}
    (hn : 2 ≤ N) (hm : n ∈ box N) :
    primeError keep N n ^ 2 ≤
      (if n ∈ primesTo N then gapLog N n ^ 2 else 0) +
      (if n ∈ highPowers N then Real.log N ^ 2 else 0) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  have t : mang n ^ 2 ≤ Real.log N ^ 2 := by
    exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
      (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast lo : (0:ℝ) < n) (by exact_mod_cast hi))) _
  rw [primeError]
  split
  · rename_i hx
    rw [ite_eq_left (show n ∈ primesTo N from mem_filter.mpr ⟨hm,hx.1⟩),mang,
      ArithmeticFunction.vonMangoldt_apply_prime hx.1,← neg_sub,neg_sq]
    unfold gapLog
    apply le_add_of_nonneg_right
    split <;> positivity
  · rename_i hx
    rw [sub_zero]
    have nn : 0 ≤ if n ∈ primesTo N then gapLog N n ^ 2 else 0 := by split <;> positivity
    by_cases z : mang n = 0
    · rw [z,zero_pow (by decide : 2 ≠ 0)]
      apply add_nonneg nn
      split <;> positivity
    have mem : n ∈ highPowers N := by
      by_cases p : n.Prime
      · exact small_in_cover hn p (le_of_not_gt (fun hh => hx ⟨p,h N n p hh⟩))
      · exact mem_highPowers hi (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp z) p
    rw [ite_eq_left mem]
    exact t.trans (le_add_of_nonneg_left nn)

theorem error_total {keep : ℕ → ℕ → Bool} (h : KeepsLarge keep)
    {N : ℕ} (hn : 2 ≤ N) :
    ∑ n ∈ box N, primeError keep N n ^ 2 ≤
      (∑ n ∈ primesTo N, gapLog N n ^ 2) + deleteCost N * N := by
  have a := sum_le_sum (s:=box N) (fun _ h' => error_terms h hn h')
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul] at a
  refine a.trans (add_le_add (sum_le_sum_of_subset_of_nonneg
    (fun _ hx => (mem_filter.mp hx).2) (fun _ _ _ => by positivity)) ?_)
  have size : #{n ∈ box N | n ∈ highPowers N} ≤ Nat.sqrt N * Nat.log 2 N := by
    refine (card_le_card (show {n ∈ box N | n ∈ highPowers N} ⊆ highPowers N from
      fun _ hx => (mem_filter.mp hx).2)).trans ?_
    exact card_image_le.trans_eq (by rw [card_product,card_box,card_box])
  have e : (#{n ∈ box N | n ∈ highPowers N} : ℝ) ≤
      (Nat.sqrt N : ℝ) * (Nat.log 2 N:ℝ) := by exact_mod_cast size
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [deleteCost,perPair,← mul_div_assoc,div_mul_cancel₀ _ np.ne']
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (Real.log N)),
    sq_nonneg (Real.log N),show 0 ≤ (Nat.sqrt N:ℝ)*Nat.log 2 N * Real.log N ^ 2 by positivity]

theorem error_small {keep : ℕ → ℕ → Bool} (h : KeepsLarge keep) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∑ n ∈ box N, primeError keep N n ^ 2 ≤ ε * N := by
  have half : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop 2,prime_loss _ half,
    deleteCost_tendsto.eventually (ge_mem_nhds half)] with N hn p k
  linarith only [error_total h hn,p,mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) N)]

theorem inner_le_squares {w : ℕ → ℝ} {M : ℝ} (hw : ∀ x, w x ^ 2 ≤ M)
    (hM : 0 ≤ M) (N : ℕ) (b : ℕ → ℝ) (ij : Pair) :
    inner N w b ij ≤ M * (∑ n ∈ box N, b n ^ 2) / (2*N) := by
  have l : (∑ a ∈ coincident N ij, b a.1 ^ 2) ≤ ∑ n ∈ box N, b n ^ 2 := by
    apply sum_push Prod.fst (fun _ ha => (mem_product.mp (mem_filter.mp ha).1).1)
      _ (fun _ _ => le_rfl) (fun _ _ => sq_nonneg _)
    intro a ha c hc e
    have x : a.1 + 2^ij.1 = a.2 + 2^ij.2 := (mem_filter.mp ha).2
    have y : c.1 + 2^ij.1 = c.2 + 2^ij.2 := (mem_filter.mp hc).2
    exact Prod.ext e (by omega)
  have r : (∑ a ∈ coincident N ij, b a.2 ^ 2) ≤ ∑ n ∈ box N, b n ^ 2 := by
    apply sum_push Prod.snd (fun _ ha => (mem_product.mp (mem_filter.mp ha).1).2)
      _ (fun _ _ => le_rfl) (fun _ _ => sq_nonneg _)
    intro a ha c hc e
    have x : a.1 + 2^ij.1 = a.2 + 2^ij.2 := (mem_filter.mp ha).2
    have y : c.1 + 2^ij.1 = c.2 + 2^ij.2 := (mem_filter.mp hc).2
    exact Prod.ext (by omega) e
  have point (a : Pair) (ha : a ∈ coincident N ij) :
      pairWt N w b ij a ≤ (M/2 * (b a.1^2+b a.2^2))/(2*N) := by
    rw [pair_meets (mem_filter.mp ha).2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have bound : b a.1 * b a.2 ≤ (b a.1^2+b a.2^2)/2 := by
      nlinarith only [sq_nonneg (b a.1-b a.2)]
    exact (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (hw _) (by positivity)).trans_eq (by ring))
  refine (sum_le_sum point).trans ?_
  rw [← sum_div,← mul_sum,sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add l r) hM]

theorem energy_le_squares {w : ℕ → ℝ} {M : ℝ} (hw : ∀ x, w x ^ 2 ≤ M)
    (hM : 0 ≤ M) (N L : ℕ) (b : ℕ → ℝ) :
    energy N L w b ≤ M * (∑ n ∈ box N, b n ^ 2) / (2*N) := by
  by_cases e : L = 0
  · rw [energy,e,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),div_zero]
    positivity
  have p : 0 < (L:ℝ)^2 := by positivity
  have a := sum_le_sum (s:=square L) (fun ij _ => inner_le_squares hw hM N b ij)
  rw [sum_const,nsmul_eq_mul,card_square,Nat.cast_pow,mul_comm] at a
  exact (div_le_iff₀ p).mpr a

theorem prime_energy {keep : ℕ → ℕ → Bool} (h : KeepsLarge keep) {w : ℕ → ℝ}
    (hw : ∀ x, w x ^ 2 ≤ 700^2) :
    Upper (fun N => energy N (cutoff N) w (primeError keep N)) 0 := by
  intro ε he
  have u := (error_small h (ε/700^2) (by positivity)).filter_mono
    (show EvenLarge ≤ atTop from inf_le_left)
  filter_upwards [u,(eventually_ge_atTop 1).filter_mono
    (show EvenLarge ≤ atTop from inf_le_left)] with N hu hn
  have pos : (0:ℝ) < N := by exact_mod_cast hn
  refine (energy_le_squares hw (by norm_num) N _ _).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < 2*(N:ℝ))]
  linarith only [hu,mul_pos he pos]

end
end R124.Paper
end

-- R124Analysis.Energy
section
namespace R124.Paper
open Finset Filter MeasureTheory
noncomputable section

def off (L : ℕ) := {p ∈ square L | p.1 ≠ p.2}

def diag (N L : ℕ) (w b : ℕ → ℝ) :=
  (∑ i ∈ box L, ∑ x ∈ box N, (w (x + 2^i))^2 * (b x)^2 / (2*N)) / (L:ℝ)^2

def cross (N L : ℕ) (w b : ℕ → ℝ) :=
  (∑ ij ∈ off L, inner N w b ij) / (L:ℝ)^2

theorem inner_diag (N : ℕ) (w b : ℕ → ℝ) (i : ℕ) :
    inner N w b (i,i) = ∑ x ∈ box N, (w (x + 2^i))^2 * (b x)^2 / (2*N) := by
  unfold inner
  refine sum_bij' (fun a _ => a.1) (fun x _ => (x,x)) ?_ ?_ ?_ (by intros; rfl) ?_
  · exact fun a ha => (mem_product.mp (mem_filter.mp ha).1).1
  · exact fun x hx => mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,rfl⟩
  · intro a ha
    have h : a.1 + 2^i = a.2 + 2^i := (mem_filter.mp ha).2
    exact Prod.ext rfl (Nat.add_right_cancel h)
  · intro a ha
    have h : a.1 + 2^i = a.2 + 2^i := (mem_filter.mp ha).2
    rw [pair_meets (mem_filter.mp ha).2, ← Nat.add_right_cancel h, sq (b a.1)]

theorem energy_split (N L : ℕ) (w b : ℕ → ℝ) :
    energy N L w b = diag N L w b + cross N L w b := by
  have d : ∑ ij ∈ square L with ij.1 = ij.2, inner N w b ij =
      ∑ i ∈ box L, inner N w b (i,i) := by
    refine sum_bij' (fun a _ => a.1) (fun x _ => (x,x)) ?_ ?_ ?_
      (by intros; rfl) ?_
    · exact fun a ha => (mem_product.mp (mem_filter.mp ha).1).1
    · exact fun x hx => mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,rfl⟩
    · exact fun a ha => Prod.ext rfl (mem_filter.mp ha).2
    · rintro ⟨i,j⟩ h
      have : i = j := (mem_filter.mp h).2
      subst j
      rfl
  simp_rw [inner_diag] at d
  unfold energy diag cross off
  rw [← add_div,← d, sum_filter_add_sum_filter_not _ (fun ij : Pair => ij.1 = ij.2)]

def offMain (w : ℕ → ℝ) (N : ℕ) :=
  cross N (cutoff N) w mang - cross N (cutoff N) w (residual N)

structure Initial (w : ℕ → ℝ) : Prop where
  diagonal : Upper (fun n => diag n (cutoff n) w (residual n))
    (Real.log 2/2 * (1 - 0.49999) * 1.32)
  main : Upper (offMain w) 1.00934
  companion : Upper (fun n => cross n (cutoff n) w mang - 3.414 * offMain w n) 0

theorem initial_energy {w : ℕ → ℝ} (i : Initial w) :
    Upper (fun n => energy n (cutoff n) w (residual n)) (26652908348 / (10:ℝ)^10) := by
  intro ε he
  have p : 0 < ε/5 := by positivity
  filter_upwards [i.diagonal _ p,i.main _ p,i.companion _ p] with n hd hm hc
  unfold offMain at hm hc
  rw [energy_split]
  linarith only [hd,hm,hc,Real.log_two_lt_d9,he]

theorem initial_row {w : ℕ → ℝ} (i : Initial w) :
    Upper (fun n => U w n 0) (26652908348 / (10:ℝ)^10) := by
  intro ε he
  filter_upwards [initial_energy i ε he] with n h
  exact (tail_full n (cutoff n) w (residual n) 0).trans h

end
end R124.Paper
end

-- R124Analysis.Quadratic
section
namespace R124.Paper
open Finset
noncomputable section

def MajorizesSupport (b φ : ℕ → ℝ) : Prop :=
  ∀ n, 0 ≤ φ n ∧ (φ n = 0 → b n = 0)

theorem two_terms {x y u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : u = 0 → x = 0) (hy : v = 0 → y = 0) :
    2*(x*y) ≤ x^2 * v / u + y^2 * u / v := by
  rcases hu.eq_or_lt with h|h
  · simp [hx h.symm,h.symm]
  rcases hv.eq_or_lt with k|k
  · simp [hy k.symm,k.symm]
  field_simp
  nlinarith only [sq_nonneg (x*v-y*u)]

def oneSide (N : ℕ) (w b φ : ℕ → ℝ) (ij a : Pair) : ℝ :=
  w (a.1 + 2^ij.1)^2 * (b a.1 ^ 2 * φ a.2 / φ a.1) / (2*N)

def oneInner (N : ℕ) (w b φ : ℕ → ℝ) (ij : Pair) :=
  ∑ a ∈ coincident N ij, oneSide N w b φ ij a

def major (N L : ℕ) (w b φ : ℕ → ℝ) :=
  (∑ ij ∈ off L, oneInner N w b φ ij) / (L:ℝ)^2

theorem one_le {b φ : ℕ → ℝ} (support : MajorizesSupport b φ)
    {ij a : Pair} (h : meets ij a) (N : ℕ) (w : ℕ → ℝ) :
    2*pairWt N w b ij a ≤ oneSide N w b φ ij a + oneSide N w b φ ij.swap a.swap := by
  have p := two_terms (support a.1).1 (support a.2).1 (support a.1).2 (support a.2).2
  rw [pair_meets h]
  unfold oneSide
  dsimp
  unfold meets at h
  rw [← h,← add_div,← mul_add, ← mul_div_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p (sq_nonneg _)) (by positivity)

theorem swap_sum {s : Finset Pair} (closed : ∀ a ∈ s, a.swap ∈ s) (f : Pair → ℝ) :
    ∑ a ∈ s, f a.swap = ∑ a ∈ s, f a :=
  sum_bij' (fun a _ => a.swap) (fun a _ => a.swap) closed closed
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

theorem swap_coincident {N : ℕ} {ij a : Pair} (ha : a ∈ coincident N ij) :
    a.swap ∈ coincident N ij.swap := by
  obtain ⟨m,e⟩ := mem_filter.mp ha
  obtain ⟨l,r⟩ := mem_product.mp m
  exact mem_filter.mpr ⟨mem_product.mpr ⟨r,l⟩, Eq.symm e⟩

theorem inner_comparison {b φ : ℕ → ℝ} (support : MajorizesSupport b φ)
    (N : ℕ) (w : ℕ → ℝ) (ij : Pair) :
    2*inner N w b ij ≤ oneInner N w b φ ij + oneInner N w b φ ij.swap := by
  have symm : oneInner N w b φ ij.swap =
      ∑ a ∈ coincident N ij, oneSide N w b φ ij.swap a.swap := by
    exact sum_bij' (fun a _ => a.swap) (fun a _ => a.swap)
      (fun a ha => swap_coincident ha) (fun a ha => swap_coincident ha)
      (by intros; rfl) (by intros; rfl) (by intros; rfl)
  rw [symm, oneInner, inner, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun a ha => one_le support (mem_filter.mp ha).2 N w)

theorem cross_comparison {b φ : ℕ → ℝ} (support : MajorizesSupport b φ)
    (N L : ℕ) (w : ℕ → ℝ) : cross N L w b ≤ major N L w b φ := by
  unfold cross major
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have closed : ∀ ij ∈ off L, ij.swap ∈ off L := by
    intro ij hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    obtain ⟨l,r⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨r,l⟩, Ne.symm e⟩
  have cmp := sum_le_sum (s:=off L) (fun ij _ => inner_comparison support N w ij)
  rw [← mul_sum, sum_add_distrib, swap_sum closed] at cmp
  linarith only [cmp]

theorem energy_comparison {b φ : ℕ → ℝ} (support : MajorizesSupport b φ)
    (N L : ℕ) (w : ℕ → ℝ) :
    energy N L w b ≤ diag N L w b + major N L w b φ := by
  rw [energy_split]
  exact add_le_add le_rfl (cross_comparison support _ _ _)

end
end R124.Paper
end

-- R124Analysis.Replacement
section
namespace R124.Paper
open Filter MeasureTheory
noncomputable section

def defect (a b : ℂ) := min ‖a‖ ‖a-b‖

theorem defect_le (a b : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ‖a‖ ^ 2 ≤ (1+δ) * ‖b‖ ^ 2 + (1+1/δ) * defect a b ^ 2 := by
  have h : ‖a‖ ≤ ‖b‖ + defect a b := by
    unfold defect
    rw [← sub_le_iff_le_add']
    exact le_min (sub_le_self _ (norm_nonneg _)) (norm_sub_norm_le _ _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  apply le_of_mul_le_mul_left _ hd
  have hdiv : δ*(1+1/δ) = δ+1 := by field_simp
  rw [mul_add δ ((1+δ)*_),← mul_assoc δ (1+1/δ),hdiv]
  nlinarith only [sq_nonneg (δ * ‖b‖ - defect a b)]

def diffDensity (N L : ℕ) (w b : ℕ → ℝ) (x : ℝ) : ℝ :=
  defect (T N L w (residual N) x) (T N L w b x) ^ 2 / (2*N)

theorem diff_cont (N L : ℕ) (w b : ℕ → ℝ) :
    Continuous (diffDensity N L w b) := by unfold diffDensity defect; have r124Fact0 := @T_cont; fun_prop

def discrepancy (w : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (y : ℝ) (N : ℕ) :=
  tailMass (diffDensity N (cutoff N) w (b N)) (fun x => ‖Q (cutoff N) x‖) y

theorem replacement_finite (N : ℕ) (w : ℕ → ℝ) (b : ℕ → ℕ → ℝ)
    (y : ℝ) {δ : ℝ} (hd : 0 < δ) :
    U w N y ≤ (1+δ) * energy N (cutoff N) w (b N) + (1+1/δ) * discrepancy w b y N := by
  let L := cutoff N
  let q := fun x => ‖Q L x‖
  have g := (on_circle (density_cont N L w (b N))).const_mul (1+δ)
  have d := (tail_integrable (diff_cont N L w (b N)) (Q_cont L).norm y).const_mul (1+1/δ)
  unfold discrepancy U tailMass
  rw [← parseval,← integral_const_mul,← integral_const_mul,← integral_add g d]
  refine integral_mono (tail_integrable (density_cont N L w (residual N)) (Q_cont L).norm y)
    (g.add d) ?_
  intro x
  dsimp only
  split
  · unfold density diffDensity
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (defect_le _ _ hd) (by positivity)
  · unfold density; positivity

theorem transfer_limit {C : ℝ} (hc : 0 ≤ C) {u v d : ℕ → ℝ}
    (cmp : ∀ n, ∀ δ : ℝ, 0 < δ → u n ≤ (1+δ)*v n + (1+1/δ)*d n)
    (hv : Upper v C) (hd : Upper d 0) : Upper u C := by
  intro ε he
  let δ := ε / (2*(C+1))
  have pos : 0 < δ := by unfold δ; positivity
  let η := ε/2/(1+δ+(1+1/δ))
  have et : 0 < η := by unfold η; positivity
  have x : (1+δ+(1+1/δ))*η = ε/2 := by
    unfold η
    exact mul_div_cancel₀ _ (by positivity)
  have z : δ*(C+1) = ε/2 := by
    have t : 0 < C+1 := by positivity
    unfold δ
    field_simp
  filter_upwards [hv η et, hd η et] with n a b
  have y := (cmp n δ pos).trans (add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
    (mul_le_mul_of_nonneg_left b (by positivity)))
  linarith only [x,z,y,pos]

theorem replacement {w : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {y C : ℝ} (hc : 0 ≤ C)
    (small : Upper (discrepancy w b y) 0)
    (bound : Upper (fun n => energy n (cutoff n) w (b n)) C) :
    Upper (fun n => U w n y) C :=
  transfer_limit hc (fun n _ h => replacement_finite n w b y h) bound small

theorem row_of_arithmetic {w : ℕ → ℝ} {b φ : ℕ → ℕ → ℝ} {y C A B : ℝ} (hc : 0 ≤ C)
    (small : Upper (discrepancy w b y) 0)
    (support : ∀ᶠ n in EvenLarge, MajorizesSupport (b n) (φ n))
    (d : Upper (fun n => diag n (cutoff n) w (b n)) A)
    (m : Upper (fun n => major n (cutoff n) w (b n) (φ n)) B)
    (sum : A+B ≤ C) : Upper (fun n => U w n y) C := by
  apply replacement hc small
  intro ε he
  filter_upwards [support,d (ε/2) (by positivity),m (ε/2) (by positivity)] with n hs hd hm
  exact (energy_comparison hs _ _ _).trans (by linarith only [sum,hd,hm])

end
end R124.Paper
end

-- R124Analysis.Model
section
namespace R124.Paper.Model
open Finset Filter
noncomputable section

def rough (N M q n : ℕ) := n = 1 ∨ (0 < n ∧ N^q < n.minFac ^ M)
instance (N M q n : ℕ) : Decidable (rough N M q n) := by unfold rough; infer_instance

def divisorSum (r : Input) (N n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with d^r.M < N^r.H,
    (ArithmeticFunction.moebius d : ℤ) * ((r.g.getD (Nat.log N (d^r.M)) 0 : ℤ) : ℝ) / 10^7

def model (r : Input) (N n : ℕ) : ℝ :=
  if rough N r.M (firstQ r) n then
    Real.log N * ((if n.Prime then 1 else 0) - divisorSum r N n)
  else 0

def piece (r : Input) (N n : ℕ) (k : Knot) : ℝ :=
  if rough N r.M k.q n then (increment r k : ℝ) else 0

def mixture (r : Input) (N n : ℕ) := (r.nodes.map (piece r N n)).sum

theorem inc_pos {r : Input} (h : valid r = true) {k : Knot} (hk : k ∈ r.nodes) :
    0 < increment r k := by
  simp only [valid, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hf := (h.2 k hk).1
  have ht := h.1.1.2.2.2.2.2.2
  have hs : 0 < k.stop := by have := (h.2 k hk).2.2.2.1; omega
  unfold increment
  positivity

theorem support_model {r : Input} (h : valid r = true) (N : ℕ) :
    MajorizesSupport (model r N) (mixture r N) := by
  intro n
  have nn (ks : List Knot) (sub : ∀ k ∈ ks, k ∈ r.nodes) :
      0 ≤ (ks.map (piece r N n)).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    unfold piece
    split
    · exact Rat.cast_nonneg.mpr (inc_pos h (sub k hk)).le
    · exact le_rfl
  refine ⟨nn _ (fun _ hu => hu),?_⟩
  intro hz
  unfold model
  split
  · rename_i hr
    have ne : 0 < r.nodes.length := by
      simp only [valid, Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1.1.2.2.2.2.2.1
    cases he : r.nodes with
    | nil => simp [he] at ne
    | cons k ks =>
      have pos : 0 < (increment r k:ℝ) := Rat.cast_pos.mpr (inc_pos h (by simp [he]))
      have t := nn ks (fun _ hk => he.symm ▸ List.mem_cons_of_mem _ hk)
      simp only [firstQ,he, List.head?_cons,Option.map_some, Option.getD_some] at hr
      change rough N r.M k.q n at hr
      unfold mixture at hz
      rw [he,List.map_cons,List.sum_cons,show piece r N n k = (increment r k:ℝ) by
        simp [piece,hr]] at hz
      exact (ne_of_gt (add_pos_of_pos_of_nonneg pos t) hz).elim
  · rfl

def start (v : Knot → ℝ) : List Knot → ℝ
  | [] => 0
  | k::_ => v k

def slices (r : Input) (v : Knot → ℝ) : List Knot → ℚ → ℝ
  | [], _ => 0
  | k::ks, acc =>
    let next := acc + increment r k
    (v k - start v ks) * ((1/next : ℚ):ℝ) + slices r v ks next

def Encloses (r : Input) (v : Knot → ℝ) :=
  ∀ k ∈ r.nodes, (lower r k:ℝ) ≤ v k ∧ v k ≤ (upper r k:ℝ)

theorem oriented {r : Input} {v : Knot → ℝ} (h : Encloses r v)
    {k : Knot} (hk : k ∈ r.nodes) (t : ℚ) :
    (t:ℝ) * v k ≤ (maxTerm r (k,t) : ℝ) := by
  by_cases nonneg : 0 ≤ t
  · simp only [maxTerm,ite_eq_left nonneg,Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left (h k hk).2 (Rat.cast_nonneg.mpr nonneg)
  · simp only [maxTerm,ite_eq_right nonneg,Rat.cast_mul]
    exact mul_le_mul_of_nonpos_left (h k hk).1 (Rat.cast_nonpos.mpr (le_of_not_ge nonneg))

theorem telescope {r : Input} {v : Knot → ℝ} (h : Encloses r v)
    (ks : List Knot) (sub : ∀ k ∈ ks, k ∈ r.nodes) (acc prev : ℚ) :
    slices r v ks acc - (prev:ℝ) * start v ks ≤
      (((steps r ks acc prev).map (maxTerm r)).sum:ℝ) := by
  induction ks generalizing acc prev with
  | nil => simp [slices,start,steps]
  | cons k ks ih =>
    have a := oriented h (sub k (by simp)) (1/(acc + increment r k) - prev)
    rw [Rat.cast_sub] at a
    have b := ih (fun _ h => sub _ (List.mem_cons_of_mem _ h))
      (acc+increment r k) (1/(acc+increment r k))
    rw [slices,start,steps,List.map_cons,List.sum_cons,Rat.cast_add]
    linarith only [a,b]

theorem cost_le {r : Input} {v : Knot → ℝ} (h : Encloses r v) :
    (diagCoeff:ℝ) * start v r.nodes + slices r v r.nodes 0 ≤ (cost r:ℝ) := by
  have x := telescope h r.nodes (fun _ h => h) 0 (-diagCoeff)
  rw [Rat.cast_neg,neg_mul,sub_neg_eq_add,add_comm] at x
  exact x

structure RowInput (w : ℕ → ℝ) (r : Input) (v : Knot → ℝ) : Prop where
  enclosures : Encloses r v
  difference : Upper (discrepancy w (model r) (r.pos / (20000:ℝ))) 0
  diagonal : Upper (fun n => diag n (cutoff n) w (model r n))
    ((diagCoeff:ℝ)*start v r.nodes)
  companion : Upper (fun n => major n (cutoff n) w (model r n) (mixture r n))
    (slices r v r.nodes 0)

theorem row_bound {w : ℕ → ℝ} {r : Input} {v : Knot → ℝ} (ok : valid r = true)
    (h : RowInput w r v) {height : ℕ} (c : cost r ≤ (height:ℚ) / 10^10) :
    Upper (fun n => U w n (r.pos / (20000:ℝ))) (height / (10:ℝ)^10) := by
  have top : (cost r:ℝ) ≤ height / (10:ℝ)^10 := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le.mpr c : (cost r:ℝ) ≤ (((height:ℚ)/10^10:ℚ):ℝ))
  exact row_of_arithmetic (by positivity) h.difference
    (Eventually.of_forall (support_model ok)) h.diagonal h.companion
      ((cost_le h.enclosures).trans top)

end
end R124.Paper.Model
end

-- R124Analysis.LastBand
section
namespace R124.Paper
open Finset

def shortDivisors (n : ℕ) := {d ∈ n.divisors | d*d ≤ n}

theorem at_most_two {n N : ℕ} (lo : 1 < n) (hi : n ≤ N)
    (rough : N < n.minFac^3) (np : ¬n.Prime) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p*q = n := by
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hq : p ≤ q := Nat.minFac_le_div (by omega) np
  have eq : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have loq : 1 < q := hp.one_lt.trans_le hq
  refine ⟨p,q,hp,?_,hq,eq⟩
  by_contra h
  have dq : q ∣ n := eq ▸ dvd_mul_left q p
  have qp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have le : p ≤ q.minFac := Nat.minFac_le_of_dvd qp.two_le ((Nat.minFac_dvd q).trans dq)
  have sq := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) h)
  have bad : p^3 ≤ N := by
    rw [pow_succ']

    exact (Nat.mul_le_mul_left p sq).trans (eq.le.trans hi)
  exact Nat.not_le.mpr rough bad

theorem short_prime {p : ℕ} (hp : p.Prime) : shortDivisors p = {1} := by
  ext d
  rw [shortDivisors,mem_filter,Nat.mem_divisors,Nat.dvd_prime hp,mem_singleton]
  have h := hp.one_lt
  constructor
  · rintro ⟨⟨rfl|rfl,_⟩,hd⟩
    · rfl
    · nlinarith
  · rintro rfl
    exact ⟨⟨Or.inl rfl,hp.ne_zero⟩,by omega⟩

theorem short_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q) :
    shortDivisors (p*q) = {1,p} := by
  have p1 := hp.one_lt
  have q1 := hq.one_lt
  have pq1 : 1 < p*q := by nlinarith
  ext d
  rw [shortDivisors, mem_filter, Nat.mem_divisors,mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hd,_⟩,ds⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime hp).mp ha with rfl|rfl <;>
      rcases (Nat.dvd_prime hq).mp hb with rfl|rfl
    · exact Or.inl rfl
    · rw [one_mul] at ds ⊢
      exact Or.inr (le_antisymm ((Nat.mul_le_mul_right_iff (by omega : 0 < b)).mp ds) le)
    · exact Or.inr (mul_one _)
    · exact False.elim (by nlinarith [Nat.mul_lt_mul_of_pos_left pq1 (show 0 < a*b by omega)])
  · rintro (rfl|rfl)
    · exact ⟨⟨one_dvd _,by omega⟩,by omega⟩
    · exact ⟨⟨dvd_mul_right _ _,by omega⟩,Nat.mul_le_mul_left _ le⟩

theorem last_band_identity {n N : ℕ} (lo : 1 < n) (hi : n ≤ N) (rough : N < n.minFac^3) :
    ∑ d ∈ shortDivisors n, ArithmeticFunction.moebius d =
      if n.Prime then (1:ℤ) else 0 := by
  by_cases h : n.Prime
  · rw [ite_eq_left h,short_prime h,sum_singleton, ArithmeticFunction.moebius_apply_one]
  rw [ite_eq_right h]
  obtain ⟨p,q,hp,hq,le,e⟩ := at_most_two lo hi rough h
  rw [← e,short_product hp hq le, sum_insert (by simp [hp.ne_one.symm]), sum_singleton,
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
  norm_num

end R124.Paper
end

-- R124Analysis.Result
section
namespace R124.Paper
open Filter
noncomputable section

namespace Model

theorem sieve_margin : ((sieveStop:ℚ) - sieveGain) / 10^13 < 3.414 := by
  decide +kernel

theorem all_ordinary {w : ℕ → ℝ}
    (endRow : Upper (fun n => U w n ((11320:ℝ) / 20000)) 0)
    {rs : List Input} {bs : List (ℕ × ℕ)} {a : ℕ}
    (ok : rs.all valid = true) (data : checkBands a rs bs = true)
    (h : ∀ r ∈ rs, ∃ v, RowInput w r v) : RowBounds (U w) a bs := by
  induction rs generalizing bs a with
  | nil =>
    cases bs with
    | nil =>
      have e : a = 11320 := of_decide_eq_true data
      subst a
      rw [RowBounds]
      simpa only [Nat.cast_ofNat] using endRow
    | cons => simp [checkBands] at data
  | cons r rs ih =>
    cases bs with
    | nil => simp [checkBands] at data
    | cons p bs =>
      obtain ⟨x,y⟩ := p
      simp only [checkBands, Bool.and_eq_true,decide_eq_true_eq] at data
      simp only [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨⟨rfl,c⟩,data⟩ := data
      obtain ⟨v,hv⟩ := h r (by simp)
      rw [RowBounds]
      exact ⟨row_bound ok.1 hv c, ih ok.2 data (fun k hk => h _ (List.mem_cons_of_mem _ hk))⟩

theorem all_levels {w : ℕ → ℝ} (i : Initial w)
    (ordinary : ∀ r ∈ models, ∃ v, RowInput w r v)
    (endRow : Upper (fun n => U w n ((11320:ℝ) / 20000)) 0) :
    RowBounds (U w) 0 bands := by
  have first : bands = (5360,26652908348) :: bands.drop 1 := rfl
  rw [first, RowBounds]
  exact ⟨by simpa only [Nat.cast_zero,zero_div,Nat.cast_ofNat] using initial_row i,
    all_ordinary endRow coefficients_ok.2 aligned ordinary⟩

end Model

open Local

structure AnalyticInputs : Prop where
  localApprox : ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∃ _ : NeZero q, W ∣ q ∧
    Accuracy q ε
  initial : Initial weight
  comparisons : ∀ r ∈ Model.models, ∃ v, Model.RowInput weight r v
  endpoint : Upper (fun n => U weight n (11320 / (20000:ℝ))) 0

theorem main_terms (h : AnalyticInputs) :
    Upper (M₂ weight) (1+0.00934) ∧ Upper (fun N => -M₃ weight N) (-(1-0.00934)) := by
  apply two_main_terms
  intro ε he
  obtain ⟨q,hq,div,e⟩ := h.localApprox ε he
  exact ⟨q,hq,profile q,comparison_of_accuracy div e⟩

theorem checked_rows (h : AnalyticInputs) : RowBounds (U weight) 0 bands :=
  Model.all_levels h.initial h.comparisons h.endpoint

def Existence : Prop := ∃ n₀ : ℕ, ∀ N ≥ n₀, N % 2 = 0 →
    ∃ p q i j k : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
    1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ cutoff N ∧ N = p + q + 2^i + 2^j + 2^k

theorem existence_of_inputs (h : AnalyticInputs) : Existence := by
  obtain ⟨m₂,m₃⟩ := main_terms h
  have e := exists_scaled actual_bounds m₂ m₃ (checked_rows h)
  obtain ⟨n₀,prop⟩ := eventually_atTop.mp (eventually_inf_principal.mp e)
  refine ⟨n₀,fun N ge even => ?_⟩
  obtain ⟨r,p,q,ne,lo,ij,jk,up,eq⟩ := prop N ge even
  exact ⟨r.p,r.q,r.i,r.j,r.k,(prime_iff _).mp p,(prime_iff _).mp q,ne,lo,ij,jk,up,eq⟩

theorem quantitative_of_inputs (h : AnalyticInputs) (hn : 0.92 ≤ normalizer)
    (hp : PairUpper) (hs : SideMoment) : Claim := by
  obtain ⟨m₂,m₃⟩ := main_terms h
  exact claim_of_estimates (w:=weight)
    ⟨(weight_bounds hn).1,m₂,m₃,checked_rows h,hp,hs⟩

end
end R124.Paper
end

-- R124Analysis.Subtable
section
namespace R124.Paper.Subtable
open Filter MeasureTheory
noncomputable section

abbrev Point := ℕ × ℕ

def width (a : ℕ) : List Point → ℕ
  | [] => 51*20000 - 49*a
  | p::_ => 49*p.1 - 49*a

def total : List Point → ℕ
  | [] => 0
  | p::ps => width p.1 ps * p.2 + total ps

def stepCost (z : ℕ) : ℝ := z / (49*20000*10^10:ℝ)
def xpos (a : ℕ) : ℝ := a / (20000:ℝ)
def span (a : ℕ) (ps : List Point) : ℝ := (width a ps : ℝ) / (49*20000:ℝ)
def height (h : ℕ) : ℝ := (h:ℝ) / 10^10

theorem add_cost (p : Point) (ps : List Point) :
    stepCost (total (p::ps)) = span p.1 ps * height p.2 + stepCost (total ps) := by
  unfold span stepCost height
  rw [total, Nat.cast_add, Nat.cast_mul]
  ring

theorem nonneg_span (a : ℕ) (ps : List Point) : 0 ≤ span a ps := by
  unfold span
  positivity

theorem span_le (a u : ℕ) :
    (u:ℝ) / (49*20000) - xpos a ≤ ((u-49*a:ℕ):ℝ) / (49*20000) := by
  have h : (u:ℝ) ≤ ↑(u-49*a:ℕ) + 49*a := by
    exact_mod_cast (show u ≤ (u-49*a)+49*a by omega)
  unfold xpos
  linarith

theorem upper_linear {u v w : ℕ → ℝ} {r a b : ℝ} (hr : 0 ≤ r)
    (pointwise : ∀ n, u n ≤ r * v n + w n) (hv : Upper v a) (hw : Upper w b) :
    Upper u (r*a+b) := by
  intro ε he
  let δ := ε / (r+1)
  have hp : 0 < δ := by unfold δ; positivity
  have eq : δ*(r+1) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hv δ hp,hw δ hp] with n v' w'
  have t := (pointwise n).trans (add_le_add (mul_le_mul_of_nonneg_left v' hr) w')
  linarith only [t,eq]

theorem last {f q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous q)
    (hf0 : ∀ x, 0 ≤ f x) (hq2 : ∀ x, q x ≤ 51/49) (a : ℕ) :
    excess f q (xpos a) ≤ span a [] * tailMass f q (xpos a) := by
  have hw : 51/49 - xpos a ≤ span a [] := by
    simpa only [span,width,Nat.cast_mul,Nat.cast_ofNat,show (51:ℝ)*20000/(49*20000)=51/49
      by norm_num] using span_le a (51*20000)
  unfold excess tailMass
  rw [← integral_const_mul]
  refine integral_mono (on_circle (by fun_prop))
    ((tail_integrable hf hq _).const_mul _) ?_
  intro x
  dsimp only
  by_cases h : xpos a < q x
  · rw [ite_eq_left h, mul_comm (span a [])]
    exact mul_le_mul_of_nonneg_left
      (max_le (by linarith only [hw,hq2 x]) (nonneg_span _ _)) (hf0 x)
  · rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero, mul_zero]

theorem advance {f q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous q)
    (hf0 : ∀ x, 0 ≤ f x) (a : ℕ) (p : Point) (ps : List Point) :
    excess f q (xpos a) ≤ span a (p::ps) * tailMass f q (xpos a) + excess f q (xpos p.1) := by
  have hw : xpos p.1 - xpos a ≤ span a (p::ps) := by
    have t := span_le a (49*p.1)
    rw [Nat.cast_mul,Nat.cast_ofNat] at t
    unfold span width xpos at *
    linarith
  have hp : 0 ≤ tailMass f q (xpos a) := by
    apply integral_nonneg
    intro x
    change 0 ≤ if xpos a < q x then f x else 0
    split <;> simp [hf0]
  exact (excess_step hf hq hf0 _ _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hw hp) _)

def Bounds (u : ℕ → ℝ → ℝ) (ps : List Point) : Prop :=
  ∀ p ∈ ps, Upper (fun n => u n (xpos p.1)) (height p.2)

theorem sub_excess {f q : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (hq : ∀ n, Continuous (q n)) (hf0 : ∀ n x, 0 ≤ f n x)
    (hq2 : ∀ n x, q n x ≤ 51/49) {p : Point} {ps : List Point}
    (b : Bounds (fun n => tailMass (f n) (q n)) (p::ps)) :
    Upper (fun n => excess (f n) (q n) (xpos p.1)) (stepCost (total (p::ps))) := by
  induction ps generalizing p with
  | nil =>
    rw [add_cost]
    have z : Upper (fun _ => 0) (stepCost (total [])) := by
      intro ε he
      exact Eventually.of_forall (fun _ => by simpa [stepCost,total] using he.le)
    exact upper_linear (nonneg_span _ _) (fun n => by
      simpa only [add_zero] using last (hf n) (hq n) (hf0 n) (hq2 n) p.1)
      (b p (by simp)) z
  | cons s ps ih =>
    rw [add_cost]
    exact upper_linear (nonneg_span _ _)
      (fun n => advance (hf n) (hq n) (hf0 n) _ _ _)
      (b p (by simp)) (ih (p:=s) (fun r hr => b r (List.mem_cons_of_mem _ hr)))

theorem signed_bound {w : ℕ → ℝ} {y : ℕ} {ps : List Point}
    (b : Bounds (U w) ((0,y)::ps)) :
    Upper (fun N => |signed N (cutoff N) w (residual N)|)
      (stepCost (total ((0,y)::ps))) := by
  have h := sub_excess (fun N => density_cont N (cutoff N) w (residual N))
    (fun N => (Q_cont (cutoff N)).norm) (fun _ _ => by unfold density; positivity)
    (fun N => Q_le (cutoff N)) b
  intro ε he
  filter_upwards [h ε he] with N hN
  have eq : excess (density N (cutoff N) w (residual N)) (fun x => ‖Q (cutoff N) x‖)
      (xpos 0) = ∫ x, density N (cutoff N) w (residual N) x * ‖Q (cutoff N) x‖ ∂circle := by
    simp [excess,xpos]
  exact (signed_abs _ _ _ _).trans (eq.symm.le.trans hN)

end
end R124.Paper.Subtable
end

-- R124Analysis.Selection
section
namespace R124.Paper.Subtable
open Filter Local Model
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def table (keep : ℕ → Bool) : List Input → List Point → List Point
  | r::rs, (_,h)::bs =>
    if keep r.pos then (r.pos,h)::table keep rs bs else table keep rs bs
  | _,_ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def chosen (keep : ℕ → Bool) := table keep models (bands.drop 1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def withInitial (keep : ℕ → Bool) := (0,26652908348)::chosen keep

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def small (pos : ℕ) : Bool :=
  [1,3,5,7,9,11,13,15,17,19,21,23,26,29,32,35,38,41,44,47,50,53,56,59,
    62,66,70,73,76,79,82,85,88,91,94,97,100,103,107,111,115,120,125,130,135,
    141,148].contains ((pos - 5360) / 40)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def large (pos : ℕ) : Bool :=
  !([139,141,143,145,147].contains ((pos - 5360) / 40))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_area :
    (chosen small).length = 47 ∧ total (withInitial small) = 9703053132000120 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_area :
    (chosen large).length = 144 ∧ total (withInitial large) = 9652522771653920 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chosen_bounds {w : ℕ → ℝ} {a : ℕ} {rs : List Input} {bs : List Point}
    {keep : ℕ → Bool} (ok : rs.all valid = true)
    (data : checkBands a rs bs = true)
    (h : ∀ r ∈ rs, keep r.pos = true → ∃ v, RowInput w r v) :
    Bounds (U w) (table keep rs bs) := by
  induction rs generalizing a bs with
  | nil => simp [Bounds,table]
  | cons r rs ih =>
    cases bs with
    | nil => simp [Bounds,table]
    | cons b bs =>
      obtain ⟨x,y⟩ := b
      simp only [checkBands, Bool.and_eq_true,decide_eq_true_eq] at data
      simp only [List.all_cons,Bool.and_eq_true] at ok
      have t := ih ok.2 data.2 (fun k hk => h k (List.mem_cons_of_mem _ hk))
      rw [table]
      split
      · rename_i hk
        obtain ⟨v,hv⟩ := h r (by simp) hk
        intro p hp
        rcases List.mem_cons.mp hp with hp|hp
        · subst p
          exact row_bound ok.1 hv data.1.2
        · exact t p hp
      · exact t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
structure Inputs (keep : ℕ → Bool) : Prop where
  localApprox : ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∃ _ : NeZero q, W ∣ q ∧
    Accuracy q ε
  initial : Initial weight
  comparisons : ∀ r ∈ models, keep r.pos = true → ∃ v, RowInput weight r v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residual {keep : ℕ → Bool} (h : Inputs keep) :
    Upper (fun N => |signed N (cutoff N) weight (Paper.residual N)|)
      (stepCost (total (withInitial keep))) := by
  apply signed_bound
  intro p hp
  rcases List.mem_cons.mp hp with hp|hp
  · subst p
    simpa [height,xpos] using initial_row h.initial
  exact chosen_bounds coefficients_ok.2 aligned h.comparisons p hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem selected_lower {keep : ℕ → Bool} (h : Inputs keep) (c : ℝ)
    (room : stepCost (total (withInitial keep)) + c ≤ 0.990275) :
    ∀ᶠ N in EvenLarge, c ≤ signed N (cutoff N) weight mang := by
  have m := two_main_terms (w:=weight) (by
    intro ε he
    obtain ⟨q,hq,div,e⟩ := h.localApprox ε he
    exact ⟨q,hq,profile q,comparison_of_accuracy div e⟩)
  filter_upwards [m.1 0.000001 (by norm_num),m.2 0.000001 (by norm_num),
    residual h 0.000001 (by norm_num)] with N h₂ h₃ ha
  have a := (abs_le.mp ha).1
  unfold M₂ at h₂
  unfold M₃ at h₃
  unfold signed at a ⊢
  linarith only [h₂,h₃,a,room]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem existence_of_47 (h : Inputs small) : Existence := by
  have s := selected_lower h (1/10000) (by rw [small_area.2]; norm_num [stepCost])
  let v := fun n => weight n / 14
  have hv : ValidWeight v := by
    intro n
    unfold v
    constructor <;> linarith [actual_bounds n]
  have low : ∀ n, 0.001/14 ≤ v n :=
    fun n => div_le_div_of_nonneg_right (actual_bounds n).1 (by norm_num)
  have e := existence_signed hv (by norm_num : (0:ℝ)<0.001/14) low (by
    filter_upwards [s] with N hs
    unfold v
    rw [signed_scale]
    linarith)
  obtain ⟨n₀,prop⟩ := eventually_atTop.mp (eventually_inf_principal.mp e)
  refine ⟨n₀,fun N ge even => ?_⟩
  obtain ⟨r,p,q,ne,lo,ij,jk,up,eq⟩ := prop N ge even
  exact ⟨r.p,r.q,r.i,r.j,r.k,(prime_iff _).mp p,(prime_iff _).mp q,ne,lo,ij,jk,up,eq⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem quantitative_of_144 (h : Inputs large) (hn : 0.92 ≤ normalizer)
    (hp : PairUpper) (hs : SideMoment) : Claim := by
  have s := selected_lower h 0.00532 (by rw [large_area.2]; norm_num [stepCost])
  have hw := (weight_bounds hn).1
  have cost : ∀ᶠ N in EvenLarge, deleteCost N ≤ 1/100000 :=
    (deleteCost_tendsto.eventually
      (ge_mem_nhds (by norm_num : (0:ℝ)<1/100000))).filter_mono inf_le_left
  have n : ∀ᶠ N in EvenLarge, 2 ≤ N := (eventually_ge_atTop 2).filter_mono inf_le_left
  suffices e : ∀ᶠ N in EvenLarge, Quantitative N (cutoff N) from
    eventually_atTop.1 (eventually_inf_principal.1 e)
  filter_upwards [s,real_second hw hp hs,positive_cutoff,n,cost] with N h1 h2 hl hN hc
  refine quantitative_of_raw hw hN hl hc ?_ h2
  have v : 0 ≤ V₂ N (cutoff N) weight mang := v2_nonneg N (cutoff N) hw
  change (521:ℝ)/100000 ≤ V₃ N (cutoff N) weight mang
  unfold signed at h1
  linarith only [h1,v]

end
end R124.Paper.Subtable
end

-- R124Analysis.Arcs
section
namespace R124.Paper.Arcs
open Finset Filter MeasureTheory Local Model
noncomputable section
open scoped Classical

def scale (n : ℕ) := (W:ℝ) * (n:ℝ) ^ ((12:ℝ)/25)
def majors (n : ℕ) : Set ℝ :=
  {x | ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ scale n ∧
    ∃ a : ℤ, (n:ℝ) * |(q:ℝ)*x - a| ≤ scale n}

theorem meas_major (n : ℕ) : MeasurableSet (majors n) := by
  unfold majors
  simp only [Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion (fun q => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (MeasurableSet.iUnion
      (fun a => measurableSet_le (by fun_prop) measurable_const))))

def exceptional (n : ℕ) (y : ℝ) :=
  {x : ℝ | y < ‖Q (cutoff n) x‖} ∩ (majors n)ᶜ

theorem meas_exceptional (n : ℕ) (y : ℝ) : MeasurableSet (exceptional n y) :=
  (isOpen_lt continuous_const (Q_cont (cutoff n)).norm).measurableSet.inter (meas_major n).compl

def rho (n : ℕ) (b : ℕ → ℝ) := density n (cutoff n) weight b

def massOn (n : ℕ) (s : Set ℝ) (b : ℕ → ℝ) :=
  ∫ x, s.indicator (rho n b) x ∂circle

theorem on_set (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) (b : ℕ → ℝ) :
    Integrable (s.indicator (rho n b)) circle :=
  (on_circle (density_cont n (cutoff n) weight b)).indicator hs

theorem T_sub (n L : ℕ) (w b c : ℕ → ℝ) (x : ℝ) :
    T n L w (fun k => b k - c k) x = T n L w b x - T n L w c x := by
  simp only [T,sub_mul,Complex.ofReal_sub,sum_sub_distrib,sub_div]

def keep (r : Input) (n k : ℕ) : Bool := decide (rough n r.M (firstQ r) k)

theorem keeps (r : Input) (ok : valid r = true) : KeepsLarge (keep r) := by
  intro n k p hk
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have ne := ok.1.1.2.2.2.2.2.1
  have a : 2 * firstQ r < r.M := by
    cases e : r.nodes with
    | nil => simp [e] at ne
    | cons d ds =>
      have u := (ok.2 d (by simp [e])).2.2.1
      simp [firstQ,e]
      omega
  apply decide_eq_true
  refine Or.inr ⟨p.pos,?_⟩
  rw [p.minFac_eq]
  calc
    n ^ firstQ r ≤ (k*k) ^ firstQ r := Nat.pow_le_pow_left hk.le _
    _ = k ^ (2*firstQ r) := by rw [pow_mul,sq]
    _ < k ^ r.M := Nat.pow_lt_pow_right p.one_lt a

def divisorPart (r : Input) (n k : ℕ) : ℝ :=
  if rough n r.M (firstQ r) k then Real.log n * divisorSum r n k else 0

theorem residual_split (n : ℕ) (r : Input) (k : ℕ) :
    residual n k - model r n k =
      primeError (keep r) n k - (truncation n k - divisorPart r n k) := by
  unfold residual model primeError keep divisorPart
  by_cases hr : rough n r.M (firstQ r) k <;> by_cases hp : Nat.Prime k <;>
    simp [hr,hp] <;> ring

theorem split_T (n : ℕ) (r : Input) (x : ℝ) :
    T n (cutoff n) weight (residual n) x - T n (cutoff n) weight (model r n) x =
    T n (cutoff n) weight (primeError (keep r) n) x -
      (T n (cutoff n) weight (truncation n) x - T n (cutoff n) weight (divisorPart r n) x) := by
  simp only [← T_sub,residual_split]

theorem triangle_sq (z u v : ℂ) :
    ‖z-(u-v)‖^2 ≤ 2*‖z‖^2+4*‖u‖^2+4*‖v‖^2 := by
  have a := (norm_sub_le z (u-v)).trans (add_le_add le_rfl (norm_sub_le u v))
  have b := pow_le_pow_left₀ (norm_nonneg _) a 2
  linarith only [b,sq_nonneg (‖z‖-(‖u‖+‖v‖)),sq_nonneg (‖u‖-‖v‖)]

theorem minor_point (n : ℕ) (r : Input) (x : ℝ) :
    diffDensity n (cutoff n) weight (model r n) x ≤
      2*rho n (primeError (keep r) n) x + 4*rho n (truncation n) x + 4*rho n (divisorPart r n) x := by
  unfold rho density diffDensity defect
  rw [split_T,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀
    (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_right _ _) 2).trans
      (triangle_sq _ _ _)) (by positivity)

theorem bound (n : ℕ) (r : Input) (y : ℝ) :
    discrepancy weight (model r) y n ≤
      massOn n (majors n) (residual n) + 2*energy n (cutoff n) weight (primeError (keep r) n) +
      4*massOn n (exceptional n y) (truncation n) +
      4*massOn n (exceptional n y) (divisorPart r n) := by
  have a := on_set n (meas_major n) (residual n)
  have b := (on_circle (density_cont n (cutoff n) weight (primeError (keep r) n))).const_mul (2:ℝ)
  have c := (on_set n (meas_exceptional n y) (truncation n)).const_mul (4:ℝ)
  have d := (on_set n (meas_exceptional n y) (divisorPart r n)).const_mul (4:ℝ)
  unfold discrepancy tailMass massOn
  rw [← parseval,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add' a b,← integral_add' (a.add b) c,← integral_add' ((a.add b).add c) d]
  apply integral_mono (tail_integrable (diff_cont _ _ _ _) (Q_cont _).norm _)
    (((a.add b).add c).add d)
  intro x
  have nn (u : ℕ → ℝ) : 0 ≤ rho n u x := by unfold rho density; positivity
  by_cases hit : y < ‖Q (cutoff n) x‖
  · by_cases m : x ∈ majors n
    · have t : diffDensity n (cutoff n) weight (model r n) x ≤ rho n (residual n) x := by
        unfold diffDensity defect rho density
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀
          (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_left _ _) _) (by positivity)
      have u := nn (primeError (keep r) n)
      simp only [Pi.add_apply,ite_eq_left hit,Set.indicator_of_mem m,
        Set.indicator_of_notMem (show x ∉ exceptional n y from fun e => e.2 m)]
      unfold rho at u t ⊢
      linarith only [t,u]
    · have mem : x ∈ exceptional n y := ⟨hit,m⟩
      simp only [Pi.add_apply,ite_eq_left hit,Set.indicator_of_mem mem,Set.indicator_of_notMem m,zero_add]
      exact minor_point n r x
  · have notmem : x ∉ exceptional n y := fun e => hit e.1
    simp only [Pi.add_apply,ite_eq_right hit,Set.indicator_of_notMem notmem,mul_zero,add_zero]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => by unfold rho density; positivity) _)
      (mul_nonneg (by norm_num) (nn _))

end
end R124.Paper.Arcs
end

-- R124Analysis.Exceptional
section
namespace R124.Paper.Orbit
open Finset MeasureTheory Filter Topology
noncomputable section

theorem directions : ∃ s : Finset ℂ, (∀ c ∈ s, ‖c‖ = 1) ∧
    ∀ u : ℂ, 0.24264 ≤ ‖u‖ → ∃ c ∈ s, 0.24 ≤ (c*u).re := by
  obtain ⟨a,sub,fin,cover⟩ := (isCompact_sphere (0:ℂ) 1).finite_cover_balls
    (show (0:ℝ) < 0.01 by norm_num)
  refine ⟨fin.toFinset, fun c hc => ?_, fun u hu => ?_⟩
  · simpa [Metric.mem_sphere] using sub (fin.mem_toFinset.mp hc)
  have p : 0 < ‖u‖ := by linarith
  have ne : u ≠ 0 := norm_pos_iff.mp p
  let b : ℂ := (‖u‖:ℂ)/u
  have h : ‖b‖ = 1 := by
    unfold b
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_self p.ne']
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (cover (show b ∈ Metric.sphere (0:ℂ) 1 by
    simpa [Metric.mem_sphere] using h))
  obtain ⟨ha,hb⟩ := Set.mem_iUnion.mp hc
  refine ⟨c,fin.mem_toFinset.mpr ha,?_⟩
  have d : ‖b-c‖ < 0.01 := by simpa [Metric.mem_ball,dist_eq_norm] using hb
  have e : (‖u‖:ℂ) - c*u = (b-c)*u := by rw [sub_mul]; unfold b; rw [div_mul_cancel₀ _ ne]
  have t := (le_abs_self _).trans (Complex.abs_re_le_norm ((‖u‖:ℂ) - c*u))
  rw [Complex.sub_re,Complex.ofReal_re,e,norm_mul] at t
  linarith only [hu,t,mul_lt_mul_of_pos_right d p]

def level (m : ℕ) (y : ℝ) := {x : ℝ | y < ‖Q m x‖}

theorem big_z {m : ℕ} {x y : ℝ} (hy : 0.268 ≤ y) (hx : x ∈ level m y) :
    0.24264 ≤ ‖z m x‖ := by
  have h := norm_sub_le (50*z m x) 1
  rw [norm_mul,norm_one] at h
  change y < ‖Q m x‖ at hx
  rw [Q,norm_div] at hx
  norm_num at h hx
  linarith only [h,hx,hy]

theorem measure_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ y : ℝ, 0.268 ≤ y →
    circle.real (level m y) ≤ C * Real.exp (-0.0288*m) := by
  obtain ⟨s,sc,proj⟩ := directions
  refine ⟨s.card,by positivity,?_⟩
  intro m hm y hy
  let g := fun (c : ℂ) (x : ℝ) => Real.exp (0.24*(m * (c*z m x).re))
  have meas : MeasurableSet (level m y) :=
    (isOpen_lt continuous_const (Q_cont m).norm).measurableSet
  have pt (x : ℝ) : (level m y).indicator (fun _ => Real.exp (0.0576*m)) x ≤ ∑ c ∈ s, g c x := by
    by_cases hx : x ∈ level m y
    · obtain ⟨c,hc,h⟩ := proj _ (big_z hy hx)
      rw [Set.indicator_of_mem hx]
      refine le_trans ?_ (single_le_sum (f:=fun d => g d x)
        (fun _ _ => (Real.exp_pos _).le) hc)
      unfold g
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]
    · rw [Set.indicator_of_notMem hx]
      exact sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have ig (c : ℂ) (_ : c ∈ s) : Integrable (g c) circle :=
    on_circle (by unfold g; have r124Fact0 := @z_cont; fun_prop)
  have t := integral_mono ((on_circle (continuous_const (y:=Real.exp (0.0576*m)))).indicator meas)
    (integrable_finsetSum _ ig) pt
  rw [integral_indicator meas,setIntegral_const,smul_eq_mul,integral_finsetSum _ ig] at t
  have e := t.trans (sum_le_sum (s:=s) (fun c hc => actual_moment c (sc c hc) 0.24 hm))
  rw [sum_const,nsmul_eq_mul] at e
  apply le_of_mul_le_mul_right _ (Real.exp_pos (0.0576*m))
  rw [mul_assoc,← Real.exp_add]
  convert e using 3
  ring

end
end R124.Paper.Orbit
end

-- R124Analysis.Minor
section
namespace R124.Paper.Arcs
open Filter MeasureTheory Topology Local Orbit
noncomputable section

theorem sharp_cutoff : ∀ᶠ n : ℕ in atTop, Real.log n ≤ 0.70 * (cutoff n:ℝ) := by
  have half : 0 < Real.log 2 / 16 := by positivity
  have lim := (isLittleO_log_rpow_atTop (show (0:ℝ)<0.005 by norm_num)).tendsto_div_nhds_zero
  have small := (lim.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (ge_mem_nhds half)
  filter_upwards [eventually_ge_atTop 2,cutoff_tendsto.eventually_ge_atTop 1000,small]
    with n hn hl hs
  have nn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have p : (0:ℝ) < n := by linarith
  have l : 0 < Real.log n := Real.log_pos nn
  have lg : 0 < Real.log 2 := by positivity
  have pt : (0:ℝ) < 16 * Real.logb 2 n := by unfold Real.logb; positivity
  change Real.log n / ((n:ℝ) ^ (0.005:ℝ)) ≤ _ at hs
  have d : 16 * Real.logb 2 n ≤ (n:ℝ)^(0.005:ℝ) := by
    rw [Real.logb,← mul_div_assoc,div_le_iff₀ lg]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<16)] at hs
    linarith
  have e := Real.log_le_log pt d
  rw [Real.log_rpow p] at e
  have up : Real.logb 2 ((n:ℝ)/(16 * Real.logb 2 n)) < (cutoff n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [Real.logb,Real.log_div p.ne' pt.ne',div_lt_iff₀ lg] at up
  have z : (1000:ℝ) ≤ cutoff n := by exact_mod_cast hl
  have t := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show (0:ℝ) ≤ (cutoff n:ℝ)+1 by positivity)
  linarith only [e,up,z,t]

def typeI : Prop :=
  ∀ᶠ n in EvenLarge, ∀ x ∉ majors n,
    ‖T n (cutoff n) weight (truncation n) x‖ ≤ (n:ℝ)^((0.5205):ℝ)

theorem minor_mass {n : ℕ} (hn : 0 < n) (y : ℝ)
    (u : ∀ x ∉ majors n, ‖T n (cutoff n) weight (truncation n) x‖ ≤ (n:ℝ)^((0.5205):ℝ)) :
    massOn n (exceptional n y) (truncation n) ≤
      circle.real (level (cutoff n) y) * Real.exp (Real.log n * 0.041) := by
  have p : (0:ℝ)<n := by exact_mod_cast hn
  let c := Real.exp (Real.log n * 0.041)
  have cp : 0 ≤ c := (Real.exp_pos _).le
  let s := level (cutoff n) y
  have m : MeasurableSet s := (isOpen_lt continuous_const (Q_cont (cutoff n)).norm).measurableSet
  have cmp (x : ℝ) : (exceptional n y).indicator (rho n (truncation n)) x ≤
      s.indicator (fun _ => c) x := by
    by_cases h : x ∈ exceptional n y
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show x ∈ s from h.1)]
      unfold rho density
      apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
      refine (pow_le_pow_left₀ (norm_nonneg _) (u x h.2) 2).trans ?_
      have e : ((n:ℝ)^(0.5205:ℝ))^2 = c*n := by
        rw [Real.rpow_def_of_pos p, sq,← Real.exp_add]
        unfold c
        conv_rhs => rhs; rw [← Real.exp_log p]
        rw [← Real.exp_add]
        ring_nf
      rw [e]
      linarith only [mul_nonneg cp p.le]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => cp) _
  have a := integral_mono (on_set n (meas_exceptional n y) _)
    ((on_circle (continuous_const (y:=c))).indicator m) cmp
  rw [integral_indicator m,setIntegral_const,smul_eq_mul] at a
  exact a

theorem minor_truncation (h : typeI) {y : ℝ} (hy : 0.268 ≤ y) :
    Upper (fun n => massOn n (exceptional n y) (truncation n)) 0 := by
  obtain ⟨C,hC,meas⟩ := measure_bound
  have t : Tendsto (fun n => (cutoff n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp cutoff_tendsto
  have t' : Tendsto (fun n => -(0.0001 * (cutoff n:ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (t.const_mul_atTop (by norm_num : (0:ℝ)<0.0001))
  have z : Tendsto (fun n => C * Real.exp (-(0.0001*(cutoff n:ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp t').const_mul C
  intro ε he
  have lower : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [h,sharp_cutoff.filter_mono lower, (eventually_ge_atTop 1).filter_mono lower,
    (cutoff_tendsto.eventually_ge_atTop 1).filter_mono lower,
    (z.eventually (ge_mem_nhds he)).filter_mono lower] with n hu log hn hl err
  rw [zero_add]
  refine (minor_mass hn y hu).trans ((mul_le_mul_of_nonneg_right (meas _ hl _ hy)
    (Real.exp_pos _).le).trans (le_trans ?_ err))
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [log])) hC

end
end R124.Paper.Arcs
end

-- R124Analysis.Totient
section
namespace R124.Paper.TypeOne
open Finset
noncomputable section

theorem product (s : Finset ℕ) (lo : ∀ x ∈ s, 2 ≤ x) :
    (∏ x ∈ s, x) ≤ (s.card+1) * ∏ x ∈ s, (x-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have ne : a ∉ s := fun h => (lt a h).false
    have ha := lo a (mem_insert_self _ _)
    have l (x : ℕ) (hx : x ∈ s) := lo x (mem_insert_of_mem hx)
    have sub : s ⊆ Ico 2 a := fun x hx => mem_Ico.mpr ⟨l x hx,lt x hx⟩
    have z := card_le_card sub
    rw [Nat.card_Ico] at z
    have e : a * (s.card+1) ≤ (s.card+1+1)*(a-1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      apply Nat.le_sub_of_add_le
      nlinarith [show s.card+2 ≤ a by omega]
    rw [prod_insert ne,prod_insert ne,card_insert_of_notMem ne]
    exact (Nat.mul_le_mul_left a (ih l)).trans (by
      rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul_right _ e)

theorem integer_coeff {d N : ℕ} (hd : 0 < d) (hi : d ≤ N) :
    d ≤ (Nat.log 2 N + 1) * d.totient := by
  have lo (p : ℕ) (h : p ∈ d.primeFactors) : 2 ≤ p := (Nat.prime_of_mem_primeFactors h).two_le
  have k : d.primeFactors.card ≤ Nat.log 2 N := by
    apply Nat.le_log_of_pow_le (by decide)
    have u := (prod_le_prod lo : (∏ _p ∈ d.primeFactors, (2:ℕ)) ≤ ∏ p ∈ d.primeFactors, p)
    rw [prod_const] at u
    exact (u.trans (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))).trans hi
  have b := Nat.mul_le_mul_left d.totient (product d.primeFactors lo)
  have t : 0 < ∏ p ∈ d.primeFactors, (p-1) := prod_pos (fun p h => by have := lo p h;omega)
  rw [Nat.totient_mul_prod_primeFactors,← mul_assoc,mul_comm d.totient] at b
  exact (Nat.le_of_mul_le_mul_right b t).trans (Nat.mul_le_mul_right _ (by omega))

def factor (N : ℕ) := (Nat.log 2 N:ℝ) + 1

theorem harmonic (N : ℕ) : ∑ j ∈ box N, (j:ℝ)⁻¹ ≤ 1 + Real.log N := by
  simpa only [box,harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log N

theorem coefficient {u d N : ℕ} (h : u ∣ d) (hd : 0 < d) (hi : d ≤ N) :
    |((ArithmeticFunction.moebius d:ℤ):ℝ) / d.totient *
       (u * ((ArithmeticFunction.moebius (d/u):ℤ):ℝ))| ≤ factor N * (↑(d/u:ℕ):ℝ)⁻¹ := by
  have m (n : ℕ) : |((ArithmeticFunction.moebius n:ℤ):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
  have p : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hu := Nat.pos_of_dvd_of_pos h hd
  have v : (0:ℝ) < ↑(d/u:ℕ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hd h) hu
  rw [abs_mul,abs_div,abs_mul,abs_of_pos p, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (m d) p.le)
    (mul_le_mul_of_nonneg_left (m (d/u)) (Nat.cast_nonneg (α:=ℝ) u))
    (by positivity) (by positivity)).trans ?_
  rw [mul_one,div_mul_eq_mul_div,one_mul,← div_eq_mul_inv,div_le_div_iff₀ p v]
  have e := integer_coeff hd hi
  unfold factor
  exact_mod_cast (Nat.mul_div_cancel' h).le.trans e

end
end R124.Paper.TypeOne
end

-- R124Analysis.Progression
section
namespace R124.Paper.TypeOne
open Finset Local
noncomputable section

def E (x : ℝ) := osc 1 x
theorem chord (y : ℝ) : 4 * |y - round y| ≤ ‖E y - 1‖ := by
  let t := Real.pi * (y - round y)
  let v : ℂ := (t:ℂ) * Complex.I
  have ev : E y = Complex.exp (v+v) := by
    unfold E osc
    have step : (↑(1:ℤ):ℂ) * (2 * Real.pi * Complex.I) * ↑y =
        v + v + (round y:ℂ) * (2 * Real.pi * Complex.I) := by
      unfold v t
      push_cast
      ring
    rw [step,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have e : E y - 1 = Complex.exp v * ((2:ℂ) * Real.sin t * Complex.I) := by
    have eq : Complex.exp v - Complex.exp (-v) = (2:ℂ) * Real.sin t * Complex.I := by
      unfold v
      rw [← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,Complex.sin_neg,Complex.cos_neg,
        Complex.ofReal_sin]
      ring
    rw [ev,Complex.exp_add,← eq,mul_sub,← Complex.exp_add v (-v),add_neg_cancel,Complex.exp_zero]
  have pt := Real.pi_pos
  have u : |t| = Real.pi * |y-round y| := by rw [show t = _ from rfl,abs_mul,abs_of_pos pt]
  have b : |t| ≤ Real.pi / 2 := by
    rw [u]
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_round y) pt.le]
  have s := Real.mul_abs_le_abs_sin b
  rw [u,← mul_assoc,div_mul_cancel₀ _ pt.ne'] at s
  rw [e,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
    show ‖Complex.exp v‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  norm_num
  linarith only [s]

def wave (a n : ℕ) (x : ℝ) := (weight (n+a):ℂ) * osc (↑(n+a:ℕ)) x
def block (N a u : ℕ) (x : ℝ) := ∑ j ∈ box (N/u), wave a (u*j) x

theorem wave_bound (a n : ℕ) (x : ℝ) : ‖wave a n x‖ ≤ 700 := by
  rw [wave,norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [actual_bounds (n+a)])]
  exact (actual_bounds _).2

theorem shifted (a u j : ℕ) (x : ℝ) :
    wave a (u*(j+W)) x = E (u*(W*x)) * wave a (u*j) x := by
  have eq : u*(j+W)+a ≡ u*j+a [MOD W] := by
    have h : u*W ≡ 0 [MOD W] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left W u)
    rw [mul_add]
    simpa using (h.add_left (u*j)).add_right a
  rw [wave,wave,weight_period eq,E,osc,osc,osc]
  rw [show (↑(↑(u*(j+W)+a:ℕ):ℤ):ℂ)*(2*Real.pi*Complex.I)*x =
    (↑(1:ℤ):ℂ)*(2*Real.pi*Complex.I)*↑((u:ℝ)*(W*x)) +
    (↑(↑(u*j+a:ℕ):ℤ):ℂ)*(2*Real.pi*Complex.I)*x by push_cast; ring,Complex.exp_add]
  ring

theorem block_trivial (N a u : ℕ) (x : ℝ) :
    ‖block N a u x‖ ≤ 700 * (↑(N/u:ℕ):ℝ) := by
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum (fun j _ => wave_bound a (u*j) x)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_box,mul_comm])

theorem box_append (f : ℕ → ℂ) (n m : ℕ) :
    (∑ j ∈ box (n+m), f j) = (∑ j ∈ box n, f j) + ∑ j ∈ box m, f (j+n) := by
  have b (g : ℕ → ℂ) (t : ℕ) :
      ∑ i ∈ box t, g i = ∑ j ∈ range t, g (1+j) := by
    rw [box,← Finset.Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range,show Order.succ t - 1 = t by rfl]
  simp_rw [b]
  rw [sum_range_add]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [show 1+(n+i) = (1+i)+n by omega])

theorem block_nontrivial (N a u : ℕ) (x : ℝ) :
    (4 * |u*(W*x)-round (u*(W*x))|) * ‖block N a u x‖ ≤ 1400*W := by
  let m := N/u
  let f := fun j => wave a (u*j) x
  let z := E (u*(W*x))
  have t := box_append f W m
  rw [add_comm W m,box_append] at t
  have s : (∑ j ∈ box m, f (j+W)) = z * block N a u x := by
    unfold f z block m
    simp_rw [shifted,← mul_sum]
  rw [s] at t
  have eq : (z-1)*block N a u x = (∑ j ∈ box W, f (j+m)) - ∑ j ∈ box W, f j := by
    rw [sub_mul,one_mul]
    change block N a u x + _ = _ at t
    linear_combination -t
  have c (g : ℕ → ℕ) : ‖∑ j ∈ box W, f (g j)‖ ≤ 700*(W:ℝ) := by
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum (fun j _ => wave_bound a (u*g j) x)).trans_eq
      (by rw [sum_const,nsmul_eq_mul,card_box,mul_comm])
  refine (mul_le_mul_of_nonneg_right (chord _) (norm_nonneg _)).trans ?_
  rw [← norm_mul,eq]
  exact (norm_sub_le _ _).trans ((add_le_add (c (fun j => j+m)) (c id)).trans_eq (by ring))

end
end R124.Paper.TypeOne
end

-- R124Analysis.Ramanujan
section
namespace R124.Paper.TypeOne
open Finset Local
noncomputable section

set_option maxHeartbeats 600000 in
def coeff (d u : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d:ℤ):ℝ)/d.totient *
    (u*((ArithmeticFunction.moebius (d/u):ℤ):ℝ))

set_option maxHeartbeats 600000 in
theorem progression_sum (N a u : ℕ) (hu : 0 < u) (x : ℝ) :
    (∑ n ∈ box N with u ∣ n, wave a n x) = block N a u x := by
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

set_option maxHeartbeats 600000 in
theorem expand_d {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ((ArithmeticFunction.moebius d:ℤ):ℝ)/d.totient * ram d n =
      ∑ u ∈ d.divisors, if u ∣ n then coeff d u else 0 := by
  have e : (d.gcd n).divisors = d.divisors.filter (fun u => u ∣ n) := by
    ext u
    have p := Nat.gcd_pos_of_pos_left n hd
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,p.ne',hd.ne']
  rw [ram,e,mul_sum,← sum_filter]
  rfl

set_option maxHeartbeats 600000 in
def sliceG (N a : ℕ) (x : ℝ) := ∑ n ∈ box N, (truncation N n:ℂ) * wave a n x

set_option maxHeartbeats 600000 in
theorem expand_g (N a : ℕ) (x : ℝ) :
    sliceG N a x = ∑ d ∈ box (radius N), ∑ u ∈ d.divisors,
      (coeff d u:ℂ) * block N a u x := by
  unfold sliceG truncation
  simp only [Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro d hd
  have h : 0 < d := (mem_Icc.mp hd).1
  simp_rw [expand_d h,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro u hu
  have up := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1 h
  rw [← progression_sum N a u up, mul_sum,sum_filter]
  refine sum_congr rfl ?_
  intro n _
  split <;> simp

set_option maxHeartbeats 600000 in
theorem divisors_box {d R : ℕ} (hd : d ∈ box R) :
    d.divisors = (box R).filter (fun u => u ∣ d) := by
  have p : 0 < d := (mem_Icc.mp hd).1
  ext u
  rw [Nat.mem_divisors,mem_filter]
  constructor
  · intro h
    exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 p,
      (Nat.le_of_dvd p h.1).trans (mem_Icc.mp hd).2⟩,h.1⟩
  · exact fun h => ⟨h.2,p.ne'⟩

set_option maxHeartbeats 600000 in
theorem coeff_sum {R N u : ℕ} (hi : R ≤ N) :
    (∑ d ∈ box R with u ∣ d, |coeff d u|) ≤ factor N * (1+Real.log N) := by
  have k (d : ℕ) (h : d ∈ (box R).filter (fun d => u ∣ d)) :
      0 < d ∧ d ≤ N ∧ u ∣ d := by
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp m).1,(mem_Icc.mp m).2.trans hi,e⟩
  have t : 0 ≤ factor N := by unfold factor; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic N) t)
  rw [mul_sum]
  refine sum_push (fun d => d/u) ?_ ?_ ?_ (fun _ _ => by positivity)
  · intro d hd
    obtain ⟨l,r,e⟩ := k d hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l e) (Nat.pos_of_dvd_of_pos e l),
      (Nat.div_le_self _ _).trans r⟩
  · intro a ha b hb eq
    have m := congrArg (u*·) eq
    rwa [Nat.mul_div_cancel' (k _ ha).2.2,Nat.mul_div_cancel' (k _ hb).2.2] at m
  · intro d hd
    obtain ⟨l,r,e⟩ := k d hd
    exact coefficient e l r

set_option maxHeartbeats 600000 in
theorem slice_le {N : ℕ} (hi : radius N ≤ N) (a : ℕ) (x : ℝ) :
    ‖sliceG N a x‖ ≤ factor N * (1+Real.log N) *
      ∑ u ∈ box (radius N), ‖block N a u x‖ := by
  rw [expand_g]
  have e (d : ℕ) (hd : d ∈ box (radius N)) :
      (∑ u ∈ d.divisors, (coeff d u:ℂ) * block N a u x) =
      ∑ u ∈ box (radius N), if u ∣ d then (coeff d u:ℂ) * block N a u x else 0 := by
    rw [divisors_box hd,sum_filter]
  rw [sum_congr rfl e,sum_comm,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun u _ => ?_))
  rw [← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,← sum_mul]
  exact mul_le_mul_of_nonneg_right (coeff_sum hi) (norm_nonneg _)

set_option maxHeartbeats 600000 in
theorem T_le {N L : ℕ} {x B : ℝ} (hn : 1 ≤ N) (hi : radius N ≤ N) (hl : 0 < L)
    (bound : ∀ a : ℕ, (∑ u ∈ box (radius N), ‖block N a u x‖) ≤ B) :
    ‖T N L weight (truncation N) x‖ ≤ factor N * (1+Real.log N) * B := by
  have p : 0 < (L:ℝ) := by exact_mod_cast hl
  have t : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn)
  have h (i : ℕ) (_ : i ∈ box L) :
      ‖sliceG N (2^i) x‖ ≤ factor N * (1+Real.log N) * B :=
    (slice_le hi _ _).trans (mul_le_mul_of_nonneg_left (bound _)
      (by unfold factor; positivity))
  have d := (norm_sum_le _ _).trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,card_box,mul_comm] at d
  rw [T,norm_div,Complex.norm_natCast,div_le_iff₀ p]
  simpa only [sliceG,wave,Complex.ofReal_mul,mul_assoc] using d

end
end R124.Paper.TypeOne
end

-- R124Analysis.Residues
section
namespace R124.Paper.TypeOne
open Finset Local
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
def rem (z : ℚ) (y : ℝ) (u : ℕ) : ℤ := z.num*u - z.den*round (u*y)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem rem_dvd (z : ℚ) (y : ℝ) {u v : ℕ} (h : rem z y u = rem z y v) :
    (z.den : ℤ) ∣ (u:ℤ) - v := by
  have t : (z.den : ℤ) ∣ z.num * ((u:ℤ)-v) := by
    refine ⟨round (u*y) - round (v*y),?_⟩
    unfold rem at h
    rw [mul_sub,mul_sub]
    omega
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at t
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact z.reduced.symm.dvd_of_dvd_mul_left t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem rem_zero (z : ℚ) (y : ℝ) {u : ℕ} (h : rem z y u = 0) : z.den ∣ u := by
  have e := rem_dvd z y (u:=u) (v:=0) (by simpa [rem] using h)
  apply Int.ofNat_dvd.mp; simpa using e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem rem_inj (z : ℚ) (y : ℝ) {u v : ℕ} (eq : rem z y u = rem z y v)
    (same : u/z.den = v/z.den) : u = v := by
  have e := rem_dvd z y eq
  have t : u ≡ v [MOD z.den] := by
    rw [Nat.modEq_iff_dvd]
    exact (dvd_neg.mpr e) |>.trans (by rw [neg_sub])
  have b := Nat.div_add_mod u z.den
  rw [same,show u % z.den=v % z.den from t,Nat.div_add_mod] at b
  exact b.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
def Close (z : ℚ) (y : ℝ) (R : ℕ) : Prop := (R:ℝ) * |z.den*y - z.num| ≤ 1/2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem remainder_bound {z : ℚ} {y : ℝ} {u R : ℕ} (ap : Close z y R) (hu : u ≤ R) :
    (↑(rem z y u).natAbs : ℝ) ≤ z.den * |u*y - round (u*y)| + 1/2 := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,rem]
  push_cast
  have b := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (abs_nonneg _)).trans ap
  rw [show (z.num:ℝ)*u - z.den*round (u*y) =
      z.den*(u*y - round (u*y)) - (u:ℝ)*(z.den*y - z.num) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) z.den),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u)]
  exact add_le_add le_rfl b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem rem_upper {z : ℚ} {y : ℝ} {u R : ℕ} (ap : Close z y R) (hu : u ≤ R) :
    (rem z y u).natAbs ≤ z.den := by
  have d : (1:ℝ) ≤ z.den := by exact_mod_cast z.pos
  have t := mul_le_mul_of_nonneg_left (abs_sub_round (u*y)) (Nat.cast_nonneg (α:=ℝ) z.den)
  exact_mod_cast (show (↑(rem z y u).natAbs:ℝ) ≤ z.den by
    linarith only [remainder_bound ap hu,d,t])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem block_rem {z : ℚ} {x : ℝ} {u R : ℕ} (ap : Close z (W*x) R) (hu : u ≤ R)
    (nz : rem z (W*x) u ≠ 0) (N a : ℕ) :
    ‖block N a u x‖ ≤ (700*(W:ℝ)*z.den) * (↑(rem z (W*x) u).natAbs : ℝ)⁻¹ := by
  have r : (1:ℝ) ≤ ↑(rem z (W*x) u).natAbs := by
    exact_mod_cast (show 1 ≤ (rem z (W*x) u).natAbs from Int.natAbs_pos.mpr nz)
  have b : (↑(rem z (W*x) u).natAbs : ℝ) ≤ 2*z.den*|u*(W*x)-round (u*(W*x))| :=
    by linarith only [r,remainder_bound ap hu]
  rw [← div_eq_mul_inv,le_div_iff₀ (by linarith)]
  have u1 := mul_le_mul_of_nonneg_left b (norm_nonneg (block N a u x))
  have u2 := mul_le_mul_of_nonneg_left (block_nontrivial N a u x)
    (Nat.cast_nonneg (α:=ℝ) z.den)
  linarith only [u1,u2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem sum_zero {R N : ℕ} {z : ℚ} {x : ℝ} (hi : R ≤ N) (a : ℕ) :
    ∑ u ∈ box R with rem z (W*x) u = 0, ‖block N a u x‖ ≤
      (700*N/z.den)*(1+Real.log N) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic N) (by positivity : (0:ℝ) ≤ 700*N/z.den))
  rw [mul_sum]
  have k (u : ℕ) (h : u ∈ (box R).filter (fun u => rem z (W*x) u = 0)) :
      0 < u ∧ u ≤ N ∧ z.den ∣ u := by
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp m).1,(mem_Icc.mp m).2.trans hi,rem_zero z _ e⟩
  refine sum_push (fun u => u/z.den) ?_ ?_ ?_ (fun _ _ => by positivity)
  · intro u hu
    obtain ⟨l,t,d⟩ := k u hu
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l d) z.pos,(Nat.div_le_self _ _).trans t⟩
  · intro u hu v hv e
    exact rem_inj _ _ ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) e
  · intro u hu
    obtain ⟨_,_,d⟩ := k u hu
    refine (block_trivial _ _ _ _).trans ?_
    rw [← div_eq_mul_inv, div_div, ← Nat.cast_mul,Nat.mul_div_cancel' d,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
def addr (z : ℚ) (y : ℝ) (u : ℕ) : Bool × ℕ × ℕ :=
  (decide (rem z y u < 0), u/z.den, (rem z y u).natAbs)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem addr_inj (z : ℚ) (y : ℝ) {u v : ℕ} (e : addr z y u = addr z y v) : u = v := by
  simp only [addr,Prod.mk.injEq,decide_eq_decide] at e
  exact rem_inj z y (by omega) e.2.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem sum_nonzero {R N : ℕ} {z : ℚ} {x : ℝ} (ap : Close z (W*x) R)
    (hi : z.den ≤ N) (a : ℕ) :
    ∑ u ∈ box R with rem z (W*x) u ≠ 0, ‖block N a u x‖ ≤
      1400*W*((R:ℝ)+z.den)*(1+Real.log N) := by
  let s := (univ : Finset Bool) ×ˢ (range (R/z.den+1) ×ˢ box N)
  let f := fun r : Bool × ℕ × ℕ => (700*(W:ℝ)*z.den)*(r.2.2:ℝ)⁻¹
  apply le_trans (b:=∑ r ∈ s, f r)
  · refine sum_push (addr z (W*x)) ?_ (fun _ _ _ _ e => addr_inj _ _ e) ?_
      (fun _ _ => by unfold f; positivity)
    · intro u hu
      obtain ⟨m,e⟩ := mem_filter.mp hu
      have t := (mem_Icc.mp m).2
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_iff.mpr (Nat.div_le_div_right t)),mem_Icc.mpr ⟨Int.natAbs_pos.mpr e,
          (rem_upper ap t).trans hi⟩⟩⟩
    · intro u hu
      exact block_rem ap (mem_Icc.mp (mem_filter.mp hu).1).2 (mem_filter.mp hu).2 _ _
  simp only [s,f,sum_product,← mul_sum,sum_const,nsmul_eq_mul,card_range,card_univ,
    Fintype.card_bool,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  have h : ((↑(R/z.den:ℕ):ℝ)+1)*z.den ≤ (R:ℝ)+z.den := by
    rw [add_mul,one_mul]
    exact add_le_add_left (by exact_mod_cast Nat.div_mul_le_self R z.den) _
  have b : 0 ≤ 1+Real.log N := by
    have m : (1:ℝ) ≤ N := by exact_mod_cast z.pos.trans_le hi
    linarith [Real.log_nonneg m]
  have v := mul_le_mul_of_nonneg_left (harmonic N)
    (by positivity : (0:ℝ) ≤ 2*((↑(R/z.den:ℕ):ℝ)+1)*(700*W*z.den))
  linarith only [v,mul_le_mul_of_nonneg_right h (show 0 ≤ 1400*(W:ℝ)*(1+Real.log N) by positivity)]

end
end R124.Paper.TypeOne
end

-- R124Analysis.Dirichlet
section
namespace R124.Paper.TypeOne
open Finset Local Arcs Filter
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
def cap (n : ℕ) := (n:ℝ) ^ (0.52:ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem cap_bounds {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cap n ∧ cap n ≤ n := by
  have z : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.one_le_rpow z (by norm_num),?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le z (show (0.52:ℝ) ≤ 1 by norm_num)).trans_eq
    (Real.rpow_one _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem half_radius : ∀ᶠ n : ℕ in atTop, 2*(radius n:ℝ) ≤ cap n := by
  have h := (tendsto_rpow_atTop (show (0:ℝ) < 0.02001 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_ge_atTop 2,eventually_ge_atTop 1] with n h1 hn
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  rw [cap,show (0.52:ℝ) = 0.02001 + 49999/100000 by norm_num, Real.rpow_add pn]
  exact mul_le_mul h1 (Nat.floor_le (by positivity)) (by positivity) (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem approx (y : ℝ) {A : ℝ} (h : 1 ≤ A) :
    ∃ z : ℚ, (z.den:ℝ) ≤ A ∧ A * |z.den*y-z.num| ≤ 1 := by
  have l : 0 < ⌊A⌋₊ := Nat.le_floor (by simpa using h : (↑(1:ℕ):ℝ) ≤ A)
  obtain ⟨z,hz,le⟩ := Real.exists_rat_abs_sub_le_and_den_le y l
  refine ⟨z,(Nat.cast_le.mpr le).trans (Nat.floor_le (by linarith)),?_⟩
  have d : (0:ℝ) < z.den := by exact_mod_cast z.pos
  rw [Rat.cast_def,← div_div,le_div_iff₀ d] at hz
  have t (b : ℝ) : |b| * z.den = |b * z.den| := by rw [abs_mul,abs_of_pos d]
  rw [t,sub_mul,div_mul_cancel₀ _ d.ne',mul_comm y] at hz
  rw [le_div_iff₀ (by positivity)] at hz
  exact (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one A).le (abs_nonneg _)).trans
    (by linarith only [hz])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem approx_minor {n : ℕ} (hn : 1 ≤ n) (rad : 2*(radius n:ℝ) ≤ cap n)
    {x : ℝ} (m : x ∉ majors n) :
    ∃ z : ℚ, Close z (W*x) (radius n) ∧ (z.den:ℝ) ≤ cap n ∧ (n:ℝ)/z.den ≤ cap n := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  let P := (n:ℝ)^(0.48:ℝ)
  have sc : scale n = (W:ℝ)*P := by unfold scale P; norm_num
  have pp : 0 < P := by unfold P; positivity
  have pw : (1:ℝ) ≤ W := by exact_mod_cast W_pos
  have cp : 0 < cap n := lt_of_lt_of_le zero_lt_one (cap_bounds hn).1
  have id : P * cap n = n := by
    unfold P cap
    rw [← Real.rpow_add pn,show (0.48:ℝ)+0.52 = 1 by norm_num,Real.rpow_one]
  obtain ⟨z,top,small⟩ := approx (W*x) (cap_bounds hn).1
  have low : P < z.den := by
    by_contra! bad
    apply m
    refine ⟨W*z.den,Nat.mul_pos W_pos z.pos,?_,z.num,?_⟩
    · rw [Nat.cast_mul,sc]
      exact mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg W)
    rw [Nat.cast_mul,show (W:ℝ)*z.den*x = z.den*(W*x) by ring]
    rw [sc]
    have g := mul_le_mul_of_nonneg_left small pp.le
    rw [← mul_assoc,id,mul_one] at g
    exact g.trans (le_mul_of_one_le_left pp.le pw)
  refine ⟨z,?_,top,(div_le_iff₀ (by exact_mod_cast z.pos : (0:ℝ)<z.den)).mpr ?_⟩
  · unfold Close
    linarith only [mul_le_mul_of_nonneg_right rad (abs_nonneg (z.den*(W*x)-z.num)),small]
  · rw [mul_comm]
    exact id.symm.le.trans (mul_le_mul_of_nonneg_right low.le cp.le)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
def multiplier : ℝ := 700 + 2800*(W:ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem all_blocks {n : ℕ} (hn : 1 ≤ n) (rad : 2*(radius n:ℝ) ≤ cap n)
    {x : ℝ} (m : x ∉ majors n) (a : ℕ) :
    ∑ u ∈ box (radius n), ‖block n a u x‖ ≤ multiplier * cap n * (1 + Real.log n) := by
  obtain ⟨z,ap,hi,lo⟩ := approx_minor hn rad m
  have r : (radius n:ℝ) ≤ cap n := by linarith [Nat.cast_nonneg (α:=ℝ) (radius n)]
  have rr : radius n ≤ n := by exact_mod_cast (r.trans (cap_bounds hn).2)
  have zz : z.den ≤ n := by exact_mod_cast (hi.trans (cap_bounds hn).2)
  rw [← sum_filter_add_sum_filter_not _ (fun u => rem z (W*x) u = 0)]
  apply (add_le_add (sum_zero (z:=z) (x:=x) rr a) (sum_nonzero ap zz a)).trans
  rw [← add_mul]
  have hp : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_div_assoc]
  unfold multiplier
  linarith only [lo,mul_le_mul_of_nonneg_left (add_le_add r hi) (Nat.cast_nonneg (α:=ℝ) W)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem factor_upper {n : ℕ} (h : 1 ≤ Real.log n) : factor n ≤ 3 * Real.log n := by
  have a := Real.natLog_le_logb n 2
  rw [Nat.cast_ofNat,Real.logb,le_div_iff₀ (by positivity)] at a
  have k := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))
  unfold factor
  linarith only [h,a,k]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem absorb :
    ∀ᶠ n : ℕ in atTop, factor n * (1+Real.log n) *
      (multiplier * cap n * (1+Real.log n)) ≤ (n:ℝ)^(0.5205:ℝ) := by
  have pos : 0 < multiplier := by unfold multiplier; positivity
  have t := (isLittleO_log_rpow_rpow_atTop (3:ℕ)
    (by norm_num : (0:ℝ) < 0.0005)).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,l.eventually_ge_atTop 1,
    t.eventually (ge_mem_nhds (by positivity : (0:ℝ)<1/(12*multiplier)))] with n hn h g
  change 1 ≤ Real.log n at h
  have hi : 1+Real.log n ≤ 2*Real.log n := by linarith
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have pc : 0 < cap n := by unfold cap; positivity
  have nn : 0 < Real.log n := by linarith
  change Real.log n ^ (↑(3:ℕ):ℝ) / (n:ℝ)^(0.0005:ℝ) ≤ _ at g
  rw [Real.rpow_natCast,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at g
  calc
    _ ≤ (3*Real.log n)*(2*Real.log n)*(multiplier * cap n * (2*Real.log n)) := by
      have f : 0 ≤ factor n := by unfold factor; positivity
      gcongr
      exact factor_upper h
    _ = Real.log n ^ 3 * (12*multiplier) * cap n := by ring
    _ ≤ (n:ℝ)^(0.0005:ℝ)*cap n := mul_le_mul_of_nonneg_right g pc.le
    _ = _ := by rw [cap,← Real.rpow_add pn]; norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem typeI_proved : typeI := by
  have lower : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [absorb.filter_mono lower,half_radius.filter_mono lower,
    (eventually_ge_atTop 1).filter_mono lower,
    (cutoff_tendsto.eventually_ge_atTop 1).filter_mono lower] with n h rad hn hl
  intro x hx
  have t : (radius n:ℝ) ≤ n := by
    linarith only [rad,(cap_bounds hn).2,Nat.cast_nonneg (α:=ℝ) n]
  exact (T_le hn (by exact_mod_cast t) hl (all_blocks hn rad hx)).trans h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem error_vanishes {y : ℝ} (hy : 0.268 ≤ y) :
    Upper (fun n => massOn n (exceptional n y) (truncation n)) 0 :=
  minor_truncation typeI_proved hy

end
end R124.Paper.TypeOne
end
