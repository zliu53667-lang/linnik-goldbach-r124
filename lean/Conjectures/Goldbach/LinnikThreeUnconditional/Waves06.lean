import Conjectures.Goldbach.LinnikThreeUnconditional.Waves05
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves03

-- R124Port.TreeCross
section
namespace R124.Paper.Tree
open Finset Filter Curve Curve.Grid Marks Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

set_option maxHeartbeats 1000000 in
def Counts (c : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N,
    perClass N a.ij a.b ≤ a.K*c+(a.K+1)*ε

set_option maxHeartbeats 1000000 in
theorem all_classes {c j δ : ℝ} (q : Counts c) (t : 0 < δ) (u : c+δ ≤ j) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N), (2:ℕ)^ij.2 ≤ 2^ij.1 →
      ∀ b ∈ range W, perClass N ij b ≤ j*Euler.classMain N ij b + 5*δ := by
  have v : Tendsto (fun n : ℕ => Real.log n ^ 2 / (2*(n:ℝ))) atTop (𝓝 0) := by
    have g := (Real.isLittleO_pow_log_id_atTop (n:=2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    convert g.div_const 2 using 1
    · ext n
      simp only [Function.comp_apply,id_eq]
      ring
    · norm_num
  filter_upwards [q δ t, eventually_ge_atTop (W*W),eventually_ge_atTop 2,
    deleteCost_tendsto.eventually (ge_mem_nhds t),v.eventually (ge_mem_nhds t)]
    with N h w n y z
  intro ij hi o b hb
  have k (l : Euler.classMain N ij b = 0)
      (r : LayerBounds N ij b (Euler.classMain N ij b) δ 0 0 0 0 0) :
      perClass N ij b ≤ j*Euler.classMain N ij b + 5*δ := by
    have g := (row_of_layer (ε:=5*δ) n (by positivity) (by linarith)
      (by rw [show 5*δ/5=δ by ring]; exact r)).2
    simpa only [l,mul_zero,zero_add] using g
  by_cases i : b.Coprime W
  · by_cases f : (b+Euler.shift ij).Coprime W
    · let a : Row N := ⟨ij,b,n,hi,o,hb,i,f⟩
      have e : perClass N ij b ≤ Euler.classMain N ij b*c+(Euler.classMain N ij b+1)*δ := h a
      linarith only [t, e, mul_le_mul_of_nonneg_left u (show 0 ≤ Euler.classMain N ij b from a.kn)]
    exact k (Euler.zero_right _ _ f) (Euler.right_layers _ f o w t _ _ _ _ _)
  exact k (Euler.zero_left _ _ i) (Euler.left_layers _ i t z _ _ _ _ _)

set_option maxHeartbeats 1000000 in
theorem cross_of_counts {c j : ℝ} (h : Counts c) (l : c < j)
    (p : 0 ≤ j) (u : j ≤ 5) :
    Upper (fun n => cross n (cutoff n) weight mang - j*mainOff n) 0 := by
  intro ε e
  let δ := min (j-c) (ε/(4900000*W+196))
  have t : 0 < δ := lt_min (sub_pos.mpr l) (by positivity)
  have y : c+δ ≤ j := by linarith only [show δ ≤ j-c from min_le_left _ _]
  have z := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.11)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (ge_mem_nhds t)
  have hε : (W:ℝ)*(4900000*δ)+196*δ ≤ ε := by
    have v := (le_div_iff₀ (by positivity : 0 < 4900000*(W:ℝ) + 196)).mp
      (show δ ≤ ε/(4900000*W+196) from min_le_right _ _)
    linarith only [v]
  have lo : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [(all_classes h t y).filter_mono lo, Euler.gap_estimate.filter_mono lo,
    z.filter_mono lo,(deleteCost_tendsto.eventually (ge_mem_nhds t)).filter_mono lo,
    (cutoff_tendsto.eventually_gt_atTop 0).filter_mono lo] with N a b d g f
  have direct (ij) (hi : ij ∈ off (cutoff N)) (o : (2:ℕ)^ij.2 ≤ 2^ij.1) :
      inner N weight mang ij ≤ j*directedValue N W weight ij + ε := by
    rw [directed_classes N ij o]
    refine (prime_inner N ij).trans ?_
    have s (r : ℕ) (hr : r ∈ range W) :
        weight (r+2^ij.1)^2*perClass N ij r ≤ j*(weight (r+2^ij.1)^2*centerClass N ij r) +
          4900000*δ := by
      have v := ((abs_le.mp (b ij hi o r)).2.trans d)
      have k : perClass N ij r ≤ j*centerClass N ij r+10*δ := by
        linarith only [a ij hi o r hr, mul_le_mul_of_nonneg_left v p,
          mul_le_mul_of_nonneg_right u t.le]
      linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg (weight (r+2^ij.1))),
        mul_le_mul_of_nonneg_right (weightSq (r+2^ij.1)) t.le]
    have w := sum_le_sum s
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range] at w
    rw [PrimeTransfer.weighted, PrimeTransfer.weighted]
    linarith only [w,g,hε]
  have each (ij) (hi : ij ∈ off (cutoff N)) :
      inner N weight mang ij ≤ j*gapValue N W weight ij + ε := by
    unfold gapValue
    split
    · next o => exact direct _ hi o
    next o =>
      obtain ⟨m,r⟩ := mem_filter.mp hi
      have v : ij.swap ∈ off (cutoff N) := mem_filter.mpr
        ⟨mem_product.mpr ⟨(mem_product.mp m).2,(mem_product.mp m).1⟩, Ne.symm r⟩
      rw [swap_inner N weight mang ij]
      exact direct _ v (le_of_not_ge o)
  have total := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at total
  have cs : ((off (cutoff N)).card:ℝ) ≤ (cutoff N:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (by simp)
  simp only [cross,mainOff,zero_add,←mul_div_assoc,←sub_div]
  rw [div_le_iff₀ (by positivity)]
  linarith only [total,mul_le_mul_of_nonneg_right cs e.le]

set_option maxHeartbeats 1000000 in
theorem cross_low (hg : PrimitiveGRH) :
    Upper (fun n => cross n (cutoff n) weight mang - 4.000013*mainOff n) 0 :=
  cross_of_counts (c:=4.000012) (fun _ e => low_prime hg e) (by norm_num) (by norm_num) (by norm_num)

end
end R124.Paper.Tree
end

-- R124Port.HighRate
section
namespace R124.Paper.Tree.High
open Finset Filter Curve Curve.Grid Marks Sift Marked
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1000000 in
def ρ : ℝ := 1/10^16
set_option maxHeartbeats 1000000 in
def old (x : ℝ) := (1-x)/2 - ρ
set_option maxHeartbeats 1000000 in
def ideal (x : ℝ) := coefficient false ((1-x)/2) x
set_option maxHeartbeats 1000000 in
def choose (x y z : ℝ) : Prop :=
  3/50 ≤ y+z ∧ y+z ≤ 2/9 ∧ Switch.v x < Switch.v (y+z) ∧
  2*x+y+z+2*ρ ≤ Switch.v (y+z)
set_option maxHeartbeats 1000000 in
def useLevel (x y z : ℝ) := if choose x y z then Switch.v (y+z) else Switch.v x
set_option maxHeartbeats 1000000 in
def reassigned (x y z : ℝ) := useLevel x y z - ρ - x - y - z
set_option maxHeartbeats 1000000 in
def box (x y z : ℝ) : Prop :=
  η < z ∧ z ≤ 1/5 ∧ z < y ∧ y ≤ 3*z ∧ y < x ∧ x ≤ y+z
set_option maxHeartbeats 1000000 in
def reward (x y z : ℝ) :=
  if box x y z then max 0 (Marks.delta x y z - ρ/η)/z else 0

variable {x y z : ℝ}
set_option maxHeartbeats 1000000 in
theorem rp : 0 < ρ := by norm_num [ρ]
set_option maxHeartbeats 1000000 in
theorem k2 : κ ≤ 2 := k_cap.trans (by norm_num)

set_option maxHeartbeats 1000000 in
theorem hi_two (x : ℝ) : hi x ≤ 2 := by
  rcases le_total x 1 with g|g
  · unfold hi Curve.cost
    rw [upper_start (by linarith),denom,max_eq_left g];simp
  exact (anti g).trans (by unfold hi Curve.cost;rw [upper_start (by norm_num)];norm_num [denom])

set_option maxHeartbeats 1000000 in
theorem lo_step (p : 2 ≤ x) (l : x ≤ y) : lo y - lo x ≤ y-x := by
  have t := move false p (p.trans l)
  have v := intervalIntegral.integral_mono_on (f:=hi) (g:=fun _ => (2:ℝ))
    (μ:=MeasureTheory.volume) (by linarith : x-1 ≤ y-1)
    ((cost_cont _).intervalIntegrable _ _) intervalIntegrable_const (fun a _ => hi_two a)
  rw [intervalIntegral.integral_const,smul_eq_mul] at v
  rw [Bool.not_false,← prod false (by linarith : 1 ≤ y),←prod false (by linarith : 1 ≤ x)] at t
  have i := mul_nonneg (sub_nonneg.mpr l) (lo_nn x)
  have q := mul_nonneg (sub_nonneg.mpr (p.trans l)) (sub_nonneg.mpr l)
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < y)
  linarith only [t,v,i,q]

set_option maxHeartbeats 1000000 in
theorem lo_lipschitz (l : x ≤ y) : lo y - lo x ≤ y-x := by
  rcases le_total 2 x with a|a
  · exact lo_step a l
  rcases le_total y 2 with b|b
  · rw [lower_seed a,lower_seed b];linarith
  have w := lo_step le_rfl b
  rw [lower_seed a,←lower_seed (le_refl (2:ℝ))]
  linarith

set_option maxHeartbeats 1000000 in
theorem room (h : x ≤ Gain.mu) : 2*x < old x := by
  unfold Gain.mu at h;unfold old ρ;linarith

set_option maxHeartbeats 1000000 in
theorem old_eq (h : x ≤ Gain.mu) : old x = Switch.v x - ρ - x := by
  rw [old,Switch.formula,ite_eq_left (show x ≤ 25/128 from h)];ring

set_option maxHeartbeats 1000000 in
theorem rise (h : x ≤ Gain.mu) (y z : ℝ) :
    old x - y - z ≤ reassigned x y z := by
  rw [old_eq h,reassigned,useLevel]
  split
  next w => linarith [w.2.2.1]
  exact le_rfl

set_option maxHeartbeats 1000000 in
theorem rate_mono (p : 0 < z) (l : x ≤ y) :
    coefficient false x z ≤ coefficient false y z :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mono (div_le_div_of_nonneg_right l p.le)) k_pos.le) p.le

set_option maxHeartbeats 1000000 in
theorem ideal_loss (p : η ≤ x) :
    ideal x - coefficient false (old x) x ≤ 2*ρ/η^2 := by
  let w := (1-x)/2
  have q := ep.trans_le p
  have u : old x / x ≤ w/x := div_le_div_of_nonneg_right
    (by unfold w old;linarith [rp]) q.le
  have v : w/x-old x/x = ρ/x := by unfold w old;ring
  have t := lo_lipschitz u
  rw [v] at t
  rw [ideal,coefficient,coefficient,←sub_div,←mul_sub]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t k_pos.le) q.le).trans
    (by rw [←mul_div_assoc,div_div,←sq];have := ep;have h := rp;gcongr; exact k2)

end
end R124.Paper.Tree.High
end

-- R124Port.HighShift
section
namespace R124.Paper.Tree.High
open Finset Filter Curve Curve.Grid Marks Sift Marked
open scoped Topology Classical
noncomputable section

variable {x y z : ℝ}

set_option maxHeartbeats 1000000 in
theorem useLE (x y z : ℝ) : useLevel x y z ≤ 1 := by
  unfold useLevel
  split
  · exact (Gain.v_cap _).trans (by norm_num [Gain.mu])
  exact (Gain.v_cap _).trans (by norm_num [Gain.mu])

set_option maxHeartbeats 1000000 in
theorem reward_nn (x y z : ℝ) : 0 ≤ reward x y z := by
  rw [reward]
  split
  next e => exact div_nonneg (le_max_left _ _) (ep.trans e.1).le
  exact le_rfl

set_option maxHeartbeats 1000000 in
theorem reward_pos (h : 0 < reward x y z) :
    box x y z ∧ 0 < Marks.delta x y z ∧
    reward x y z = (Marks.delta x y z - ρ/η)/z := by
  by_cases b : box x y z
  · rw [reward,ite_eq_left b] at h ⊢
    have t := (div_pos_iff_of_pos_right (ep.trans b.1)).mp h
    have r := (lt_max_iff.mp t).resolve_left (lt_irrefl _)
    exact ⟨b,lt_trans (div_pos rp ep) (sub_pos.mp r),by rw [max_eq_right r.le]⟩
  simp [reward,b] at h

set_option maxHeartbeats 1000000 in
theorem switch_paid (b : box x y z) (p : 0 < Marks.delta x y z) :
    Gain.Usable x y z ∧ choose x y z ∧
    Marks.delta x y z ≤
      lo (Gain.arg (Switch.v (y+z)) x y z) - lo (Gain.arg (Switch.v x) x y z) := by
  have u := Marks.delta_support covered ⟨b.1.le,b.2.1⟩
    ⟨b.2.2.1,b.2.2.2.1⟩ b.2.2.2.2 p
  exact ⟨u.1,⟨u.1.left.le,u.1.right.le,u.1.improve,by unfold ρ;linarith only [u.1.capacity]⟩,u.2⟩

set_option maxHeartbeats 1000000 in
theorem increase (h : x ≤ Gain.mu) (n : 0 < z) (y : ℝ) :
    coefficient false (old x-y-z) z + κ * reward x y z ≤
    coefficient false (reassigned x y z) z := by
  by_cases g : 0 < reward x y z
  · obtain ⟨b,p,e⟩ := reward_pos g
    obtain ⟨_,k,j⟩ := switch_paid b p
    let t := Gain.arg (Switch.v (y+z)) x y z
    let s := Gain.arg (Switch.v x) x y z
    have eq : reassigned x y z / z = t - ρ/z := by
      rw [reassigned,useLevel,ite_eq_left k];unfold t Gain.arg;ring
    have eq' : (old x - y - z) / z = s - ρ/z := by
      rw [old_eq h];unfold s Gain.arg;ring
    have r := div_pos rp n
    have v := lo_lipschitz (by linarith : t - ρ/z ≤ t)
    have w := mono (by linarith : s - ρ/z ≤ s)
    have f := div_le_div_of_nonneg_left rp.le ep b.1.le
    have j' : Marks.delta x y z ≤ lo t - lo s := j
    have a : lo (s-ρ/z) + (Marks.delta x y z - ρ/η) ≤ lo (t-ρ/z) := by
      linarith only [j',v,w,f]
    rw [coefficient,coefficient,e,eq,eq',←mul_div_assoc,←add_div,←mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a k_pos.le) n.le
  rw [le_antisymm (le_of_not_gt g) (reward_nn x y z),mul_zero,add_zero]
  exact rate_mono n (rise h _ _)

end
end R124.Paper.Tree.High
end

-- R124Port.HighPool
section
namespace R124.Paper.Tree.High
open Finset Filter Curve Curve.Grid Marks Sift Marked
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1000000 in
def pool (N d : ℕ) := band N d η 1
set_option maxHeartbeats 1000000 in
def full (N d : ℕ) (f : ℝ → ℝ → ℝ → ℝ) :=
  ∑ p ∈ pool N d, ∑ q ∈ pool N d, ∑ l ∈ pool N d,
    g p*g q*g l*f (loc N p) (loc N q) (loc N l)
set_option maxHeartbeats 1000000 in
def raw (x y z : ℝ) := if box x y z then Marks.delta x y z / z else 0

set_option maxHeartbeats 1000000 in
theorem extend (s : Finset ℕ) (A : Finset ℕ) (B : ℕ → Finset ℕ) (C : ℕ → ℕ → Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℝ) (h : ∀ a b c, f a b c ≠ 0 →
      (a ∈ A ∧ b ∈ B a ∧ c ∈ C a b ↔ a ∈ s ∧ b ∈ s ∧ c ∈ s)) :
    (∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C a b, f a b c) =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a b c := by
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro a ha na
    exact sum_eq_zero fun b hb => sum_eq_zero fun c hc =>
      Classical.byContradiction fun k => na ((h a b c k).mp ⟨ha,hb,hc⟩).1
  · intro a ha na
    exact sum_eq_zero fun b hb => sum_eq_zero fun c hc =>
      Classical.byContradiction fun k => na ((h a b c k).mpr ⟨ha,hb,hc⟩).1
  intro a ha h₁
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro b hb nb
    exact sum_eq_zero fun c hc => Classical.byContradiction fun k => nb ((h a b c k).mp ⟨ha,hb,hc⟩).2.1
  · intro b hb nb
    exact sum_eq_zero fun c hc => Classical.byContradiction fun k => nb ((h a b c k).mpr ⟨h₁,hb,hc⟩).2.1
  intro b hb h₂
  refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · exact fun c hc nc => Classical.byContradiction fun k => nc ((h a b c k).mp ⟨ha,hb,hc⟩).2.2
  exact fun c hc nc => Classical.byContradiction fun k => nc ((h a b c k).mpr ⟨h₁,h₂,hc⟩).2.2

set_option maxHeartbeats 1000000 in
theorem reverse (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a b c) =
      ∑ c ∈ s, ∑ b ∈ s, ∑ a ∈ s, f a b c := by
  calc
    _ = ∑ a ∈ s, ∑ c ∈ s, ∑ b ∈ s, f a b c := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c ∈ s, ∑ a ∈ s, ∑ b ∈ s, f a b c := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

set_option maxHeartbeats 1000000 in
theorem raw_full {N : ℕ} (n : 1 < N) (d : ℕ) : primeBonus N d = full N d raw := by
  let A := band N d η (1/5)
  let B := fun l => band N d (loc N l) (3*loc N l)
  let C := fun l q => band N d (loc N q) (loc N q+loc N l)
  let f := fun l q p => g p*g q*g l*raw (loc N p) (loc N q) (loc N l)
  have e : ∀ l q p, l ∈ A → q ∈ B l → p ∈ C l q →
      box (loc N p) (loc N q) (loc N l) :=
    fun _ _ _ a b c =>
      ⟨((mem_band n).mp a).2.2.1,((mem_band n).mp a).2.2.2,
        ((mem_band n).mp b).2.2.1,((mem_band n).mp b).2.2.2,((mem_band n).mp c).2.2⟩
  unfold full
  rw [reverse]
  refine Eq.trans ?_ (extend (pool N d) A B C f ?_)
  · unfold primeBonus
    refine sum_congr rfl fun l a => sum_congr rfl fun q b => sum_congr rfl fun p c => ?_
    unfold f raw
    rw [ite_eq_left (e _ _ _ a b c),bonus,mul_div_assoc]
  intro l q p t
  have h : box (loc N p) (loc N q) (loc N l) := by
    by_contra a
    simp [f,raw,a] at t
  simp only [box] at h
  simp only [A,B,C,pool,mem_band n]
  constructor
  · rintro ⟨⟨a,b,c,k⟩,⟨i,j,v,m⟩,⟨r,s,w,u⟩⟩
    exact ⟨⟨a,b,c,by linarith⟩,⟨i,j,c.trans v,by linarith⟩,⟨r,s,c.trans (v.trans w),by linarith⟩⟩
  rintro ⟨⟨a,b,_⟩,⟨i,j,_⟩,⟨r,s,_⟩⟩
  exact ⟨⟨a,b,h.1,h.2.1⟩,⟨i,j,h.2.2.1,h.2.2.2.1⟩,⟨r,s,h.2.2.2.2⟩⟩

end
end R124.Paper.Tree.High
end

-- R124Port.HighReward
section
namespace R124.Paper.Tree.High
open Finset Filter Curve Curve.Grid Marks Sift Marked
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1000000 in
theorem reward_point (x y z : ℝ) : raw x y z ≤ reward x y z + ρ/η^2 := by
  have q := ep
  have p := rp
  unfold raw reward
  split
  next h =>
    have t := q.trans h.1
    have w := div_le_div_of_nonneg_right (le_max_right (0:ℝ) (Marks.delta x y z - ρ/η)) t.le
    rw [sub_div,div_div] at w
    have v : ρ/(η*z) ≤ ρ/η^2 :=
      div_le_div_of_nonneg_left p.le (sq_pos_of_pos q) (by rw [sq];gcongr;exact h.1.le)
    linarith only [w,v]
  positivity

set_option maxHeartbeats 1000000 in
theorem sum100 {N : ℕ} (n : 1 < N) (d : ℕ) {v : ℝ} (l : v ≤ 1) :
    ∑ p ∈ band N d η v, g p ≤ 100 :=
  (band_upper N n ep l).trans (by norm_num [η])

set_option maxHeartbeats 1000000 in
theorem pay_erosion {N : ℕ} (n : 1 < N) (d : ℕ) :
    primeBonus N d ≤ full N d reward + 1/10^7 := by
  let G := ∑ p ∈ pool N d, g p
  have gm : G ≤ 100 := sum100 n d le_rfl
  have gn : 0 ≤ G := sum_nonneg (fun i _ => g_nn i)
  have c : G^3*(ρ/η^2) ≤ 1/10^7 := by
    have t := pow_le_pow_left₀ gn gm 3
    unfold ρ η
    linarith only [t]
  rw [raw_full n]
  refine le_trans ?_ (add_le_add le_rfl c)
  rw [show G^3*(ρ/η^2) = G*(G*(G*(ρ/η^2))) by ring]
  unfold full G
  simp_rw [sum_mul,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  have v := mul_le_mul_of_nonneg_left (reward_point (loc N i) (loc N j) (loc N k))
    (mul_nonneg (mul_nonneg (g_nn i) (g_nn j)) (g_nn k))
  linarith only [v]

set_option maxHeartbeats 1000000 in
def mainBand (T : Sample) := band T.N T.d η Gain.mu
set_option maxHeartbeats 1000000 in
def term (N p q l : ℕ) := g p*g q*g l*reward (loc N p) (loc N q) (loc N l)

set_option maxHeartbeats 1000000 in
theorem ordered_reward (T : Sample) (s : T.ξ ≤ η) :
    (∑ p ∈ mainBand T, ∑ q ∈ before T.P p, ∑ l ∈ before T.P q, term T.N p q l) =
      full T.N T.d reward := by
  have n := T.sample.big
  apply extend
  intro p q l h
  have t : 0 < reward (loc T.N p) (loc T.N q) (loc T.N l) := by
    refine lt_of_le_of_ne (reward_nn _ _ _) ?_
    intro u
    simp only [term,←u,mul_zero] at h
    exact h rfl
  obtain ⟨b,v,_⟩ := reward_pos t
  have hp := (switch_paid b v).1.cap
  have h' := b.2.2.1
  have h'' := b.2.2.2.2.1
  have pp : η < loc T.N p := b.1.trans (h'.trans h'')
  have qq := b.1.trans h'
  have r : Gain.mu ≤ 1 := by norm_num [Gain.mu]
  simp only [mainBand,pool,before,mem_filter,Sample.P,mem_band n]
  constructor
  · rintro ⟨⟨a,c,o,_⟩,⟨⟨i,j,_,u⟩,_⟩,⟨⟨e,f,_,w⟩,_⟩⟩
    exact ⟨⟨a,c,o,hp.le.trans r⟩,⟨i,j,qq,u.trans r⟩,⟨e,f,b.1,w.trans r⟩⟩
  rintro ⟨⟨a,c,_⟩,⟨i,j,_⟩,⟨e,f,_⟩⟩
  exact ⟨⟨a,c,pp,hp.le⟩,⟨⟨i,j,s.trans_lt qq,(h''.trans hp).le⟩,(log_inc n i a).mp h''⟩,
    ⟨⟨e,f,s.trans_lt b.1,(h'.trans (h''.trans hp)).le⟩,(log_inc n e i).mp h'⟩⟩

end
end R124.Paper.Tree.High
end

-- R124Port.HighTriple
section
namespace R124.Paper.Tree.High
open Finset Filter Curve Curve.Grid Marks Sift Marked
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1000000 in
def balance3 (T : Sample) (p q l : ℕ) := T.debt (Sample.depth T.ξ) false
  (insert l (insert q {p})) l (loc T.N l)
  (reassigned (loc T.N p) (loc T.N q) (loc T.N l))
set_option maxHeartbeats 1000000 in
def balance2 (T : Sample) (p q : ℕ) := T.charge true (insert q {p}) +
    ∑ l ∈ before T.P q, balance3 T p q l
set_option maxHeartbeats 1000000 in
def balance1 (T : Sample) (p : ℕ) := T.charge false {p} +
    ∑ q ∈ before T.P p, balance2 T p q
set_option maxHeartbeats 1000000 in
def balance (T : Sample) := ∑ p ∈ mainBand T, balance1 T p
set_option maxHeartbeats 1000000 in
def saving2 (T : Sample) (p q : ℕ) := ∑ l ∈ before T.P q, term T.N p q l
set_option maxHeartbeats 1000000 in
def saving1 (T : Sample) (p : ℕ) := ∑ q ∈ before T.P p, saving2 T p q

variable {T : Sample} {p q l : ℕ}
set_option maxHeartbeats 1000000 in
theorem in_p (s : T.ξ ≤ η) (h : p ∈ mainBand T) : p ∈ T.P := by
  obtain ⟨a,b,u,v⟩ := (mem_band T.sample.big).mp h
  exact T.eligible.mpr ⟨a,b,s.trans_lt u,v⟩

set_option maxHeartbeats 1000000 in
theorem node_p (h : p ∈ T.P) : T.Node {p} p (loc T.N p) := by
  obtain ⟨_,_,u,v⟩ := T.eligible.mp h
  exact ⟨singleton_subset_iff.mpr h, by simp, u.le, v,T.before_prime h⟩

set_option maxHeartbeats 1000000 in
theorem size_p (h : p ∈ T.P) : 0 < loc T.N p :=
  T.sample.start.trans (T.eligible.mp h).2.2.1

set_option maxHeartbeats 1000000 in
theorem payment3 (h : p ∈ T.P) (u : q ∈ before T.P p) (v : l ∈ before T.P q) :
    T.residual false (insert l (insert q {p})) l (loc T.N l)
      (old (loc T.N p) - loc T.N q - loc T.N l) ≤
        T.fee (insert l (insert q {p})) (loc T.N l) +
          (balance3 T p q l - T.K*κ*term T.N p q l) := by
  have a := node_p h
  have b := a.next u
  have c := b.next v
  have r : reassigned (loc T.N p) (loc T.N q) (loc T.N l) ≤ 1 := by
    unfold reassigned
    linarith only [useLE (loc T.N p) (loc T.N q) (loc T.N l),a.low,b.low,c.low,T.sample.start,rp]
  have w := Sample.recurse c (k:=false) (by simp) r (Sample.depth T.ξ) (r.trans T.depth_ge)
  have z := increase a.high (T.sample.start.trans_le c.low) (loc T.N q)
  have z₁ := mul_le_mul_of_nonneg_left z (T.main_nn (insert l (insert q {p})))
  have eq : T.K*κ*term T.N p q l = T.main (insert l (insert q {p})) *
      (κ*reward (loc T.N p) (loc T.N q) (loc T.N l)) := by
    rw [Sample.main,Sample.mult_new (b.fresh v),Sample.mult_new (a.fresh u),mult,prod_singleton,term]
    ring
  rw [eq,balance3,Sample.residual,show sign false = -1 by rfl]
  rw [Sample.residual,show sign false = -1 by rfl] at w
  linarith only [z₁,w]

set_option maxHeartbeats 1000000 in
theorem payment2 (h : p ∈ T.P) (u : q ∈ before T.P p) :
    T.residual true (insert q {p}) q (loc T.N q) (old (loc T.N p) - loc T.N q) ≤
      T.fee (insert q {p}) (loc T.N q) + (balance2 T p q - T.K*κ*saving2 T p q) := by
  have a := node_p h
  have b := a.next u
  have m : loc T.N q ≤ old (loc T.N p) - loc T.N q := by
    linarith only [room a.high,a.less u]
  have w : old (loc T.N p)-loc T.N q ≤ 1 := by
    unfold old;linarith only [a.low,b.low,T.sample.start,rp]
  have t := Sample.amortize b (k:=true) m w
    (fun l => balance3 T p q l - T.K*κ*term T.N p q l) (fun _ v => payment3 h u v)
  rw [sum_sub_distrib,←mul_sum] at t
  unfold balance2 saving2
  linarith only [t]

set_option maxHeartbeats 1000000 in
theorem payment1 (h : p ∈ T.P) :
    T.residual false {p} p (loc T.N p) (old (loc T.N p)) ≤
      T.fee {p} (loc T.N p) + (balance1 T p - T.K*κ*saving1 T p) := by
  have a := node_p h
  have w : old (loc T.N p) ≤ 1 := by unfold old;linarith only [a.low,T.sample.start,rp]
  have t := Sample.amortize a (k:=false) (room a.high) w
    (fun q => balance2 T p q - T.K*κ*saving2 T p q) (fun _ u => payment2 h u)
  rw [sum_sub_distrib,←mul_sum] at t
  unfold balance1 saving1
  linarith only [t]

end
end R124.Paper.Tree.High
end

-- R124Port.HighAssemble
section
namespace R124.Paper.Tree.High
open Finset Filter Curve Curve.Grid Marks Sift Marked
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1000000 in
theorem ημ : η ≤ Gain.mu := by norm_num [η,Gain.mu]
set_option maxHeartbeats 1000000 in
theorem μ1 : Gain.mu ≤ 1 := by norm_num [Gain.mu]

variable {T : Sample}
set_option maxHeartbeats 1000000 in
theorem strip (h : T.ξ ≤ η) :
    T.topCount Gain.mu = T.topCount η - ∑ p ∈ mainBand T, T.C {p} p := by
  rw [Sample.topCount,Sample.topCount,T.desc ∅ _,T.desc ∅ _,T.root_band le_rfl,T.root_band ημ]
  have w := band_split T.sample.big T.d h ημ (fun p => T.C {p} p)
  unfold mainBand
  simp only [insert_empty_eq]
  linarith only [w]

set_option maxHeartbeats 1000000 in
theorem fee_sum (T : Sample) (t : T.e=T.ξ^3) :
    ∑ p ∈ mainBand T, T.fee {p} (loc T.N p) ≤ (T.K+1)*(400*T.ξ) := by
  have K := T.k
  have q := T.sample.start
  have a (p : ℕ) (hp : p ∈ mainBand T) :
      T.fee {p} (loc T.N p) ≤ (T.K+1)*(4*T.ξ)*g p := by
    obtain ⟨_,_,l,u⟩ := (mem_band T.sample.big).mp hp
    have v := ep.trans l
    have u' : loc T.N p ≤ 1 := u.trans μ1
    have z := mul_le_of_le_one_right (mul_nonneg (T.plus_nn {p}) (by positivity : 0 ≤ 4*T.ξ))
      (pow_le_one₀ v.le u' (n:=2))
    rw [Sample.fee,fee_small T t,←mul_assoc]
    refine z.trans_eq ?_
    rw [Sample.plus,mult,prod_singleton];ring
  have v := sum_le_sum a
  rw [←mul_sum] at v
  exact v.trans ((mul_le_mul_of_nonneg_left (sum100 T.sample.big T.d μ1)
    (by positivity)).trans_eq (by ring))

set_option maxHeartbeats 1000000 in
theorem bill_ideal (T : Sample) :
    bill T.N (mainBand T) ideal -
        bill T.N (mainBand T) (fun x => coefficient false (old x) x) ≤ 1/10^8 := by
  rw [bill,bill,←sum_sub_distrib]
  refine (sum_le_sum (g:=fun p => g p*(2*ρ/η^2)) ?_).trans ?_
  · intro p hp
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left (ideal_loss ((mem_band T.sample.big).mp hp).2.2.1.le) (g_nn p)
  rw [←sum_mul]
  have t := sum100 T.sample.big T.d μ1
  exact (mul_le_mul_of_nonneg_right t (by norm_num [ρ,η])).trans (by norm_num [ρ,η])

set_option maxHeartbeats 1000000 in
theorem main_assembly (h : T.ξ ≤ η) (t : T.e = T.ξ^3) :
    T.topCount Gain.mu ≤ T.topCount η -
        T.K * bill T.N (mainBand T) ideal - T.K*κ*primeBonus T.N T.d +
        T.K/10^6 + (T.K+1)*(400*T.ξ) + balance T := by
  have z (p : ℕ) (hp : p ∈ mainBand T) :
      T.K*(g p*coefficient false (old (loc T.N p)) (loc T.N p)) - T.C {p} p ≤
        T.fee {p} (loc T.N p) + (balance1 T p - T.K*κ*saving1 T p) := by
    have a := payment1 (in_p h hp)
    rw [Sample.residual,Sample.main,mult,prod_singleton,show sign false = -1 by rfl] at a
    linarith only [a]
  have r := sum_le_sum z
  rw [sum_sub_distrib,←mul_sum,sum_add_distrib,sum_sub_distrib,←mul_sum] at r
  have s : ∑ p ∈ mainBand T, saving1 T p = full T.N T.d reward := ordered_reward T h
  rw [s] at r
  have w := mul_le_mul_of_nonneg_left (pay_erosion T.sample.big T.d) (mul_nonneg T.k k_pos.le)
  have f := mul_le_mul_of_nonneg_left (bill_ideal T) T.k
  unfold bill at f
  rw [strip h,balance,bill]
  linarith only [r,w,f,fee_sum T t,mul_le_mul_of_nonneg_left k2 T.k,T.k]

end
end R124.Paper.Tree.High
end

-- R124Port.HighCount
section
namespace R124.Paper.Tree.High
open Finset Filter Curve Curve.Grid Marks Sift Marked
open scoped Topology Classical
noncomputable section

open Center PrimeTransfer Local

set_option maxHeartbeats 1000000 in
def PaidAt (ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ h : Mesh N a.d ξ (ξ^3),
    balance (a.actual h) ≤ (a.K+1)*ε

set_option maxHeartbeats 1000000 in
def Paid : Prop :=
  ∃ ω : ℝ, 0 < ω ∧ ∀ α : ℝ, 0 < α → α < ω →
    ∀ τ : ℝ, 0 < τ → ∃ ξ : ℝ, Ready α ξ ∧ ξ ≤ τ ∧ PaidAt ξ

set_option maxHeartbeats 1000000 in
theorem primary :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      (∫ t in η..Gain.mu, draw t) - bill N (band N d η Gain.mu) High.ideal ≤ 1/10^6 := by
  have h : Continuous (Function.uncurry fun (_ : ℝ) t => High.ideal (max η t)) := by
    have v : Continuous (fun w : ℝ × ℝ => max η w.2) := by fun_prop
    have z (w : ℝ × ℝ) : max η w.2 ≠ 0 := (ep.trans_le (le_max_left _ _)).ne'
    have f : Continuous (fun w : ℝ × ℝ => ((1-max η w.2)/2)/(max η w.2)) :=
      ((continuous_const.sub v).div_const _).div v z
    exact (continuous_const.mul ((cost_cont false).comp f)).div v z
  filter_upwards [weighted_uniform (isCompact_singleton (x:=(0:ℝ))) (fun _ => High.ideal)
    h ep ημ μ1 (by norm_num : (0:ℝ)<1/10^6)] with N v
  intro d hd dn
  have t := v _ hd dn 0 rfl _ _ le_rfl ημ le_rfl
  rw [abs_sub_comm] at t
  exact (abs_le.mp t).2

set_option maxHeartbeats 1000000 in
theorem numerical_event :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      coefficient true (1/2) η - bill N (band N d η Gain.mu) High.ideal -
        κ * primeBonus N d + 1/10^6 ≤ 3.413 := by
  have r := root_identity ep ημ ημ
  rw [min_self] at r
  have w := prime_stop ep (by norm_num [η])
  filter_upwards [primary,Zprime_limit (by norm_num : (0:ℝ)<1/10^6),
    eventually_gt_atTop 1] with N f g n
  intro d hd dn
  have t := mul_le_mul_of_nonneg_left (abs_le.mp (g d hd dn)).1 k_pos.le
  rw [Z_eq n d] at t
  linarith only [r,w,f d hd dn,t,k2]

set_option maxHeartbeats 1000000 in
theorem paid_counts (hg : PrimitiveGRH) (h : Paid) : Counts 3.413 := by
  intro ε e
  obtain ⟨ω,w,f⟩ := h
  have v : 0 < ε/5 := by positivity
  obtain ⟨α,i,t,c⟩ := choose_reduction (y:=η) v
    (lt_min w (by norm_num : (0:ℝ) < 1/100))
  obtain ⟨ξ,u,b,r⟩ := f α i (lt_min_iff.mp t).1 (min η (ε/3000)) (lt_min ep (by positivity))
  obtain ⟨l,j⟩ := le_min_iff.mp b
  have z : η ≤ 1/2-6*α := by unfold η;linarith only [(lt_min_iff.mp t).2]
  filter_upwards [low_families hg u,r _ v,numerical_event,
    deleteCost_tendsto.eventually (ge_mem_nhds v)] with N q a g d
  intro s
  obtain ⟨m,h₁⟩ := q s
  have pay := a s m
  have h₂ := h₁.top l ημ z (by linarith)
  rw [fee_small _ rfl] at h₂
  have K := s.kn
  have h₃ := main_assembly (T:=s.actual m) l rfl
  rw [s.top_eq m (l.trans ημ) le_rfl] at h₃
  have h₄ := per_sift s (by norm_num [Gain.mu] : Gain.mu ≤ 1/2)
  have z' := mul_le_mul_of_nonneg_left (g _ s.pd s.dn) K
  have j' := mul_le_mul_of_nonneg_left j (add_nonneg K zero_le_one)
  simp only [mainBand, Row.actual,η] at h₂ h₃ pay
  unfold η at c z'
  linarith only [h₂,h₃,h₄,pay,z',j',mul_le_mul_of_nonneg_left c K,d,
    e,mul_nonneg K e.le]

set_option maxHeartbeats 1000000 in
theorem off_diagonal (hg : PrimitiveGRH) (h : Paid) :
    Upper (fun n => cross n (cutoff n) weight mang - 3.414 * mainOff n) 0 :=
  cross_of_counts (paid_counts hg h) (by norm_num) (by norm_num) (by norm_num)

end
end R124.Paper.Tree.High
end

-- R124Port.DensityTrace
section
namespace R124.Paper.Tree
open Finset Filter Curve Curve.Grid Marks Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

namespace Density
open Sift.Cube High

set_option maxHeartbeats 1000000 in
abbrev Signal := Bool → Point → ℝ

variable (T : Sample) (f : Signal)
set_option maxHeartbeats 1000000 in
def branch : ℕ → Bool → Point → ℕ → ℝ → ℝ → ℝ
  | 0,k,A,_,y,R => if active k R y then f k A else 0
  | i+1,k,A,z,y,R => if active k R y then
      ∑ p ∈ before T.P z, branch i (!k) (insert p A) p (loc T.N p) (R-loc T.N p)
    else 0

set_option maxHeartbeats 1000000 in
def trace3 (p q l : ℕ) :=
  ∑ i ∈ range (Sample.depth T.ξ), branch T f i false (insert l (insert q {p}))
    l (loc T.N l) (reassigned (loc T.N p) (loc T.N q) (loc T.N l))

set_option maxHeartbeats 1000000 in
def trace :=
  ∑ p ∈ mainBand T, (f false {p} +
    ∑ q ∈ before T.P p, (f true (insert q {p}) +
      ∑ l ∈ before T.P q, trace3 T f p q l))

set_option maxHeartbeats 1000000 in
theorem branch_eq (i : ℕ) (k : Bool) (A : Point) (z : ℕ) (y r : ℝ) :
    branch T T.charge i k A z y r = T.layer i k A z y r := by
  induction i generalizing k A z y r with
  | zero => rw [branch,Sample.layer]
  | succ i ih => simp only [branch,Sample.layer,ih]

set_option maxHeartbeats 1000000 in
theorem trace_eq : trace T T.charge = balance T := by
  simp only [trace,balance,balance1,balance2,trace3,balance3,branch_eq,Sample.debt]

variable {T f} {u : Signal}

set_option maxHeartbeats 1000000 in
def Le (T : Sample) (f u : Signal) := ∀ k A, A ⊆ T.P → f k A ≤ u k A

set_option maxHeartbeats 1000000 in
theorem branch_mono (r : Le T f u) (i : ℕ) (k : Bool) {A : Point}
    (s : A ⊆ T.P) (z : ℕ) (y b : ℝ) :
    branch T f i k A z y b ≤ branch T u i k A z y b := by
  induction i generalizing k A z y b with
  | zero =>
    rw [branch,branch]
    split
    · exact r k A s
    exact le_rfl
  | succ i ih =>
    rw [branch,branch]
    split
    · exact sum_le_sum fun p hp => ih _ (insert_subset (mem_filter.mp hp).1 s) _ _ _
    exact le_rfl

set_option maxHeartbeats 1000000 in
theorem trace_mono (t : T.ξ ≤ η) (r : Le T f u) :
    trace T f ≤ trace T u := by
  apply sum_le_sum
  intro p hp
  have a := singleton_subset_iff.mpr (in_p t hp)
  refine add_le_add (r _ _ a) (sum_le_sum fun q hq => ?_)
  have b := insert_subset (mem_filter.mp hq).1 a
  refine add_le_add (r _ _ b) (sum_le_sum fun l hl => ?_)
  have c := insert_subset (mem_filter.mp hl).1 b
  exact sum_le_sum fun i _ => branch_mono r i _ c _ _ _

end Density

end
end R124.Paper.Tree
end

-- R124Port.DensityTilt
section
namespace R124.Paper.Tree
open Finset Filter Curve Curve.Grid Marks Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

namespace Density
open Sift.Cube High

set_option maxHeartbeats 1000000 in
def tilt (P : Point) (w : ℕ → ℝ) (r : ℝ) (k : Bool) (A : Law) :=
  if k then A (squareAmp P g w) / (1-2*r) else - A (lowerPoly P g w)

variable {P : Point} {w : ℕ → ℝ} {c X : ℝ} {A : Law}

set_option maxHeartbeats 1000000 in
theorem tilt_le (s : Thin P g w c) (o : Sift.Cube.Ordered P A) (x : 0 ≤ X)
    (q : tail c ≤ 1/4) (k : Bool) :
    sign k*(A clear - X*Cube.density P g) ≤
      4*tail c*(X*Cube.density P g) + tilt P w (tail c) k (A-X • Sift.Cube.ideal P g) := by
  have y := mul_nonneg x s.prob.density_nn
  have u : 0 ≤ tail c := (Real.exp_pos _).le
  cases k
  · have h := o (lowerPoly P g w) clear (fun a ha => by
      rw [lowerPoly_agree _ _ _ ha]
      exact (s.sandwich a).1)
    have e : Cube.density P g*(1-3*tail c) ≤ mean P g (lowerPoly P g w) :=
      s.lower_mean.trans_eq (mean_congr P g fun _ h => (lowerPoly_agree _ _ _ h).symm)
    change -1*(A clear-X*Cube.density P g) ≤ 4*tail c*(X*Cube.density P g) +
      -(A (lowerPoly P g w) - X*mean P g (lowerPoly P g w))
    linarith only [h,mul_le_mul_of_nonneg_left e x,mul_nonneg u y]
  have h : (1-2*tail c)*A clear ≤ A (squareAmp P g w) := by
    rw [←smul_eq_mul,←map_smul]
    exact o _ _ fun a _ => (s.sandwich a).2
  have t : 0 < 1-2*tail c := by linarith
  change 1*(A clear-X*Cube.density P g) ≤ 4*tail c*(X*Cube.density P g) +
    (A (squareAmp P g w)-X*mean P g (squareAmp P g w))/(1-2*tail c)
  rw [←sub_le_iff_le_add',le_div_iff₀ t]
  have e := mul_nonneg (show 0 ≤ 1-4*tail c by linarith) (mul_nonneg u y)
  linarith only [h,e,mul_le_mul_of_nonneg_left s.upper_mean x]

set_option maxHeartbeats 1000000 in
theorem transfer {s x y b r v e z : ℝ} (k : Bool)
    (p : 0 ≤ b) (q : 0 ≤ z) (m : 0 ≤ r) (t : r ≤ 1/4)
    (spare : 4*r*b ≤ e/2) (u : sign k*(s-y) ≤ 4*r*y+v)
    (h : |y-x| ≤ (e/4)*z) (d : x ≤ b*z) :
    sign k*(s-x)-z*e ≤ v := by
  have w := abs_le.mp h
  have j := mul_le_mul_of_nonneg_left w.2 m
  have a := mul_le_mul_of_nonneg_left d m
  have f := mul_le_mul_of_nonneg_right spare q
  have l : 0 ≤ e := by nlinarith [mul_nonneg m p]
  have g := mul_le_mul_of_nonneg_right t (mul_nonneg l q)
  cases k <;> norm_num [sign] at u ⊢ <;> linarith only [u,w.1,w.2,j,a,f,g]

end Density

end
end R124.Paper.Tree
end

-- R124Port.DensityTerms
section
namespace R124.Paper.Tree
open Finset Filter Curve Curve.Grid Marks Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

namespace Density
open Sift.Cube High

set_option maxHeartbeats 1000000 in
def evaluate (P : Point) (w : ℕ → ℝ) (u v : Point → ℝ) (Q : Point) :=
  ∑ B ∈ support P w, ∑ F ∈ support P w, u B * u F * v (Q ∪ (B ∪ F))

set_option maxHeartbeats 1000000 in
def applyWeights (P : Point) (w : ℕ → ℝ) (u v : Point → ℝ) (r : ℝ) (k : Bool) :=
  let Z := evaluate P w u v
  if k then Z ∅ / (1-2*r) else (∑ p ∈ P, Z {p}) - Z ∅

set_option maxHeartbeats 1000000 in
def discrepancy {N : ℕ} (a : Row N) (A : Point) (Q : Point) :=
  bias N a.ij a.b (Euler.pack A * Euler.pack Q)

set_option maxHeartbeats 1000000 in
def signal {N : ℕ} (a : Row N) (α ξ : ℝ) (u : Point → ℝ) : Signal :=
  fun k A => applyWeights (Sift.initial N a.ij ξ) (Sift.cost ((N:ℝ)^α)) u
    (discrepancy a A) (tail (ξ / α)) k

variable {P : Point} {w : ℕ → ℝ} {c : ℝ} {A : Law} {v : Point → ℝ}

set_option maxHeartbeats 1000000 in
theorem evaluate_eq (s : Thin P g w c) (h : ∀ Q ⊆ P, A (hit Q) = v Q)
    (Q : Point) (t : Q ⊆ P) :
    A (fun u => hit Q u * squareAmp P g w u) =
      evaluate P w (coeff P g (tap w)) v Q := by
  let u := coeff P g (tap w)
  have e : (fun z => hit Q z * squareAmp P g w z) =
      ∑ B ∈ support P w, ∑ F ∈ support P w, (u B * u F) • hit (Q ∪ (B ∪ F)) := by
    ext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,u]
    exact s.expand_quad Q z
  rw [e,map_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [map_sum]
  refine sum_congr rfl fun F hf => ?_
  rw [map_smul,smul_eq_mul,h _ (union_subset t (union_subset
    (mem_powerset.mp (mem_filter.mp hb).1) (mem_powerset.mp (mem_filter.mp hf).1)))]

set_option maxHeartbeats 1000000 in
theorem tilt_eq (s : Thin P g w c) (h : ∀ Q ⊆ P, A (hit Q) = v Q)
    (k : Bool) :
    tilt P w (tail c) k A = applyWeights P w (coeff P g (tap w)) v (tail c) k := by
  have t := evaluate_eq s h ∅ (empty_subset _)
  simp only [hit_empty,one_mul] at t
  cases k
  · simp only [tilt,applyWeights,Bool.false_eq_true,ite_false,lowerPoly,map_sub,map_sum,t,neg_sub]
    refine congrArg (· - evaluate _ _ _ _ ∅) (sum_congr rfl fun p hp =>
      evaluate_eq s h _ (singleton_subset_iff.mpr hp))
  simp [tilt,applyWeights,t]

set_option maxHeartbeats 1000000 in
theorem abs_coeff (s : Thin P g w c) :
    ∀ B ∈ support P w, |coeff P g (tap w) B| ≤ 1 := by
  intro B h
  exact coeff_abs s.prob (fun D _ => tap_range _ D) (mem_powerset.mp (mem_filter.mp h).1)

end Density

end
end R124.Paper.Tree
end

-- R124Port.DensityCharge
section
namespace R124.Paper.Tree
open Finset Filter Curve Curve.Grid Marks Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

namespace Density
open Sift.Cube High

variable {N : ℕ} {α ξ : ℝ} (a : Row N)

set_option maxHeartbeats 1000000 in
def table (ξ : ℝ) := Sift.initial N a.ij ξ
set_option maxHeartbeats 1000000 in
def scale (N : ℕ) (α : ℝ) := Sift.cost ((N:ℝ)^α)
set_option maxHeartbeats 1000000 in
def u0 (α ξ : ℝ) := coeff (table a ξ) g (tap (scale N α))
set_option maxHeartbeats 1000000 in
def close (ξ : ℝ) :=
  |Sift.volume N a.ij 1 * Cube.density (table a ξ) g - constant/ξ*a.K| ≤
    (ξ^3/4)*(a.K+1)

set_option maxHeartbeats 1000000 in
theorem tiny (r : Ready α ξ) : Tiny (table a ξ) ((N:ℝ)^α) (ξ/α) := by
  have np : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from a.big)
  have v := eligible_tiny (Real.one_lt_rpow np r.reduced) (div_pos r.positive r.reduced)
    r.cap a.d
  rw [←Real.rpow_mul (zero_le_one.trans np.le),mul_div_cancel₀ _ r.reduced.ne'] at v
  exact v

set_option maxHeartbeats 1000000 in
theorem scaled (r : Ready α ξ) (t : close a ξ) (m : Mesh N a.d ξ (ξ^3)) :
    Le (a.actual m) (a.actual m).charge (signal a α ξ (u0 a α ξ)) := by
  intro k A sub
  let T := a.actual m
  let P := table a ξ
  let d := Euler.pack A
  let X := Sift.volume N a.ij d
  have s := T.sound.sub sub
  have den := mult_pos s
  have eq : X = Sift.volume N a.ij 1 * mult A := by
    rw [mult,prod_g s,volume,Nat.totient_one,Nat.cast_one,div_one]
    unfold X d Sift.volume
    ring
  have iv : |X * Cube.density P g - T.main A*(constant/ξ)| ≤ (ξ^3/4)*T.plus A := by
    rw [eq,Sample.main,Sample.plus]
    have w := mul_le_mul_of_nonneg_right t den.le
    rw [←abs_of_pos den,←abs_mul,abs_of_pos den] at w
    change |(Sift.volume N a.ij 1*mult A)*Cube.density P g -
      a.K*mult A*(constant/ξ)| ≤ (ξ^3/4)*((a.K+1)*mult A)
    rw [show Sift.volume N a.ij 1*mult A*Cube.density P g -
      a.K*mult A*(constant/ξ) = (Sift.volume N a.ij 1*Cube.density P g -
      constant/ξ*a.K)*mult A by ring,←mul_assoc (ξ^3/4)]
    exact w
  have p : 0 ≤ constant/ξ := div_nonneg constant_pos.le r.positive.le
  have tx := tiny a r
  have l := tilt_le tx.thin (law_order N a.ij a.b P d) (vol_nn N a.ij d) r.tiny k
  rw [law_clear] at l
  have h : ∀ Q ⊆ P, Sift.delta N a.ij a.b P d (hit Q) = discrepancy a A Q :=
    fun Q hQ => delta_hit _ _ _ (tx.primes.sub hQ) hQ (cop_sub (a.proper_mark m sub).2 hQ)
  have w := tilt_eq tx.thin h k
  have h₀ : T.main A*(constant/ξ) ≤ (constant/ξ)*T.plus A := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (T.main_le A) p
  rw [Sample.charge,Sample.diff,a.bare_eq m sub]
  exact le_trans (transfer k p (T.plus_nn A) (Real.exp_pos _).le r.tiny
    r.spare l iv h₀) w.le

set_option maxHeartbeats 1000000 in
theorem close_families (r : Ready α ξ) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, close a ξ := by
  have t := r.positive
  filter_upwards [density_uniform t (by positivity : 0 < ξ^3/4)] with N h
  exact fun a => h _ a.key a.side a.b a.x a.y

end Density

end
end R124.Paper.Tree
end

-- R124Port.DensityResult
section
namespace R124.Paper.Tree
open Finset Filter Curve Curve.Grid Marks Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

namespace Density
open Sift.Cube High

set_option maxHeartbeats 1000000 in
def Fixed (α ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ h : Mesh N a.d ξ (ξ^3),
    ∀ u : Point → ℝ, (∀ B ∈ support (table a ξ) (scale N α), |u B| ≤ 1) →
      |trace (a.actual h) (signal a α ξ u)| ≤ ε

set_option maxHeartbeats 1000000 in
def Input : Prop := ∃ ω : ℝ, 0 < ω ∧ ∀ α : ℝ, 0 < α → α < ω →
    ∀ τ : ℝ, 0 < τ → ∃ ξ : ℝ, Ready α ξ ∧ ξ ≤ τ ∧ ξ ≤ η ∧ Fixed α ξ

set_option maxHeartbeats 1000000 in
theorem Fixed.toPaid {α ξ : ℝ} (d : Fixed α ξ) (r : Ready α ξ) (l : ξ ≤ η) :
    PaidAt ξ := by
  intro ε e
  filter_upwards [d ε e,close_families r] with N z f
  intro a m
  rw [←trace_eq]
  have v := z a m (u0 a α ξ) (abs_coeff (tiny a r).thin)
  exact (trace_mono l (scaled a r (f a) m)).trans
    ((abs_le.mp v).2.trans (by linarith only [mul_nonneg a.kn e.le]))

set_option maxHeartbeats 1000000 in
theorem payment (h : Input) : Paid := by
  obtain ⟨ω,p,v⟩ := h
  refine ⟨ω,p,?_⟩
  intro α a b τ t
  obtain ⟨ξ,r,u,z,m⟩ := v α a b τ t
  exact ⟨ξ,r,u,m.toPaid r z⟩

set_option maxHeartbeats 1000000 in
theorem count (hg : PrimitiveGRH) (h : Input) : Counts 3.413 :=
  paid_counts hg (payment h)

set_option maxHeartbeats 1000000 in
theorem off (hg : PrimitiveGRH) (h : Input) :
    Upper (fun n => cross n (cutoff n) weight mang - 3.414 * mainOff n) 0 :=
  off_diagonal hg (payment h)

open Model Arcs

set_option maxHeartbeats 1000000 in
structure Remaining (select : ℕ → Bool) : Prop where
  localFactors : FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  fixed : Input
  rows : ∀ r ∈ models, select r.pos = true → ∃ v, ArithmeticRow r v

set_option maxHeartbeats 1000000 in
theorem existence (hg : PrimitiveGRH) (h : Remaining Subtable.small) : Existence :=
  Center.existence_of_remaining hg
    ⟨h.localFactors,h.diagonal,h.differences,off hg h.fixed,Major.arcs hg,h.rows⟩

end Density

end
end R124.Paper.Tree
end

-- R124Port.StopResult
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Model Arcs Local Center

set_option maxHeartbeats 1250000 in
structure SquareRow (u : Input) (v : Knot → ℝ) : Prop where
  enclosures : Encloses u v
  diagonal : Upper (fun n => diag n (cutoff n) weight (model u n))
    ((diagCoeff:ℝ)*start v u.nodes)
  companion : Upper (fun n => major n (cutoff n) weight (model u n) (mixture u n))
    (slices u v u.nodes 0)

set_option maxHeartbeats 1250000 in
theorem toArithmetic (hg : Center.PrimitiveGRH) {u : Input} {v : Knot → ℝ}
    (q : u ∈ models) (a : OrbitBounds u) (r : SquareRow u v) : ArithmeticRow u v :=
  ⟨small_arc hg q a,r.enclosures,r.diagonal,r.companion⟩

set_option maxHeartbeats 1250000 in
def FourierInput := ∀ u ∈ models, Subtable.small u.pos = true → OrbitBounds u
set_option maxHeartbeats 1250000 in
def SquareInput := ∀ u ∈ models, Subtable.small u.pos = true → ∃ v, SquareRow u v

set_option maxHeartbeats 1250000 in
theorem discrepancy_bound (hg : Center.PrimitiveGRH) (a : FourierInput) {u : Input}
    (h : u ∈ models) (s : Subtable.small u.pos=true) :
    Upper (discrepancy weight (model u) (u.pos/(20000:ℝ))) 0 :=
  small_discrepancy (Major.arcs hg) h (small_arc hg h (a _ h s))

set_option maxHeartbeats 1250000 in
structure Outstanding : Prop where
  localFactors : Center.FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  fixed : Tree.Density.Input
  orbit : FourierInput
  square : SquareInput

set_option maxHeartbeats 1250000 in
theorem result (hg : Center.PrimitiveGRH) (h : Outstanding) : Existence := by
  apply Tree.Density.existence hg
  refine ⟨h.localFactors,h.diagonal,h.differences,h.fixed,?_⟩
  intro u q s
  obtain ⟨v,r⟩ := h.square _ q s
  exact ⟨v,toArithmetic hg q (h.orbit _ q s) r⟩

end
end R124.Paper.Bridge
end

-- R124Port.OrbitPoly
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1400000 in
abbrev Mon := (ℤ × ℤ) × ℤ
set_option maxHeartbeats 1400000 in
abbrev Expr := List Mon

set_option maxHeartbeats 1400000 in
def single (m : Mon) (c z : ℂ) : ℂ := m.2 * c ^ m.1.1 * z ^ m.1.2
set_option maxHeartbeats 1400000 in
def val (s : Expr) (c z : ℂ) : ℂ := (s.map fun u => single u c z).sum
set_option maxHeartbeats 1400000 in
def mass (s : Expr) : ℕ := (s.map fun u => u.2.natAbs).sum

variable {c z : ℂ}
set_option maxHeartbeats 1400000 in
@[simp] theorem val_nil (c z : ℂ) : val [] c z = 0 := rfl
set_option maxHeartbeats 1400000 in
@[simp] theorem val_cons (u : Mon) (s : Expr) (c z : ℂ) :
    val (u::s) c z = single u c z + val s c z := by simp [val]
set_option maxHeartbeats 1400000 in
@[simp] theorem val_append (s t : Expr) (c z : ℂ) :
    val (s++t) c z = val s c z + val t c z := by simp [val]
set_option maxHeartbeats 1400000 in
@[simp] theorem mass_nil : mass [] = 0 := rfl
set_option maxHeartbeats 1400000 in
@[simp] theorem mass_cons (u : Mon) (s : Expr) : mass (u::s) = u.2.natAbs + mass s := by
  simp [mass]

set_option maxHeartbeats 1400000 in
theorem norm_val (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) (s : Expr) :
    ‖val s c z‖ ≤ (mass s:ℝ) := by
  induction s with
  | nil => simp
  | cons u l h =>
    rw [val_cons,mass_cons,Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ h)
    simp [single,hc,hz]

set_option maxHeartbeats 1400000 in
def chain (u : Mon) : Expr → Expr
  | [] => [u]
  | v::s => if u.1 == v.1 then chain (u.1,u.2+v.2) s else u::chain v s

set_option maxHeartbeats 1400000 in
def fuse (s : Expr) : Expr :=
  match s with
  | [] => []
  | u::t => chain u t

set_option maxHeartbeats 1400000 in
def cmp (u v : Mon) : Bool :=
  if u.1.2 == v.1.2 then decide (u.1.1 ≤ v.1.1) else decide (u.1.2 ≤ v.1.2)

set_option maxHeartbeats 1400000 in
def push (u : Mon) (s : Expr) (k : Expr → Expr) : Expr → Expr
  | [] => u::s
  | v::t => if cmp u v then u::k (v::t) else v::push u s k t

set_option maxHeartbeats 1400000 in
def meld : Expr → Expr → Expr
  | [] => id
  | u::s => push u s (meld s)

set_option maxHeartbeats 1400000 in
def union (s t : Expr) : Expr := fuse (meld s t)

set_option maxHeartbeats 1400000 in
theorem val_chain (u : Mon) (l : Expr) :
    val (chain u l) c z = single u c z + val l c z := by
  induction l generalizing u with
  | nil => simp [chain]
  | cons v l h =>
    rw [chain]
    split
    · rename_i e
      have p := beq_iff_eq.mp e
      rw [h,val_cons]
      simp [single,p]
      ring
    · rw [val_cons,h,val_cons]

set_option maxHeartbeats 1400000 in
@[simp] theorem val_union (s t : Expr) :
    val (union s t) c z = val s c z + val t c z := by
  have f (a : Expr) : val (fuse a) c z = val a c z := by
    cases a <;> simp [fuse,val_chain]
  rw [union,f]
  induction s generalizing t with
  | nil => simp [meld]
  | cons u s hs =>
    rw [meld]
    induction t with
    | nil => simp [push]
    | cons v t ht =>
      rw [push]
      split
      · simp only [val_cons,hs,add_assoc]
      · simp only [val_cons,ht]
        abel

set_option maxHeartbeats 1400000 in
def scale (a : ℤ) (s : Expr) : Expr := s.map fun u => (u.1,a*u.2)
set_option maxHeartbeats 1400000 in
def dil (s : Expr) : Expr := s.map fun u => ((u.1.1,2*u.1.2),u.2)
set_option maxHeartbeats 1400000 in
def evenPart (s : Expr) : Expr := s.filter fun u => u.1.2 % 2 == 0
set_option maxHeartbeats 1400000 in
def times1 (u : Mon) (s : Expr) : Expr :=
  s.map fun v => ((u.1.1+v.1.1,u.1.2+v.1.2),u.2*v.2)
set_option maxHeartbeats 1400000 in
def times : Expr → Expr → Expr
  | [],_ => []
  | u::l,t => union (times1 u t) (times l t)

set_option maxHeartbeats 1400000 in
theorem val_scale (a : ℤ) (s : Expr) :
    val (scale a s) c z = a * val s c z := by
  induction s with
  | nil => simp [scale]
  | cons u s h =>
    change val ((u.1,a*u.2)::scale a s) c z = _
    rw [val_cons,val_cons,h]
    simp [single]
    ring

set_option maxHeartbeats 1400000 in
theorem val_dil (s : Expr) : val (dil s) c z = val s c (z^2) := by
  induction s with
  | nil => rfl
  | cons u s h =>
    change val (((u.1.1,2*u.1.2),u.2)::dil s) c z = _
    rw [val_cons,val_cons,h]
    simp [single,zpow_mul]

set_option maxHeartbeats 1400000 in
theorem val_even (s : Expr) :
    val (evenPart s) c z = (val s c z + val s c (-z))/2 := by
  induction s with
  | nil => simp [evenPart]
  | cons u s h =>
    by_cases e : Even u.1.2
    · have hh : evenPart (u::s) = u::evenPart s := by simp [evenPart,Int.even_iff.mp e]
      rw [hh,val_cons,h,val_cons,val_cons]
      unfold single
      rw [e.neg_zpow]
      ring
    · have hh : evenPart (u::s) = evenPart s := by
        simp [evenPart,mt Int.even_iff.mpr e]
      rw [hh,h,val_cons,val_cons]
      unfold single
      rw [(Int.not_even_iff_odd.mp e).neg_zpow]
      ring

set_option maxHeartbeats 1400000 in
theorem val_times (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) (s t : Expr) :
    val (times s t) c z = val s c z * val t c z := by
  have cn : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero : ‖c‖ ≠ 0)
  have zn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero : ‖z‖ ≠ 0)
  have k (u : Mon) (a : Expr) : val (times1 u a) c z = single u c z * val a c z := by
    induction a with
    | nil => simp [times1]
    | cons v l h =>
      change val (((u.1.1+v.1.1,u.1.2+v.1.2),u.2*v.2)::times1 u l) c z = _
      rw [val_cons,h,val_cons]
      simp [single,zpow_add₀ cn,zpow_add₀ zn]
      ring
  induction s with
  | nil => simp [times]
  | cons u l h => rw [times,val_union,h,k,val_cons,add_mul]

end
end R124.Paper.Transfer
end

-- R124Port.OrbitExp
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1400000 in
def A (j : ℕ) : ℝ := j / 50
set_option maxHeartbeats 1400000 in
def F (j : ℕ) (c z : ℂ) : ℝ := Real.exp (A j * (c*z).re)
set_option maxHeartbeats 1400000 in
def base (j : ℕ) : Expr := [((-1,-1),j),((1,1),j)]
set_option maxHeartbeats 1400000 in
def powL (j : ℕ) : ℕ → Expr
  | 0 => [((0,0),1)]
  | n+1 => times (base j) (powL j n)
set_option maxHeartbeats 1400000 in
def expo (j : ℕ) : ℕ → Expr
  | 0 => [((0,0),1)]
  | n+1 => union (scale (((n:ℤ)+1)*100) (expo j n)) (powL j (n+1))
set_option maxHeartbeats 1400000 in
def D (n : ℕ) := 100^n * n.factorial

variable {j : ℕ} {c z : ℂ}

set_option maxHeartbeats 1400000 in
theorem inv_conj (hz : ‖z‖ = 1) : z⁻¹ = conj z := by
  symm
  exact eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz];norm_num)

set_option maxHeartbeats 1400000 in
theorem val_base (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) :
    val (base j) c z = 100 * ((A j * (c*z).re:ℝ):ℂ) := by
  have e := Complex.add_conj (c*z)
  rw [map_mul] at e
  simp only [base,val_cons,val_nil,single,zpow_neg,zpow_one,inv_conj hc,inv_conj hz,
    A,Int.cast_natCast,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at *
  linear_combination (j:ℂ)*e

set_option maxHeartbeats 1400000 in
theorem val_powL (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) (n : ℕ) :
    val (powL j n) c z = (100 * ((A j * (c*z).re:ℝ):ℂ))^n := by
  induction n with
  | zero => simp [powL,single]
  | succ n h => rw [powL,val_times hc hz,val_base hc hz,h,pow_succ']

set_option maxHeartbeats 1400000 in
theorem val_expo (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) (n : ℕ) :
    val (expo j n) c z = (D n:ℂ) *
      ∑ i ∈ range (n+1), ((A j * (c*z).re:ℝ):ℂ)^i / (i.factorial:ℂ) := by
  induction n with
  | zero => simp [expo,D,single]
  | succ n h =>
    rw [expo,val_union,val_scale,h,val_powL hc hz,sum_range_succ _ (n+1),mul_add]
    congr 1
    · simp only [D,Nat.factorial_succ,pow_succ]
      push_cast
      ring
    · rw [mul_pow,D,Nat.cast_mul,Nat.cast_pow]
      have nn : ((n+1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n+1)).ne'
      push_cast
      field_simp

set_option maxHeartbeats 1400000 in
theorem exp_error (hj : j ≤ 50) (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) :
    ‖(F j c z:ℂ) - val (expo j 11) c z / (D 11:ℂ)‖ ≤ 1/100000000 := by
  rw [val_expo hc hz,mul_div_cancel_left₀ _ (by norm_num [D,Nat.factorial]),F,Complex.ofReal_exp]
  have b : ‖((A j * (c*z).re:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have a : |A j| ≤ 1 := by
      rw [A,abs_of_nonneg (by positivity)]
      have : (j:ℝ) ≤ 50 := by exact_mod_cast hj
      linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) a).trans ((Complex.abs_re_le_norm _).trans (by simp [hc,hz]))
  refine (Complex.exp_bound b (show 0 < 11+1 by decide)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) b) (by positivity)).trans ?_
  norm_num [Nat.factorial]

set_option maxHeartbeats 1400000 in
def B : ℕ := 1000000000

set_option maxHeartbeats 1400000 in
def vec (v : Expr) : Expr := union [((0,0),B)] v
set_option maxHeartbeats 1400000 in
def resid (j : ℕ) (v l : Expr) : Expr :=
  union (scale B (evenPart (times (expo j 11) (vec v))))
    (scale (-(D 11:ℤ)) (times l (dil (vec v))))

set_option maxHeartbeats 1400000 in
def check (j : ℕ) (v l : Expr) : Bool :=
  decide (j ≤ 50 ∧ 2*mass v ≤ B ∧ 125000*mass (resid j v l) ≤ D 11 * B * B)

end
end R124.Paper.Transfer
end

-- R124Port.OrbitResidual
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {j : ℕ} {v l : Expr} {c z : ℂ}
set_option maxHeartbeats 1400000 in
def V (v : Expr) (c z : ℂ) := (val (vec v) c z).re
set_option maxHeartbeats 1400000 in
def approx (j : ℕ) (v : Expr) (c z : ℂ) :=
    (val (expo j 11) c z / (D 11:ℂ) * val (vec v) c z).re

set_option maxHeartbeats 1400000 in
theorem bounds (h : 2*mass v ≤ B) (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) :
    B/2 ≤ V v c z ∧ ‖val (vec v) c z‖ ≤ 3*(B:ℝ)/2 := by
  have e : val (vec v) c z = (B:ℂ) + val v c z := by simp [vec,single]
  have a : 2*(mass v:ℝ) ≤ B := by exact_mod_cast h
  have b := norm_val hc hz v
  constructor
  · rw [V,e,Complex.add_re,Complex.natCast_re]
    have := (abs_le.mp (Complex.abs_re_le_norm (val v c z))).1
    linarith
  · rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]
    linarith

set_option maxHeartbeats 1400000 in
theorem approx_upper (hj : j ≤ 50) (h : 2*mass v ≤ B) (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) :
    F j c z * V v c z ≤ approx j v c z + B/10000000 := by
  have e := Complex.re_le_norm (((F j c z:ℂ) - val (expo j 11) c z / (D 11:ℂ))
     * val (vec v) c z)
  rw [norm_mul] at e
  have t := e.trans (mul_le_mul (exp_error hj hc hz) (bounds h hc hz).2
    (norm_nonneg _) (by norm_num))
  rw [sub_mul,Complex.sub_re,Complex.re_ofReal_mul] at t
  unfold approx V
  linarith [show 0 ≤ (B:ℝ) by positivity]

set_option maxHeartbeats 1400000 in
theorem resid_re (j : ℕ) (v l : Expr) (hc : ‖c‖ = 1) (hz : ‖z‖ = 1)
    {p : ℝ} (hl : val l c z = (p:ℂ)) :
    (val (resid j v l) c z).re = (D 11:ℝ) *
    (B * ((approx j v c z + approx j v c (-z))/2) - p*V v c (z^2)) := by
  rw [resid,val_union,val_scale,val_scale,val_even,val_times hc hz,
    val_times hc (by simpa using hz : ‖-z‖ = 1),val_times hc hz,val_dil,hl]
  have d : (D 11:ℝ) ≠ 0 := by norm_num [D,Nat.factorial]
  have u (a b : ℂ) : (a/(D 11:ℂ)*b).re = (a*b).re/(D 11:ℝ) := by
    rw [div_mul_eq_mul_div, ← Complex.ofReal_natCast,Complex.div_ofReal_re]
  have w (n : ℕ) (a : ℂ) : ((n:ℂ)*a).re = (n:ℝ) * a.re := by
    rw [← Complex.ofReal_natCast,Complex.re_ofReal_mul]
  simp only [Int.cast_neg,Int.cast_natCast,Complex.add_re,Complex.neg_re,neg_mul,
    w,Complex.re_ofReal_mul,Complex.div_ofNat_re,approx,V,u]
  field_simp
  ring

set_option maxHeartbeats 1400000 in
theorem upper (h : check j v l = true) (hc : ‖c‖ = 1) (hz : ‖z‖ = 1)
    {p : ℝ} (hl : val l c z = (p:ℂ)) :
    (F j c z*V v c z + F j c (-z)*V v c (-z))/2 ≤
      ((p+20000)/B) * V v c (z^2) := by
  simp only [check,decide_eq_true_eq] at h
  have a := (Complex.re_le_norm _).trans (norm_val hc hz (resid j v l))
  rw [resid_re j v l hc hz hl] at a
  have d : 0 < (D 11:ℝ) := by norm_num [D,Nat.factorial]
  have b : 125000*(mass (resid j v l):ℝ) ≤ (D 11:ℝ) * B * B := by exact_mod_cast h.2.2
  have ab : B * ((approx j v c z+approx j v c (-z))/2) - p*V v c (z^2) ≤
      (B:ℝ)*B/125000 := by
    apply le_of_mul_le_mul_left _ d
    linarith
  have s := approx_upper h.1 h.2.1 hc hz
  have t := approx_upper h.1 h.2.1 hc (show ‖-z‖=1 by simpa using hz)
  have w := (bounds h.2.1 hc (show ‖z^2‖=1 by simp [hz])).1
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num [B] : (0:ℝ)<B)]
  unfold B at ab w s t ⊢
  push_cast at ab w s t ⊢
  linarith

end
end R124.Paper.Transfer
end

-- R124Port.OrbitDirection
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1400000 in
structure Band where
  j : ℕ
  neg : ℕ
  pos : ℕ
  deriving DecidableEq, Repr
set_option maxHeartbeats 1400000 in
structure Data where
  y : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  rest : List (ℤ × ℤ)
  v : Expr

set_option maxHeartbeats 1400000 in
def patch (l : List (ℤ × ℤ)) : Expr :=
  l.flatMap fun ⟨i,b⟩ => [((-i,0),b),((i,0),b)]
set_option maxHeartbeats 1400000 in
def eigen (u : Data) : Expr :=
  ((0,0),u.y)::patch (([(1,u.a),(2,u.b),(3,u.d)] : List (ℤ × ℤ))++u.rest)
set_option maxHeartbeats 1400000 in
def tailVal (l : List (ℤ × ℤ)) (c : ℂ) : ℝ :=
  (l.map fun ⟨i,b⟩ => 2*(b:ℝ)*(c ^ i).re).sum
set_option maxHeartbeats 1400000 in
def slope (u : Data) (c : ℂ) : ℝ :=
  u.y + 2*u.a*c.re + 2*u.b*(2*c.re^2-1) + 2*u.d*(4*c.re^3-3*c.re) + tailVal u.rest c

variable {c z : ℂ}

set_option maxHeartbeats 1400000 in
theorem val_patch (hc : ‖c‖ = 1) (l : List (ℤ × ℤ)) :
    val (patch l) c z = (tailVal l c:ℂ) := by
  induction l with
  | nil => simp [patch,tailVal]
  | cons t r h =>
    obtain ⟨i,b⟩ := t
    change val (((-i,0),b)::((i,0),b)::patch r) c z = _
    rw [val_cons,val_cons,h]
    have e := Complex.add_conj (c^i)
    rw [← inv_conj (by simp [hc] : ‖c^i‖ = 1),Complex.ofReal_mul,Complex.ofReal_ofNat] at e
    simp only [tailVal,List.map_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_intCast,single,zpow_neg,zpow_zero,mul_one]
    linear_combination (b:ℂ)*e

set_option maxHeartbeats 1400000 in
theorem re_sq (hc : ‖c‖ = 1) : (c^2).re = 2*c.re^2-1 := by
  have a := Complex.normSq_apply c
  rw [Complex.normSq_eq_norm_sq,hc] at a
  rw [sq,Complex.mul_re]
  nlinarith

set_option maxHeartbeats 1400000 in
theorem re_cube (hc : ‖c‖ = 1) : (c^3).re = 4*c.re^3-3*c.re := by
  have a := Complex.normSq_apply c
  rw [Complex.normSq_eq_norm_sq,hc] at a
  rw [pow_succ,sq,Complex.mul_re,Complex.mul_re,Complex.mul_im]
  linear_combination 3*c.re*a

set_option maxHeartbeats 1400000 in
theorem val_eigen (hc : ‖c‖ = 1) (u : Data) :
    val (eigen u) c z = (slope u c:ℂ) := by
  rw [eigen,val_cons,val_patch hc]
  simp only [single,zpow_zero,mul_one,Int.cast_natCast,tailVal,List.cons_append,
    List.nil_append,List.map_cons,List.sum_cons]
  norm_num [slope,tailVal,re_sq hc,re_cube hc]
  ring

set_option maxHeartbeats 1400000 in
theorem slope_upper (hc : ‖c‖ = 1) (u : Data) :
    slope u c + 20000 ≤ ((u.y:ℝ) + mass (patch u.rest) + 20000) +
      2*u.a*c.re + 2*u.b*(2*c.re^2-1) + 2*u.d*(4*c.re^3-3*c.re) := by
  have t := (Complex.re_le_norm _).trans (norm_val hc (by simp : ‖(1:ℂ)‖ = 1) (patch u.rest))
  rw [val_patch hc,Complex.ofReal_re] at t
  unfold slope
  linarith

end
end R124.Paper.Transfer
end

-- R124Port.OrbitEndpoint
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1400000 in
def Wt : ℕ := 100000000
set_option maxHeartbeats 1400000 in
def realB (u : ℕ) : ℝ := u / Wt
set_option maxHeartbeats 1400000 in
def low (u : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => Wt*(n+1)*low u n + u^(n+1)
set_option maxHeartbeats 1400000 in
def cap (n : ℕ) := Wt^n * n.factorial
set_option maxHeartbeats 1400000 in
def datum (u : Data) : ℤ := u.y + (mass (patch u.rest):ℤ) + 20000

set_option maxHeartbeats 1400000 in
def endpoint (q : ℕ) (j h : ℤ) : Bool :=
  decide (2500*(cap 6:ℤ)*h ≤ (low q 6:ℤ)*(2500+j)*B)

set_option maxHeartbeats 1400000 in
def matchesBand (t : Band) (u : Data) : Bool :=
  let x := datum u
  let a := (2:ℤ)*u.a
  let b := (2:ℤ)*u.b
  let d := (2:ℤ)*u.d
  let tight := decide (4*u.d ≤ u.b)
  endpoint t.pos 0 (x-b) &&
  endpoint t.pos t.j (x+a+b+d) &&
  endpoint t.neg 0 (if tight then x-b else x+b+d) &&
  endpoint t.neg (-(t.j:ℤ)) (if tight then x-a+b-d else x-a+b+d) &&
  check t.j u.v (eigen u)

set_option maxHeartbeats 1400000 in
def line (q j : ℕ) (x : ℝ) := (low q 6:ℝ)/cap 6 * (2500+j*x) * B/2500

set_option maxHeartbeats 1400000 in
theorem cap_pos (n : ℕ) : 0 < (cap n:ℝ) := by
  exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < Wt) n) (Nat.factorial_pos _)

set_option maxHeartbeats 1400000 in
theorem low_eq (q n : ℕ) :
    (low q n:ℝ) = (cap n:ℝ)*∑ i ∈ range (n+1), (realB q)^i / (i.factorial:ℝ) := by
  induction n with
  | zero => simp [low,cap]
  | succ n h =>
    rw [low,Nat.cast_add,Nat.cast_mul,h,sum_range_succ _ (n+1),mul_add (cap (n+1):ℝ)]
    congr 1
    · simp only [cap,pow_succ,Nat.factorial_succ]
      push_cast
      ring
    · have d : (Wt:ℝ) ≠ 0 := by norm_num [Wt]
      have e : ((n+1).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      unfold cap realB
      push_cast
      rw [div_pow]
      field_simp

set_option maxHeartbeats 1400000 in
theorem low_le (q n : ℕ) : (low q n:ℝ)/cap n ≤ Real.exp (realB q) := by
  rw [low_eq,mul_div_cancel_left₀ _ (cap_pos n).ne']
  exact Real.sum_le_exp_of_nonneg (by unfold realB; positivity) (n+1)

set_option maxHeartbeats 1400000 in
theorem at_line {q j : ℕ} {h i : ℤ} {x : ℝ} (e : (i:ℝ) = (j:ℝ)*x)
    (p : endpoint q i h = true) : (h:ℝ) ≤ line q j x := by
  simp only [endpoint,decide_eq_true_eq] at p
  have t : 2500*(cap 6:ℝ)*h ≤ (low q 6:ℝ)*(2500+(i:ℝ))*B := by exact_mod_cast p
  rw [e] at t
  have a := cap_pos 6
  unfold line
  field_simp
  linarith

set_option maxHeartbeats 1400000 in
theorem line_bound {q j : ℕ} {x : ℝ} (hj : j ≤ 50) (hx : -1 ≤ x) :
    line q j x / B ≤ Real.exp (realB q + A j*x/50) := by
  have a : (j:ℝ) ≤ 50 := by exact_mod_cast hj
  rw [Real.exp_add]
  have h : 0 ≤ 1 + A j*x/50 := by
    unfold A
    nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (j:ℝ))]
  calc
    line q j x/B = (low q 6:ℝ)/cap 6 * (1+A j*x/50) := by
      unfold line A B
      push_cast
      ring
    _ ≤ _ := mul_le_mul (low_le q 6) (by linarith [Real.add_one_le_exp (A j*x/50)]) h
      (Real.exp_pos _).le

end
end R124.Paper.Transfer
end

-- R124Port.OrbitLog
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1400000 in
def quo (x y : ℕ) := Wt*x/y+1
set_option maxHeartbeats 1400000 in
def term (x y i : ℕ) := quo (x^(2*i+1)) ((2*i+1)*y^(2*i+1))
set_option maxHeartbeats 1400000 in
def series (x y : ℕ) :=
  2*(term x y 0 + term x y 1 + term x y 2 + term x y 3 +
     term x y 4 + term x y 5 + quo (x^13) (y^11*(y^2-x^2)))

set_option maxHeartbeats 1400000 in
def logShift (x y a b : ℕ) : ℤ :=
  let u := x*2^a
  let w := y*2^b
  (series (u-w) (u+w) : ℤ) + 69314719*b - 69314718*a

set_option maxHeartbeats 1400000 in
def lg (x y : ℕ) : ℤ :=
  let a := y.log2
  let b := x.log2
  if y*2^b ≤ x*2^a then logShift x y a b else logShift x y (a+1) b

set_option maxHeartbeats 1400000 in
theorem quo_ge (x y : ℕ) (hy : 0 < y) :
    (Wt:ℝ)*x/y ≤ (quo x y:ℝ) := by
  rw [div_le_iff₀ (by positivity),mul_comm (quo x y:ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ (Wt*x) hy).le

set_option maxHeartbeats 1400000 in
theorem term_ge (x y i : ℕ) (hy : 0 < y) :
    (Wt:ℝ)*((x:ℝ)/y)^(2*i+1)/(2*i+1) ≤ (term x y i:ℝ) := by
  have h := quo_ge (x^(2*i+1)) ((2*i+1)*y^(2*i+1)) (by positivity)
  push_cast at h
  refine le_trans (le_of_eq ?_) h
  rw [div_pow,mul_div_assoc',div_div,mul_comm ((y:ℝ)^_)]

set_option maxHeartbeats 1400000 in
theorem series_ge {x y : ℕ} (h : x < y) :
    (Wt:ℝ)*Real.log ((1+(x:ℝ)/y)/(1-(x:ℝ)/y)) ≤ (series x y:ℝ) := by
  have hy : 0 < y := by omega
  have yp : 0 < (y:ℝ) := by positivity
  have l := Real.log_div_le_sum_range_add (x:=(x:ℝ)/y) (by positivity)
    ((div_lt_one yp).mpr (by exact_mod_cast h)) 6
  have q : x^2 < y^2 := Nat.pow_lt_pow_left h (by decide)
  have r : (Wt:ℝ)*((x:ℝ)/y)^13/(1-((x:ℝ)/y)^2) ≤
      (quo (x^13) (y^11*(y^2-x^2)):ℝ) := by
    have t := quo_ge (x^13) (y^11*(y^2-x^2)) (by exact Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt q))
    rw [Nat.cast_mul,Nat.cast_sub q.le] at t
    push_cast at t
    refine le_trans (le_of_eq ?_) t
    rw [div_pow,div_pow,one_sub_div (by positivity : (y:ℝ)^2 ≠ 0)]
    field_simp
  rw [mul_div_assoc] at r
  have e0 := term_ge x y 0 hy
  have e1 := term_ge x y 1 hy
  have e2 := term_ge x y 2 hy
  have e3 := term_ge x y 3 hy
  have e4 := term_ge x y 4 hy
  have e5 := term_ge x y 5 hy
  norm_num [sum_range_succ] at l e0 e1 e2 e3 e4 e5
  unfold series
  push_cast
  linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) Wt),
    e0,e1,e2,e3,e4,e5,r]

set_option maxHeartbeats 1400000 in
theorem logShift_ge {x y a b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : y*2^b ≤ x*2^a) :
    (Wt:ℝ)*Real.log ((x:ℝ)/y) ≤ (logShift x y a b:ℝ) := by
  let u := x*2^a
  let w := y*2^b
  have wu : w ≤ u := h
  have hp : 0 < w := by unfold w;positivity
  have uq : 0 < (u:ℝ) := by exact_mod_cast hp.trans_le wu
  have wq : 0 < (w:ℝ) := by positivity
  have t := series_ge (show u-w < u+w by omega)
  rw [Nat.cast_sub wu,Nat.cast_add] at t
  have e : (1+((u:ℝ)-w)/(u+w))/(1-((u:ℝ)-w)/(u+w)) = (u:ℝ)/w := by
    rw [one_add_div (by positivity),one_sub_div (by positivity),
      show (u:ℝ)+w+(u-w) = 2*u by ring,show (u:ℝ)+w-(u-w)=2*w by ring]
    field_simp
  rw [e] at t
  have l : Real.log ((u:ℝ)/w) =
      Real.log ((x:ℝ)/y) + (a:ℝ)*Real.log 2 - (b:ℝ)*Real.log 2 := by
    unfold u w
    push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    ring
  rw [l] at t
  change _ ≤ ((↑(series (u-w) (u+w)) + (69314719:ℤ)*b - (69314718:ℤ)*a:ℤ):ℝ)
  push_cast
  unfold Wt at *
  push_cast at *
  linarith only [t,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) a),
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) b)]

set_option maxHeartbeats 1400000 in
theorem lg_ge {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (Wt:ℝ)*Real.log ((x:ℝ)/y) ≤ (lg x y:ℝ) := by
  unfold lg
  dsimp only
  split
  · exact logShift_ge hx hy ‹_›
  · exact logShift_ge hx hy (Nat.mul_le_mul (Nat.lt_log2_self (n:=y)).le
      (Nat.log2_self_le hx.ne') |>.trans_eq (Nat.mul_comm _ _))

end
end R124.Paper.Transfer
end

-- R124Port.OrbitChord
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1400000 in
theorem left_chord {a b d y x : ℝ} (hx : -1 ≤ x) (h0 : x ≤ 0) (hd : 0 ≤ d)
    (ht : 4*d ≤ b) :
    y+a*x + b*(2*x^2-1) + d*(4*x^3-3*x) ≤ (1+x)*(y-b) + (-x)*(y-a+b-d) := by
  have u : 0 ≤ 2*b-4*d*(1-x) := by nlinarith
  linarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr h0) (show 0 ≤ 1+x by linarith)) u]

set_option maxHeartbeats 1400000 in
theorem right_chord {a b d y x : ℝ} (hx : x ≤ 1) (h0 : 0 ≤ x) (hd : 0 ≤ d)
    (hb : 0 ≤ b) :
    y+a*x + b*(2*x^2-1) + d*(4*x^3-3*x) ≤ (1-x)*(y-b) + x*(y+a+b+d) := by
  have u : 0 ≤ 2*b+4*d*(1+x) := by positivity
  linarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hx)) u]

set_option maxHeartbeats 1400000 in
theorem loose_chord {a b d y x : ℝ} (hx : -1 ≤ x) (h0 : x ≤ 0) (hd : 0 ≤ d)
    (hb : 0 ≤ b) :
    y+a*x + b*(2*x^2-1) + d*(4*x^3-3*x) ≤ (1+x)*(y+b+d) + (-x)*(y-a+b+d) := by
  have h : 0 ≤ 1-x := by linarith
  linarith [mul_nonneg (mul_nonneg h (sq_nonneg (2*x+1))) hd,
    mul_nonneg (mul_nonneg h (show 0 ≤ 1+x by linarith)) hb]

set_option maxHeartbeats 1400000 in
def side (p : Bool) (x : ℝ) : Prop := if p then 0 ≤ x else x ≤ 0
set_option maxHeartbeats 1400000 in
def pick (p : Bool) (t : Band) := if p then t.pos else t.neg
set_option maxHeartbeats 1400000 in
def cost (p : Bool) (t : Band) := realB (pick p t)

variable {c z : ℂ} {p : Bool} {u : Data} {t : Band}

set_option maxHeartbeats 1400000 in
theorem eigen_line (hc : ‖c‖ = 1) (hs : side p c.re) (h : matchesBand t u = true) :
    slope u c + 20000 ≤ line (pick p t) t.j c.re := by
  simp only [matchesBand,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨e₁,e₂⟩,e₃⟩,e₄⟩,_⟩ := h
  obtain ⟨hm,hp⟩ := abs_le.mp ((Complex.abs_re_le_norm c).trans hc.le)
  apply (slope_upper hc u).trans
  have h₀ : ((0:ℤ):ℝ) = t.j*(0:ℝ) := by simp
  have h₁ : ((-(t.j:ℤ)):ℝ) = t.j*(-1:ℝ) := by simp
  have h₂ : ((t.j:ℤ):ℝ) = t.j*(1:ℝ) := by simp
  have hd : 0 ≤ 2*(u.d:ℝ) := by positivity
  have hb : 0 ≤ 2*(u.b:ℝ) := by positivity
  cases p
  · change c.re ≤ 0 at hs
    change _ ≤ line t.neg t.j c.re
    have left {b a : ℤ} (e3 : endpoint t.neg 0 b = true)
        (e4 : endpoint t.neg (-(t.j:ℤ)) a = true) :
        (1+c.re)*(b:ℝ) + (-c.re)*(a:ℝ) ≤ line t.neg t.j c.re := by
      refine (add_le_add (mul_le_mul_of_nonneg_left (at_line h₀ e3) (by linarith))
        (mul_le_mul_of_nonneg_left (at_line h₁ e4) (by linarith))).trans ?_
      unfold line
      exact le_of_eq (by ring)
    by_cases hq : 4*u.d ≤ u.b
    · simp only [hq,decide_true,ite_true] at e₃ e₄
      have a := left e₃ e₄
      unfold datum at a
      push_cast at a
      have k : 4*(u.d:ℝ) ≤ u.b := by exact_mod_cast hq
      exact (left_chord hm hs hd (by linarith : 4*(2*(u.d:ℝ)) ≤ 2*u.b)).trans a
    · simp only [hq,decide_false,Bool.false_eq_true,ite_false] at e₃ e₄
      have a := left e₃ e₄
      unfold datum at a
      push_cast at a
      exact (loose_chord hm hs hd hb).trans a
  · change 0 ≤ c.re at hs
    change _ ≤ line t.pos t.j c.re
    have a := at_line h₀ e₁
    have b := at_line h₂ e₂
    unfold datum at a b
    push_cast at a b
    refine (right_chord hp hs hd hb).trans ((add_le_add
      (mul_le_mul_of_nonneg_left a (by linarith))
      (mul_le_mul_of_nonneg_left b hs)).trans ?_)
    exact le_of_eq (by unfold line; ring)

end
end R124.Paper.Transfer
end

-- R124Port.OrbitStep
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Orbit
variable {c z : ℂ} {p : Bool} {u : Data} {t : Band}
set_option maxHeartbeats 1400000 in
def boundRate (p : Bool) (t : Band) (c : ℂ) := cost p t + A t.j * c.re/50
set_option maxHeartbeats 1400000 in
def R (u : Data) (c : ℂ) (x : ℝ) := 2 * V u.v c (osc 1 x) / B
set_option maxHeartbeats 1400000 in
def gate (t : Band) (c : ℂ) (m : ℕ) (x : ℝ) := Real.exp (A t.j * S c m x)

set_option maxHeartbeats 1400000 in
theorem gate_cont (t : Band) (c : ℂ) (m : ℕ) : Continuous (gate t c m) := by
  unfold gate; have r124Fact0 := @S_cont; fun_prop
set_option maxHeartbeats 1400000 in
theorem gate_nonneg (t : Band) (c : ℂ) (m : ℕ) (x : ℝ) : 0 ≤ gate t c m x :=
  (Real.exp_pos _).le
set_option maxHeartbeats 1400000 in
theorem gate_periodic (t : Band) (c : ℂ) (m : ℕ) : Function.Periodic (gate t c m) 1 :=
  fun x => by simp [gate,S_period]

set_option maxHeartbeats 1400000 in
theorem get_check (h : matchesBand t u = true) : check t.j u.v (eigen u) = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

set_option maxHeartbeats 1400000 in
theorem bounds' (h : matchesBand t u = true) : t.j ≤ 50 ∧ 2*mass u.v ≤ B := by
  have a := get_check h
  simp only [check,decide_eq_true_eq] at a
  exact ⟨a.1,a.2.1⟩

set_option maxHeartbeats 1400000 in
theorem real_step (hc : ‖c‖ = 1) (hs : side p c.re) (h : matchesBand t u = true)
    (hz : ‖z‖ = 1) :
    (F t.j c z * V u.v c z + F t.j c (-z) * V u.v c (-z))/2 ≤
      Real.exp (boundRate p t c) * V u.v c (z^2) := by
  refine (upper (get_check h) hc hz (val_eigen hc u)).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact (div_le_div_of_nonneg_right (eigen_line hc hs h) (by positivity)).trans
      (line_bound (bounds' h).1 (abs_le.mp ((Complex.abs_re_le_norm _).trans hc.le)).1)
  · exact le_trans (by positivity) (bounds (bounds' h).2 hc (show ‖z^2‖ = 1 by simp [hz])).1

set_option maxHeartbeats 1400000 in
theorem R_cont (u : Data) (c : ℂ) : Continuous (R u c) := by
  have a (s : Expr) : Continuous (fun x => val s c (osc 1 x)) := by
    induction s with
    | nil => simp; fun_prop
    | cons y s h =>
      simp only [val_cons,single]
      refine Continuous.add (Continuous.mul continuous_const ?_) h
      exact (osc_cont 1).zpow₀ _ (fun x => Or.inl (show osc 1 x ≠ 0 from norm_ne_zero_iff.mp (by simp)))
  unfold R V
  have e := a (vec u.v)
  fun_prop

set_option maxHeartbeats 1400000 in
theorem R_range (hc : ‖c‖ = 1) (h : matchesBand t u = true) (x : ℝ) :
    1 ≤ R u c x ∧ R u c x ≤ 3 := by
  have a := bounds (bounds' h).2 hc (osc_norm 1 x)
  have b := Complex.re_le_norm (val (vec u.v) c (osc 1 x))
  unfold R V
  unfold V at a
  have p : (0:ℝ) < B := by norm_num [B]
  exact ⟨(le_div_iff₀ p).mpr (by linarith [a.1]),(div_le_iff₀ p).mpr (by linarith [a.2])⟩

set_option maxHeartbeats 1400000 in
theorem osc_opp (x : ℝ) : osc 1 (x/2+1/2) = -osc 1 (x/2) := by
  unfold osc
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  have h : (↑(1:ℤ):ℂ) * (2 * Real.pi * Complex.I) * ↑((1:ℝ)/2) =
      (Real.pi:ℂ) * Complex.I := by push_cast;ring
  rw [h,Complex.exp_pi_mul_I,mul_neg_one]

set_option maxHeartbeats 1400000 in
theorem osc_sq (x : ℝ) : osc 1 (x/2)^2 = osc 1 x := by
  rw [sq,← osc_add]
  simpa [show 2*(x/2)=x by ring] using osc_double 0 (x/2)

set_option maxHeartbeats 1400000 in
theorem step (hc : ‖c‖ = 1) (hs : side p c.re) (h : matchesBand t u = true) (n : ℕ)
    (x : ℝ) :
    (R u c (x/2) * gate t c (n+1) (x/2) + R u c (x/2+1/2) * gate t c (n+1) (x/2+1/2))/2 ≤
     Real.exp (boundRate p t c) * (R u c x * gate t c n x) := by
  have a := real_step hc hs h (osc_norm 1 (x/2))
  rw [osc_sq] at a
  have e (b : ℝ) : gate t c (n+1) b = gate t c n (2*b) * F t.j c (osc 1 b) := by
    rw [gate,S_succ,mul_add,Real.exp_add]
    rfl
  rw [e,e,show 2*(x/2)=x by ring,show 2*(x/2+1/2)=x+1 by ring,gate_periodic]
  unfold R
  rw [osc_opp]
  unfold B
  push_cast
  linarith only [mul_le_mul_of_nonneg_right a (gate_nonneg t c n x)]

end
end R124.Paper.Transfer
end

-- R124Port.OrbitPower
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Orbit
variable {c : ℂ} {p : Bool} {u : Data} {t : Band} {g : ℝ → ℝ}

set_option maxHeartbeats 1400000 in
theorem freq_period (hp : Function.Periodic g 1) (m : ℕ) :
    Function.Periodic (fun x => g (2^m*x)) 1 := by
  intro x
  simpa [mul_add] using (hp.nat_mul (2^m)) (2^m*x)

set_option maxHeartbeats 1400000 in
theorem freq_eq (hg : Continuous g) (hp : Function.Periodic g 1) (m : ℕ) :
    (∫ x, g (2^m*x) ∂circle) = ∫ x, g x ∂circle := by
  induction m with
  | zero => simp
  | succ n h =>
    rw [split_integral (f:=fun x => g (2^(n+1)*x)) (by have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop),← h]
    apply integral_congr_ae
    filter_upwards with x
    have e := freq_period hp n x
    dsimp only at e
    rw [show (2:ℝ)^(n+1)*(x/2+1/2)=2^n*(x+1) by ring,
      show (2:ℝ)^(n+1)*(x/2)=2^n*x by ring,e,add_self_div_two]

set_option maxHeartbeats 1400000 in
theorem segment (hc : ‖c‖ = 1) (hs : side p c.re) (h : matchesBand t u = true)
    (hg : Continuous g) (hp : Function.Periodic g 1) (hn : ∀ x, 0 ≤ g x) (m : ℕ) :
    (∫ x, gate t c m x * g (2^m*x) ∂circle) ≤
     3 * Real.exp (m * boundRate p t c) * ∫ x, g x ∂circle := by
  have aux (n : ℕ) :
      (∫ x, R u c x * gate t c n x * g (2^n*x) ∂circle) ≤
        3 * Real.exp (n * boundRate p t c) * ∫ x, g x ∂circle := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,Real.exp_zero,mul_one,pow_zero,one_mul]
      rw [← integral_const_mul]
      refine integral_mono (on_circle (by have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop)) (on_circle (by have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop)) (fun x => ?_)
      have w : gate t c 0 x = 1 := by simp [gate,S]
      simp only [w,mul_one]
      exact mul_le_mul_of_nonneg_right (R_range hc h x).2 (hn x)
    | succ n ih =>
      rw [split_integral (f:=fun x => R u c x * gate t c (n+1) x * g (2^(n+1)*x)) (by have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop)]
      calc
        _ ≤ ∫ x, Real.exp (boundRate p t c) * (R u c x * gate t c n x * g (2^n*x)) ∂circle := by
          apply integral_mono (on_circle (by have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop)) (on_circle (by have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop))
          intro x
          have e := freq_period hp n x
          dsimp only at e ⊢
          rw [show (2:ℝ)^(n+1)*(x/2+1/2)=2^n*(x+1) by ring,
            show (2:ℝ)^(n+1)*(x/2)=2^n*x by ring,e,← add_mul,← div_mul_eq_mul_div,← mul_assoc (Real.exp _)]
          exact mul_le_mul_of_nonneg_right (step hc hs h n x) (hn _)
        _ ≤ _ := by
          rw [integral_const_mul]
          refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
          rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]
          ring
  apply le_trans _ (aux m)
  apply integral_mono (on_circle (by have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop)) (on_circle (by have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop))
  intro x
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (gate_nonneg t c m x) (R_range hc h x).1) (hn _)

set_option maxHeartbeats 1400000 in
theorem single_block (hc : ‖c‖ = 1) (hs : side p c.re) (h : matchesBand t u = true)
    (m : ℕ) :
    (∫ x, gate t c m x ∂circle) ≤ 3 * Real.exp (m * boundRate p t c) := by
  simpa [circle,Measure.real,Set.univ_inter,Real.volume_Ioc] using segment hc hs h
    (g:=fun _=> (1:ℝ)) continuous_const (fun _ => rfl) (fun _ => zero_le_one) m

set_option maxHeartbeats 1400000 in
theorem two_blocks (hc : ‖c‖ = 1) (hs : side p c.re) (h : matchesBand t u = true)
    (a b k i : ℕ) (ha : a ≤ k) :
    (∫ x, gate t c a (2^i*x) * gate t c b (2^(k+i)*x) ∂circle) ≤
      9 * Real.exp ((a+b:ℝ) * boundRate p t c) := by
  let f (x : ℝ) := gate t c b (2^(k-a)*x)
  have hp : Function.Periodic f 1 := freq_period (gate_periodic _ _ _) _
  have g := segment hc hs h (g:=f) (by unfold f;have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop) hp (fun _ => gate_nonneg _ _ _ _) a
  have e : (∫ x, f x ∂circle) = ∫ x, gate t c b x ∂circle :=
    freq_eq (gate_cont _ _ _) (gate_periodic _ _ _) _
  rw [e] at g
  have pe : Function.Periodic (fun x => gate t c a x * f (2^a*x)) 1 :=
    (gate_periodic _ _ _).mul (freq_period hp _)
  rw [← freq_eq (by unfold f;have r124Fact0 := @gate_cont; have r124Fact1 := @R_cont; fun_prop) pe i] at g
  have v (x : ℝ) : f (2^a*(2^i*x)) = gate t c b (2^(k+i)*x) := by
    unfold f
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ha,← mul_assoc,← pow_add]
  simp_rw [v] at g
  refine g.trans ((mul_le_mul_of_nonneg_left (single_block hc hs h b) (by positivity)).trans_eq ?_)
  rw [add_mul,Real.exp_add]
  ring

end
end R124.Paper.Transfer
end

-- R124Port.OrbitCycle
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Orbit
set_option maxHeartbeats 360000 in
def tone (i : ℕ) (x : ℝ) : ℂ := osc (↑(2^(i+1):ℕ)) x
set_option maxHeartbeats 360000 in
def run (L m k : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range m, tone ((k+i) % L) x
set_option maxHeartbeats 360000 in
def window (L m k : ℕ) (x : ℝ) : ℂ := (50 * (run L m k x /m) - 1) / 49

variable {L m k i : ℕ} {x y : ℝ}
set_option maxHeartbeats 360000 in
theorem continuous_window (L m k : ℕ) : Continuous (window L m k) := by
  unfold window run tone
  have r124Fact0 := @osc_cont; fun_prop

set_option maxHeartbeats 360000 in
theorem window_sum (hm : 0 < m) (hb : m ≤ L) (x : ℝ) :
    ∑ k ∈ range L, window L m k x = L * Q L x := by
  have e (i : ℕ) (hi : i ∈ range m) :
      ∑ k ∈ range L, tone ((k+i) % L) x = ∑ k ∈ range L, tone k x := by
    have il := mem_range.mp hi
    refine sum_bij' (fun k _ => (k+i) % L) (fun k _ => (k+(L-i)) % L)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega))) ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      rw [Nat.mod_add_mod,show k+i+(L-i)=k+L by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (mem_range.mp hk)]
    · intro k hk
      rw [Nat.mod_add_mod,show k+(L-i)+i=k+L by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (mem_range.mp hk)]
  have a : ∑ k ∈ range L, run L m k x = m * (∑ i ∈ box L, osc (↑(2^i:ℕ)) x) := by
    unfold run
    rw [sum_comm,sum_congr rfl e,sum_const,card_range,nsmul_eq_mul,box,
      ← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [tone,add_comm]
  have p : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have q : (L:ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le hb).ne'
  unfold window Q z
  rw [← sum_div,sum_sub_distrib,← mul_sum,← sum_div,a,sum_const,card_range,nsmul_eq_mul]
  field_simp

set_option maxHeartbeats 360000 in
theorem hit (hm : 0 < m) (hb : m ≤ L) (hx : y < ‖Q L x‖) :
    ∃ k ∈ range L, y < ‖window L m k x‖ := by
  by_contra! h
  have a := (norm_sum_le (range L) (fun k => window L m k x)).trans
    (sum_le_card_nsmul (range L) _ y h)
  rw [window_sum hm hb,norm_mul,Complex.norm_natCast,card_range,nsmul_eq_mul] at a
  exact (mul_lt_mul_of_pos_left hx (by exact_mod_cast (hm.trans_le hb) : 0 < (L:ℝ))).not_ge a

set_option maxHeartbeats 360000 in
theorem window_range (hm : 0 < m) (L k : ℕ) (x : ℝ) : ‖window L m k x‖ ≤ 51/49 := by
  have u : ‖run L m k x‖ ≤ (m:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [tone]
  have t : ‖run L m k x/m‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    exact u
  unfold window
  rw [norm_div,Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by norm_num)
  rw [norm_mul,Complex.norm_ofNat,norm_one]
  linarith

set_option maxHeartbeats 360000 in
theorem full (L : ℕ) (x : ℝ) : window L L 0 x = Q L x := by
  unfold window Q run z
  simp only [zero_add]
  have h : ∑ i ∈ range L, tone (i % L) x = ∑ i ∈ box L, osc (↑(2^i:ℕ)) x := by
    rw [box,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    apply sum_congr rfl
    intro i hi
    rw [Nat.mod_eq_of_lt (mem_range.mp hi),add_comm 1 i]
    rfl
  rw [h]

set_option maxHeartbeats 360000 in
theorem osc_times (i k : ℕ) (x : ℝ) :
    tone (k+i) x = osc (↑(2^i:ℕ)) (2^(k+1)*x) := by
  unfold tone osc
  congr 1
  rw [show k+i+1=i+(k+1) by omega,pow_add]
  push_cast
  ring

set_option maxHeartbeats 360000 in
theorem blocks (hb : m ≤ L) (hk : k < L) (c : ℂ) :
    ∃ a b : ℕ, a ≤ k ∧ m=a+b ∧ ∀ x : ℝ,
      (c * run L m k x).re = S c a (2^1*x) + S c b (2^(k+1)*x) := by
  let b := min m (L-k)
  let a := m-b
  have h : m = b+a := by dsimp [a,b];omega
  refine ⟨a,b,by dsimp [a,b];omega,by omega,?_⟩
  intro x
  unfold run
  rw [mul_sum,Complex.re_sum,h,sum_range_add,add_comm]
  unfold S
  refine congrArg₂ (fun a b : ℝ => a+b) ?_ ?_
  · apply sum_congr rfl
    intro i hi
    have g := mem_range.mp hi
    have r : (k+(b+i)) % L = i := by
      have l : k+(b+i) = L+i := by dsimp [a,b] at g ⊢;omega
      rw [l,add_comm L i,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [r,← zero_add i,osc_times]
    simp
  · apply sum_congr rfl
    intro i hi
    have g := mem_range.mp hi
    rw [Nat.mod_eq_of_lt (by dsimp [b] at g;omega : k+i < L),osc_times]

end
end R124.Paper.Transfer
end
