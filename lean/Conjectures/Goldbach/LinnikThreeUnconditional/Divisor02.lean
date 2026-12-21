import Conjectures.Goldbach.LinnikThreeUnconditional.Divisor01
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves08
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves10
import Conjectures.Goldbach.LinnikThreeUnconditional.Square02

-- R124Port.AdjustedHighRate
section
namespace R124.Paper.Narrow.High
open Finset Filter Curve Curve.Grid Gauge Sift Marked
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
  3/50 ≤ y+z ∧ y+z ≤ 2/9 ∧ Plan.v x < Plan.v (y+z) ∧
  2*x+y+z+2*ρ ≤ Plan.v (y+z)
set_option maxHeartbeats 1000000 in
def useLevel (x y z : ℝ) := if choose x y z then Plan.v (y+z) else Plan.v x
set_option maxHeartbeats 1000000 in
def reassigned (x y z : ℝ) := useLevel x y z - ρ - x - y - z
set_option maxHeartbeats 1000000 in
def box (x y z : ℝ) : Prop :=
  η < z ∧ z ≤ 1/5 ∧ z < y ∧ y ≤ 3*z ∧ y < x ∧ x ≤ y+z
set_option maxHeartbeats 1000000 in
def reward (x y z : ℝ) :=
  if box x y z then max 0 (Gauge.delta x y z - ρ/η)/z else 0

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
theorem room (h : x ≤ Adapt.mu) : 2*x < old x := by
  unfold Adapt.mu at h;unfold old ρ;linarith

set_option maxHeartbeats 1000000 in
theorem old_eq (h : x ≤ Adapt.mu) : old x = Plan.v x - ρ - x := by
  rw [old,Plan.formula,ite_eq_left (show x ≤ 49/250 from h)];ring

set_option maxHeartbeats 1000000 in
theorem rise (h : x ≤ Adapt.mu) (y z : ℝ) :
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
end R124.Paper.Narrow.High
end

-- R124Port.AdjustedHighShift
section
namespace R124.Paper.Narrow.High
open Finset Filter Curve Curve.Grid Gauge Sift Marked
open scoped Topology Classical
noncomputable section

variable {x y z : ℝ}

set_option maxHeartbeats 1000000 in
theorem useLE (x y z : ℝ) : useLevel x y z ≤ 1 := by
  unfold useLevel
  split
  · exact (Adapt.v_cap _).trans (by norm_num [Adapt.mu])
  exact (Adapt.v_cap _).trans (by norm_num [Adapt.mu])

set_option maxHeartbeats 1000000 in
theorem reward_nn (x y z : ℝ) : 0 ≤ reward x y z := by
  rw [reward]
  split
  next e => exact div_nonneg (le_max_left _ _) (ep.trans e.1).le
  exact le_rfl

set_option maxHeartbeats 1000000 in
theorem reward_pos (h : 0 < reward x y z) :
    box x y z ∧ 0 < Gauge.delta x y z ∧
    reward x y z = (Gauge.delta x y z - ρ/η)/z := by
  by_cases b : box x y z
  · rw [reward,ite_eq_left b] at h ⊢
    have t := (div_pos_iff_of_pos_right (ep.trans b.1)).mp h
    have r := (lt_max_iff.mp t).resolve_left (lt_irrefl _)
    exact ⟨b,lt_trans (div_pos rp ep) (sub_pos.mp r),by rw [max_eq_right r.le]⟩
  simp [reward,b] at h

set_option maxHeartbeats 1000000 in
theorem switch_paid (b : box x y z) (p : 0 < Gauge.delta x y z) :
    Adapt.Usable x y z ∧ choose x y z ∧
    Gauge.delta x y z ≤
      lo (Adapt.arg (Plan.v (y+z)) x y z) - lo (Adapt.arg (Plan.v x) x y z) := by
  have u := Gauge.delta_support covered ⟨b.1.le,b.2.1⟩
    ⟨b.2.2.1,b.2.2.2.1⟩ b.2.2.2.2 p
  exact ⟨u.1,⟨u.1.left.le,u.1.right.le,u.1.improve,by unfold ρ;linarith only [u.1.capacity]⟩,u.2⟩

set_option maxHeartbeats 1000000 in
theorem increase (h : x ≤ Adapt.mu) (n : 0 < z) (y : ℝ) :
    coefficient false (old x-y-z) z + κ * reward x y z ≤
    coefficient false (reassigned x y z) z := by
  by_cases g : 0 < reward x y z
  · obtain ⟨b,p,e⟩ := reward_pos g
    obtain ⟨_,k,j⟩ := switch_paid b p
    let t := Adapt.arg (Plan.v (y+z)) x y z
    let s := Adapt.arg (Plan.v x) x y z
    have eq : reassigned x y z / z = t - ρ/z := by
      rw [reassigned,useLevel,ite_eq_left k];unfold t Adapt.arg;ring
    have eq' : (old x - y - z) / z = s - ρ/z := by
      rw [old_eq h];unfold s Adapt.arg;ring
    have r := div_pos rp n
    have v := lo_lipschitz (by linarith : t - ρ/z ≤ t)
    have w := mono (by linarith : s - ρ/z ≤ s)
    have f := div_le_div_of_nonneg_left rp.le ep b.1.le
    have j' : Gauge.delta x y z ≤ lo t - lo s := j
    have a : lo (s-ρ/z) + (Gauge.delta x y z - ρ/η) ≤ lo (t-ρ/z) := by
      linarith only [j',v,w,f]
    rw [coefficient,coefficient,e,eq,eq',←mul_div_assoc,←add_div,←mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a k_pos.le) n.le
  rw [le_antisymm (le_of_not_gt g) (reward_nn x y z),mul_zero,add_zero]
  exact rate_mono n (rise h _ _)

end
end R124.Paper.Narrow.High
end

-- R124Port.AdjustedHighPool
section
namespace R124.Paper.Narrow.High
open Finset Filter Curve Curve.Grid Gauge Sift Marked
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1000000 in
def pool (N d : ℕ) := band N d η 1
set_option maxHeartbeats 1000000 in
def full (N d : ℕ) (f : ℝ → ℝ → ℝ → ℝ) :=
  ∑ p ∈ pool N d, ∑ q ∈ pool N d, ∑ l ∈ pool N d,
    g p*g q*g l*f (loc N p) (loc N q) (loc N l)
set_option maxHeartbeats 1000000 in
def raw (x y z : ℝ) := if box x y z then Gauge.delta x y z / z else 0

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
end R124.Paper.Narrow.High
end

-- R124Port.AdjustedHighReward
section
namespace R124.Paper.Narrow.High
open Finset Filter Curve Curve.Grid Gauge Sift Marked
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
    have w := div_le_div_of_nonneg_right (le_max_right (0:ℝ) (Gauge.delta x y z - ρ/η)) t.le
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
def mainBand (T : Sample) := band T.N T.d η Adapt.mu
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
  have r : Adapt.mu ≤ 1 := by norm_num [Adapt.mu]
  simp only [mainBand,pool,before,mem_filter,Sample.P,mem_band n]
  constructor
  · rintro ⟨⟨a,c,o,_⟩,⟨⟨i,j,_,u⟩,_⟩,⟨⟨e,f,_,w⟩,_⟩⟩
    exact ⟨⟨a,c,o,hp.le.trans r⟩,⟨i,j,qq,u.trans r⟩,⟨e,f,b.1,w.trans r⟩⟩
  rintro ⟨⟨a,c,_⟩,⟨i,j,_⟩,⟨e,f,_⟩⟩
  exact ⟨⟨a,c,pp,hp.le⟩,⟨⟨i,j,s.trans_lt qq,(h''.trans hp).le⟩,(log_inc n i a).mp h''⟩,
    ⟨⟨e,f,s.trans_lt b.1,(h'.trans (h''.trans hp)).le⟩,(log_inc n e i).mp h'⟩⟩

end
end R124.Paper.Narrow.High
end

-- R124Port.AdjustedHighTriple
section
namespace R124.Paper.Narrow.High
open Finset Filter Curve Curve.Grid Gauge Sift Marked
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
end R124.Paper.Narrow.High
end

-- R124Port.AdjustedHighAssemble
section
namespace R124.Paper.Narrow.High
open Finset Filter Curve Curve.Grid Gauge Sift Marked
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1000000 in
theorem ημ : η ≤ Adapt.mu := by norm_num [η,Adapt.mu]
set_option maxHeartbeats 1000000 in
theorem μ1 : Adapt.mu ≤ 1 := by norm_num [Adapt.mu]

variable {T : Sample}
set_option maxHeartbeats 1000000 in
theorem strip (h : T.ξ ≤ η) :
    T.topCount Adapt.mu = T.topCount η - ∑ p ∈ mainBand T, T.C {p} p := by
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
    T.topCount Adapt.mu ≤ T.topCount η -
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
end R124.Paper.Narrow.High
end

-- R124Port.AdjustedHighCount
section
namespace R124.Paper.Narrow.High
open Finset Filter Curve Curve.Grid Gauge Sift Marked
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
      (∫ t in η..Adapt.mu, draw t) - bill N (band N d η Adapt.mu) High.ideal ≤ 1/10^6 := by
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
      coefficient true (1/2) η - bill N (band N d η Adapt.mu) High.ideal -
        κ * primeBonus N d + 1/10^6 ≤ 3.413 := by
  have r := root_upper ημ
  rw [min_self] at r
  have w := prime_stop_scaled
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
  have h₄ := per_sift s (by norm_num [Adapt.mu] : Adapt.mu ≤ 1/2)
  have z' := mul_le_mul_of_nonneg_left (g _ s.pd s.dn) K
  have j' := mul_le_mul_of_nonneg_left j (add_nonneg K zero_le_one)
  simp only [mainBand, Row.actual,η] at h₂ h₃ pay
  unfold η at c z'
  linarith only [h₂,h₃,h₄,pay,z',j',mul_le_mul_of_nonneg_left c K,d,
    e,mul_nonneg K e.le]

set_option maxHeartbeats 1000000 in
theorem off_diagonal (hg : PrimitiveGRH) (h : Paid) :
    Upper (fun n => cross n (cutoff n) weight mang - 3.414 * mainOff n) 0 :=
  Tree.cross_of_counts (to_original (paid_counts hg h)) survives (by norm_num) (by norm_num)

end
end R124.Paper.Narrow.High
end

-- R124Port.AdjustedDensityTrace
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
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
end R124.Paper.Narrow
end

-- R124Port.AdjustedDensityTilt
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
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
end R124.Paper.Narrow
end

-- R124Port.AdjustedDensityTerms
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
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
  fun k A => applyWeights (baseSet N a.ij ξ) (Sift.cost ((N:ℝ)^(Plan.scale*α))) u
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
end R124.Paper.Narrow
end

-- R124Port.AdjustedDensityCharge
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
open scoped Topology Classical
noncomputable section

open Marked PrimeTransfer Center Local

namespace Density
open Sift.Cube High

variable {N : ℕ} {α ξ : ℝ} (a : Row N)

set_option maxHeartbeats 1000000 in
def table (ξ : ℝ) := baseSet N a.ij ξ
set_option maxHeartbeats 1000000 in
def scale (N : ℕ) (α : ℝ) := Sift.cost ((N:ℝ)^(Plan.scale*α))
set_option maxHeartbeats 1000000 in
def u0 (α ξ : ℝ) := coeff (table a ξ) g (tap (scale N α))
set_option maxHeartbeats 1000000 in
def close (ξ : ℝ) :=
  |Sift.volume N a.ij 1 * Cube.density (table a ξ) g - constant/ξ*a.K| ≤
    (ξ^3/4)*(a.K+1)

set_option maxHeartbeats 1000000 in
theorem tiny (r : Ready α ξ) : Tiny (table a ξ) ((N:ℝ)^(Plan.scale*α)) (ξ/α) := by
  have np : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from a.big)
  have v := eligible_tiny (Real.one_lt_rpow np (mul_pos Plan.scale_pos r.reduced)) (div_pos r.positive r.reduced)
    r.cap a.d
  rw [←Real.rpow_mul (zero_le_one.trans np.le),mul_assoc,mul_div_cancel₀ _ r.reduced.ne'] at v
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
  filter_upwards [Row.density t (by positivity : 0 < ξ^3/4)] with N h
  exact fun a => h a

end Density

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedDensityResult
section
namespace R124.Paper.Narrow
open Finset Filter Curve Curve.Grid Gauge Sift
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

end Density

end
end R124.Paper.Narrow
end

-- R124Port.AdjustedCompanionBranch
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

variable {T : Sample} {α y : ℝ} {g₁ : Signal}

set_option maxHeartbeats 1000000 in
def chain (T : Sample) (f : Signal) (k : Bool) (A : Finset ℕ) (z : ℕ) (y R : ℝ) :=
  ∑ i ∈ range (Sample.depth T.ξ), branch T f i k A z y R

set_option maxHeartbeats 1000000 in
def costs (T : Sample) (α y : ℝ) (f : Signal) :=
  chain T f true ∅ (stop T.N η) η (1/2-6*α) +
    ∑ p ∈ band T.N T.d η y, chain T f false {p} p (loc T.N p) (old (loc T.N p))

set_option maxHeartbeats 1000000 in
theorem recurse (h : Density.Le T T.charge g₁) {k : Bool} {A : Finset ℕ}
    {z : ℕ} {x R : ℝ} (n : T.Node A z x) (c : k = true → x ≤ R) (l : R ≤ 1) :
    T.residual k A z x R ≤ T.fee A x + chain T g₁ k A z x R := by
  refine (Sample.recurse n c l _ (l.trans T.depth_ge)).trans (add_le_add le_rfl ?_)
  apply sum_le_sum
  intro i _
  rw [←branch_eq]
  exact branch_mono h i _ n.sub _ _ _

set_option maxHeartbeats 1000000 in
theorem head_bound (u : T.ξ ≤ η) (h : Density.Le T T.charge g₁)
    (t : T.e=T.ξ^3) (v : η ≤ 1/2-6*α) (p : 0 < α) :
    T.topCount η ≤ T.K * coefficient true (1/2-6*α) η + (T.K+1)*(4*T.ξ*η^2) +
      chain T g₁ true ∅ (stop T.N η) η (1/2-6*α) := by
  have z := recurse h (k:=true) (Sample.root u ημ) (R:=1/2-6*α) (fun _ => v) (by linarith)
  simp only [Sample.residual,sign,ite_true,one_mul,Sample.main,mult,prod_empty,mul_one,
    Sample.fee,Sample.plus,fee_small T t] at z
  rw [Sample.topCount]
  linarith only [z]

set_option maxHeartbeats 1000000 in
theorem branch_bound (h : Density.Le T T.charge g₁) {p : ℕ} (w : p ∈ T.P) :
    T.K*(g p*coefficient false (old (loc T.N p)) (loc T.N p)) - T.C {p} p ≤
      T.fee {p} (loc T.N p) + chain T g₁ false {p} p (loc T.N p) (old (loc T.N p)) := by
  have l : old (loc T.N p) ≤ 1 := by unfold old; linarith [size_p w,rp]
  have q := recurse h (k:=false) (node_p w) (by simp) l
  rw [Sample.residual,Sample.main,mult,prod_singleton,show sign false = -1 by rfl] at q
  linarith only [q]

set_option maxHeartbeats 1000000 in
theorem subs (b : y ≤ Adapt.mu) : band T.N T.d η y ⊆ mainBand T := by
  intro i e
  obtain ⟨w,l,u,v⟩ := (mem_band T.sample.big).mp e
  exact (mem_band T.sample.big).mpr ⟨w,l,u,v.trans b⟩

set_option maxHeartbeats 1000000 in
theorem strip (h : T.ξ ≤ η) (a : η ≤ y) (b : y ≤ Adapt.mu) :
    T.topCount y = T.topCount η - ∑ p ∈ band T.N T.d η y, T.C {p} p := by
  rw [Sample.topCount,Sample.topCount,T.desc ∅ _,T.desc ∅ _,T.root_band b,T.root_band ημ]
  have w := band_split T.sample.big T.d h a (fun p => T.C {p} p)
  simp only [insert_empty_eq]
  linarith only [w]

set_option maxHeartbeats 1000000 in
theorem loss_sum (T : Sample) (b : y ≤ Adapt.mu) :
    bill T.N (band T.N T.d η y) ideal -
        bill T.N (band T.N T.d η y) (fun x => coefficient false (old x) x) ≤ 1/10^8 := by
  rw [bill,bill,←sum_sub_distrib]
  refine (sum_le_sum (g:=fun p => g p*(2*ρ/η^2)) ?_).trans ?_
  · intro p hp
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left (ideal_loss ((mem_band T.sample.big).mp hp).2.2.1.le) (g_nn p)
  rw [←sum_mul]
  have t := sum100 T.sample.big T.d (b.trans μ1)
  exact (mul_le_mul_of_nonneg_right t (by norm_num [ρ,η])).trans (by norm_num [ρ,η])

set_option maxHeartbeats 1000000 in
theorem assembly (l : T.ξ ≤ η) (h : Density.Le T T.charge g₁)
    (t : T.e=T.ξ^3) (v : η ≤ 1/2-6*α) (p : 0 < α) (a : η ≤ y) (b : y ≤ Adapt.mu) :
    T.topCount y ≤ T.K * (coefficient true (1/2-6*α) η -
      bill T.N (band T.N T.d η y) High.ideal + 1/10^8) +
      (T.K+1)*(401*T.ξ) + costs T α y g₁ := by
  have f := sum_le_sum (s:=band T.N T.d η y)
    (fun i hi => branch_bound h (in_p l (subs b hi)))
  rw [sum_sub_distrib,←mul_sum,sum_add_distrib] at f
  have u := sum_le_sum_of_subset_of_nonneg (f:=fun p => T.fee {p} (loc T.N p))
    (subs (T:=T) b) (fun i _ _ => by
      rw [Sample.fee,fee_small _ t]
      have := T.sample.start
      exact mul_nonneg (T.plus_nn _) (by positivity))
  have g := mul_le_mul_of_nonneg_left (loss_sum T b) T.k
  have d := head_bound l h t v p
  rw [strip l a b,costs]
  unfold bill at g ⊢
  have v' : 4*T.ξ*η^2 ≤ T.ξ := by unfold η;linarith [T.sample.start]
  linarith only [f,g,d,u,fee_sum T t,mul_le_mul_of_nonneg_left v' (add_nonneg T.k zero_le_one)]

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedCompanionKnot
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1000000 in
theorem primary_cut :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N → ∀ y : ℝ, η ≤ y → y ≤ Adapt.mu →
      (∫ t in η..y, draw t) - bill N (band N d η y) High.ideal ≤ 1/10^6 := by
  have h : Continuous (Function.uncurry fun (_ : ℝ) t => High.ideal (max η t)) := by
    have v : Continuous (fun w : ℝ × ℝ => max η w.2) := by fun_prop
    have z (w : ℝ × ℝ) : max η w.2 ≠ 0 := (ep.trans_le (le_max_left _ _)).ne'
    have f : Continuous (fun w : ℝ × ℝ => ((1-max η w.2)/2)/(max η w.2)) :=
      ((continuous_const.sub v).div_const _).div v z
    exact (continuous_const.mul ((cost_cont false).comp f)).div v z
  filter_upwards [weighted_uniform (isCompact_singleton (x:=(0:ℝ))) (fun _ => High.ideal)
    h ep ημ μ1 (by norm_num : (0:ℝ)<1/10^6)] with N v
  intro d hd dn y l b
  have t := v _ hd dn 0 rfl _ _ le_rfl l b
  rw [abs_sub_comm] at t
  exact (abs_le.mp t).2

set_option maxHeartbeats 1000000 in
def fraction (u : Model.Input) (k : Model.Knot) := (k.q:ℝ)/u.M
set_option maxHeartbeats 1000000 in
def cap (u : Model.Input) (k : Model.Knot) := min (fraction u k) Adapt.mu
set_option maxHeartbeats 1000000 in
def upper (k : Model.Knot) : ℝ := (k.stop:ℝ)/10^13

variable {u : Model.Input} {k : Model.Knot} {α : ℝ}

set_option maxHeartbeats 1000000 in
theorem cap_ok (m : u ∈ Model.models) (h : k ∈ u.nodes) :
    η ≤ fraction u k ∧ η ≤ cap u k ∧ cap u k ≤ Adapt.mu := by
  obtain ⟨p,q,_⟩ := Grid.get u m k h
  have a : (3:ℝ)*u.M < 50*k.q := by exact_mod_cast q
  have t : η ≤ fraction u k := by
    rw [fraction,le_div_iff₀ (by positivity)]
    unfold η
    linarith
  exact ⟨t,le_min t ημ,min_le_right _ _⟩

set_option maxHeartbeats 1000000 in
def Level (α : ℝ) :=
  η ≤ 1/2-6*α ∧ coefficient true (1/2-6*α) η ≤ coefficient true (1/2) η + 1/10^5

set_option maxHeartbeats 1000000 in
theorem near {ω : ℝ} (w : 0 < ω) : ∃ α : ℝ, 0 < α ∧ α < ω ∧ Level α := by
  obtain ⟨α,p,v,k⟩ := choose_reduction (y:=η) (by norm_num : (0:ℝ)<1/10^5)
    (lt_min w (by norm_num : (0:ℝ)<1/100))
  obtain ⟨a,b⟩ := lt_min_iff.mp v
  exact ⟨α,p,a,by unfold η;linarith,k⟩

set_option maxHeartbeats 1000000 in
theorem rates (m : u ∈ Model.models) (h : k ∈ u.nodes) (v : Level α) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      coefficient true (1/2-6*α) η - bill N (band N d η (cap u k)) High.ideal +
        1/10^8 ≤ upper k := by
  obtain ⟨l,r,s⟩ := cap_ok m h
  have f := root_upper l
  have g := companion_stop ep (by norm_num [η]) u m k h
  filter_upwards [primary_cut] with N q
  intro d p b
  specialize q d p b (cap u k) r s
  unfold upper cap fraction at *
  linarith only [v.2,f,g,q]

set_option maxHeartbeats 1000000 in
theorem bound {T : Sample} {f : Signal} (m : u ∈ Model.models) (h : k ∈ u.nodes)
    (v : Level α) (p : 0 < α) (l : T.ξ ≤ η) (t : T.e=T.ξ^3)
    (z : Density.Le T T.charge f)
    (e : coefficient true (1/2-6*α) η - bill T.N (band T.N T.d η (cap u k)) High.ideal +
        1/10^8 ≤ upper k) :
    T.topCount (cap u k) ≤ T.K * upper k +
      (T.K+1)*(401*T.ξ) + costs T α (cap u k) f := by
  obtain ⟨_,r,s⟩ := cap_ok m h
  exact (assembly l z t v.1 p r s).trans (by gcongr; exact T.k)

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedCompanionTest
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube

set_option maxHeartbeats 1000000 in
structure Test (N : ℕ) where
  a : Row N
  rev : Bool
  f : ℕ → ℝ
  nn : ∀ x, 0 ≤ f x

namespace Test
variable {N : ℕ} (s : Test N) {α ξ e : ℝ}

set_option maxHeartbeats 1000000 in
def residue := if s.rev then (s.a.b + s.a.d) % W else s.a.b
set_option maxHeartbeats 1000000 in
def mate (x : ℕ) := if s.rev then x-s.a.d+(s.a.d-x) else x+s.a.d
set_option maxHeartbeats 1000000 in
def domain := (box N).filter (fun x => x % W = s.residue)
set_option maxHeartbeats 1000000 in
def mass := ∑ x ∈ s.domain, s.f x
set_option maxHeartbeats 1000000 in
def scalar := s.mass/Sift.volume N s.a.ij 1
set_option maxHeartbeats 1000000 in
def K := s.scalar*s.a.K
set_option maxHeartbeats 1000000 in
def marks (P : Point) (x : ℕ) := P.filter (fun p => p ∣ s.mate x)
set_option maxHeartbeats 1000000 in
def raw (m : ℕ) := ∑ x ∈ s.domain, if m ∣ s.mate x then s.f x else 0
set_option maxHeartbeats 1000000 in
def discrepancy (A Q : Point) :=
  s.raw (Euler.pack A * Euler.pack Q) - s.mass * mult A * mult Q
set_option maxHeartbeats 1000000 in
def signal (α ξ : ℝ) (u : Point → ℝ) : Signal :=
  fun k A => applyWeights (table s.a ξ) (scale N α) u (s.discrepancy A) (tail (ξ/α)) k

set_option maxHeartbeats 1000000 in
theorem mass_nn : 0 ≤ s.mass := sum_nonneg (fun _ _ => s.nn _)
set_option maxHeartbeats 1000000 in
theorem scalar_nn : 0 ≤ s.scalar := div_nonneg s.mass_nn (vol_nn _ _ _)
set_option maxHeartbeats 1000000 in
theorem k_nn : 0 ≤ s.K := mul_nonneg s.scalar_nn s.a.kn
set_option maxHeartbeats 1000000 in
theorem ref_pos (h : 4 ≤ N) : 0 < Sift.volume N s.a.ij 1 := by
  have z : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have a := long s.a.big s.a.key
  have p : 0 < (∑ x ∈ Ioc 1 (endpoint N s.a.ij), Dispersion.invLog x) := by
    apply sum_pos (fun i hi => ?_) ⟨2,mem_Ioc.mpr ⟨by decide,by omega⟩⟩
    exact inv_pos.mpr (Real.log_pos (by exact_mod_cast (mem_Ioc.mp hi).1))
  have b := Nat.totient_pos.mpr W_pos
  have l := Real.log_pos z
  rw [volume,ref,Nat.totient_one,Nat.cast_one,div_one,Sift.unit]
  positivity

set_option maxHeartbeats 1000000 in
theorem mass_eq (h : 4 ≤ N) : s.mass = Sift.volume N s.a.ij 1*s.scalar := by
  rw [scalar,mul_div_cancel₀ _ (s.ref_pos h).ne']

set_option maxHeartbeats 1000000 in
def actual (h : Mesh N s.a.d ξ e) : Sample where
  N := N
  d := s.a.d
  ξ := ξ
  e := e
  K := s.K
  I := ℕ
  rows := s.domain
  w := fun x => if s.marks (table s.a ξ) x = ∅ then s.f x else 0
  hit := s.marks (band N s.a.d ξ Adapt.mu)
  sample := h
  k := s.k_nn
  weights := by intro i _;split;exact s.nn _;exact le_rfl
  labels := by intro i _;exact filter_subset _ _

set_option maxHeartbeats 1000000 in
def law (ξ : ℝ) (A : Point) :=
  Cube.rows s.domain (fun x => if Euler.pack A ∣ s.mate x then s.f x else 0) (s.marks (table s.a ξ))

set_option maxHeartbeats 1000000 in
theorem order (ξ : ℝ) (A : Point) : Cube.Ordered (table s.a ξ) (s.law ξ A) :=
  Cube.rows_order (fun i _ => by split;exact s.nn i;exact le_rfl) (fun _ _ => filter_subset _ _)

set_option maxHeartbeats 1000000 in
theorem mark_iff {P A : Point} (c : Euler.sound A) (p : A ⊆ P) (x : ℕ) :
    A ⊆ s.marks P x ↔ Euler.pack A ∣ s.mate x := by
  change A ⊆ PrimeTransfer.marks P (0,s.mate x) ↔ _
  exact marks_iff c p _

set_option maxHeartbeats 1000000 in
theorem bare (m : Mesh N s.a.d ξ e) {A : Point} (p : A ⊆ (s.actual m).P) :
    s.law ξ A Cube.clear = (s.actual m).bare A := by
  change (∑ i ∈ s.domain, (if Euler.pack A ∣ s.mate i then s.f i else 0) *
    Cube.clear (s.marks (table s.a ξ) i)) =
    ∑ i ∈ s.domain, if A ⊆ s.marks (s.actual m).P i then
      (if s.marks (table s.a ξ) i = ∅ then s.f i else 0) else 0
  apply sum_congr rfl
  intro i _
  simp only [s.mark_iff ((s.actual m).sound.sub p) p, Cube.clear]
  split_ifs <;> simp

set_option maxHeartbeats 1000000 in
theorem hit_eq (r : Ready α ξ) {A Q : Point} (m : Mesh N s.a.d ξ (ξ^3))
    (p : A ⊆ (s.actual m).P) (q : Q ⊆ table s.a ξ) :
    (s.law ξ A - (s.mass*mult A) • Cube.ideal (table s.a ξ) g) (Cube.hit Q) =
      s.discrepancy A Q := by
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  have e : Cube.ideal (table s.a ξ) g (Cube.hit Q) = mult Q := mean_hit g q
  rw [e,discrepancy]
  apply congrArg (· - s.mass*mult A*mult Q)
  change (∑ i ∈ s.domain, (if Euler.pack A ∣ s.mate i then s.f i else 0) *
    Cube.hit Q (s.marks (table s.a ξ) i)) = _
  unfold raw
  have c := cop_sub (s.a.proper_mark m p).2 q
  apply sum_congr rfl
  intro i _
  have aux : Euler.pack A * Euler.pack Q ∣ s.mate i ↔ Euler.pack A ∣ s.mate i ∧ Euler.pack Q ∣ s.mate i :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => c.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [Cube.hit,s.mark_iff ((tiny s.a r).primes.sub q) q,aux]
  split_ifs <;> simp_all

end Test

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedCompanionCharge
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube
namespace Test
variable {N : ℕ} {α ξ : ℝ} (s : Test N)

set_option maxHeartbeats 1000000 in
def close (ξ : ℝ) :=
  |s.mass * Cube.density (table s.a ξ) g - constant/ξ*s.K| ≤ (ξ^3/4)*(s.K+1)

set_option maxHeartbeats 1000000 in
theorem scaled (r : Ready α ξ) (t : s.close ξ) (m : Mesh N s.a.d ξ (ξ^3)) :
    Density.Le (s.actual m) (s.actual m).charge (s.signal α ξ (u0 s.a α ξ)) := by
  intro k A sub
  let T := s.actual m
  let P := table s.a ξ
  let X := s.mass*mult A
  have den := mult_pos (T.sound.sub sub)
  have iv : |X * Cube.density P g - T.main A*(constant/ξ)| ≤ (ξ^3/4)*T.plus A := by
    have w := mul_le_mul_of_nonneg_right t den.le
    rw [←abs_of_pos den,←abs_mul,abs_of_pos den] at w
    change |(s.mass*mult A)*Cube.density P g -
      s.K*mult A*(constant/ξ)| ≤ (ξ^3/4)*((s.K+1)*mult A)
    rw [show s.mass*mult A*Cube.density P g -
      s.K*mult A*(constant/ξ) = (s.mass*Cube.density P g -
      constant/ξ*s.K)*mult A by ring,←mul_assoc (ξ^3/4)]
    exact w
  have p : 0 ≤ constant/ξ := div_nonneg constant_pos.le r.positive.le
  have tx := tiny s.a r
  have l := tilt_le tx.thin (s.order ξ A) (mul_nonneg s.mass_nn den.le) r.tiny k
  rw [s.bare m sub] at l
  have w := tilt_eq tx.thin (fun Q q => s.hit_eq r m sub q) k
  have h₀ : T.main A*(constant/ξ) ≤ (constant/ξ)*T.plus A := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (T.main_le A) p
  rw [Sample.charge,Sample.diff]
  exact le_trans (Density.transfer k p (T.plus_nn A) (Real.exp_pos _).le r.tiny
    r.spare l iv h₀) w.le

set_option maxHeartbeats 1000000 in
theorem close_families (r : Ready α ξ) {M : ℝ} (p : 1 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ s : Test N, s.scalar ≤ M → s.close ξ := by
  have t := r.positive
  have m : 0 < M := by linarith
  filter_upwards [Row.density t (by positivity : 0 < ξ^3/4/M),
    eventually_ge_atTop 4] with N h n
  intro s b
  have v : |Sift.volume N s.a.ij 1 * Cube.density (table s.a ξ) g -
    constant/ξ*s.a.K| ≤ ξ^3/4/M*(s.a.K+1) := h s.a
  have q := mul_le_mul_of_nonneg_right v s.scalar_nn
  rw [←abs_of_nonneg s.scalar_nn,←abs_mul,abs_of_nonneg s.scalar_nn] at q
  rw [close,s.mass_eq n,K,show Sift.volume N s.a.ij 1*s.scalar*Cube.density (table s.a ξ) g -
    constant/ξ*(s.scalar*s.a.K) = (Sift.volume N s.a.ij 1*Cube.density (table s.a ξ) g -
    constant/ξ*s.a.K)*s.scalar by ring]
  refine q.trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ m]
  have w := mul_le_mul_of_nonneg_left p (mul_nonneg s.scalar_nn s.a.kn)
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
end Test

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedCompanionRows
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model
variable {N : ℕ} {u : Model.Input} {k : Knot} {ξ : ℝ}

set_option maxHeartbeats 1000000 in
theorem valid (h : u ∈ models) : Model.valid u = true :=
  List.all_eq_true.mp coefficients_ok.2 _ h

set_option maxHeartbeats 1000000 in
def beta (u : Model.Input) (N x : ℕ) :=
  model u N x ^ 2 / mixture u N x / (2*N)
set_option maxHeartbeats 1000000 in
def onRow (h : u ∈ models) (a : Row N) (rev : Bool) : Test N :=
  ⟨a,rev,beta u N,fun x => div_nonneg
    (div_nonneg (sq_nonneg _) (support_model (valid h) N x).1) (by positivity)⟩

set_option maxHeartbeats 1000000 in
theorem excludes (h : u ∈ models) (n : 1 < N) {p j : ℕ} (a : p.Prime)
    (f : rough N u.M k.q j) (c : loc N p ≤ fraction u k) : ¬p ∣ j := by
  have b : 0 < j := by rcases f with rfl|l; exact Nat.one_pos; exact l.1
  intro v
  have r := (Wedge.powered (Wedge.row_member h).1).mp ((Wedge.all_factors b).mp f p a v)
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast n.le
  have q : 0 ≤ fraction u k := by unfold fraction;positivity
  exact not_lt_of_ge (((loc_le n a _).mp c).trans
    (Real.rpow_le_rpow_of_exponent_le np (mul_le_of_le_one_left q Plan.scale_le_one))) r

namespace Test
variable (s : Test N)

set_option maxHeartbeats 1000000 in
def sift (u : Model.Input) (k : Knot) :=
  ∑ x ∈ s.domain, if rough N u.M k.q (s.mate x) then s.f x else 0

set_option maxHeartbeats 1000000 in
theorem sift_le (h : u ∈ models) (hk : k ∈ u.nodes) (l : ξ ≤ η)
    (m : Mesh N s.a.d ξ (ξ^3)) :
    s.sift u k ≤ (s.actual m).topCount (cap u k) := by
  change (∑ x ∈ s.domain, if rough N u.M k.q (s.mate x) then s.f x else 0) ≤
    ∑ x ∈ s.domain, if (∅ : Finset ℕ) ⊆ (s.actual m).hit x then
      (s.actual m).w x * alive ((s.actual m).hit x) (stop N (cap u k)) else 0
  apply sum_le_sum
  intro x hx
  rw [ite_eq_left (empty_subset _)]
  split
  · next f =>
    have r : s.marks (table s.a ξ) x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨w,d⟩ := mem_filter.mp hp
      obtain ⟨v,_,t⟩ := (eligible_iff m.big p s.a.d ξ).mp w
      exact excludes h m.big v f (t.trans (l.trans (cap_ok h hk).1)) d
    have b : ∀ p ∈ (s.actual m).hit x, stop N (cap u k) ≤ p := by
      intro p hp
      obtain ⟨w,d⟩ := mem_filter.mp hp
      obtain ⟨v,_⟩ := (mem_band m.big).mp w
      exact le_of_not_gt (fun z => excludes h m.big v f
        (((less_stop m.big v _).mp z).trans (min_le_left _ _)) d)
    rw [alive,ite_eq_left b,mul_one]
    change s.f x ≤ if _ then s.f x else 0
    rw [ite_eq_left r]
  exact mul_nonneg ((s.actual m).weights x hx) (by unfold alive;split <;> simp)

end Test
open Sift.Cube

set_option maxHeartbeats 1000000 in
def Fixed (h : u ∈ models) (k : Knot) (α ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ rev : Bool, ∀ m : Mesh N a.d ξ (ξ^3),
    ∀ w : Point → ℝ, (∀ B ∈ support (table a ξ) (scale N α), |w B| ≤ 1) →
      |costs ((onRow h a rev).actual m) α (cap u k) ((onRow h a rev).signal α ξ w)| ≤ ε

set_option maxHeartbeats 1000000 in
def Distribution (h : u ∈ models) : Prop := ∀ k ∈ u.nodes,
  ∃ ω : ℝ, 0 < ω ∧ ∀ α : ℝ, 0 < α → α < ω →
    ∀ τ : ℝ, 0 < τ → ∃ ξ : ℝ, Ready α ξ ∧ ξ ≤ τ ∧ ξ ≤ η ∧ Fixed h k α ξ

set_option maxHeartbeats 1000000 in
theorem rough_bound (h : u ∈ models) (hk : k ∈ u.nodes) (f : Distribution h)
    {M ε : ℝ} (p : 1 ≤ M) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ rev : Bool,
      let s := onRow h a rev
      s.scalar ≤ M → s.sift u k ≤ s.K*upper k + (s.K+1)*ε := by
  obtain ⟨ω,w,z⟩ := f k hk
  obtain ⟨α,i,b,d⟩ := near w
  obtain ⟨ξ,r,x,l,v⟩ := z α i b _ (show 0 < ε/802 by positivity)
  have t := r.positive
  filter_upwards [rates h hk d,Test.close_families r p,v (ε/2) (half_pos e),
    mesh_limit t (l.trans (ημ.trans μ1)) (by positivity : 0 < ξ^3)] with N q u₀ g y
  intro a rev s c
  have m := y a.d a.pd a.dn
  have D := s.scaled r (u₀ s c) m
  have B := bound h hk d i (T:=s.actual m) l rfl D (q _ a.pd a.dn)
  have A := (abs_le.mp (g a rev m _ (abs_coeff (tiny a r).thin))).2
  refine ((s.sift_le h hk l m).trans B).trans ?_
  change s.K * upper k + (s.K+1)*(401*ξ) +
    costs (s.actual m) α (cap u k) (s.signal α ξ (u0 a α ξ)) ≤ _
  have U : costs (s.actual m) α (cap u k) (s.signal α ξ (u0 a α ξ)) ≤ ε/2 := A
  linarith only [U,mul_le_mul_of_nonneg_left x (add_nonneg s.k_nn zero_le_one),
    mul_nonneg s.k_nn e.le]

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedCompanionLow
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube Model Moment
variable {α ξ : ℝ} {u : Model.Input}

set_option maxHeartbeats 1000000 in
def NodeError (N : ℕ) (a : Row N) (ξ α : ℝ) (v : Point → Point → ℝ) :=
  ∀ m : Mesh N a.d ξ (ξ^3), ∀ A ⊆ (a.actual m).P,
    (Euler.pack A:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α) → ∀ Q ⊆ table a ξ,
      (Euler.pack Q:ℝ) ≤ ((N:ℝ)^α)^3 → |v A Q| ≤ 2*(N:ℝ)^(-5*α)*mult A

set_option maxHeartbeats 1000000 in
def prev {N : ℕ} (a : Row N) : Tree.Row N :=
  ⟨a.ij,a.b,a.big,a.key,a.side,a.wheel,a.x,a.y⟩

set_option maxHeartbeats 1000000 in
theorem companion_low (hg : PrimitiveGRH) (h : u ∈ models)
    (r : Ready α ξ) (small : α < 1/1000) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ rev : Bool,
      NodeError N a ξ α (onRow h a rev).discrepancy := by
  have ap := r.reduced
  filter_upwards [Tree.Companion.bare_gap hg h ap, Roots.space (by positivity : 0 < 3*α)] with N x y
  intro a rev m A sub p Q d l
  obtain ⟨u₀,v⟩ := a.proper_mark m sub
  have u₁ : proper a.ij (Euler.pack Q) :=
    ((eligible_proper _ a.ij).sub d)
  have z := y _ (Tree.Companion.product_level m.big.le p l)
  have c := (a.actual m).sound.sub sub
  have t := (tiny a r).primes.sub d
  have b := x (prev a) rev _ (Nat.mul_pos c.pos t.pos) z (u₀.mul u₁)
  have co := cop_sub v d
  have g := Tree.Companion.relative m.big.le small c.pos t.pos co p b
  rw [Test.discrepancy,mult,mult,prod_g c,prod_g t]
  rw [Nat.totient_mul co,Nat.cast_mul] at g
  simpa only [div_eq_mul_inv,one_mul,mul_inv_rev,←mul_assoc,
    mul_right_comm _ ((↑(Euler.pack Q).totient:ℝ)⁻¹) ((↑(Euler.pack A).totient:ℝ)⁻¹)] using! g

set_option maxHeartbeats 1000000 in
theorem prime_low (hg : PrimitiveGRH) (r : Ready α ξ) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, NodeError N a ξ α (Density.discrepancy a) := by
  filter_upwards [Sift.point hg r.reduced] with N x
  intro a m A sub p Q d l
  have u₀ := (a.proper_mark m sub).1
  have u₁ : proper a.ij (Euler.pack Q) := (eligible_proper _ a.ij).sub d
  have c := (a.actual m).sound.sub sub
  have t := (tiny a r).primes.sub d
  have v := u₀.mul u₁
  have b := x a.ij a.key a.side a.b (unit_mem.mpr ⟨mem_range.mp a.wheel,a.x⟩)
    _ (mem_Icc.mpr ⟨Nat.mul_pos c.pos t.pos,mark_level m.big.le r.reduced p l⟩) v.1 v.2
  have z := Nat.totient_pos.mpr c.pos
  rw [mult,prod_g c,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)).trans
    ((Tree.Companion.payment_factor m.big.le p).trans ?_)
  linarith only [show 0 ≤ (N:ℝ)^(-5*α) by positivity]

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedCompanionTrim
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube Model
variable {N : ℕ} {α ξ D c E : ℝ} {v u : Point → ℝ} {P : Point}

set_option maxHeartbeats 1000000 in
theorem weighted_size (t : Tiny P D c) (q : tail c ≤ 1/4)
    (h : ∀ B ∈ support P (Sift.cost D), |u B| ≤ 1)
    (e : 0 ≤ E) (f : ∀ Q ⊆ P, (Euler.pack Q:ℝ) ≤ D^3 → |v Q| ≤ E) (k : Bool) :
    |applyWeights P (Sift.cost D) u v (tail c) k| ≤ 2*D^3*E := by
  have p := zero_lt_one.trans t.level
  have w (Q : Point) (b : Q ⊆ P) (l : #Q ≤ 1) :
      |Density.evaluate P (Sift.cost D) u v Q| ≤ D*(D*E) := by
    have y {A : Point} (a : A ∈ support P (Sift.cost D)) := h A a
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (D*E) (fun A a => ?_)).trans (by
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right t.card.2 (by positivity))
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ E (fun B d => ?_)).trans (by
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right t.card.2 e)
    obtain ⟨m,n⟩ := t.triple b l a d
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (y d)).trans (y a))).trans (f _ m n)
  have z := w ∅ (empty_subset _) (by simp)
  have a := mul_le_mul_of_nonneg_right t.level.le (by positivity : 0 ≤ D*(D*E))
  cases k
  · change |(∑ i ∈ P, Density.evaluate _ _ u v {i}) - Density.evaluate _ _ u v ∅| ≤ _
    have y := sum_le_card_nsmul P (fun i => |Density.evaluate P (Sift.cost D) u v {i}|)
      (D*(D*E)) (fun i hi => w {i} (singleton_subset_iff.mpr hi) (by simp))
    rw [nsmul_eq_mul] at y
    refine (abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans y) z |>.trans ?_)
    linarith only [a,mul_le_mul_of_nonneg_right t.card.1 (by positivity : 0 ≤ D*(D*E))]
  change |Density.evaluate P (Sift.cost D) u v ∅ / (1-2*tail c)| ≤ _
  have r : 0 < 1-2*tail c := by linarith
  rw [abs_div,abs_of_pos r,div_le_iff₀ r]
  linarith only [z,a,mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ D^3*E)]

set_option maxHeartbeats 1000000 in
def trim (N : ℕ) (α : ℝ) (f : Signal) : Signal :=
  fun k A => if (Euler.pack A:ℝ) ≤ (N:ℝ)^(Plan.scale*((1:ℝ)/2-6*α)) then 0 else f k A

set_option maxHeartbeats 1000000 in
def CloseTo (T : Sample) (f g : Signal) (ε : ℝ) :=
  ∀ k A, A ⊆ T.P → |f k A - g k A| ≤ ε * mult A

set_option maxHeartbeats 1000000 in
theorem trim_size {a : Row N} {V : Point → Point → ℝ}
    (r : Ready α ξ) (s : α < 1/1000) (t : NodeError N a ξ α V)
    (h : ∀ B ∈ support (table a ξ) (scale N α), |u B| ≤ 1)
    (m : Mesh N a.d ξ (ξ^3)) :
    let f : Signal := fun k A =>
      applyWeights (table a ξ) (scale N α) u (V A) (tail (ξ/α)) k
    CloseTo (a.actual m) f (trim N α f) (4*(N:ℝ)^(-(2*α))) := by
  intro f k A b
  have g := mult_pos ((a.actual m).sound.sub b)
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_trans Nat.one_pos m.big)
  rw [trim]
  split
  · next w =>
    rw [sub_zero]
    have b₀ : 1 ≤ (N:ℝ) := by exact_mod_cast m.big.le
    have A₀ := w.trans (Real.rpow_le_rpow_of_exponent_le b₀
      (mul_le_of_le_one_left (by linarith : 0 ≤ (1:ℝ)/2-6*α) Plan.scale_le_one))
    have b₁ := Real.rpow_le_rpow_of_exponent_le b₀
      (mul_le_of_le_one_left r.reduced.le Plan.scale_le_one)
    have A₁ := fun Q d l => t m A b A₀ Q d (le_trans l (pow_le_pow_left₀ (by positivity) b₁ 3))
    refine (weighted_size (tiny a r) r.tiny h (by positivity :
      0 ≤ 2*(N:ℝ)^(-5*α)*mult A) A₁ k).trans ?_
    refine le_trans (b:=2*((N:ℝ)^α)^3 * (2*(N:ℝ)^(-5*α)*mult A)) (by gcongr) ?_
    rw [←Real.rpow_mul_natCast pn.le]
    push_cast
    rw [show -(2*α) = α*3+(-5)*α by ring,Real.rpow_add pn]
    exact le_of_eq (by ring)
  rw [sub_self,abs_zero]
  positivity

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedCompanionMass
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube
variable {T : Sample} {f u : Signal} {ε ξ y R : ℝ} {A : Point} {z : ℕ}

set_option maxHeartbeats 1000000 in
def breadth (ξ : ℝ) := 1/ξ^2

set_option maxHeartbeats 1000000 in
theorem breadth_nn (ξ : ℝ) : 0 ≤ breadth ξ := by unfold breadth;positivity

set_option maxHeartbeats 1000000 in
theorem breadth_le (x : T.ξ ≤ η) {B : Point} (b : B ⊆ T.P) :
    ∑ p ∈ B, g p ≤ breadth T.ξ := by
  have a := T.sample.start
  have z : 0 ∉ T.P := fun y => Nat.not_prime_zero (T.sound _ y)
  have q := T.sample.square Adapt.mu (x.trans ημ) μ1 0
  change (∑ p ∈ T.P.erase 0, _) ≤ _ at q
  rw [erase_eq_of_notMem z] at q
  rw [breadth,le_div_iff₀ (by positivity),sum_mul]
  have e (p : ℕ) (v : p ∈ T.P) := (T.eligible.mp v).2.2.1
  refine (sum_le_sum_of_subset_of_nonneg b (fun i _ _ => mul_nonneg (g_nn _) (sq_nonneg _))).trans ?_
  refine (sum_le_sum (fun p v => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le (e p v).le 2)
    (g_nn p))).trans (q.trans ?_)
  nlinarith [sq_nonneg T.ξ, show Adapt.mu^2 ≤ 1 by norm_num [Adapt.mu]]

set_option maxHeartbeats 1000000 in
theorem series_error {ι : Type} (I : Finset ι) {F G H : ι → ℝ}
    (b : ∀ i ∈ I, |F i - G i| ≤ H i) :
    |(∑ i ∈ I, F i) - ∑ i ∈ I, G i| ≤ ∑ i ∈ I, H i := by
  rw [←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum b)

set_option maxHeartbeats 1000000 in
theorem add_error {a b c d U V : ℝ} (h : |a-c| ≤ U) (i : |b-d| ≤ V) :
    |a+b-(c+d)| ≤ U+V := by
  rw [show a+b-(c+d)=a-c+(b-d) by ring]
  exact (abs_add_le _ _).trans (add_le_add h i)

set_option maxHeartbeats 1000000 in
theorem pay_prime {F G : ℕ → ℝ} {B : Point} {t : ℝ}
    (x : T.ξ ≤ η) (b : B ⊆ T.P) (e : 0 ≤ t)
    (h : ∀ p ∈ B, |F p-G p| ≤ t*g p) :
    |(∑ p ∈ B, F p) - ∑ p ∈ B, G p| ≤ t*breadth T.ξ := by
  apply (series_error B h).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (breadth_le x b) e

set_option maxHeartbeats 1000000 in
theorem pay_insert {F G : ℕ → ℝ} {t : ℝ}
    (x : T.ξ ≤ η) (n : T.Node A z y) (e : 0 ≤ t)
    (h : ∀ p ∈ before T.P z, |F p-G p| ≤ t*mult (insert p A)) :
    |(∑ p ∈ before T.P z, F p) - ∑ p ∈ before T.P z, G p| ≤
      t*breadth T.ξ*mult A := by
  rw [mul_right_comm t]
  refine pay_prime x (filter_subset _ _) (mul_nonneg e (mult_pos (T.sound.sub n.sub)).le)
    (fun p hp => ?_)
  rw [mul_assoc,←Sample.mult_new (n.fresh hp)]
  exact h _ hp

set_option maxHeartbeats 1000000 in
theorem branch_error (x : T.ξ ≤ η) (e : 0 ≤ ε) (c : CloseTo T f u ε)
    (i : ℕ) (k : Bool) (n : T.Node A z y) (R : ℝ) :
    |branch T f i k A z y R - branch T u i k A z y R| ≤
      ε*(breadth T.ξ)^i*mult A := by
  have w := breadth_nn T.ξ
  induction i generalizing k A z y R with
  | zero =>
    rw [branch,branch,pow_zero,mul_one]
    split
    · exact c _ _ n.sub
    simp only [sub_self,abs_zero]
    exact mul_nonneg e (mult_pos (T.sound.sub n.sub)).le
  | succ i ih =>
    rw [branch,branch]
    split
    · rw [pow_succ,←mul_assoc]
      exact pay_insert x n (by positivity) (fun _ hp => ih _ (n.next hp) _)
    simp only [sub_self,abs_zero]
    exact mul_nonneg (by positivity) (mult_pos (T.sound.sub n.sub)).le

set_option maxHeartbeats 1000000 in
def series (ξ : ℝ) := ∑ i ∈ range (Sample.depth ξ), (breadth ξ)^i
set_option maxHeartbeats 1000000 in
theorem series_nn (ξ : ℝ) : 0 ≤ series ξ := sum_nonneg fun _ _ => pow_nonneg (breadth_nn ξ) _

set_option maxHeartbeats 1000000 in
theorem chain_error (x : T.ξ ≤ η) (e : 0 ≤ ε) (c : CloseTo T f u ε)
    (k : Bool) (n : T.Node A z y) (R : ℝ) :
    |chain T f k A z y R - chain T u k A z y R| ≤ ε*series T.ξ*mult A := by
  refine (series_error (range (Sample.depth T.ξ)) (fun i _ => branch_error x e c i k n R)).trans_eq ?_
  rw [←sum_mul,←mul_sum]
  rfl

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedCompanionStability
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube
variable {T : Sample} {f u : Signal} {ε α ξ y : ℝ} {A : Point} {z : ℕ}

set_option maxHeartbeats 1000000 in
def chargeC (ξ : ℝ) := series ξ*(1+breadth ξ)
set_option maxHeartbeats 1000000 in
def chargeP (ξ : ℝ) := (1+(1+series ξ*breadth ξ)*breadth ξ)*breadth ξ

set_option maxHeartbeats 1000000 in
theorem costs_error (x : T.ξ ≤ η) (e : 0 ≤ ε) (c : CloseTo T f u ε)
    (v : y ≤ Adapt.mu) (α : ℝ) :
    |costs T α y f - costs T α y u| ≤ ε*chargeC T.ξ := by
  have a := chain_error x e c true (Sample.root x ημ) (1/2-6*α)
  simp only [mult,prod_empty,mul_one] at a
  have b : band T.N T.d η y ⊆ T.P := fun _ h => in_p x (subs v h)
  have h := pay_prime (F:=fun p => chain T f false {p} p (loc T.N p) (old (loc T.N p)))
    (G:=fun p => chain T u false {p} p (loc T.N p) (old (loc T.N p)))
    x b (mul_nonneg e (series_nn T.ξ)) (fun p hp => by
      simpa only [mult,prod_singleton] using chain_error x e c false (node_p (b hp)) (old (loc T.N p)))
  exact (add_error a h).trans_eq (by rw [chargeC];ring)

set_option maxHeartbeats 1000000 in
theorem trace_error (x : T.ξ ≤ η) (e : 0 ≤ ε) (c : CloseTo T f u ε) :
    |trace T f - trace T u| ≤ ε*chargeP T.ξ := by
  have b : mainBand T ⊆ T.P := fun _ h => in_p x h
  have w := breadth_nn T.ξ
  have g := series_nn T.ξ
  let m := ε*series T.ξ
  have d : 0 ≤ m := mul_nonneg e g
  let r := ε + m*breadth T.ξ
  have j : 0 ≤ r := add_nonneg e (mul_nonneg d w)
  rw [chargeP,←mul_assoc,trace,trace]
  refine pay_prime x b (by positivity) (fun p hp => ?_)
  have n := node_p (b hp)
  have v := c false _ n.sub
  rw [mult,prod_singleton] at v
  refine (add_error v (V:=(r*breadth T.ξ)*mult {p}) ?_).trans_eq ?_
  · refine pay_insert x n j (fun q hq => ?_)
    have l := n.next hq
    have a := c true _ l.sub
    refine (add_error a (V:=(m*breadth T.ξ)*mult (insert q {p})) ?_).trans_eq
      (by unfold r;ring)
    exact pay_insert x l d (fun i hl => chain_error x e c false (l.next hl)
      (reassigned (loc T.N p) (loc T.N q) (loc T.N i)))
  rw [mult,prod_singleton]
  unfold r m
  ring

set_option maxHeartbeats 1000000 in
theorem shrinking (a : 0 < α) {τ : ℝ} (t : 0 < τ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, 4*(N:ℝ)^(-(2*α))*C ≤ τ/2 := by
  have p := (tendsto_rpow_neg_atTop (by positivity : 0 < 2*α)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have w := (p.const_mul 4).mul_const C
  rw [mul_zero,zero_mul] at w
  exact w.eventually (ge_mem_nhds (half_pos t))

set_option maxHeartbeats 1000000 in
theorem squeeze {a b c t : ℝ} (h : |a-b| ≤ c) (x : c ≤ t/2) (y : |b| ≤ t/2) :
    |a| ≤ t := by
  have f := abs_add_le (a-b) b
  rw [sub_add_cancel] at f
  linarith

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedCompanionHigh
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube Model
variable {α ξ : ℝ} {u : Model.Input} {k : Knot}

set_option maxHeartbeats 1000000 in
def highPrime (α ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ h : Mesh N a.d ξ (ξ^3),
    ∀ u : Point → ℝ, (∀ B ∈ support (table a ξ) (scale N α), |u B| ≤ 1) →
      |trace (a.actual h) (trim N α (Density.signal a α ξ u))| ≤ ε

set_option maxHeartbeats 1000000 in
def highSquare (h : u ∈ models) (k : Knot) (α ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ rev : Bool, ∀ m : Mesh N a.d ξ (ξ^3),
    ∀ w : Point → ℝ, (∀ B ∈ support (table a ξ) (scale N α), |w B| ≤ 1) →
      |costs ((onRow h a rev).actual m) α (cap u k)
        (trim N α ((onRow h a rev).signal α ξ w))| ≤ ε

set_option maxHeartbeats 1000000 in
theorem prime_full (hg : PrimitiveGRH) (r : Ready α ξ) (l : ξ ≤ η) (s : α < 1/1000) (e : highPrime α ξ) :
    Density.Fixed α ξ := by
  intro ε ep
  filter_upwards [prime_low hg r,e _ (half_pos ep),shrinking r.reduced ep (chargeP ξ)] with N t v z
  intro a m u h
  have c := trim_size r s (t a) h m
  exact squeeze (trace_error (T:=a.actual m) l (by positivity : 0 ≤ 4*(N:ℝ)^(-(2*α))) c) z
    (v a m u h)

set_option maxHeartbeats 1000000 in
theorem square_full (hg : PrimitiveGRH) (h : u ∈ models) (w : k ∈ u.nodes)
    (r : Ready α ξ) (l : ξ ≤ η) (s : α < 1/1000) (e : highSquare h k α ξ) :
    Fixed h k α ξ := by
  intro ε ep
  filter_upwards [companion_low hg h r s,e _ (half_pos ep),shrinking r.reduced ep (chargeC ξ)]
    with N t v z
  intro a rev m u₀ b
  let S := onRow h a rev
  have c : CloseTo (S.actual m) (S.signal α ξ u₀)
      (trim N α (S.signal α ξ u₀)) (4*(N:ℝ)^(-(2*α))) := trim_size r s (t a rev) b m
  exact squeeze (costs_error l (by positivity : 0 ≤ 4*(N:ℝ)^(-(2*α))) c (cap_ok h w).2.2 α)
    z (v a rev m u₀ b)

set_option maxHeartbeats 1000000 in
def Available (g : ℝ → ℝ → Prop) : Prop :=
  ∃ ω : ℝ, 0 < ω ∧ ∀ α : ℝ, 0 < α → α < ω → ∀ τ : ℝ, 0 < τ →
    ∃ ξ : ℝ, Ready α ξ ∧ ξ ≤ τ ∧ ξ ≤ η ∧ g α ξ

set_option maxHeartbeats 1000000 in
theorem shrink {B C : ℝ → ℝ → Prop} (b : Available B)
    (f : ∀ α ξ, Ready α ξ → ξ ≤ η → α < 1/1000 → B α ξ → C α ξ) : Available C := by
  obtain ⟨ω,p,h⟩ := b
  refine ⟨min ω (1/1000),lt_min p (by norm_num),?_⟩
  intro α v u τ y
  obtain ⟨g,i⟩ := lt_min_iff.mp u
  obtain ⟨ξ,r,w,l,t⟩ := h _ v g τ y
  exact ⟨ξ,r,w,l,f _ _ r l i t⟩

set_option maxHeartbeats 1000000 in
theorem off_prime (hg : PrimitiveGRH) (p : Available highPrime) :
    Upper (fun n => cross n (cutoff n) weight mang - 3.414*mainOff n) 0 :=
  Density.off hg (shrink (C:=Density.Fixed) p (fun _ _ r l s => prime_full hg r l s))

set_option maxHeartbeats 1000000 in
def HighSquare (h : u ∈ models) :=
  ∀ k ∈ u.nodes, Available (highSquare h k)

set_option maxHeartbeats 1000000 in
theorem square_all (hg : PrimitiveGRH) (h : u ∈ models) (e : HighSquare h) :
    Distribution h := fun k w => shrink (C:=Fixed h k) (e k w) (fun _ _ => square_full hg h w)

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedHighWindow
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube
variable {T : Sample} {A : Point} {p q l z : ℕ} {k : Bool} {α R y : ℝ} {f : Signal}

set_option maxHeartbeats 1000000 in
def exponent (N : ℕ) (A : Point) := ∑ p ∈ A, loc N p

set_option maxHeartbeats 1000000 in
theorem loc_count (a : A ⊆ T.P) :
    exponent T.N A ≤ (#A:ℝ)*Adapt.mu := by
  simpa only [exponent,nsmul_eq_mul] using sum_le_card_nsmul A (loc T.N)
    Adapt.mu (fun p hp => (T.eligible.mp (a hp)).2.2.2)

set_option maxHeartbeats 1000000 in
theorem pow_exponent (a : A ⊆ T.P) : (T.N:ℝ)^(Plan.scale*exponent T.N A) = Euler.pack A := by
  have l := T.sample.big
  have y : 1 < (T.N:ℝ) := by exact_mod_cast l
  rw [exponent,mul_sum]
  simp_rw [loc_eq,mul_div_cancel₀ _ Plan.scale_pos.ne']
  unfold Marks.loc
  rw [←sum_div,←Sift.log_pack (T.sound.sub a)]
  exact Real.rpow_logb (zero_lt_one.trans y) y.ne' (Nat.cast_pos.mpr (T.sound.sub a).pos)

set_option maxHeartbeats 1000000 in
def inWindow (N : ℕ) (α : ℝ) (A : Point) : Prop :=
  4 ≤ #A ∧ 1/2-6*α < exponent N A ∧ exponent N A ≤ 299/500-ρ

set_option maxHeartbeats 1000000 in
def window (N : ℕ) (α : ℝ) (g : Signal) : Signal :=
  fun k A => if inWindow N α A then g k A else 0

set_option maxHeartbeats 1000000 in
structure Inside (T : Sample) (k : Bool) (A : Point) (z : ℕ) (y R : ℝ) : Prop where
  node : T.Node A z y
  level : exponent T.N A + R ≤ 299/500-ρ
  last : z ∈ A
  height : loc T.N z = y
  one : #A = 1 → k = false
  two : #A = 2 → k = true
  three : #A = 3 → k = false

set_option maxHeartbeats 1000000 in
theorem Inside.next (a : Inside T k A z y R) (b : p ∈ before T.P z) :
    Inside T (!k) (insert p A) p (loc T.N p) (R-loc T.N p) := by
  have w := a.node.fresh b
  refine ⟨a.node.next b,?_,mem_insert_self _ _,rfl,?_,?_,?_⟩
  · rw [exponent,sum_insert w]
    have t := a.level
    unfold exponent at t
    linarith only [t]
  · rw [card_insert_of_notMem w]
    have e := card_pos.mpr (show A.Nonempty from ⟨z,a.last⟩)
    omega
  · rw [card_insert_of_notMem w]
    intro h
    rw [a.one (by omega)];rfl
  rw [card_insert_of_notMem w]
  intro h
  rw [a.two (by omega)];rfl

set_option maxHeartbeats 1000000 in
theorem Inside.cut (a : Inside T k A z y R) (e : active k R y) (s : α < 1/1000)
    (b : 1/2-6*α < exponent T.N A) : inWindow T.N α A := by
  have y₀ := T.sample.start.trans_le a.node.low
  have r : 0 < R := by unfold active at e;split at e <;> linarith
  refine ⟨?_,b,by linarith only [a.level,r]⟩
  by_contra! g
  by_cases c : #A ≤ 2
  · have w : (#A:ℝ) ≤ 2 := by exact_mod_cast c
    have d := loc_count a.node.sub
    unfold Adapt.mu at d
    linarith
  have f := a.three (by omega)
  have l : 2*y < R := by simpa [active,f] using e
  have t : (#(A.erase z):ℝ) = 2 := by
    exact_mod_cast (show #(A.erase z) = 2 by rw [card_erase_of_mem a.last];omega)
  have m := loc_count ((erase_subset z A).trans a.node.sub)
  rw [t,Adapt.mu] at m
  have d : exponent T.N (A.erase z)+y = exponent T.N A := by
    rw [←a.height,exponent,exponent,sum_erase_add _ _ a.last]
  linarith only [d,m,l,b,s,a.level,rp]

set_option maxHeartbeats 1000000 in
theorem Inside.compare (a : Inside T k A z y R) (e : active k R y) (s : α < 1/1000) :
    trim T.N α f k A = window T.N α f k A := by
  have x : 1 < (T.N:ℝ) := by exact_mod_cast T.sample.big
  have g : ((Euler.pack A:ℝ) ≤ (T.N:ℝ)^(Plan.scale*((1:ℝ)/2-6*α))) ↔ exponent T.N A ≤ 1/2-6*α := by
    rw [←pow_exponent a.node.sub,Real.rpow_le_rpow_left_iff x,mul_le_mul_iff_right₀ Plan.scale_pos]
  by_cases t : 1/2-6*α < exponent T.N A
  · rw [trim,ite_eq_right (mt g.mp (not_le.mpr t)),window,ite_eq_left (a.cut e s t)]
  rw [trim,ite_eq_left (g.mpr (le_of_not_gt t)),window,ite_eq_right (fun h => t h.2.1)]

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedHighChains
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube
variable {T : Sample} {A : Point} {p q l z : ℕ} {k : Bool} {α R y : ℝ} {f : Signal}

set_option maxHeartbeats 1000000 in
theorem Inside.branch_eq (a : Inside T k A z y R) (s : α < 1/1000) (i : ℕ) :
    branch T (trim T.N α f) i k A z y R = branch T (window T.N α f) i k A z y R := by
  induction i generalizing k A z y R with
  | zero => rw [branch,branch];split;exact a.compare ‹_› s;rfl
  | succ i ih =>
    rw [branch,branch];split
    · exact sum_congr rfl (fun _ b => ih (a.next b))
    rfl

set_option maxHeartbeats 1000000 in
theorem Inside.single (h : p ∈ T.P) :
    Inside T false {p} p (loc T.N p) (old (loc T.N p)) := by
  refine ⟨node_p h,?_,by simp,rfl,fun _ => rfl,by simp,by simp⟩
  rw [exponent,sum_singleton,old]
  have v := (node_p h).high
  unfold Adapt.mu at v
  linarith only [v]

set_option maxHeartbeats 1000000 in
theorem Inside.triple (h : p ∈ T.P) (d : q ∈ before T.P p) (t : l ∈ before T.P q) :
    Inside T false (insert l (insert q {p})) l (loc T.N l)
      (reassigned (loc T.N p) (loc T.N q) (loc T.N l)) := by
  have a := node_p h
  have b := a.next d
  have c := b.next t
  refine ⟨c,?_,mem_insert_self _ _,rfl,fun _ => rfl,?_,fun _ => rfl⟩
  · rw [exponent,sum_insert (b.fresh t),sum_insert (a.fresh d),sum_singleton,reassigned]
    have e (t : ℝ) : Plan.v t ≤ 299/500 := by simpa only [show (299:ℝ)/500=0.598 by norm_num] using Plan.peak t
    unfold useLevel
    split <;> linarith only [e (loc T.N q+loc T.N l),e (loc T.N p)]
  rw [card_insert_of_notMem (b.fresh t),card_insert_of_notMem (a.fresh d),card_singleton]
  norm_num

set_option maxHeartbeats 1000000 in
theorem vanish_base (n : T.Node A z y)
    (m : exponent T.N A + R ≤ 1/2-6*α) (i : ℕ) :
    branch T (trim T.N α f) i k A z y R = 0 := by
  induction i generalizing A z y R k with
  | zero =>
    rw [branch]
    split
    · next w =>
      have a := T.sample.start.trans_le n.low
      have l : 0 ≤ R := by unfold active at w;split at w <;> linarith
      have b : 1 ≤ (T.N:ℝ) := by exact_mod_cast T.sample.big.le
      rw [trim,ite_eq_left]
      rw [←pow_exponent n.sub]
      exact Real.rpow_le_rpow_of_exponent_le b (mul_le_mul_of_nonneg_left (by linarith) Plan.scale_pos.le)
    rfl
  | succ i ih =>
    rw [branch]
    split
    · refine sum_eq_zero fun p hp => ih (n.next hp) ?_
      rw [exponent,sum_insert (n.fresh hp)]
      unfold exponent at m
      linarith
    rfl

set_option maxHeartbeats 1000000 in
theorem compare_short (s : α < 1/1000) (a : A ⊆ T.P) (h : #A ≤ 2) (k : Bool) :
    trim T.N α f k A = 0 := by
  have b : 1 ≤ (T.N:ℝ) := by exact_mod_cast T.sample.big.le
  rw [trim,ite_eq_left]
  rw [←pow_exponent a]
  refine Real.rpow_le_rpow_of_exponent_le b (mul_le_mul_of_nonneg_left ?_ Plan.scale_pos.le)
  have e := loc_count a
  have w : (#A:ℝ) ≤ 2 := by exact_mod_cast h
  unfold Adapt.mu at e
  linarith

set_option maxHeartbeats 1000000 in
def primeBlocks (T : Sample) (f : Signal) :=
  ∑ p ∈ mainBand T, ∑ q ∈ before T.P p, ∑ l ∈ before T.P q, trace3 T f p q l

set_option maxHeartbeats 1000000 in
theorem trace_short (x : T.ξ ≤ η) (s : α < 1/1000) (f : Signal) :
    trace T (trim T.N α f) = primeBlocks T (window T.N α f) := by
  refine sum_congr rfl fun p hp => ?_
  have a := node_p (in_p x hp)
  rw [compare_short s a.sub (by simp),zero_add]
  refine sum_congr rfl fun q hq => ?_
  have b := a.next hq
  rw [compare_short s b.sub (by rw [card_insert_of_notMem (a.fresh hq),card_singleton]),zero_add]
  refine sum_congr rfl fun l hl => sum_congr rfl fun i _ => ?_
  exact (Inside.triple (in_p x hp) hq hl).branch_eq s i

set_option maxHeartbeats 1000000 in
def squareBlocks (T : Sample) (y : ℝ) (f : Signal) :=
  ∑ p ∈ band T.N T.d η y, chain T f false {p} p (loc T.N p) (old (loc T.N p))

set_option maxHeartbeats 1000000 in
theorem costs_short (x : T.ξ ≤ η) (s : α < 1/1000) (f : Signal) (v : y ≤ Adapt.mu) :
    costs T α y (trim T.N α f) = squareBlocks T y (window T.N α f) := by
  have z : chain T (trim T.N α f) true ∅ (stop T.N η) η (1/2-6*α) = 0 :=
    sum_eq_zero fun i _ => vanish_base (Sample.root x ημ) (by simp [exponent]) i
  rw [costs,z,zero_add]
  exact sum_congr rfl fun p hp => sum_congr rfl fun i _ =>
    (Inside.single (in_p x (subs v hp))).branch_eq s i

end
end R124.Paper.Narrow.Companion
end

-- R124Port.Placing
section
namespace R124.Paper.Narrow.Placement
open Finset Filter Curve Curve.Grid Gauge Sift Sift.Cube
open Marked PrimeTransfer Center Local Density High Companion
open scoped Topology Classical
noncomputable section
variable {N p q l z : ℕ} {A B C K : Point} {α ξ R t y : ℝ} {k : Bool}
variable {T : Sample} {f g : Signal}

set_option maxHeartbeats 1600000 in
structure Parts (A B C K : Point) : Prop where
  union : A = B ∪ C ∪ K
  bc : Disjoint B C
  last : Disjoint (B ∪ C) K

set_option maxHeartbeats 1600000 in
theorem Parts.sum (h : Parts A B C K) (N : ℕ) :
    exponent N A = exponent N B + exponent N C + exponent N K := by
  unfold exponent
  rw [h.union,sum_union h.last,sum_union h.bc]

set_option maxHeartbeats 1600000 in
theorem Parts.prod (h : Parts A B C K) :
    Euler.pack A = Euler.pack B * (Euler.pack C * Euler.pack K) := by
  unfold Euler.pack
  rw [h.union,prod_union h.last,prod_union h.bc,mul_assoc]

set_option maxHeartbeats 1600000 in
theorem Parts.pushB (h : Parts A B C K) (e : p ∉ A) :
    Parts (insert p A) (insert p B) C K := by
  rw [h.union,mem_union,mem_union] at e
  refine ⟨by rw [h.union,insert_union,insert_union],
    disjoint_insert_left.mpr ⟨fun i => e (.inl (.inr i)),h.bc⟩,?_⟩
  rw [insert_union]
  exact disjoint_insert_left.mpr ⟨fun i => e (.inr i),h.last⟩

set_option maxHeartbeats 1600000 in
theorem Parts.pushC (h : Parts A B C K) (e : p ∉ A) :
    Parts (insert p A) B (insert p C) K := by
  rw [h.union,mem_union,mem_union] at e
  refine ⟨by rw [h.union,union_insert,insert_union],
    disjoint_insert_right.mpr ⟨fun i => e (.inl (.inl i)),h.bc⟩,?_⟩
  rw [union_insert]
  exact disjoint_insert_left.mpr ⟨fun i => e (.inr i),h.last⟩

set_option maxHeartbeats 1600000 in
structure Load (N : ℕ) (A B C K : Point) (R t : ℝ)  : Prop extends Parts A B C K where
  size : #K ≤ 2
  min : 1/2 + exponent N K/4 ≤ Plan.v (exponent N K)
  level : exponent N A + R + ρ = Plan.v (exponent N K)
  left : exponent N B ≤ t
  right : exponent N C ≤ Plan.v (exponent N K) - exponent N K - t

set_option maxHeartbeats 1600000 in
def Fit (N : ℕ) (A : Point) (R : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 0.3355 → ∃ B C K, Load N A B C K R t

set_option maxHeartbeats 1600000 in
theorem Fit.add (h : Fit N A R) (e : p ∉ A) (j : 2*loc N p ≤ R) :
    Fit N (insert p A) (R-loc N p) := by
  intro t ht tb
  obtain ⟨B,C,K,g⟩ := h t ht tb
  have he : exponent N (insert p A) = loc N p + exponent N A :=
    sum_insert e
  have w : exponent N (insert p A) + (R-loc N p)+ρ = Plan.v (exponent N K) := by
    linarith only [he,g.level]
  by_cases b : loc N p + exponent N B ≤ t
  · refine ⟨insert p B,C,K,g.toParts.pushB e,g.size,g.min,w,?_,g.right⟩
    have f : p ∉ B := fun m => e (g.union ▸ mem_union.mpr (.inl (mem_union.mpr (.inl m))))
    rwa [exponent,sum_insert f]
  refine ⟨B,insert p C,K,g.toParts.pushC e,g.size,g.min,w,g.left,?_⟩
  have f : p ∉ C := fun m => e (g.union ▸ mem_union.mpr (.inl (mem_union.mpr (.inr m))))
  rw [show exponent N (insert p C) = loc N p + exponent N C from sum_insert f]
  linarith only [g.toParts.sum N,g.level,b,rp,j]

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PlacingRoots
section
namespace R124.Paper.Narrow.Placement
open Finset Filter Curve Curve.Grid Gauge Sift Sift.Cube
open Marked PrimeTransfer Center Local Density High Companion
open scoped Topology Classical
noncomputable section
variable {N p q l z : ℕ} {A B C K : Point} {α ξ R t y : ℝ} {k : Bool}
variable {T : Sample} {f g : Signal}

set_option maxHeartbeats 1600000 in
theorem Fit.seed (h : #K ≤ 2)
    (b : 1/2 + exponent N K/4 ≤ Plan.v (exponent N K)) :
    Fit N K (Plan.v (exponent N K)-ρ-exponent N K) := by
  intro t ht tb
  refine ⟨∅,∅,K,⟨by simp,by simp,by simp⟩,h,b,by ring,?_,?_⟩
  · simpa [exponent] using ht
  rw [exponent,sum_empty]
  exact sub_nonneg.mpr (tb.trans (Plan.margin b).2.1)

set_option maxHeartbeats 1600000 in
theorem loc_edge (h : p ∈ T.P) : 0 < loc T.N p ∧ loc T.N p ≤ Plan.edge :=
  ⟨T.sample.start.trans (T.eligible.mp h).2.2.1,(T.eligible.mp h).2.2.2⟩

set_option maxHeartbeats 1600000 in
theorem Fit.single (h : p ∈ T.P) :
    Fit T.N {p} (old (loc T.N p)) := by
  obtain ⟨lo,hi⟩ := loc_edge h
  have v : exponent T.N {p} = loc T.N p := sum_singleton _ _
  have g := Fit.seed (N:=T.N) (K:={p}) (by simp) (by rw [v];exact Plan.self lo.le hi)
  rw [v,Plan.formula,ite_eq_left (show loc T.N p ≤ 49/250 from hi)] at g
  convert g using 1
  unfold old
  ring

set_option maxHeartbeats 1600000 in
theorem Fit.triple (h : p ∈ T.P) (d : q ∈ before T.P p) (u : l ∈ before T.P q)
    (a : active false (reassigned (loc T.N p) (loc T.N q) (loc T.N l)) (loc T.N l)) :
    Fit T.N (insert l (insert q {p}))
      (reassigned (loc T.N p) (loc T.N q) (loc T.N l)) := by
  have e := (loc_edge h).2
  have v := node_p h
  have j := v.next d
  have r : loc T.N q ≤ loc T.N p := v.less d
  have b : loc T.N l ≤ loc T.N q := j.less u
  have i := (mem_filter.mp d).2
  have m := (mem_filter.mp u).2
  unfold reassigned useLevel at *
  split
  · next w =>
    have g : exponent T.N {q,l} = loc T.N q+loc T.N l := by
      rw [exponent,sum_insert (by simp [m.ne']),sum_singleton]
    have f := Fit.seed (N:=T.N) (K:={q,l}) (by
      rw [card_insert_of_notMem (by simp [m.ne']),card_singleton])
      (by rw [g];exact Plan.switched e r b w.2.2.1)
    rw [g] at f
    have z := f.add (p:=p) (by simp [i.ne',(lt_trans m i).ne']) (by linarith only [rp,w.2.2.2])
    rw [show insert l (insert q {p}) = insert p ({q,l} : Point) by ext; simp;tauto]
    convert z using 1
    ring
  next w =>
    simp only [ite_eq_right w] at a
    change 2*loc T.N l < _ at a
    have eq : (1+loc T.N p)/2 = Plan.v (loc T.N p) := by
      rw [Plan.formula,ite_eq_left (show loc T.N p ≤ 49/250 from e)]
    have u₀ := (Fit.single h).add (v.fresh d) (by
      unfold old ρ;linarith only [Plan.room e,r,eq])
    have u₁ := u₀.add (j.fresh u) (by
      unfold old;linarith only [a,(loc_edge (mem_filter.mp u).1).1,eq])
    convert u₁ using 1
    unfold old
    linarith

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PlacingPaths
section
namespace R124.Paper.Narrow.Placement
open Finset Filter Curve Curve.Grid Gauge Sift Sift.Cube
open Marked PrimeTransfer Center Local Density High Companion
open scoped Topology Classical
noncomputable section
variable {N p q l z : ℕ} {A B C K : Point} {α ξ R t y : ℝ} {k : Bool}
variable {T : Sample} {f g : Signal}

set_option maxHeartbeats 1600000 in
theorem next_fit (x : Inside T k A z y R) (t₀ : Fit T.N A R)
    (w : active k R y) (b : p ∈ before T.P z)
    (u : active (!k) (R-loc T.N p) (loc T.N p)) :
    Fit T.N (insert p A) (R-loc T.N p) := by
  refine t₀.add (x.node.fresh b) ?_
  cases k
  · have h : 2*y < R := w
    linarith only [x.node.less b,h]
  have h : 2*loc T.N p < R-loc T.N p := u
  linarith only [h,(loc_edge (mem_filter.mp b).1).1]

set_option maxHeartbeats 1600000 in
def Visits (T : Sample) (α : ℝ) (A : Point) :=
  A ⊆ T.P ∧ inWindow T.N α A ∧ ∃ R, 0 < R ∧ Fit T.N A R

set_option maxHeartbeats 1600000 in
def Agrees (T : Sample) (α : ℝ) (f g : Signal) :=
  ∀ k A, Visits T α A → f k A = g k A

set_option maxHeartbeats 1600000 in
theorem Agrees.run (e : Agrees T α f g) (i : ℕ) (x : Inside T k A z y R)
    (v : active k R y → Fit T.N A R) :
    branch T (window T.N α f) i k A z y R =
    branch T (window T.N α g) i k A z y R := by
  induction i generalizing k A z y R with
  | zero =>
    rw [branch,branch]
    split
    · next w =>
      unfold window
      split
      · have p := T.sample.start.trans_le x.node.low
        have t : 0 < R := by unfold active at w;split at w <;> linarith
        exact e _ _ ⟨x.node.sub,‹_›,R,t,v w⟩
      rfl
    rfl
  | succ i ih =>
    rw [branch,branch]
    split
    · next w => exact sum_congr rfl (fun _ b => ih (x.next b) (next_fit x (v w) w b))
    rfl

set_option maxHeartbeats 1600000 in
theorem Agrees.prime (e : Agrees T α f g) (x : T.ξ ≤ η) :
    primeBlocks T (window T.N α f) = primeBlocks T (window T.N α g) := by
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => sum_congr rfl fun l hl =>
      sum_congr rfl fun i _ => ?_
  exact e.run i (Inside.triple (in_p x hp) hq hl) (Fit.triple (in_p x hp) hq hl)

set_option maxHeartbeats 1600000 in
theorem Agrees.square (e : Agrees T α f g) (x : T.ξ ≤ η) (a : y ≤ Adapt.mu) :
    squareBlocks T y (window T.N α f) = squareBlocks T y (window T.N α g) := by
  refine sum_congr rfl fun p hp => sum_congr rfl fun i _ => ?_
  have b := in_p x (subs a hp)
  exact e.run i (Inside.single b) (fun _ => Fit.single b)

end
end R124.Paper.Narrow.Placement
end

-- R124Port.BadMoment
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X Y D j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}

set_option maxHeartbeats 950000 in
theorem moment (Y j : ℕ) : ∑ n ∈ box Y, tau n^j ≤ Y*(ht Y)^(2^j) := by
  have t := mul_le_mul_of_nonneg_left (moment_tau Y j) (Nat.cast_nonneg (α:=ℝ) Y)
  rw [mul_sum] at t
  apply le_trans _ t
  refine sum_le_sum fun n hn => ?_
  obtain ⟨p,l⟩ := mem_Icc.mp hn
  rw [harmonicWeight,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  unfold tau
  gcongr

set_option maxHeartbeats 950000 in
theorem by_product (p : ∀ m ∈ I, ∀ n ∈ J, m*n ∈ box X)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ m ∈ I, ∑ n ∈ J, f (m*n)) ≤ ∑ v ∈ box X, tau v * f v := by
  let g (b : ℕ × ℕ) := b.1*b.2
  have has (t : ℕ × ℕ) (e : t ∈ I ×ˢ J) : g t ∈ box X :=
    p _ (mem_product.mp e).1 _ (mem_product.mp e).2
  rw [← sum_product' I J (fun m n => f (m*n)),← sum_fiberwise_of_maps_to' has f]
  refine sum_le_sum fun n hn => ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hf n)
  have q : 0 < n := (mem_Icc.mp hn).1
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro t ht
    have h : g t = n := (mem_filter.mp ht).2
    exact Nat.mem_divisors.mpr ⟨h ▸ (dvd_mul_right t.1 t.2),q.ne'⟩
  · rintro ⟨m,u⟩ hm ⟨v,w⟩ hv (rfl : m = v)
    have a : m*u = n := (mem_filter.mp hm).2
    have b : m*w = n := (mem_filter.mp hv).2
    have mp : 0 < m := Nat.pos_of_mul_pos_right (a ▸ q : 0 < m*u)
    rw [Nat.eq_of_mul_eq_mul_left mp (a.trans b.symm)]

set_option maxHeartbeats 950000 in
def distance (a : ℤ) (v : ℕ) := ((v:ℤ)-a).natAbs

set_option maxHeartbeats 950000 in
theorem shifted (a : ℤ) (j : ℕ) (e : X+a.natAbs ≤ Y) :
    ∑ v ∈ box X, tau (distance a v)^(j+1) ≤ 2*(Y:ℝ)*(ht Y)^(2^(j+1)) := by
  let g (v : ℕ) := (decide (a ≤ v),distance a v)
  let f (z : Bool × ℕ) := tau z.2^(j+1)
  have hi : Set.InjOn g ↑(box X) := by
    intro x _ y _ h
    have t := Prod.mk.inj h
    have p : (a ≤ x) ↔ (a ≤ y) := by simpa using t.1
    have z : ((x:ℤ)-a).natAbs = ((y:ℤ)-a).natAbs := t.2
    omega
  have m : (box X).image g ⊆ univ ×ˢ Icc 0 Y := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    refine mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨Nat.zero_le _,?_⟩⟩
    have l := (mem_Icc.mp hn).2
    exact (Int.natAbs_sub_le _ _).trans (by rw [Int.natAbs_natCast];omega)
  have h : ∑ v ∈ box X, tau (distance a v)^(j+1) ≤ ∑ z ∈ univ ×ˢ Icc 0 Y, f z :=
    sum_le_sum_of_injOn g hi m (fun _ _ => le_rfl) (fun z _ _ => pow_nonneg (tau_nn _) _)
  have d : Icc 0 Y = insert 0 (box Y) := by ext n;simp [box];omega
  have z : tau 0 = 0 := by simp [tau]
  rw [sum_product,d] at h
  simp only [f,sum_insert (show 0 ∉ box Y by simp [box]),z,zero_pow (Nat.succ_ne_zero _),
    zero_add,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at h
  exact h.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (moment Y (j+1)) (by norm_num))

set_option maxHeartbeats 950000 in
theorem mixed (a : ℤ) (e : X+a.natAbs ≤ Y) :
    (∑ t ∈ box X, tau t * ((tau t + tau (distance a t))^6)) ≤
      192 * Y * ht Y^128 := by
  have p (v : ℕ) : tau v * (tau v + tau (distance a v))^6 ≤
      64*(tau v^7+tau (distance a v)^7) := by
    have q := tau_nn v
    have r := tau_nn (distance a v)
    rcases le_total (tau v) (tau (distance a v)) with b|b
    · calc
        _ ≤ tau (distance a v)*(tau (distance a v)+tau (distance a v))^6 := by gcongr
        _ = 64*tau (distance a v)^7 := by ring
        _ ≤ _ := by gcongr;exact le_add_of_nonneg_left (by positivity)
    · calc
        _ ≤ tau v*(tau v+tau v)^6 := by gcongr
        _ = 64*tau v^7 := by ring
        _ ≤ _ := by gcongr;exact le_add_of_nonneg_right (by positivity)
  refine (sum_le_sum (s:=box X) fun v _ => p v).trans ?_
  rw [←mul_sum,sum_add_distrib]
  have t := (sum_le_sum_of_subset_of_nonneg (show box X ⊆ box Y by
    intro i hi;exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (by omega)⟩)
    (f:=fun v => tau v^7) (fun i _ _ => pow_nonneg (tau_nn _) 7)).trans (moment Y 7)
  have b := shifted a 6 e
  norm_num at b t
  linarith only [t,b]

end
end R124.Paper.Bad
end

-- R124Port.BadSpacing
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X Y D j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}

namespace Block
set_option maxHeartbeats 950000 in
def active (P : Block) (m k : ℕ) := {n ∈ P.ns | k ∣ rem P.a m n}
set_option maxHeartbeats 950000 in
def event (P : Block) (m k p : ℕ) (b : Bool) :=
  {n ∈ P.active m k | if b then p ∣ n else p.Coprime P.a.natAbs ∧ k*p ∣ rem P.a m n}

set_option maxHeartbeats 950000 in
theorem close_count (a : ∀ n ∈ I, n ≤ 2*U) (b : ∀ n ∈ I, ∀ v ∈ I, n ≡ v [MOD k])
    (p : 0 < K) (q : K ≤ k) (h : K ≤ U) :
    (#I:ℝ) ≤ 3*U/K := by
  have t : #I ≤ #(Icc 0 (2*U/k)) := by
    refine card_le_card_of_injOn (fun i => i/k) ?_ ?_
    · intro i hi
      exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right (a i hi)⟩
    · intro i hi j hj e
      have m := Nat.mod_add_div i k
      change i/k = j/k at e
      rw [e,show i % k=j % k from b i hi j hj,Nat.mod_add_div] at m
      exact m.symm
  rw [Nat.card_Icc,Nat.sub_zero] at t
  rw [le_div_iff₀ (by positivity)]
  have z : #I*K ≤ 3*U := by
    refine (Nat.mul_le_mul_right _ t).trans ?_
    rw [Nat.add_mul,one_mul]
    have c := (Nat.mul_le_mul_left (2*U/k) q).trans (Nat.div_mul_le_self _ _)
    omega
  exact_mod_cast z

set_option maxHeartbeats 950000 in
theorem active_card (t : k ∈ P.ks) (m : ℕ) :
    (#(P.active m k):ℝ) ≤ 3*P.U/P.K := by
  refine close_count (fun n hn => (P.n _ (mem_filter.mp hn).1).2.1) ?_ P.kp
    (P.k _ t).1 P.size'
  exact fun i hi l hl => same_mod (mem_filter.mp hi).2 (mem_filter.mp hl).2 (P.k _ t).2.2

set_option maxHeartbeats 950000 in
theorem event_card (t : k ∈ P.ks) (e : p ∈ P.primes) (m : ℕ) (b : Bool) :
    (#(P.event m k p b):ℝ) ≤ 3*P.U/(P.K*P.Z) := by
  have kp := (P.k k t).2.2
  have pz := (mem_filter.mp e).2.2
  rw [← Nat.cast_mul]
  refine close_count (fun n hn => (P.n _ (mem_filter.mp (mem_filter.mp hn).1).1).2.1)
    ?_ (Nat.mul_pos P.kp P.zp') (Nat.mul_le_mul (P.k k t).1 pz) P.size
  intro u hu v hv
  obtain ⟨au,eu⟩ := mem_filter.mp hu
  obtain ⟨av,ev⟩ := mem_filter.mp hv
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte] at eu ev
    exact same_mod eu.2 ev.2 (Nat.coprime_mul_iff_left.mpr ⟨kp,eu.1⟩)
  · simp only [↓reduceIte] at eu ev
    have du := (mem_filter.mp au).2
    have dv := (mem_filter.mp av).2
    have g := (rem_unit du kp).2.symm.of_dvd_right eu
    have f : u ≡ v [MOD p] := by
      exact (Nat.modEq_zero_iff_dvd.mpr eu).trans (Nat.modEq_zero_iff_dvd.mpr ev).symm
    rw [← g.lcm_eq_mul,Nat.modEq_and_modEq_iff_modEq_lcm.symm]
    exact ⟨same_mod du dv kp,f⟩

set_option maxHeartbeats 950000 in
theorem events (h' : 0 < m) (q : ¬ (m:ℤ) ∣ P.a) (b : Bool) (t : n ∈ P.active m k) :
    (#{p ∈ P.primes | n ∈ P.event m k p b}:ℝ) ≤ tau (m*n)+tau (rem P.a m n) := by
  have h := np (mem_filter.mp t).1
  have s : {p ∈ P.primes | n ∈ P.event m k p b} ⊆
      (m*n).divisors ∪ (rem P.a m n).divisors := by
    intro p hp
    have u := (mem_filter.mp (mem_filter.mp hp).2).2
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte] at u
      exact mem_union_right _ (Nat.mem_divisors.mpr
        ⟨dvd_trans (dvd_mul_left _ _) u.2,(rem_pos q n).ne'⟩)
    · simp only [↓reduceIte] at u
      exact mem_union_left _ (Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_right u _,(Nat.mul_pos h' h).ne'⟩)
  unfold tau
  exact_mod_cast (card_le_card s).trans (card_union_le _ _)
end Block

end
end R124.Paper.Bad
end

-- R124Port.BadSlot
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X Y D j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}

set_option maxHeartbeats 950000 in
abbrev Slot := ℕ × ℕ
set_option maxHeartbeats 950000 in
abbrev UnitRow := ℕ × Slot
set_option maxHeartbeats 950000 in
def value (z : Slot) := z.1*z.2
set_option maxHeartbeats 950000 in
def mark (b : Bool) (i : UnitRow) := if b then i.1 else value i.2
set_option maxHeartbeats 950000 in
def weight (a : ℤ) (m k : ℕ) (i : UnitRow) := ‖center i.1 k (value i.2) a m‖

set_option maxHeartbeats 950000 in
theorem multiples (h : ∀ n ∈ I, 0 < n ∧ n ≤ X) (p : ℕ) (hp : 0 < p) :
    (#{n ∈ I | p ∣ n}:ℝ) ≤ X / (p:ℝ) := by
  have t : {n ∈ I | p ∣ n} ⊆ {k ∈ range X.succ | k ≠ 0 ∧ p ∣ k} := by
    intro i hi
    obtain ⟨e,d⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (h i e).2),(h i e).1.ne',d⟩
  have q := card_le_card t
  rw [Nat.card_multiples'] at q
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ q).trans (Nat.div_mul_le_self _ _)

set_option maxHeartbeats 950000 in
theorem all_card (h : ∀ n ∈ I, 0 < n ∧ n ≤ X) : #I ≤ X :=
  (card_le_card (show I ⊆ Icc 1 X from fun i e => mem_Icc.mpr (h i e))).trans_eq (by
    rw [Nat.card_Icc,Nat.add_sub_cancel])

namespace Block

set_option maxHeartbeats 950000 in
def slots (P : Block) := P.rs ×ˢ P.ss
set_option maxHeartbeats 950000 in
theorem slot_value (h : (r,s) ∈ P.slots) :
    P.R*P.S ≤ r*s ∧ r*s ≤ 4*P.R*P.S ∧ large P.Z (r*s) ∧ (r*s).Coprime P.a.natAbs := by
  obtain ⟨a,b⟩ := mem_product.mp h
  obtain ⟨l,u,v,w⟩ := P.r _ a
  obtain ⟨l',u',v',w'⟩ := P.s _ b
  exact ⟨Nat.mul_le_mul l l'.le,(Nat.mul_le_mul u u').trans_eq (by ring),v.mul v',
    Nat.coprime_mul_iff_left.mpr ⟨w,w'⟩⟩

set_option maxHeartbeats 950000 in
theorem values {z : Slot} (h : z ∈ P.slots) : P.R*P.S ≤ value z ∧ value z ≤ 4*P.R*P.S ∧
    large P.Z (value z) ∧ (value z).Coprime P.a.natAbs := slot_value h

set_option maxHeartbeats 950000 in
theorem rbox (hr : r ∈ P.rs) : 0 < r ∧ r ≤ 2*P.R := ⟨rp' hr,(P.r r hr).2.1⟩
set_option maxHeartbeats 950000 in
theorem sbox (hr : s ∈ P.ss) : 0 < s ∧ s ≤ 2*P.S := ⟨sp' hr,(P.s s hr).2.1⟩

set_option maxHeartbeats 950000 in
theorem slotCount (P : Block) : #P.slots ≤ 4*P.R*P.S := by
  rw [slots,card_product]
  exact (Nat.mul_le_mul (all_card (fun _ => rbox (P:=P))) (all_card (fun _ => sbox (P:=P)))).trans_eq
    (by ring)

set_option maxHeartbeats 950000 in
theorem marked_count (pp : p.Prime) (P : Block) :
    (#{z ∈ P.slots | p ∣ value z}:ℝ) ≤ 8*P.R*P.S/p := by
  let A := {r ∈ P.rs | p ∣ r} ×ˢ P.ss
  let B := P.rs ×ˢ {s ∈ P.ss | p ∣ s}
  have sub : {z ∈ P.slots | p ∣ value z} ⊆ A ∪ B := by
    intro z hz
    obtain ⟨m,d⟩ := mem_filter.mp hz
    obtain ⟨r,s⟩ := mem_product.mp m
    rcases pp.dvd_mul.mp d with a|a
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨r,a⟩,s⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨r,mem_filter.mpr ⟨s,a⟩⟩)
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le A B))) ?_
  unfold A B
  rw [Nat.cast_add,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  have rr := all_card (I:=P.rs) (fun _ => rbox)
  have ss := all_card (I:=P.ss) (fun _ => sbox)
  refine (add_le_add (mul_le_mul (multiples (I:=P.rs) (fun _ => rbox) p pp.pos)
    (Nat.cast_le.mpr ss) (by positivity) (by positivity))
    (mul_le_mul (Nat.cast_le.mpr rr) (multiples (I:=P.ss) (fun _ => sbox) p pp.pos)
      (by positivity) (by positivity))).trans_eq ?_
  push_cast
  ring

set_option maxHeartbeats 950000 in
def marked (P : Block) (n p : ℕ) (b : Bool) :=
  {z ∈ P.slots | p ∣ mark b (n,z)}

set_option maxHeartbeats 950000 in
theorem weak (pp : p.Prime) (P : Block) (n : ℕ) (b : Bool) :
    ∑ z ∈ P.marked n p b, 1/(value z:ℝ) ≤
      (if b = true ∧ p ∣ n then 4 else 0) + 8/(p:ℝ) := by
  have rp := P.rp
  have sp := P.sp
  have bound : ∑ z ∈ P.marked n p b, 1/(value z:ℝ) ≤
      (#(P.marked n p b):ℝ)/(P.R*P.S) := by
    rw [←mul_one_div,←nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ (fun z hz => one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (values (mem_filter.mp hz).1).1
  refine bound.trans ?_
  cases b
  · have e : P.marked n p false = {z ∈ P.slots | p ∣ value z} := by simp [marked,mark]
    rw [e]
    simp only [Bool.false_eq_true,false_and,↓reduceIte,zero_add]
    exact (div_le_div_of_nonneg_right (marked_count pp P) (by positivity : 0 ≤ (P.R:ℝ)*P.S)).trans_eq
      (by field_simp)
  · by_cases h : p ∣ n
    · rw [ite_eq_left ⟨rfl,h⟩]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [div_le_iff₀ (by positivity)]
      have e : #(P.marked n p true) ≤ 4*P.R*P.S :=
        (card_le_card (filter_subset _ _)).trans P.slotCount
      rw [← mul_assoc]
      exact_mod_cast e
    · have e : P.marked n p true = ∅ := by simp [marked,mark,h]
      rw [e];simp [h]; positivity
end Block

end
end R124.Paper.Bad
end

-- R124Port.BadLocal
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X Y D j : ℕ} {x ε L : ℝ}
variable {P : Block} {I J : Finset ℕ}
variable {b : Bool} {i : UnitRow} {z : Slot}

set_option maxHeartbeats 950000 in
theorem hit_zero (e : ¬ k ∣ rem a m n) : center n k t a m = 0 := by
  have u : ¬ (k:ℤ) ∣ (n:ℤ)*m-a := mt rem_dvd.mpr e
  have v : ¬ ((k*t:ℕ):ℤ) ∣ (n:ℤ)*m-a :=
    fun v => u (dvd_trans (by push_cast;exact dvd_mul_right _ _) v)
  simp only [center,hit,ite_eq_right u,ite_eq_right v,zero_div,sub_zero]

set_option maxHeartbeats 950000 in
theorem pointwise (a : ℤ) (m n k t : ℕ) :
    ‖center n k t a m‖ ≤ (if k*t ∣ rem a m n then 1 else 0) + 1/(t:ℝ) := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simp only [hit,rem_dvd]
    split <;> simp
  · rw [norm_div,Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold hit
    split <;> simp

namespace Block
set_option maxHeartbeats 950000 in
def rowMass (P : Block) (m k n p : ℕ) (b : Bool) :=
  ∑ z ∈ P.marked n p b, weight P.a m k (n,z)

set_option maxHeartbeats 950000 in
def total (P : Block) (m k p : ℕ) (b : Bool) :=
  ∑ i ∈ P.rows k with p ∣ mark b i, weight P.a m k i

set_option maxHeartbeats 950000 in
theorem total_nn (P : Block) (m k p : ℕ) (b : Bool) :
    0 ≤ P.total m k p b := sum_nonneg fun _ _ => norm_nonneg _

set_option maxHeartbeats 950000 in
theorem count_hits (w : ¬ (m:ℤ) ∣ P.a) :
    (#{z ∈ P.marked n p b | k * value z ∣ rem P.a m n}:ℝ) ≤ tau (rem P.a m n)^2 := by
  let Y := (rem P.a m n).divisors
  have e := (rem_pos w n).ne'
  have sub : {z ∈ P.marked n p b | k * value z ∣ rem P.a m n} ⊆ Y ×ˢ Y := by
    intro z hz
    have h := dvd_trans (dvd_mul_left (value z) k) (mem_filter.mp hz).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) h,e⟩,
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) h,e⟩⟩
  unfold tau
  rw [sq,← Nat.cast_mul,← card_product]
  exact Nat.cast_le.mpr (card_le_card sub)

set_option maxHeartbeats 950000 in
theorem hit_event (v : n ∈ P.active m k)
    (q : z ∈ P.marked n p b) (r : k * value z ∣ rem P.a m n) : n ∈ P.event m k p b := by
  obtain ⟨t,y⟩ := mem_filter.mp q
  refine mem_filter.mpr ⟨v,?_⟩
  cases b
  · change p ∣ value z at y
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ⟨(values t).2.2.2.of_dvd_left y,dvd_trans (Nat.mul_dvd_mul_left k y) r⟩
  · simpa [mark] using y

set_option maxHeartbeats 950000 in
theorem rowMass_bound (w : ¬ (m:ℤ) ∣ P.a) (v : n ∈ P.active m k) (pp : p.Prime) :
    P.rowMass m k n p b ≤
      (if n ∈ P.event m k p b then 5 * tau (rem P.a m n)^2 else 0) + 8/p := by
  unfold rowMass weight
  refine (sum_le_sum fun z _ => pointwise P.a m n k (value z)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine (add_le_add (le_refl _) (weak pp P n b)).trans ?_
  by_cases h : n ∈ P.event m k p b
  · rw [ite_eq_left h]
    have t := count_hits (n:=n) (k:=k) (p:=p) (b:=b) w
    have e := one_le_pow₀ (tau_ge (rem_pos w n)) (n:=2)
    split <;> linarith
  · have y : ¬ (b = true ∧ p ∣ n) := by
      rintro ⟨rfl,hp⟩
      exact h (mem_filter.mpr ⟨v,by simpa using hp⟩)
    have em : {z ∈ P.marked n p b | k * value z ∣ rem P.a m n} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun z e => h (hit_event v
        (mem_filter.mp e).1 (mem_filter.mp e).2))
    rw [ite_eq_right h,ite_eq_right y,em,card_empty,Nat.cast_zero,zero_add]

set_option maxHeartbeats 950000 in
theorem total_le (P : Block) (m k p : ℕ) (b : Bool) :
    P.total m k p b ≤ ∑ n ∈ P.active m k, P.rowMass m k n p b := by
  let J := {i ∈ P.rows k | p ∣ mark b i}
  have eq : P.total m k p b = ∑ i ∈ J with k ∣ rem P.a m i.1, weight P.a m k i := by
    symm
    refine sum_subset (filter_subset _ _) fun i hi h => ?_
    have t : ¬ k ∣ rem P.a m i.1 := fun r => h (mem_filter.mpr ⟨hi,r⟩)
    rw [weight,hit_zero t,norm_zero]
  rw [eq,← sum_fiberwise_of_maps_to (g:=Prod.fst) (s:={i ∈ J | k ∣ rem P.a m i.1})
    (t:=P.active m k) (fun i hi => mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp
      (mem_filter.mp (mem_filter.mp hi).1).1).1).1,(mem_filter.mp hi).2⟩) (weight P.a m k)]
  refine sum_le_sum fun n hn => ?_
  unfold rowMass
  refine sum_le_sum_of_injOn Prod.snd ?_ ?_ ?_ (fun i _ _ => norm_nonneg _)
  · intro i hi j hj e
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨u,e⟩ := mem_filter.mp hi
    obtain ⟨t,y⟩ := mem_filter.mp (mem_filter.mp u).1
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp t).1).2,by rw [← e];exact y⟩
  · intro i hi
    rw [← (mem_filter.mp hi).2]

end Block

end
end R124.Paper.Bad
end
