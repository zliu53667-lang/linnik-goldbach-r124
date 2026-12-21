import Conjectures.Goldbach.LinnikThreeUnconditional.Waves08

-- R124Port.CompanionRows
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
  exact not_lt_of_ge ((loc_le n a _).mp c) r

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
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionSlice
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model
variable {N : ℕ} {u : Model.Input} {k : Knot}

set_option maxHeartbeats 1000000 in
def Sorted (l : List Knot) := l.Pairwise (fun x y => x.q ≤ y.q)

set_option maxHeartbeats 1000000 in
theorem sorted (h : u ∈ models) : Sorted u.nodes := by
  have ds : models.all (fun r => decide (r.nodes.Pairwise (fun x y => x.q ≤ y.q))) = true := by
    decide +kernel
  unfold Sorted
  exact of_decide_eq_true (List.all_eq_true.mp ds _ h)

set_option maxHeartbeats 1000000 in
theorem first_ok (h : u ∈ models) :
    ∃ k ∈ u.nodes, firstQ u = k.q ∧ ∀ v, start v u.nodes = v k := by
  have t := valid h
  simp only [Model.valid,Bool.and_eq_true,decide_eq_true_eq] at t
  have n : 0 < u.nodes.length := t.1.1.2.2.2.2.2.1
  cases a : u.nodes with
  | nil => simp [a] at n
  | cons x xs => exact ⟨x, by simp,by simp [firstQ,a],by simp [start]⟩

set_option maxHeartbeats 1000000 in
def component (u : Model.Input) (N n : ℕ) (k : Knot) :=
  if rough N u.M k.q n then model u N n ^ 2 else 0

set_option maxHeartbeats 1000000 in
theorem whole (h : u ∈ models) (N x : ℕ) :
    start (component u N x) u.nodes = model u N x ^ 2 := by
  obtain ⟨k,_,d,q⟩ := first_ok h
  rw [q,component,←d]
  split
  · rfl
  next e => simp [Model.model,e]

set_option maxHeartbeats 1000000 in
theorem sub_rough {n i j : ℕ} (p : 0 < N) (e : i ≤ j) (a : rough N u.M j n) :
    rough N u.M i n :=
  a.imp id (fun y => ⟨y.1,lt_of_le_of_lt (Nat.pow_le_pow_right p e) y.2⟩)

set_option maxHeartbeats 1000000 in
theorem partition_aux (n : ℕ) (p : 0 < N) (l : List Knot) (d : Sorted l)
    (a : ℚ) :
    slices u (component u N n) l a =
      model u N n ^ 2/((a:ℝ) + (l.map (piece u N n)).sum) -
      (model u N n ^ 2 - start (component u N n) l)/(a:ℝ) := by
  induction l generalizing a with
  | nil => simp [slices,start]
  | cons x xs ih =>
    obtain ⟨c,g⟩ := List.pairwise_cons.mp d
    rw [slices,start,ih g,List.map_cons,List.sum_cons,Rat.cast_add]
    by_cases f : rough N u.M x.q n
    · simp only [piece,component,ite_eq_left f,Rat.cast_div,Rat.cast_one,Rat.cast_add]
      ring
    have v : (xs.map (piece u N n)).sum = 0 := by
      apply List.sum_eq_zero
      intro b hb
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
      exact ite_eq_right (fun y => f (sub_rough (u:=u) p (c k hk) y))
    rw [v,show piece u N n x = 0 by simp [piece,f],
      show component u N n x = 0 by simp [component,f]]
    simp only [Rat.cast_div,Rat.cast_one,Rat.cast_add]
    ring

set_option maxHeartbeats 1000000 in
theorem partition (h : u ∈ models) (p : 0 < N) (x : ℕ) :
    slices u (component u N x) u.nodes 0 = model u N x ^ 2 / mixture u N x := by
  rw [partition_aux x p u.nodes (sorted h),whole h,mixture]
  simp

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionMean
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model
variable {u : Model.Input} {N b : ℕ} {v : Knot → ℝ}

set_option maxHeartbeats 1000000 in
def cell (N b : ℕ) := (box N).filter (fun x => x % W=b)
set_option maxHeartbeats 1000000 in
def norm (N : ℕ) : ℝ := (W.totient:ℝ)/(N*Real.log N)
set_option maxHeartbeats 1000000 in
def hist (u : Model.Input) (N b : ℕ) (k : Knot) :=
  norm N * ∑ x ∈ cell N b, component u N x k
set_option maxHeartbeats 1000000 in
def ClassLimits (u : Model.Input) (v : Knot → ℝ) : Prop :=
  ∀ k ∈ u.nodes, ∀ b ∈ range W, b.Coprime W →
    Tendsto (fun N => hist u N b k) atTop (𝓝 (v k))
set_option maxHeartbeats 1000000 in
def mean (u : Model.Input) (N b : ℕ) :=
  norm N * ∑ x ∈ cell N b, Model.model u N x ^ 2 / mixture u N x

set_option maxHeartbeats 1000000 in
theorem linear_start (u : Model.Input) (N b : ℕ) (l : List Knot) :
    start (hist u N b) l =
      norm N * ∑ x ∈ cell N b, start (component u N x) l := by
  cases l <;>simp [start,hist]

set_option maxHeartbeats 1000000 in
theorem linear_slices (u : Model.Input) (N b : ℕ) (l : List Knot) (a : ℚ) :
    slices u (hist u N b) l a =
      norm N * ∑ x ∈ cell N b, slices u (component u N x) l a := by
  induction l generalizing a with
  | nil => simp [slices]
  | cons x xs ih =>
    simp only [slices,ih,linear_start,hist,sum_add_distrib,←sum_mul,sum_sub_distrib]
    ring

set_option maxHeartbeats 1000000 in
theorem start_limit (f : ClassLimits u v) (m : b ∈ range W) (r : b.Coprime W)
    (l : List Knot) (g : ∀ j ∈ l, j ∈ u.nodes) :
    Tendsto (fun N => start (hist u N b) l) atTop (𝓝 (start v l)) := by
  cases l with
  | nil => exact tendsto_const_nhds
  | cons x xs => exact f _ (g x (by simp)) _ m r

set_option maxHeartbeats 1000000 in
theorem slice_limit (f : ClassLimits u v) (m : b ∈ range W) (r : b.Coprime W)
    (l : List Knot) (g : ∀ j ∈ l, j ∈ u.nodes) (a : ℚ) :
    Tendsto (fun N => slices u (hist u N b) l a) atTop (𝓝 (slices u v l a)) := by
  induction l generalizing a with
  | nil => exact tendsto_const_nhds
  | cons x xs ih =>
    have w := fun j (hj : j ∈ xs) => g j (List.mem_cons_of_mem _ hj)
    exact (((f x (g _ (by simp)) _ m r).sub (start_limit f m r xs w)).mul_const
      ((1/(a+increment u x):ℚ):ℝ)).add (ih w _)

set_option maxHeartbeats 1000000 in
theorem mean_limit (h : u ∈ models) (f : ClassLimits u v)
    (m : b ∈ range W) (r : b.Coprime W) :
    Tendsto (fun N => mean u N b) atTop (𝓝 (slices u v u.nodes 0)) := by
  refine (slice_limit f m r u.nodes (fun _ t => t) 0).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N p
  simp only [linear_slices,partition h p,mean]

set_option maxHeartbeats 1000000 in
theorem class_mass (h : u ∈ models) (f : ClassLimits u v)
    (m : b ∈ range W) (r : b.Coprime W) :
    Tendsto (fun N => norm N * ∑ x ∈ cell N b, Model.model u N x ^ 2)
      atTop (𝓝 (start v u.nodes)) := by
  refine (start_limit f m r u.nodes (fun _ t => t)).congr ?_
  intro N
  simp only [linear_start,whole h]

set_option maxHeartbeats 1000000 in
theorem mean_nn (h : u ∈ models) (p : 1 < N) (b : ℕ) : 0 ≤ mean u N b := by
  have q : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  exact mul_nonneg (by unfold norm;positivity)
    (sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (support_model (valid h) N x).1)

set_option maxHeartbeats 1000000 in
theorem positive (h : u ∈ models) (f : ClassLimits u v) :
    0 ≤ slices u v u.nodes 0 ∧ 0 ≤ start v u.nodes := by
  have m : 1 ∈ range W := mem_range.mpr (by decide +kernel)
  refine ⟨ge_of_tendsto (mean_limit h f m (Nat.coprime_one_left _))
    ((eventually_gt_atTop _).mono fun _ p => mean_nn h p _),
    ge_of_tendsto (class_mass h f m (Nat.coprime_one_left _)) ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N p
  have q : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  exact mul_nonneg (by unfold norm;positivity) (sum_nonneg fun _ _ => sq_nonneg _)

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionScale
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model
variable {u : Model.Input} {N : ℕ} {v : Knot → ℝ}

set_option maxHeartbeats 1000000 in
def factor (N : ℕ) : ℝ := 2*W.totient/Real.log N

set_option maxHeartbeats 1000000 in
theorem fac_pos (p : 1 < N) : 0 < factor N := by
  have a := Nat.totient_pos.mpr W_pos
  have b := Real.log_pos (by exact_mod_cast p : 1 < (N:ℝ))
  unfold factor
  positivity

set_option maxHeartbeats 1000000 in
theorem mean_eq (h : u ∈ models) (a : Row N) (r : Bool) :
    (onRow h a r).mass * factor N = mean u N (onRow h a r).residue := by
  change (∑ x ∈ cell N (onRow h a r).residue,
    Model.model u N x ^ 2 / mixture u N x / (2*N)) * _ = _
  rw [←sum_div,factor,mean,norm]
  ring

set_option maxHeartbeats 1000000 in
theorem vol_lower {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, 1-ε ≤ Sift.volume N a.ij 1 * factor N := by
  have t := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually_ge_atTop (1/ε),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/ε)] with N l n
  intro a
  have p : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from a.big)
  have lp := Real.log_pos p
  have t₀ : 1/ε ≤ Real.logb 2 N := l
  have l₀ : 0 < Real.logb 2 N := lt_of_lt_of_le (by positivity) t₀
  have b := mem_Icc.mp (mem_product.mp (mem_filter.mp a.key).1).1
  have y : (a.d:ℝ) ≤ (N:ℝ)/(16*Real.logb 2 N) :=
    (Nat.cast_le.mpr (show a.d ≤ (2:ℕ)^a.ij.1 from Nat.sub_le _ _)).trans
      (Euler.small_power a.big b.1 b.2)
  have c : (a.d:ℝ) ≤ N * (ε/2) := by
    apply y.trans
    rw [div_le_iff₀ (by positivity)]
    have q := (div_le_iff₀ e).mp t₀
    linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) N),p]
  have d : 2 ≤ (N:ℝ)*ε := (div_le_iff₀ e).mp n
  have q := Nat.totient_pos.mpr W_pos
  have r : Sift.volume N a.ij 1 * factor N =
      (∑ i ∈ Ioc 1 (endpoint N a.ij), Dispersion.invLog i) * Real.log N / N := by
    rw [Sift.volume,Nat.totient_one,Nat.cast_one,div_one,ref,Sift.unit,factor]
    field_simp
  have j := long a.big a.key
  have b' := a.big
  have w := ratio_lower (show 1 ≤ endpoint N a.ij by omega) (Nat.sub_le _ _)
  have z : (endpoint N a.ij:ℝ) = (N:ℝ)-a.d := Nat.cast_sub a.dn
  rw [r,le_div_iff₀ (by linarith)]
  linarith only [w,z,d,c]

set_option maxHeartbeats 1000000 in
theorem cop_mod (a : ℕ) : (a % W).Coprime W ↔ a.Coprime W := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm a W,Nat.gcd_rec W a]

set_option maxHeartbeats 1000000 in
theorem residue_unit (h : u ∈ models) (a : Row N) (r : Bool) :
    (onRow h a r).residue ∈ range W ∧ (onRow h a r).residue.Coprime W := by
  cases r
  · exact ⟨a.wheel,a.x⟩
  exact ⟨mem_range.mpr (Nat.mod_lt _ W_pos),(cop_mod _).mpr a.y⟩

set_option maxHeartbeats 1000000 in
theorem scaling (h : u ∈ models) (f : ClassLimits u v) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ r : Bool,
      (onRow h a r).scalar ≤ slices u v u.nodes 0 + ε := by
  let S := slices u v u.nodes 0
  have sn : 0 ≤ S := (positive h f).1
  let δ := ε/(S+ε+1)
  have d : 0 < δ := by unfold δ;positivity
  have q : ∀ᶠ N : ℕ in atTop, ∀ b ∈ range W, b.Coprime W → mean u N b ≤ S+δ := by
    refine (eventually_all_finset _).mpr ?_
    intro b a
    by_cases k : b.Coprime W
    · exact ((mean_limit h f a k).eventually (ge_mem_nhds (show S < S+δ by linarith))).mono
        (fun _ t _ => t)
    exact Eventually.of_forall fun _ m => (k m).elim
  filter_upwards [q,vol_lower d,eventually_ge_atTop 4] with N w y p
  intro a r
  obtain ⟨x,z⟩ := residue_unit h a r
  have t := w _ x z
  rw [←mean_eq h a r] at t
  have b := (onRow h a r).ref_pos p
  rw [Test.scalar,div_le_iff₀ b]
  apply le_of_mul_le_mul_right _ (fac_pos a.big)
  have m : δ*(S+ε+1)=ε := div_mul_cancel₀ _ (by positivity)
  change (onRow h a r).mass * factor N ≤ (S+ε)*Sift.volume N a.ij 1 * factor N
  linarith only [m,t,mul_le_mul_of_nonneg_left (y a) (add_nonneg sn e.le)]

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionMix
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model
variable {u : Model.Input} {N : ℕ} {v : Knot → ℝ} {k : Knot}

set_option maxHeartbeats 1000000 in
theorem mass_share (h : u ∈ models) (b : k ∈ u.nodes) :
    (increment u k : ℝ) * upper k = (k.f:ℝ) / totalF u / 1.00934 := by
  have y := valid h
  simp only [Model.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at y
  have p : 0 < k.stop := lt_trans (by norm_num) (y.2 k b).2.2.2.1
  have z : 0 < totalF u := y.1.1.2.2.2.2.2.2
  unfold increment upper
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1000000 in
def item (s : Test N) (u : Model.Input) (k : Knot) := (increment u k : ℝ) * s.sift u k
set_option maxHeartbeats 1000000 in
def mixed (s : Test N) (u : Model.Input) :=
  ∑ x ∈ s.domain, s.f x * mixture u N (s.mate x)

set_option maxHeartbeats 1000000 in
theorem mixed_eq (s : Test N) (u : Model.Input) :
    mixed s u = (u.nodes.map (item s u)).sum := by
  suffices ∀ l : List Knot, ∑ x ∈ s.domain, s.f x * (l.map (piece u N (s.mate x))).sum =
      (l.map (item s u)).sum from this u.nodes
  intro l
  induction l with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih]
    rw [item,Test.sift,mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    simp only [piece]
    split <;>ring

set_option maxHeartbeats 1000000 in
theorem item_le (h : u ∈ models) (b : k ∈ u.nodes) (f : ClassLimits u v)
    (d : Distribution h) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ r : Bool,
      item (onRow h a r) u k ≤
        a.K * slices u v u.nodes 0 * ((k.f:ℝ) / totalF u / 1.00934) + (a.K+1)*ε := by
  let S := slices u v u.nodes 0
  let i : ℝ := increment u k
  have sn : 0 ≤ S := (positive h f).1
  have un : 0 ≤ upper k := by unfold upper;positivity
  have ip : 0 < i := Rat.cast_pos.mpr (inc_pos (valid h) b)
  let δ := min 1 (ε/(i*(S+upper k+2)))
  have y : 0 < δ := by unfold δ;positivity
  have u₁ : δ ≤ 1 := min_le_left _ _
  have A := (le_div_iff₀ (by positivity : 0 < i*(S+upper k+2))).mp
    (show δ ≤ ε/(i*(S+upper k+2)) from min_le_right _ _)
  filter_upwards [rough_bound h b d (show 1 ≤ S+1 by linarith) y,scaling h f y] with N q t
  intro a r
  let s := onRow h a r
  have w : s.scalar ≤ S + δ := t a r
  have U : s.K ≤ (S+δ)*a.K := mul_le_mul_of_nonneg_right w a.kn
  have P : s.K ≤ (S+1)*a.K := U.trans (by gcongr;exact a.kn)
  have R : s.sift u k ≤ s.K*upper k + (s.K+1)*δ := q a r (by linarith)
  rw [item,←mass_share h b]
  change i*s.sift u k ≤ a.K*S*(i*upper k)+(a.K+1)*ε
  have B : s.sift u k ≤ a.K*S*upper k + (a.K+1)*(δ*(S+upper k+2)) := by
    linarith only [mul_le_mul_of_nonneg_right U un,mul_le_mul_of_nonneg_right P y.le,R,y,
      mul_nonneg y.le sn,mul_nonneg y.le un,mul_nonneg y.le a.kn]
  linarith only [mul_le_mul_of_nonneg_left B ip.le,
    mul_le_mul_of_nonneg_left A (add_nonneg a.kn zero_le_one)]

set_option maxHeartbeats 1000000 in
theorem list_mix (h : u ∈ models) (f : ClassLimits u v) (d : Distribution h)
    (l : List Knot) (sub : ∀ k ∈ l, k ∈ u.nodes) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ r : Bool,
      (l.map (item (onRow h a r) u)).sum ≤
        a.K*slices u v u.nodes 0 * (((l.map Knot.f).sum:ℝ) / totalF u / 1.00934) + (a.K+1)*ε := by
  induction l generalizing ε with
  | nil =>
    refine Eventually.of_forall fun N a r => ?_
    simp only [List.map_nil,List.sum_nil,Nat.cast_zero,zero_div,mul_zero,zero_add]
    exact mul_nonneg (add_nonneg a.kn zero_le_one) e.le
  | cons x xs ih =>
    filter_upwards [item_le h (sub x (by simp)) f d (half_pos e),
      ih (fun k hk => sub k (List.mem_cons_of_mem _ hk)) (half_pos e)] with N q p
    intro a r
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact (add_le_add (q a r) (p a r)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem mixed_bound (h : u ∈ models) (f : ClassLimits u v) (d : Distribution h)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ r : Bool,
      mixed (onRow h a r) u ≤
        a.K * (slices u v u.nodes 0 / 1.00934) + (a.K+1)*ε := by
  have y := valid h
  simp only [Model.valid,Bool.and_eq_true,decide_eq_true_eq] at y
  have z : 0 < totalF u := y.1.1.2.2.2.2.2.2
  filter_upwards [list_mix h f d u.nodes (fun _ q => q) e] with N r
  intro a b
  have q := r a b
  rw [show (u.nodes.map Knot.f).sum = totalF u from rfl,div_self (by positivity)] at q
  rw [mixed_eq]
  exact q.trans_eq (by ring)

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionSide
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model
variable {N b : ℕ} {ij a : Pair} {u : Model.Input}

set_option maxHeartbeats 1000000 in
def arg (r : Bool) (a : Pair) := if r then a.2 else a.1
set_option maxHeartbeats 1000000 in
def orient (r : Bool) (ij : Pair) := if r then ij.swap else ij
set_option maxHeartbeats 1000000 in
def part (N : ℕ) (ij : Pair) (b : ℕ) := (coincident N ij).filter (fun a => a.1 % W=b)
set_option maxHeartbeats 1000000 in
def pairRow (u : Model.Input) (N : ℕ) (r : Bool) (a : Pair) :=
  beta u N (arg r a) * mixture u N (arg (!r) a)
set_option maxHeartbeats 1000000 in
def per (u : Model.Input) (N : ℕ) (ij : Pair) (r : Bool) (b : ℕ) :=
  ∑ a ∈ part N ij b, pairRow u N r a
set_option maxHeartbeats 1000000 in
def pieceSum (u : Model.Input) (N : ℕ) (ij : Pair) :=
  oneInner N weight (Model.model u N) (mixture u N) ij

set_option maxHeartbeats 1000000 in
theorem part_info (v : a ∈ part N ij b) (l : (2:ℕ)^ij.2 ≤ 2^ij.1) :
    a.1 ∈ box N ∧ a.2 ∈ box N ∧ a.1 % W=b ∧ a.2=a.1+Euler.shift ij := by
  obtain ⟨w,e⟩ := mem_filter.mp v
  obtain ⟨x,y⟩ := mem_filter.mp w
  obtain ⟨p,q⟩ := mem_product.mp x
  change a.1+2^ij.1=a.2+2^ij.2 at y
  exact ⟨p,q,e,by unfold Euler.shift;omega⟩

set_option maxHeartbeats 1000000 in
theorem point_id (h : u ∈ models) (q : Row N) (r : Bool) (c : a ∈ part N q.ij q.b) :
    arg r a ∈ (onRow h q r).domain ∧
    (onRow h q r).mate (arg r a) = arg (!r) a := by
  obtain ⟨p,y,e,v⟩ := part_info c q.side
  change a.2 = a.1 + q.d at v
  cases r
  · exact ⟨mem_filter.mpr ⟨p,e⟩,v.symm⟩
  change _ ∧ a.2 - q.d + (q.d-a.2)=a.1
  have s : a.2 % W=(q.b+q.d) % W := by
    rw [v,← e,Nat.mod_add_mod]
  exact ⟨mem_filter.mpr ⟨y,s⟩,by omega⟩

set_option maxHeartbeats 1000000 in
theorem per_le (h : u ∈ models) (q : Row N) (r : Bool) :
    per u N q.ij r q.b ≤ mixed (onRow h q r) u := by
  have inj : Set.InjOn (arg r) (part N q.ij q.b) := by
    intro a ha b hb t
    have x := (part_info ha q.side).2.2.2
    have y := (part_info hb q.side).2.2.2
    apply Prod.ext <;> cases r <;> simp only [arg,Bool.false_eq_true,ite_false,ite_true] at t <;> omega
  let s := onRow h q r
  have maps : (part N q.ij q.b).image (arg r) ⊆ s.domain := by
    intro x hx
    obtain ⟨a,m,rfl⟩ := mem_image.mp hx
    exact (point_id h q r m).1
  have g := sum_le_sum_of_subset_of_nonneg (f:=fun x => s.f x * mixture u N (s.mate x)) maps
    (fun i _ _ => mul_nonneg (s.nn i) (support_model (valid h) N _).1)
  rw [sum_image inj] at g
  refine le_trans (le_of_eq ?_) g
  apply sum_congr rfl
  intro a ha
  change pairRow u N r a = beta u N (arg r a) * mixture u N ((onRow h q r).mate (arg r a))
  rw [(point_id h q r ha).2]
  rfl

set_option maxHeartbeats 1000000 in
theorem orient_sum (u : Model.Input) (N : ℕ) (ij : Pair) (r : Bool) :
    pieceSum u N (orient r ij) = ∑ a ∈ coincident N ij,
      oneSide N weight (Model.model u N) (mixture u N) (orient r ij) (orient r a) := by
  cases r
  · rfl
  exact sum_bij' (fun a _ => a.swap) (fun a _ => a.swap)
    (fun a h => swap_coincident (ij:=ij.swap) h) (fun a h => swap_coincident (ij:=ij) h)
    (by intros;rfl) (by intros;rfl) (by intros;rfl)

set_option maxHeartbeats 1000000 in
theorem by_class (u : Model.Input) (N : ℕ) (ij : Pair) (r : Bool) :
    pieceSum u N (orient r ij) = PrimeTransfer.weighted (per u N ij r) ij := by
  have p (a : Pair) (_ : a ∈ coincident N ij) : a.1 % W ∈ range W :=
    mem_range.mpr (Nat.mod_lt _ W_pos)
  rw [orient_sum,←sum_fiberwise_of_maps_to p,PrimeTransfer.weighted]
  apply sum_congr rfl
  intro b hb
  rw [per,mul_sum]
  apply sum_congr rfl
  intro a ha
  obtain ⟨z,y⟩ := mem_filter.mp ha
  have e : a.1 + 2^ij.1 = a.2 + 2^ij.2 := (mem_filter.mp z).2
  have m : a.1 ≡ b [MOD W] := by rw [Nat.ModEq,y,Nat.mod_eq_of_lt (mem_range.mp hb)]
  have w := weight_period (m.add_right (2^ij.1))
  cases r <;> simp only [arg,orient,Bool.false_eq_true,ite_true,ite_false,
    pairRow,beta,oneSide,Prod.fst_swap,Prod.snd_swap,Bool.not_true,Bool.not_false,←e,w] <;> ring

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionUnits
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model
variable {N b : ℕ} {ij : Pair} {u : Model.Input} {v : Knot → ℝ}

set_option maxHeartbeats 1000000 in
def Units (u : Model.Input) (N : ℕ) :=
  ∀ x ∈ box N, ¬ x.Coprime W →
    Model.model u N x = 0 ∧ mixture u N x = 0

set_option maxHeartbeats 1000000 in
theorem unit_support (h : u ∈ models) : ∀ᶠ N : ℕ in atTop, Units u N := by
  filter_upwards [(pow_top ep).eventually_ge_atTop W,eventually_gt_atTop 1] with N t n
  intro x hx f
  obtain ⟨p,q,d,g⟩ := Nat.Prime.not_coprime_iff_dvd.mp f
  have s : (p:ℝ) ≤ (N:ℝ)^η := (Nat.cast_le.mpr (Nat.le_of_dvd W_pos g)).trans t
  have z (k : Knot) (b : k ∈ u.nodes) : ¬rough N u.M k.q x := by
    intro y
    exact excludes h n q y (((loc_le n q η).mpr s).trans (cap_ok h b).1) d
  have m : mixture u N x = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨k,b,rfl⟩ := List.mem_map.mp ha
    exact ite_eq_right (z _ b)
  exact ⟨(support_model (valid h) N _).2 m,m⟩

set_option maxHeartbeats 1000000 in
theorem congr_unit {x y : ℕ} (p : x ≡ y [MOD W]) : x.Coprime W ↔ y.Coprime W := by
  rw [←cop_mod x,←cop_mod y,show x % W=y % W from p]

set_option maxHeartbeats 1000000 in
theorem vanish (z : Units u N) (l : (2:ℕ)^ij.2 ≤ 2^ij.1) (r : Bool)
    (b₀ : b ∈ range W) (d : ¬ (b.Coprime W ∧ (b+Euler.shift ij).Coprime W)) :
    per u N ij r b = 0 := by
  apply sum_eq_zero
  intro a w
  obtain ⟨p,q,e,v⟩ := part_info w l
  have y : a.1 ≡ b [MOD W] := by rw [Nat.ModEq,e,Nat.mod_eq_of_lt (mem_range.mp b₀)]
  have t : ¬ (a.1.Coprime W ∧ a.2.Coprime W) := by
    rw [v,congr_unit y,congr_unit (y.add_right _)]
    exact d
  by_cases j : a.1.Coprime W
  · obtain ⟨i,k⟩ := z a.2 q (fun x => t ⟨j,x⟩)
    cases r <;>simp [pairRow,beta,arg,i,k]
  obtain ⟨i,k⟩ := z a.1 p j
  cases r <;> simp [pairRow,beta,arg,i,k]

set_option maxHeartbeats 1000000 in
def rate (u : Model.Input) (v : Knot → ℝ) := slices u v u.nodes 0 / 1.00934

set_option maxHeartbeats 1000000 in
theorem class_bound (h : u ∈ models) (f : ClassLimits u v) (d : Distribution h)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N), (2:ℕ)^ij.2 ≤ 2^ij.1 →
      ∀ r : Bool, ∀ b ∈ range W, per u N ij r b ≤
        (rate u v+ε)*Euler.classMain N ij b + ε := by
  have sn := (positive h f).1
  have g : 0 ≤ rate u v := div_nonneg sn (by norm_num)
  filter_upwards [unit_support h,mixed_bound h f d e,eventually_ge_atTop 2] with N z t n
  intro ij hi l r b hb
  by_cases y : b.Coprime W ∧ (b+Euler.shift ij).Coprime W
  · let a : Row N := ⟨ij,b,n,hi,l,hb,y.1,y.2⟩
    have k := (per_le h a r).trans (t a r)
    change per u N ij r b ≤ a.K*rate u v + (a.K+1)*ε at k
    exact k.trans_eq (by change _ = (rate u v+ε)*a.K + ε;ring)
  rw [vanish z l r hb y]
  exact add_nonneg (mul_nonneg (add_nonneg g e.le)
    (center_nn (Euler.positive_shift n hi l).1)) e.le

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionOff
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model
variable {u : Model.Input} {v : Knot → ℝ}

set_option maxHeartbeats 1000000 in
theorem rate_nn (h : u ∈ models) (f : ClassLimits u v) : 0 ≤ rate u v :=
  div_nonneg (positive h f).1 (by norm_num)

set_option maxHeartbeats 1000000 in
theorem pair_bound (h : u ∈ models) (f : ClassLimits u v) (d : Distribution h)
    {δ : ℝ} (e : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N),
      pieceSum u N ij ≤ (rate u v + δ) * gapValue N W weight ij + W*(980000*δ) := by
  have c := add_pos_of_nonneg_of_pos (rate_nn h f) e
  have z := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.11)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (ge_mem_nhds (div_pos e c))
  filter_upwards [class_bound h f d e,Euler.gap_estimate,z] with N q b p
  have dir (ij) (hi : ij ∈ off (cutoff N)) (l : (2:ℕ)^ij.2 ≤ 2^ij.1) (r : Bool) :
      pieceSum u N (orient r ij) ≤
        (rate u v+δ) * directedValue N W weight ij + W*(980000*δ) := by
    rw [by_class,directed_classes _ _ l]
    have s (x : ℕ) (hx : x ∈ range W) :
        weight (x+2^ij.1)^2*per u N ij r x ≤
          (rate u v+δ)*(weight (x+2^ij.1)^2*centerClass N ij x) + 980000*δ := by
      have a := (le_div_iff₀ c).mp ((abs_le.mp (b ij hi l x)).2.trans p)
      have k : per u N ij r x ≤ (rate u v+δ)*centerClass N ij x + 2*δ := by
        linarith only [q ij hi l r x hx,a]
      linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg (weight (x+2^ij.1))),
        mul_le_mul_of_nonneg_right (weightSq (x+2^ij.1)) e.le]
    have w := sum_le_sum s
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range] at w
    exact w
  intro ij hi
  unfold gapValue
  split
  · next l => exact dir ij hi l false
  next l =>
    obtain ⟨m,r⟩ := mem_filter.mp hi
    have w : ij.swap ∈ off (cutoff N) := mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_product.mp m).2,(mem_product.mp m).1⟩,Ne.symm r⟩
    exact dir ij.swap w (le_of_not_ge l) true

set_option maxHeartbeats 1000000 in
theorem off_bound (a : Upper mainOff 1.00934) (h : u ∈ models) (f : ClassLimits u v)
    (d : Distribution h) :
    Upper (fun N => major N (cutoff N) weight (Model.model u N) (mixture u N))
      (slices u v u.nodes 0) := by
  intro ε e
  let j := rate u v
  have y : 0 ≤ j := rate_nn h f
  let δ := min 1 (ε/(W*980000+j+4))
  have t : 0 < δ := by unfold δ;positivity
  have p := (le_div_iff₀ (by positivity : 0 < W*980000+j+4)).mp
    (show δ ≤ ε/(W*980000+j+4) from min_le_right _ _)
  have b : j*1.00934 = slices u v u.nodes 0 := div_mul_cancel₀ _ (by norm_num)
  have l : (j+δ)*(1.00934+δ) + W*(980000*δ) ≤ slices u v u.nodes 0 + ε := by
    have w : δ ≤ 1 := min_le_left _ _
    linarith only [t,b,p,mul_le_mul_of_nonneg_left w t.le]
  have lo : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [(pair_bound h f d t).filter_mono lo,a δ t,
    (cutoff_tendsto.eventually_gt_atTop 0).filter_mono lo] with N r m n
  have q := sum_le_sum r
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at q
  have cs : ((off (cutoff N)).card:ℝ) ≤ (cutoff N:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (by simp)
  refine le_trans (b:=(j+δ)*mainOff N + W*(980000*δ)) ?_
    ((add_le_add (mul_le_mul_of_nonneg_left m (add_nonneg y t.le)) le_rfl).trans l)
  change (∑ ij ∈ off (cutoff N), pieceSum u N ij) / (cutoff N:ℝ)^2 ≤ _
  rw [mainOff,←mul_div_assoc,div_le_iff₀ (by positivity),add_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact q.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right cs (by positivity)).trans_eq (mul_comm _ _)))

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionDiag
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model
variable {u : Model.Input} {v : Knot → ℝ}

set_option maxHeartbeats 1000000 in
theorem cell_upper (h : u ∈ models) (f : ClassLimits u v) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ b ∈ range W,
      (∑ x ∈ cell N b, Model.model u N x ^ 2 / (2*N)) ≤
        (Real.log N/2*(start v u.nodes+δ))*unitDensity W b := by
  apply (eventually_all_finset _).mpr
  intro b hb
  by_cases k : b.Coprime W
  · filter_upwards [(class_mass h f hb k).eventually
      (ge_mem_nhds (show start v u.nodes < start v u.nodes+δ by linarith)),
      eventually_gt_atTop 1] with N t n
    have g : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have z : 0 < (W.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr W_pos)
    have lp := Real.log_pos (by exact_mod_cast n : 1 < (N:ℝ))
    rw [unitDensity,ite_eq_left k,←sum_div]
    refine le_trans (b:=Real.log N/2*(norm N *
      ∑ x ∈ cell N b, Model.model u N x ^ 2)*(1/(W.totient:ℝ))) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by positivity)) (by positivity))
    unfold norm
    field_simp
  filter_upwards [unit_support h] with N t
  rw [unitDensity,ite_eq_right k,mul_zero]
  refine (sum_eq_zero ?_).le
  intro x hx
  obtain ⟨y,e⟩ := mem_filter.mp hx
  have r : ¬x.Coprime W := fun m => k (e ▸ (cop_mod x).mpr m)
  simp [(t x y r).1]

set_option maxHeartbeats 1000000 in
theorem diag_each (h : u ∈ models) (f : ClassLimits u v) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ,
      (∑ x ∈ box N, weight (x+2^i)^2*Model.model u N x ^ 2 / (2*N)) ≤
        (Real.log N/2*(start v u.nodes+δ))*Center.second W weight i := by
  filter_upwards [cell_upper h f d] with N t
  intro i
  have p (x : ℕ) (_ : x ∈ box N) : x % W ∈ range W := mem_range.mpr (Nat.mod_lt _ W_pos)
  rw [←sum_fiberwise_of_maps_to p,Center.second,mul_sum]
  apply sum_le_sum
  intro b hb
  rw [mul_left_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (t b hb) (sq_nonneg (weight (b+2^i))))
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  have r : x ≡ b [MOD W] := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hb)]
    exact (mem_filter.mp hx).2
  rw [weight_period (r.add_right _),mul_div_assoc]

set_option maxHeartbeats 1000000 in
theorem diagonal (a : momentD W weight ≤ 1.32) (h : u ∈ models) (f : ClassLimits u v) :
    Upper (fun n => diag n (cutoff n) weight (Model.model u n))
      ((diagCoeff:ℝ)*start v u.nodes) := by
  intro ε e
  let S := start v u.nodes
  have k : 0 ≤ S := (positive h f).2
  let δ := min 1 (ε/(S+3))
  have dp : 0 < δ := by unfold δ;positivity
  have ep := (le_div_iff₀ (by positivity : 0 < S+3)).mp (show δ ≤ ε/(S+3) from min_le_right _ _)
  have e₁ : δ ≤ 1 := min_le_left _ _
  have r : 0.69315/2*(S+δ)*(1.32+δ) ≤ (diagCoeff:ℝ)*S + ε := by
    norm_num [diagCoeff]
    linarith only [ep,dp,mul_nonneg k dp.le,mul_le_mul_of_nonneg_left e₁ dp.le]
  have lo : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [(diag_each h f dp).filter_mono lo,
    (log_cut (by norm_num : (0:ℝ)<0.000001)).filter_mono lo,
    (second_bound Center.actual W_odd a dp).filter_mono lo,
    (cutoff_tendsto.eventually_gt_atTop 0).filter_mono lo] with N z l t y
  have cp := Nat.cast_nonneg (α:=ℝ) (cutoff N)
  have l₁ : Real.log N ≤ 0.69315 * cutoff N := by
    linarith only [l,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le cp,cp]
  have i := sum_le_sum (s:=box (cutoff N)) (fun j _ => z j)
  rw [←mul_sum] at i
  rw [diag,div_le_iff₀ (by positivity)]
  refine i.trans ?_
  calc
    _ ≤ (0.69315 * cutoff N/2*(S+δ))*((1.32+δ)*cutoff N) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [l₁] : Real.log N/2 ≤
        0.69315 * cutoff N/2) (add_nonneg k dp.le)) t (sum_nonneg fun _ _ => second_nonneg _ _ _)
          (by positivity)
    _ = (0.69315/2*(S+δ)*(1.32+δ))*(cutoff N:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right r (sq_nonneg _)

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionResult
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model

set_option maxHeartbeats 1000000 in
def Histogram (u : Model.Input) := ∃ v, ClassLimits u v ∧ Encloses u v

set_option maxHeartbeats 1000000 in
theorem square (a : Upper mainOff 1.00934) (b : momentD W weight ≤ 1.32)
    {u : Model.Input} (h : u ∈ models) (t : Histogram u) (d : Distribution h) :
    ∃ v, Bridge.SquareRow u v := by
  obtain ⟨v,f,j⟩ := t
  exact ⟨v,j,diagonal b h f,off_bound a h f d⟩

set_option maxHeartbeats 1000000 in
structure Remaining : Prop where
  localFactors : Center.FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  fixed : Density.Input
  companion : ∀ u (h : u ∈ models), Subtable.small u.pos = true → Distribution h
  histogram : ∀ u ∈ models, Subtable.small u.pos = true → Histogram u

set_option maxHeartbeats 1000000 in
theorem existence (hg : PrimitiveGRH) (h : Remaining) : Existence :=
  Transfer.existence hg ⟨h.localFactors,h.diagonal,h.differences,h.fixed,fun u r s =>
    square h.differences h.diagonal r (h.histogram u r s) (h.companion u r s)⟩

end
end R124.Paper.Tree.Companion
end

-- R124Port.RootConv
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1200000 in
def Test (N k : ℕ) (A : ℝ) (f : ℕ → ℂ) :=
  Bounded N A f ∧
    ∀ q : ℕ, 0 < q → q ≤ N → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      InitialBound N k A False (tw f χ)

set_option maxHeartbeats 1200000 in
def Root (F : Seq) := ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
  ∀ᶠ N : ℕ in atTop, Test N k (cost N ε) (F N)

variable {ε A B : ℝ} {N k q : ℕ} {f g : ℕ → ℂ} {F G : Seq}

set_option maxHeartbeats 1200000 in
theorem Test.weaken (h : Test N k A f) (a : A ≤ B) : Test N k B f :=
  ⟨fun _ w => (h.1 _ w).trans a,fun q p l χ c t ht v hv =>
    (h.2 q p l χ c t ht v hv).trans (mul_le_mul_of_nonneg_right a (simple _ _ (by positivity) _))⟩

set_option maxHeartbeats 1200000 in
theorem reduce_cost (j : ℕ) (_a : ε ≤ 1) (e : 0 < ε)
    (h : ∀ᶠ N : ℕ in atTop, Test N k (cost N ε^j) (F N))
    {δ : ℝ} (d : ε*j ≤ δ) :
    ∀ᶠ N : ℕ in atTop, Test N k (cost N δ) (F N) := by
  filter_upwards [h,basic e] with N y r
  apply y.weaken
  rw [cost,cost,← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by linarith [r.1])) d

set_option maxHeartbeats 1200000 in
theorem Root.conv (a : Root F) (b : Root G) : Root (fun n => Wedge.conv (F n) (G n)) := by
  intro δ d k
  let ε := min 1 (δ/6)
  have e : 0 < ε := by unfold ε;positivity
  have i : ε ≤ 1 := min_le_left _ _
  apply reduce_cost 6 i e _ (by norm_num;linarith [show ε ≤ δ/6 from min_le_right _ _])
  filter_upwards [a _ e (k+15),b _ e (k+15),ready e] with N h l y
  obtain ⟨n,hA,z,w,g⟩ := y
  have m : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have r : 1 ≤ cost N ε := by linarith
  have u := zero_lt_one.trans_le r
  refine ⟨fun x hx => (bounded_conv u.le h.1 l.1 g _ hx).trans (pow_le_pow_right₀ r (by decide)),?_⟩
  intro q p qn χ c t ht v hv
  rw [tw_conv]
  have hf : Bounded N N (tw (F N) χ) :=
    fun _ x => (bounded_tw h.1 χ _ x).trans (cost_le m i)
  have hg : Bounded N N (tw (G N) χ) :=
    fun _ x => (bounded_tw l.1 χ _ x).trans (cost_le m i)
  refine (all_boxes (by omega) r (h.2 q p qn χ c) (l.2 q p qn χ c) hf hg _ ht _ hv).trans
    (mul_le_mul_of_nonneg_right ?_ (simple _ _ (by positivity) _))
  have p' := Real.log_nonneg m
  calc
    _ ≤ (cost N ε)^2 * (600*cost N ε*(4*cost N ε)^2) := by gcongr
    _ = 9600*(cost N ε)^5 := by ring
    _ ≤ cost N ε*(cost N ε)^5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem basic_root (h : Regular F) : Root F := by
  intro ε e k
  filter_upwards [h _ e k] with N a
  refine ⟨a.1,fun q p b χ c => ?_⟩
  simpa only [show (χ = 1) = False from eq_false c] using a.2 q p b χ

set_option maxHeartbeats 1200000 in
theorem unit : Root Wedge.unit := basic_root regular_unit

end
end R124.Paper.Roots
end

-- R124Port.RootLinear
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {F G : Seq} {N t k q : ℕ} {b : Prop} {A : ℝ}

set_option maxHeartbeats 1200000 in
theorem Root.congr (h : Root F)
    (u : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ N → F N n = G N n) : Root G := by
  intro ε e k
  filter_upwards [h _ e k,u] with N y w
  refine ⟨fun n hn => ?_,fun q p l χ nc t ht v hv => ?_⟩
  · obtain ⟨a,c⟩ := mem_Ioc.mp hn
    rw [← w _ a c];exact y.1 _ hn
  have r : initial (tw (G N) χ) v t = initial (tw (F N) χ) v t := by
    unfold initial measureBlock
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨a,c⟩ := mem_Icc.mp hn
    simp only [tw,w _ a (c.trans ht)]
  rw [r]
  exact y.2 _ p l χ nc _ ht _ hv

set_option maxHeartbeats 1200000 in
theorem Root.scale (h : Root F) {a : ℕ → ℂ} (v : Slow a) : Root (fun N n => a N * F N n) := by
  intro ε e k
  have d : 0 < ε/2 := by positivity
  filter_upwards [h _ d k,v _ d] with N y w
  have u := (norm_nonneg _).trans w
  rw [← square_cost,sq]
  refine ⟨fun n hn => ?_,fun q p l χ nc t ht x hx => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul w (y.1 _ hn) (norm_nonneg _) u
  simp only [initial,measureBlock,tw,mul_assoc,← mul_sum]
  rw [norm_mul]
  refine mul_le_mul w ?_ (norm_nonneg _) u
  simpa only [initial,measureBlock,tw,mul_assoc] using y.2 q p l χ nc t ht x hx

set_option maxHeartbeats 1200000 in
theorem Root.times (h : Root F) (a : ℂ) : Root (fun N n => a * F N n) :=
  h.scale (constant a)

set_option maxHeartbeats 1200000 in
theorem Root.add (h : Root F) (v : Root G) : Root (fun N n => F N n + G N n) := by
  intro ε e k
  have d : 0 < ε/2 := by positivity
  filter_upwards [h _ d k,v _ d k,basic d] with N y w u
  have p : cost N (ε/2)+cost N (ε/2) ≤ cost N ε := by
    rw [← square_cost (ε:=ε)]
    nlinarith [u.2.1]
  refine ⟨fun n hn => (norm_add_le _ _).trans ((add_le_add (y.1 _ hn) (w.1 _ hn)).trans p),
    fun q r l χ nc t ht x hx => ?_⟩
  simp only [initial,measureBlock,tw,add_mul,sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add (y.2 q r l χ nc t ht x hx)
    (w.2 q r l χ nc t ht x hx)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right p (simple _ _ (by positivity) _)

set_option maxHeartbeats 1200000 in
theorem Root.sub (h : Root F) (v : Root G) : Root (fun N n => F N n - G N n) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (v.times (-1))

set_option maxHeartbeats 1200000 in
theorem zero_root : Root (fun _ _ => 0) := by
  intro ε e k
  filter_upwards [basic e] with N h
  have z : 0 ≤ cost N ε := by linarith [h.2.1]
  refine ⟨by intro i _;simpa,fun q p l χ nc t ht x hx => ?_⟩
  simp only [initial,measureBlock,tw,zero_mul,sum_const_zero,norm_zero]
  exact mul_nonneg z (simple _ _ (by positivity) _)

set_option maxHeartbeats 1200000 in
theorem finite {ι : Type*} (I : Finset ι) (f : ι → Seq) (h : ∀ i ∈ I, Root (f i)) :
    Root (fun N n => ∑ i ∈ I, f i N n) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero_root
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

set_option maxHeartbeats 1200000 in
theorem Root.cut (h : Root F) (r : ℕ → ℕ → Prop)
    (p : ∀ N : ℕ, ∀ i j : ℕ, 0 < i → i ≤ j → r N j → r N i) :
    Root (fun N n => if r N n then F N n else 0) := by
  intro ε e k
  filter_upwards [h _ e k,basic e] with N y z
  have g : 0 ≤ cost N ε := by linarith [z.2.1]
  refine ⟨fun n hn => ?_,fun q a l χ nc t ht x hx => ?_⟩
  · dsimp only
    split
    · exact y.1 _ hn
    simpa
  let i := Nat.findGreatest (r N) t
  have it : i ≤ t := Nat.findGreatest_le _
  have o : (box t).filter (r N) = box i := by
    ext n
    rw [mem_filter]
    simp only [box,mem_Icc]
    refine ⟨fun w => ⟨w.1.1,Nat.le_findGreatest w.1.2 w.2⟩,
      fun w => ⟨⟨w.1,w.2.trans it⟩,?_⟩⟩
    exact p N n i w.1 w.2 (Nat.findGreatest_of_ne_zero (n:=t) rfl (by omega))
  simp only [initial,measureBlock,tw,ite_mul,zero_mul,← sum_filter,o]
  exact (y.2 _ a l χ nc _ (it.trans ht) _ hx).trans (mul_le_mul_of_nonneg_left
    (mono (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_le.mpr it) _ _) g)

set_option maxHeartbeats 1200000 in
theorem Root.after (h : Root F) (r : ℕ → ℕ → Prop)
    (p : ∀ N : ℕ, ∀ i j : ℕ, 0 < i → i ≤ j → r N i → r N j) :
    Root (fun N n => if r N n then F N n else 0) := by
  apply (h.sub (h.cut (fun N n => ¬r N n) (fun N i j a b => mt (p N i j a b)))).congr
  exact Eventually.of_forall fun N n _ _ => by by_cases v : r N n <;>simp [v]

set_option maxHeartbeats 1200000 in
def Poly (v : ℕ → ℝ) := ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, |v N| ≤ (N:ℝ)^k
set_option maxHeartbeats 1200000 in
def tuned (F : Seq) (v : ℕ → ℝ) : Seq := fun N n => F N n * tone (v N) n
variable {v w : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
theorem add_size {x y : ℝ} {i j : ℕ} (p : 2 ≤ N)
    (s : |x| ≤ (N:ℝ)^i) (t : |y| ≤ (N:ℝ)^j) :
    |x+y| ≤ (N:ℝ)^(i+j+1) := by
  have b : 2 ≤ (N:ℝ) := by exact_mod_cast p
  have r : 1 ≤ (N:ℝ) := by linarith
  have a := s.trans (pow_le_pow_right₀ r (Nat.le_add_right i j))
  have c := t.trans (pow_le_pow_right₀ r (Nat.le_add_left j i))
  rw [pow_succ]
  linarith only [a,c,abs_add_le x y,mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ (N:ℝ)^(i+j))]

set_option maxHeartbeats 1200000 in
theorem Poly.add (a : Poly v) (b : Poly w) : Poly (v+w) := by
  obtain ⟨i,r⟩ := a
  obtain ⟨j,t⟩ := b
  refine ⟨i+j+1,?_⟩
  filter_upwards [r,t,eventually_ge_atTop 2] with N p q s
  exact add_size s p q

set_option maxHeartbeats 1200000 in
theorem at_one (x : ℝ) : tone x 1 = 1 := by simp [tone_eq Nat.one_pos]

set_option maxHeartbeats 1200000 in
theorem at_zero (n : ℕ) : tone 0 n = 1 := by simp [tone,Twist.iv]

set_option maxHeartbeats 1200000 in
theorem tone_add {n : ℕ} (p : 0 < n) (x y : ℝ) :
    tone (x+y) n = tone x n * tone y n := by
  rw [tone_eq p,tone_eq p,tone_eq p,←Complex.exp_add]
  congr 1;push_cast;ring

set_option maxHeartbeats 1200000 in
theorem Root.tune (a : Root F) (b : Poly v) : Root (tuned F v) := by
  obtain ⟨i,r⟩ := b
  intro ε e k
  filter_upwards [a _ e (i+k+1),r,eventually_ge_atTop 2] with N u t l
  refine ⟨fun n hn => ?_,fun q p x χ c j hj y hy => ?_⟩
  · rw [tuned,norm_mul,tone_norm (mem_Ioc.mp hn).1,mul_one]
    exact u.1 n hn
  have d : initial (tw (tuned F v N) χ) y j =
      initial (tw (F N) χ) (v N+y) j := by
    unfold initial measureBlock
    refine sum_congr rfl fun n hn => ?_
    rw [tw,tw,tuned,tone_add (mem_Icc.mp hn).1]
    ring
  rw [d]
  simpa only [capsule,ite_false] using
    u.2 _ p x χ c _ hj _ (add_size l t hy)

end
end R124.Paper.Roots
end

-- R124Port.RootSparse
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {A : ℝ} {N t : ℕ} {F G : Seq}

set_option maxHeartbeats 1200000 in
def Small (F : Seq) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Bounded N (cost N ε) (F N)
set_option maxHeartbeats 1200000 in
theorem Root.small (h : Root F) : Small F := fun _ e => (h _ e 0).mono (fun _ a => a.1)
set_option maxHeartbeats 1200000 in
theorem Small.mul (h : Small F) (g : Small G) : Small (fun N n => F N n * G N n) := by
  intro ε e
  filter_upwards [h _ (half_pos e),g _ (half_pos e)] with N r s
  intro x hx
  rw [norm_mul,←square_cost,sq]
  exact mul_le_mul (r _ hx) (s _ hx) (norm_nonneg _) ((norm_nonneg _).trans (r _ hx))

set_option maxHeartbeats 1200000 in
theorem Small.conv (h : Small F) (g : Small G) :
    Small (fun N => Wedge.conv (F N) (G N)) := by
  intro ε e
  have d : 0 < ε/3 := by positivity
  filter_upwards [h _ d,g _ d,card_d d] with N r s t
  have y : cost N ε = (cost N (ε/3))^3 := by
    rw [cost,cost,←Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [y]
  exact bounded_conv (by unfold cost;positivity) r s t

set_option maxHeartbeats 1200000 in
def thick (n : ℕ) := ∀ p m : ℕ, p.Prime → p*m=n → p ∣ m

set_option maxHeartbeats 1200000 in
theorem thick_cover {n : ℕ} (p : 0 < n) (c : thick n) :
    ∃ a b, 0 < b ∧ b^2*a=n ∧ a ∣ b := by
  obtain ⟨a,b,ap,bp,e,s⟩ := Nat.sq_mul_squarefree_of_pos p
  refine ⟨a,b,bp,e,?_⟩
  rw [←Nat.prod_primeFactors_of_squarefree s,Nat.prod_primeFactors_dvd_iff bp.ne']
  intro q h
  obtain ⟨k,d,_⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨m,mh⟩ := d
  have v : q ∣ b^2*m := c q _ k (by rw [←e,mh];ring)
  refine Nat.mem_primeFactors.mpr ⟨k,?_,bp.ne'⟩
  rcases k.dvd_mul.mp v with t|t
  · exact k.dvd_of_dvd_pow t
  exact (Nat.squarefree_iff_prime_squarefree.mp s q k
    (mh.symm ▸ (mul_dvd_mul_left q t))).elim

set_option maxHeartbeats 1200000 in
theorem thick_size (h : ∀ q : ℕ, 0 < q → q ≤ N → (#q.divisors:ℝ) ≤ A)
    (p : 0 ≤ A) (l : t ≤ N) :
    (#{n ∈ box t | thick n} : ℝ) ≤ √(t:ℝ) * A := by
  let L (d : ℕ) := d.divisors.image (fun m => d^2*m)
  have y : {n ∈ box t | thick n} ⊆ (box t.sqrt).biUnion L := by
    intro n hn
    obtain ⟨b,c⟩ := mem_filter.mp hn
    obtain ⟨a,d,dp,m,e⟩ := thick_cover (mem_Icc.mp b).1 c
    have ap := Nat.pos_of_dvd_of_pos e dp
    refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨dp,Nat.le_sqrt.mpr ?_⟩,
      mem_image.mpr ⟨a,Nat.mem_divisors.mpr ⟨e,dp.ne'⟩,m⟩⟩
    rw [←sq]
    exact (Nat.le_mul_of_pos_right _ ap).trans (m.le.trans (mem_Icc.mp b).2)
  have z : (t.sqrt:ℝ) ≤ √(t:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.sqrt_le t
  refine (Nat.cast_le.mpr ((card_le_card y).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ A ?_).trans ?_
  · intro d hd
    obtain ⟨r,w⟩ := mem_Icc.mp hd
    exact (Nat.cast_le.mpr card_image_le).trans (h d r (w.trans ((Nat.sqrt_le_self t).trans l)))
  rw [nsmul_eq_mul,card_box]
  exact mul_le_mul_of_nonneg_right z p

set_option maxHeartbeats 1200000 in
theorem sparse (h : Small F) (s : ∀ᶠ N : ℕ in atTop,
    ∀ p m : ℕ, p.Prime → ¬p ∣ m → F N (p*m) = 0) : Root F := by
  intro ε e k
  filter_upwards [h _ e,h _ (half_pos e),s,card_d (half_pos e)] with N a b v d
  refine ⟨a,fun q _ _ χ _ t l w _ => ?_⟩
  let I := {n ∈ box t | thick n}
  have r : ∑ n ∈ I, tw (F N) χ n * tone w n = initial (tw (F N) χ) w t := by
    refine sum_subset (filter_subset _ _) ?_
    intro n hn m
    have i : ¬thick n := fun c => m (mem_filter.mpr ⟨hn,c⟩)
    simp only [thick,not_forall] at i
    obtain ⟨p,m',g,f,u⟩ := i
    rw [←f,tw,v _ _ g u,zero_mul,zero_mul]
  have cp : 0 ≤ cost N (ε/2) := by unfold cost;positivity
  rw [←r]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (cost N (ε/2)) ?_).trans ?_)
  · intro n hn
    obtain ⟨p,x⟩ := mem_Icc.mp (mem_filter.mp hn).1
    rw [norm_mul,tone_norm p,mul_one]
    exact bounded_tw b χ n (mem_Ioc.mpr ⟨p,x.trans l⟩)
  rw [nsmul_eq_mul,←square_cost (ε:=ε)]
  simp only [capsule,ite_false,add_zero]
  exact (mul_le_mul_of_nonneg_right (thick_size d cp l) cp).trans_eq (by ring)

end
end R124.Paper.Roots
end

-- R124Port.RootCompare
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1200000 in
abbrev AF := ArithmeticFunction ℂ
set_option maxHeartbeats 1200000 in
abbrev RootFamily := ℕ → AF
set_option maxHeartbeats 1200000 in
def unpack (A : RootFamily) : Seq := fun n => A n
set_option maxHeartbeats 1200000 in
def AFRoot (A : RootFamily) := Root (unpack A)
set_option maxHeartbeats 1200000 in
def Multi (A : RootFamily) := ∀ n, (A n).IsMultiplicative

variable {A B C F G : RootFamily}

set_option maxHeartbeats 1200000 in
theorem coeff_mul (a b : AF) (n : ℕ) :
    (a*b) n = conv a b n := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d k => a d * b k)]
  rfl

set_option maxHeartbeats 1200000 in
theorem prime_mul {f g : AF} (a : f.IsMultiplicative) (b : g.IsMultiplicative)
    {p : ℕ} (h : p.Prime) : (f*g) p = f p + g p := by
  rw [coeff_mul,conv,h.divisors,sum_insert (by simp [h.ne_one.symm]),sum_singleton,
    Nat.div_one,Nat.div_self h.pos,a.map_one,b.map_one,one_mul,mul_one,add_comm]

set_option maxHeartbeats 1200000 in
theorem Multi.mul (h : Multi A) (g : Multi B) : Multi (A*B) := fun n => (h n).mul (g n)

set_option maxHeartbeats 1200000 in
theorem AFRoot.mul (a : AFRoot A) (b : AFRoot B) : AFRoot (A*B) := by
  apply (Root.conv a b).congr
  exact Eventually.of_forall fun N n _ _ => (coeff_mul _ _ _).symm

set_option maxHeartbeats 1200000 in
theorem AFRoot.compare (a : AFRoot A) (b : AFRoot B) (i : A*B=1)
    (ma : Multi A) (mb : Multi B) (mf : Multi F) (hf : Small (unpack F))
    (p : ∀ N r, Nat.Prime r → F N r = A N r) :
    AFRoot F := by
  have h : Small (unpack (F*B)) := by
    have t : unpack (F*B) = fun N => conv (unpack F N) (unpack B N) := by
      funext N n
      exact coeff_mul _ _ _
    rw [t]
    exact hf.conv (Root.small b)
  have g : AFRoot (F*B) := by
    apply sparse h
    refine Eventually.of_forall fun N r m w s => ?_
    change (F N * B N) (r*m) = 0
    rw [((mf N).mul (mb N)).map_mul_of_coprime (w.coprime_iff_not_dvd.mpr s),
      prime_mul (mf N) (mb N) w,p N r w,←prime_mul (ma N) (mb N) w]
    have e : A N * B N = 1 := congrFun i N
    rw [e,ArithmeticFunction.one_apply,ite_eq_right w.ne_one,zero_mul]
  have t := g.mul a
  rw [mul_assoc,mul_comm B A,i,mul_one] at t
  exact t

end
end R124.Paper.Roots
end

-- R124Port.RootLift
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open ArithmeticFunction Model
variable {M q n d p : ℕ} {v w : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
def lift (M q : ℕ) (v : ℕ → ℝ) (f : AF) : RootFamily := fun N =>
  ⟨fun n => if rough N M q n then f n * tone (v N) n else 0,by simp⟩

set_option maxHeartbeats 1200000 in
theorem lift_apply (M q : ℕ) (v : ℕ → ℝ) (f : AF) (N n : ℕ) :
    lift M q v f N n = if rough N M q n then f n*tone (v N) n else 0 := rfl

set_option maxHeartbeats 1200000 in
theorem lift_one (M q : ℕ) (v : ℕ → ℝ) : lift M q v 1 = 1 := by
  funext N
  apply ArithmeticFunction.ext
  intro n
  change lift M q v 1 N n = (1:AF) n
  by_cases r : n=1
  · simp [lift_apply,r,rough,at_one]
  simp [lift_apply,r]

set_option maxHeartbeats 1200000 in
theorem lift_product {N a b : ℕ} (pa : 0 < a) (pb : 0 < b) (M q : ℕ) (v : ℕ → ℝ)
    (f g : AF) :
    lift M q v f N a * lift M q v g N b =
      if rough N M q (a*b) then f a * g b * tone (v N) (a*b) else 0 := by
  simp only [lift_apply,both pa pb,tone_mul pa pb]
  by_cases x : rough N M q a <;> by_cases y : rough N M q b <;> simp [x,y]
  ring

set_option maxHeartbeats 1200000 in
theorem lift_mul (M q : ℕ) (v : ℕ → ℝ) (f g : AF) :
    lift M q v (f*g) = lift M q v f * lift M q v g := by
  funext N
  apply ArithmeticFunction.ext
  intro n
  change lift M q v (f*g) N n = (lift M q v f N * lift M q v g N) n
  rw [lift_apply,coeff_mul,coeff_mul,conv,conv,sum_mul]
  have r (d : ℕ) (hd : d ∈ n.divisors) :
      lift M q v f N d * lift M q v g N (n/d) =
        if rough N M q n then f d * g (n/d) * tone (v N) n else 0 := by
    have a := Nat.pos_of_mem_divisors hd
    have b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1) a
    rw [lift_product a b,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  rw [sum_congr rfl r]
  split_ifs <;>simp

set_option maxHeartbeats 1200000 in
theorem lift_multi (M q : ℕ) (v : ℕ → ℝ) {f : AF} (t : f.IsMultiplicative) :
    Multi (lift M q v f) := by
  intro N
  refine ⟨by simp [lift_apply,rough,at_one,t.map_one],?_⟩
  intro a b h
  rcases a.eq_zero_or_pos with rfl|p
  · simp
  rcases b.eq_zero_or_pos with rfl|r
  · simp
  rw [lift_product p r,lift_apply,t.map_mul_of_coprime h]

set_option maxHeartbeats 1200000 in
def neg (M q : ℕ) (v : ℕ → ℝ) := lift M q v (moebius : AF)
set_option maxHeartbeats 1200000 in
def pos (M q : ℕ) (v : ℕ → ℝ) := lift M q v (zeta : AF)

set_option maxHeartbeats 1200000 in
theorem cancel (M q : ℕ) (v : ℕ → ℝ) : neg M q v * pos M q v = 1 := by
  rw [neg,pos,←lift_mul,coe_moebius_mul_coe_zeta,lift_one]

set_option maxHeartbeats 1200000 in
theorem pos_m (M q : ℕ) (v : ℕ → ℝ) : Multi (pos M q v) :=
  lift_multi _ _ _ isMultiplicative_zeta.natCast
set_option maxHeartbeats 1200000 in
theorem neg_m (M q : ℕ) (v : ℕ → ℝ) : Multi (neg M q v) :=
  lift_multi _ _ _ isMultiplicative_moebius.intCast

set_option maxHeartbeats 1200000 in
theorem pos_at (M q : ℕ) (v : ℕ → ℝ) (N : ℕ) (a : 0 < n) :
    pos M q v N n = if rough N M q n then tone (v N) n else 0 := by
  simp [pos,lift_apply,zeta_apply,a.ne']

set_option maxHeartbeats 1200000 in
theorem neg_at (M q : ℕ) (v : ℕ → ℝ) (N n : ℕ) :
    neg M q v N n = if rough N M q n then mob n * tone (v N) n else 0 := rfl

set_option maxHeartbeats 1200000 in
theorem neg_p (M q : ℕ) (v : ℕ → ℝ) (N : ℕ) (a : Nat.Prime p) :
    neg M q v N p = -pos M q v N p := by
  simp [neg_at,pos_at _ _ _ _ a.pos,mob,moebius_apply_prime a]
  split <;>simp

set_option maxHeartbeats 1200000 in
theorem pos_root (hg : Center.PrimitiveGRH) (m : 0 < M) (b : 0 < q)
    (a : Poly v) : AFRoot (pos M q v) := by
  apply ((basic_root (regular_plain hg m b)).tune a).congr
  refine Eventually.of_forall fun N i p _ => ?_
  rw [unpack,pos_at _ _ _ _ p,tuned,plain,filtered]
  split <;>simp

set_option maxHeartbeats 1200000 in
theorem neg_root (hg : Center.PrimitiveGRH) (m : 0 < M) (b : 0 < q)
    (a : Poly v) : AFRoot (neg M q v) := by
  apply ((basic_root (regular_signed hg m b)).tune a).congr
  refine Eventually.of_forall fun N i _ _ => ?_
  rw [unpack,neg_at,tuned,Wedge.signed,filtered]
  split <;>simp

end
end R124.Paper.Roots
end

-- R124Port.RootPair
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Model
variable {M q n : ℕ} {v w : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
theorem poly_zero : Poly 0 := ⟨0,Eventually.of_forall fun _ => by simp⟩

set_option maxHeartbeats 1200000 in
def pair (M q : ℕ) (v w : ℕ → ℝ) : RootFamily :=
  fun N => ((neg M q v * pos M q 0) N).pmul ((neg M q w * pos M q 0) N)

set_option maxHeartbeats 1200000 in
theorem pair_root (hg : Center.PrimitiveGRH) (m : 0 < M) (b : 0 < q)
    (a : Poly v) (c : Poly w) : AFRoot (pair M q v w) := by
  have pr := fun {y} (h : Poly y) => pos_root hg m b h
  have br := fun {y} (h : Poly y) => neg_root hg m b h
  have G := (br a).mul (pr poly_zero)
  have H := (br c).mul (pr poly_zero)
  apply AFRoot.compare (G.mul ((br c).mul (pr (a.add c))))
    (((pr a).mul (br poly_zero)).mul ((pr c).mul (br (a.add c))))
  · rw [mul_mul_mul_comm,mul_mul_mul_comm (neg M q v),cancel,mul_comm (pos M q 0),
      cancel,mul_mul_mul_comm (neg M q w),cancel,mul_comm (pos M q (v+w)),cancel]
    simp
  · exact ((neg_m _ _ _).mul (pos_m _ _ _)).mul ((neg_m _ _ _).mul (pos_m _ _ _))
  · exact ((pos_m _ _ _).mul (neg_m _ _ _)).mul ((pos_m _ _ _).mul (neg_m _ _ _))
  · exact fun N => (((neg_m M q v).mul (pos_m M q 0)) N).pmul
      (((neg_m M q w).mul (pos_m M q 0)) N)
  · exact (Root.small G).mul (Root.small H)
  intro N p d
  simp only [pair,ArithmeticFunction.pmul_apply,Pi.mul_apply]
  rw [prime_mul ((neg_m M q v N).mul (pos_m M q 0 N))
      ((neg_m M q w N).mul (pos_m M q (v+w) N)) d]
  simp only [prime_mul (neg_m M q _ N) (pos_m M q _ N) d,
    neg_p _ _ _ _ d,pos_at _ _ _ _ d.pos,Pi.zero_apply,Pi.add_apply,at_zero,tone_add d.pos]
  split <;>ring

set_option maxHeartbeats 1200000 in
def score (r : ℝ) (n : ℕ) := ∑ d ∈ n.divisors, mob d*tone r d

set_option maxHeartbeats 1200000 in
theorem single_at (M q : ℕ) (v : ℕ → ℝ) (N : ℕ) (p : 0 < n) :
    (neg M q v * pos M q 0) N n =
      if rough N M q n then score (v N) n else 0 := by
  rw [Pi.mul_apply,coeff_mul,conv]
  have s (d : ℕ) (hd : d ∈ n.divisors) :
      neg M q v N d * pos M q 0 N (n/d) =
        if rough N M q n then mob d*tone (v N) d else 0 := by
    have y := Nat.pos_of_mem_divisors hd
    have t := Nat.div_pos (Nat.le_of_dvd p (Nat.mem_divisors.mp hd).1) y
    simp only [neg_at,pos_at _ _ _ _ t,Pi.zero_apply,at_zero,split_factors p hd]
    by_cases a : rough N M q d <;> by_cases c : rough N M q (n/d) <;> simp [a,c]
  rw [sum_congr rfl s]
  split <;>simp [score]

set_option maxHeartbeats 1200000 in
theorem scores (hg : Center.PrimitiveGRH) (m : 0 < M) (b : 0 < q)
    (a : Poly v) (c : Poly w) : Root (fun N n =>
      if rough N M q n then score (v N) n * score (w N) n else 0) := by
  apply (Root.congr (pair_root hg m b a c))
  refine Eventually.of_forall fun N i p _ => ?_
  rw [unpack,pair,ArithmeticFunction.pmul_apply,single_at _ _ _ _ p,single_at _ _ _ _ p]
  split <;>simp

end
end R124.Paper.Roots
end

-- R124Port.RootGate
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {N d t i j : ℕ}

set_option maxHeartbeats 1200000 in
def mark (N : ℕ) (x : ℝ) := 1/4 + Real.log x/4/N
set_option maxHeartbeats 1200000 in
def freq (N : ℕ) (k : ℤ) : ℝ := k*Real.pi/2/N
set_option maxHeartbeats 1200000 in
def wall (t n : ℕ) : ℂ := if n ≤ t then 1 else 0
set_option maxHeartbeats 1200000 in
def wide (N t : ℕ) := cutoffAt (slots N) (mark N (t+1/2))
set_option maxHeartbeats 1200000 in
def proxy (N t d : ℕ) := (value (slots N) (wide N t) (mark N d) : ℂ)

set_option maxHeartbeats 1200000 in
theorem gate_value (v : 0 < N) (h : d ∈ box N) :
    step (mark N d) (mark N (t+1/2)) = wall t d := by
  have p := (mem_Icc.mp h).1
  have y : (0:ℝ) < N := by positivity
  have c : mark N d ≤ mark N (t+1/2) ↔ d ≤ t := by
    rw [mark,mark,add_le_add_iff_left,div_le_div_iff_of_pos_right y,
      div_le_div_iff_of_pos_right (by norm_num),Real.log_le_log_iff (by positivity) (by positivity)]
    constructor
    · intro r
      by_contra! e
      linarith only [r,show (t:ℝ)+1 ≤ d by exact_mod_cast e]
    exact fun z => by linarith only [show (d:ℝ) ≤ t by exact_mod_cast z]
  simp only [step,wall,c]

set_option maxHeartbeats 1200000 in
theorem gate_near (v : 8 ≤ N) (l : t ≤ N) (h : d ∈ box N) :
    ‖proxy N t d - wall t d‖ ≤ 1/(4*(N:ℝ)) := by
  have n : (8:ℝ) ≤ N := by exact_mod_cast v
  have p : 0 < N := by omega
  obtain ⟨u,x⟩ := mem_Icc.mp h
  have z : (0:ℝ) < N := by positivity
  have g : 1/4 ≤ mark N d := le_add_of_nonneg_right (div_nonneg
    (div_nonneg (Real.log_nonneg (by exact_mod_cast u)) (by norm_num)) z.le)
  have a : mark N d ≤ 3/4 := by
    have e : Real.log d / 4 / (N:ℝ) ≤ 1/2 := by
      rw [div_le_iff₀ z]
      linarith [Real.log_le_self (by positivity : 0 ≤ (d:ℝ)),show (d:ℝ) ≤ N by exact_mod_cast x]
    unfold mark;linarith
  have m : 1/(16*(N:ℝ)^2)/N ≤ |mark N d-mark N (t+1/2)| := by
    have r := gap_nat (M:=1) (L:=1) p l u x Nat.one_pos p
    convert div_le_div_of_nonneg_right r z.le using 1
    simp only [marker,mark,Nat.cast_one,mul_one,Real.log_one,sub_zero]
    rw [← abs_of_pos z,←abs_div,abs_of_pos z]
    congr 1
    ring
  have e : 1/(16*(N:ℝ)^2)/N ≤ 1/4 := by
    rw [div_le_iff₀ z,div_le_iff₀ (by positivity)]
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) n 3
    linarith only [q]
  rw [proxy,wide,←gate_value p h]
  refine (approximation (show 0 < slots N by unfold slots;positivity) (by positivity) g a e m).trans ?_
  rw [slots,Nat.cast_pow]
  field_simp
  have w := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) n 7
  linarith only [w]

set_option maxHeartbeats 1200000 in
theorem wave (N : ℕ) (k : ℤ) {n : ℕ} (p : 0 < n) :
    osc k (mark N n) = osc k (1/4) * tone (freq N k) n := by
  rw [tone_eq p,mark,freq,osc,osc,←Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem size_freq (p : 8 ≤ N) (a : i ∈ range (slots N)) (b : j ∈ range (slots N)) :
    |freq N (i-j)| ≤ (N:ℝ)^14 := by
  have n : (8:ℝ) ≤ N := by exact_mod_cast p
  have c : |(i:ℝ)-j| ≤ (N:ℝ)^14 := by
    have x : (i:ℝ) < (N:ℝ)^14 := by exact_mod_cast mem_range.mp a
    have y : (j:ℝ) < (N:ℝ)^14 := by exact_mod_cast mem_range.mp b
    rw [abs_le];constructor <;>linarith [Nat.cast_nonneg (α:=ℝ) i, Nat.cast_nonneg (α:=ℝ) j]
  unfold freq
  push_cast
  rw [abs_div,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by linarith : (0:ℝ)<N),div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul c Real.pi_lt_four.le Real.pi_pos.le (by positivity),
    mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ (N:ℝ)^14),
    show 0 ≤ (N:ℝ)^14 by positivity]

end
end R124.Paper.Roots
end

-- R124Port.RootWall
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1200000 in
abbrev Wave := ℕ → ℂ
set_option maxHeartbeats 1200000 in
abbrev Probe := Wave →ₗ[ℂ] ℂ
set_option maxHeartbeats 1200000 in
def Local (N : ℕ) (L : Probe) := ∀ f g, (∀ d ∈ box N, f d = g d) → L f=L g
variable {L : Probe} {N j : ℕ} {A : ℝ}

set_option maxHeartbeats 1200000 in
theorem shape (h : Local N L) (f : Wave) :
    L f = ∑ i ∈ box N, f i*(L (wall i)-L (wall (i-1))) := by
  calc
    _ = L (∑ i ∈ box N, f i • (wall i - wall (i-1))) := by
      apply h
      intro d hd
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      rw [sum_eq_single_of_mem d hd]
      · simp [wall,show ¬d ≤ d-1 by have := (mem_Icc.mp hd).1;omega]
      intro b _ ne
      by_cases v : d ≤ b
      · simp [wall,v,show d ≤ b-1 by omega]
      simp [wall,v,show ¬d ≤ b-1 by omega]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,map_sub]

set_option maxHeartbeats 1200000 in
theorem close_proxy (h : Local N L) (n : 8 ≤ N)
    (m : ∀ i, i ≤ N → ‖L (wall i)‖ ≤ A) (a : j ≤ N) :
    ‖L (proxy N j) - L (wall j)‖ ≤ A/2 := by
  have p : 0 ≤ A := (norm_nonneg _).trans (m 0 (Nat.zero_le _))
  have c : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [←map_sub,shape h]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1/(4*(N:ℝ))*(A+A)) ?_).trans ?_)
  · intro d hd
    have t := (mem_Icc.mp hd).2
    rw [norm_mul,Pi.sub_apply]
    exact mul_le_mul (gate_near n a hd)
      ((norm_sub_le _ _).trans (add_le_add (m _ t) (m _ (by omega))))
      (norm_nonneg _) (by positivity)
  rw [card_box,nsmul_eq_mul]
  apply le_of_eq
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem fed (h : Local N L) (n : 8 ≤ N) (a : 0 ≤ A)
    (m : ∀ x : ℝ, |x| ≤ (N:ℝ)^14 → ‖L (tone x)‖ ≤ A) (j : ℕ) :
    ‖L (proxy N j)‖ ≤ 12*(1+Real.log (slots N))*A := by
  let s (i k : ℕ) := coef (slots N) (wide N j) (i-k) * osc (i-k) (1/4)
  have e : L (proxy N j) = L (∑ i ∈ range (slots N), ∑ k ∈ range (slots N),
        s i k • tone (freq N (i-k))) := by
    apply h
    intro d hd
    rw [proxy,series]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,s,wave _ _ (mem_Icc.mp hd).1,mul_assoc]
  rw [e,map_sum]
  simp only [map_sum,map_smul,smul_eq_mul]
  have p : 0 < slots N := by
    have u : 0 < N := by omega
    unfold slots;positivity
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_price p
    (show wide N j ≤ 2*slots N from cutoff_le _ _)) a)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  unfold s
  rw [norm_mul,norm_mul,osc_norm,mul_one]
  exact mul_le_mul_of_nonneg_left (m _ (size_freq n hi hk)) (norm_nonneg _)

set_option maxHeartbeats 1200000 in
theorem wall_price (h : Local N L) (n : 8 ≤ N) (a : 0 ≤ A)
    (m : ∀ x : ℝ, |x| ≤ (N:ℝ)^14 → ‖L (tone x)‖ ≤ A) (j : ℕ) (q : j ≤ N) :
    ‖L (wall j)‖ ≤ 24*(1+Real.log (slots N))*A := by
  obtain ⟨i,w,t⟩ := exists_max_image (range (N+1)) (fun d => ‖L (wall d)‖)
    ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have d : ∀ r, r ≤ N → ‖L (wall r)‖ ≤ ‖L (wall i)‖ := fun r u =>
    t r (mem_range.mpr (Nat.lt_succ_iff.mpr u))
  have b := close_proxy h n d (Nat.lt_succ_iff.mp (mem_range.mp w))
  have v := norm_le_norm_sub_add (L (wall i)) (L (proxy N i))
  rw [norm_sub_rev] at b
  linarith only [v,b,d j q,fed h n a m i]

end
end R124.Paper.Roots
end

-- R124Port.RootAction
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1200000 in
abbrev Action := ℕ → Wave →ₗ[ℂ] Wave
set_option maxHeartbeats 1200000 in
def Causal (T : Action) :=
  ∀ N f g, (∀ d ∈ box N, f d=g d) → ∀ n ∈ box N, T N f n=T N g n
set_option maxHeartbeats 1200000 in
def Works (T : Action) := ∀ v, Poly v → Root (fun N => T N (tone (v N)))
variable {N t q k : ℕ} {A : ℝ} {T : Action}

set_option maxHeartbeats 1200000 in
def read (n : ℕ) : Probe where
  toFun f := f n
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

set_option maxHeartbeats 1200000 in
def character (χ : DirichletCharacter ℂ q) (v : ℝ) (t : ℕ) : Probe where
  toFun f := initial (tw f χ) v t
  map_add' := by intros; simp [tw,initial,measureBlock,add_mul,sum_add_distrib]
  map_smul' := by intros; simp [tw,initial,measureBlock,mul_assoc,mul_sum]

set_option maxHeartbeats 1200000 in
theorem query (s : Causal T) (p : Probe) (l : Local N p) : Local N (p.comp (T N)) :=
  fun f g e => l _ _ (s N f g e)

set_option maxHeartbeats 1200000 in
theorem spatial (h : t ∈ box N) : Local N (read t) := fun _ _ v => v t h
set_option maxHeartbeats 1200000 in
theorem spectral (h : t ≤ N) (χ : DirichletCharacter ℂ q) (v : ℝ) :
    Local N (character χ v t) := by
  intro f g l
  change initial (tw f χ) v t = initial (tw g χ) v t
  unfold initial measureBlock
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨b,p⟩ := mem_Icc.mp hn
  rw [tw,tw,l n (mem_Icc.mpr ⟨b,p.trans h⟩)]

set_option maxHeartbeats 1200000 in
theorem wall_test (s : Causal T) (n : 8 ≤ N) (a : 0 ≤ A)
    (m : ∀ x, |x| ≤ (N:ℝ)^14 → Test N k A (T N (tone x))) (l : t ≤ N) :
    Test N k (24*(1+Real.log (slots N))*A) (T N (wall t)) := by
  refine ⟨fun d hd => ?_,fun q r w χ c i u y p => ?_⟩
  · exact wall_price (query s (read d) (spatial (mem_Icc.mpr (mem_Ioc.mp hd)))) n a
      (fun x hx => (m x hx).1 d hd) t l
  rw [mul_assoc]
  exact wall_price (query s (character χ y i) (spectral u χ y)) n
    (mul_nonneg a (simple _ _ (by positivity) _))
    (fun x hx => (m x hx).2 _ r w χ c i u y p) t l

set_option maxHeartbeats 1200000 in
theorem uniform (w : Works T) {ε : ℝ} (e : 0 < ε) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x, |x| ≤ (N:ℝ)^14 → Test N k (cost N ε) (T N (tone x)) := by
  have a (N : ℕ) : ∃ v : ℝ, |v| ≤ (N:ℝ)^14 ∧
      (Test N k (cost N ε) (T N (tone v)) →
        ∀ x, |x| ≤ (N:ℝ)^14 → Test N k (cost N ε) (T N (tone x))) := by
    by_cases h : ∀ x, |x| ≤ (N:ℝ)^14 → Test N k (cost N ε) (T N (tone x))
    · exact ⟨0,by simp,fun _ => h⟩
    push Not at h
    obtain ⟨v,b,g⟩ := h
    exact ⟨v,b,fun y => (g y).elim⟩
  choose v p h using a
  exact (w v ⟨14,Eventually.of_forall p⟩ ε e k).mono h

set_option maxHeartbeats 1200000 in
theorem sharp (s : Causal T) (w : Works T) (t : ℕ → ℕ) (l : ∀ N, t N ≤ N) :
    Root (fun N => T N (wall (t N))) := by
  intro ε e k
  have p : 0 < ε/2 := half_pos e
  filter_upwards [uniform w p k,Dispersion.logSaving 1 p (by norm_num : (0:ℝ)<400),
    eventually_ge_atTop 8] with N h g n
  have u : 0 ≤ cost N (ε/2) := by unfold cost;positivity
  apply (wall_test s n u h (l N)).weaken
  rw [←square_cost (ε:=ε),sq]
  apply mul_le_mul_of_nonneg_right _ u
  simp only [slots,Nat.cast_pow,Real.log_pow,cost]
  have r := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1 < N by omega))
  have a : 1 ≤ Real.log N := by
    have b := Real.log_le_log (by norm_num : (0:ℝ)<2^3)
      (by norm_num;exact_mod_cast n : (2:ℝ)^3 ≤ N)
    rw [Real.log_pow] at b
    norm_num at b
    linarith [Real.log_two_gt_d9]
  norm_num at *
  linarith

end
end R124.Paper.Roots
end

-- R124Port.RootScore
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Model
set_option maxHeartbeats 1200000 in
def Stable (f : Seq) := ∀ T : Action, Causal T → Works T → Root (fun N => T N (f N))

set_option maxHeartbeats 1200000 in
theorem down (r : ℕ → ℕ → Prop)
    (p : ∀ N i j, 0 < i → i ≤ j → r N j → r N i) :
    Stable (fun N n => if r N n then 1 else 0) := by
  intro T h w
  let t := fun N => Nat.findGreatest (r N) N
  apply (sharp h w t (fun N => Nat.findGreatest_le _)).congr
  refine Eventually.of_forall fun N n l u => h _ _ _ ?_ n (mem_Icc.mpr ⟨l,u⟩)
  intro d hd
  obtain ⟨a,b⟩ := mem_Icc.mp hd
  have q : d ≤ t N ↔ r N d := ⟨fun z => p N _ _ a z
    (Nat.findGreatest_of_ne_zero (n:=N) rfl (show t N ≠ 0 by omega)),Nat.le_findGreatest b⟩
  simp only [wall,q]

set_option maxHeartbeats 1200000 in
def single (u : Input) (j : ℕ) : Seq :=
  fun N d => if Nat.log N (d^u.M)=j then entryAt u j else 0

set_option maxHeartbeats 1200000 in
theorem atom (u : Input) (j : ℕ) : Stable (single u j) := by
  intro T h w
  have a := down (fun N d => Nat.log N (d^u.M) ≤ j)
    (fun _ _ _ _ s r => (Nat.log_mono_right (Nat.pow_le_pow_left s _)).trans r) T h w
  have b := down (fun N d => Nat.log N (d^u.M) < j)
    (fun _ _ _ _ s r => lt_of_le_of_lt (Nat.log_mono_right (Nat.pow_le_pow_left s _)) r) T h w
  apply ((a.sub b).times (entryAt u j)).congr
  refine Eventually.of_forall fun N n _ _ => ?_
  have f : single u j N = entryAt u j •
      ((fun d => if Nat.log N (d^u.M) ≤ j then (1:ℂ) else 0) -
      (fun d => if Nat.log N (d^u.M) < j then (1:ℂ) else 0)) := by
    funext d
    simp only [single,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    rcases lt_trichotomy (Nat.log N (d^u.M)) j with v|v|v
    · simp [v,v.le,v.ne]
    · simp [v]
    simp [v.not_ge,v.not_gt,v.ne']
  rw [f,map_smul,map_sub,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  congr! 7

set_option maxHeartbeats 1200000 in
def scoreAt (u : Input) : Seq := fun N d =>
  if d^u.M < N^u.H then entryAt u (Nat.log N (d^u.M)) else 0

set_option maxHeartbeats 1200000 in
theorem score_stable (u : Input) : Stable (scoreAt u) := by
  intro T h w
  apply (finite (range u.H) (fun j N => T N (single u j N))
    (fun j _ => atom u j T h w)).congr
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N p
  intro n v s
  have d : ∀ i ∈ box N, (∑ j ∈ range u.H, single u j N) i = scoreAt u N i := by
    intro i hi
    have y := (mem_Icc.mp hi).1
    simp only [Finset.sum_apply,single,sum_ite_eq,mem_range,scoreAt,Nat.log_lt_iff_lt_pow p
      (pow_ne_zero u.M (Nat.ne_of_gt y))]
  simpa only [map_sum,Finset.sum_apply] using h _ _ _ d n (mem_Icc.mpr ⟨v,s⟩)

set_option maxHeartbeats 1200000 in
def testScore (f : Wave) (n : ℕ) := ∑ d ∈ n.divisors, mob d*f d

set_option maxHeartbeats 1200000 in
def act (M q : ℕ) (b : Seq) : Action := fun N => {
  toFun := fun f n => if rough N M q n then testScore f n * testScore (b N) n else 0
  map_add' := by
    intro f g;funext n
    by_cases a : rough N M q n <;>simp [a,testScore,mul_add,sum_add_distrib,add_mul]
  map_smul' := by
    intro c f;funext n
    by_cases a : rough N M q n <;>simp [a,testScore,mul_left_comm _ c,←mul_sum,mul_assoc] }

set_option maxHeartbeats 1200000 in
theorem reads (M q : ℕ) (b : Seq) : Causal (act M q b) := by
  intro N f g e n h
  obtain ⟨p,l⟩ := mem_Icc.mp h
  have a : testScore f n = testScore g n := by
    refine sum_congr rfl fun d hd => ?_
    rw [e _ (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd p (Nat.mem_divisors.mp hd).1).trans l⟩)]
  simp [act,a]

set_option maxHeartbeats 1200000 in
theorem score_times (hg : Center.PrimitiveGRH) {M q : ℕ} (m : 0 < M) (p : 0 < q)
    {f g : Seq} (a : Stable f) (b : Stable g) :
    Root (fun N n => if rough N M q n then testScore (f N) n * testScore (g N) n else 0) := by
  suffices Works (act M q g) from a _ (reads M q g) this
  intro v hv
  have z : Works (act M q (fun N => tone (v N))) :=
    fun w hw => scores hg m p hw hv
  apply (b _ (reads _ _ _) z).congr
  exact Eventually.of_forall fun N n _ _ => by
    simp only [act,LinearMap.coe_mk,AddHom.coe_mk,mul_comm]

end
end R124.Paper.Roots
end

-- R124Port.RootQuadratic
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Model
variable {M q N n : ℕ} {u : Input} {k : Knot} {F G : Seq}

set_option maxHeartbeats 1200000 in
def hadamard (F : Seq) : Action := fun N => {
  toFun := fun x n => F N n * x n
  map_add' := by intro f g;funext n;simp [mul_add]
  map_smul' := by intro c f;funext n;simp [mul_left_comm] }

set_option maxHeartbeats 1200000 in
theorem Root.stable (h : Root F) (g : Stable G) : Root (fun N n => F N n * G N n) :=
  g (hadamard F) (by intro N f h₁ e i a; simp [hadamard,e i a])
    (fun _ b => h.tune b)

set_option maxHeartbeats 1200000 in
def primeOnly (M q : ℕ) : Seq := fun N n =>
  if rough N M q n then primes N n else 0

set_option maxHeartbeats 1200000 in
theorem prime_only (hg : Center.PrimitiveGRH) (M q : ℕ) : Root (primeOnly M q) := by
  apply ((basic_root (regular_primes hg)).after (fun N n => N^q < n^M)
    (fun _ _ _ _ l k => lt_of_lt_of_le k (Nat.pow_le_pow_left l _))).congr
  refine Eventually.of_forall fun N j _ _ => ?_
  by_cases p : Nat.Prime j
  · simp [primeOnly,primes,rough,p,p.pos,p.ne_one]
  simp [primeOnly,primes,p]

set_option maxHeartbeats 1200000 in
theorem mob_at_prime (p : Nat.Prime n) (f : Wave) :
    testScore f n = f 1 - f n := by
  rw [testScore,p.divisors,sum_insert (by simp [p.ne_one.symm]),sum_singleton]
  simp [mob,ArithmeticFunction.moebius_apply_prime p,sub_eq_add_neg]

set_option maxHeartbeats 1200000 in
theorem score_one (h : u ∈ models) (p : 1 < N) :
    scoreAt u N 1 = entryAt u 0 := by
  have a := Tree.Companion.valid h
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at a
  have v := a.1.1.2.2.1
  have b : 0 < u.H := by omega
  simp [scoreAt,one_lt_pow₀ p b.ne']

set_option maxHeartbeats 1200000 in
theorem score_eq (u : Input) (N n : ℕ) :
    testScore (scoreAt u N) n = (divisorSum u N n:ℂ) := by
  simp only [testScore,divisorSum,sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold scoreAt mob entryAt
  split <;>push_cast <;>ring

set_option maxHeartbeats 1200000 in
def residualSquare (u : Input) (s : ℕ) : Seq := fun N n =>
  if rough N u.M s n then
    (primes N n - testScore (scoreAt u N) n)^2 else 0

set_option maxHeartbeats 1200000 in
theorem residual_root (hg : Center.PrimitiveGRH) (h : u ∈ models)
    (p : 0 < q) : Root (residualSquare u q) := by
  have a := prime_only hg u.M q
  have c := score_stable u
  have v := score_times hg (Wedge.row_member h).1 p c c
  have w := (a.times (1-2*entryAt u 0)).add ((a.stable c).times 2)
  apply (w.add v).congr
  filter_upwards [eventually_gt_atTop 1] with N r
  intro x _ _
  by_cases j : rough N u.M q x
  · by_cases b : x.Prime
    · simp only [residualSquare,primeOnly,ite_eq_left j,primes,ite_eq_left b,
        mob_at_prime b,score_one h r]
      ring
    simp [residualSquare,primeOnly,primes,j,b,sq]
  simp [residualSquare,primeOnly,j]

set_option maxHeartbeats 1200000 in
theorem first_rough (h : u ∈ models) (w : k ∈ u.nodes) (p : 0 < N)
    (v : rough N u.M k.q n) : rough N u.M (firstQ u) n := by
  have y := Tree.Companion.sorted h
  apply Tree.Companion.sub_rough (u:=u) p _ v
  unfold firstQ
  cases e : u.nodes with
  | nil => simp [e] at w
  | cons g gs =>
    unfold Tree.Companion.Sorted at y
    rw [e,List.pairwise_cons] at y
    rw [e,List.mem_cons] at w
    rcases w with rfl|m
    · simp
    exact y.1 k m

set_option maxHeartbeats 1200000 in
theorem component_root (hg : Center.PrimitiveGRH) (h : u ∈ models)
    (w : k ∈ u.nodes) :
    Root (fun N n => (Tree.Companion.component u N n k : ℂ)) := by
  obtain ⟨_,a,_⟩ := Curve.Grid.get _ h _ w
  have v := residual_root (q:=k.q) hg h (by omega)
  apply ((v.scale log_slow).scale log_slow).congr
  filter_upwards [eventually_gt_atTop 0] with N p
  intro x _ _
  by_cases y : rough N u.M k.q x
  · simp only [Tree.Companion.component,residualSquare,ite_eq_left y,
      model,ite_eq_left (first_rough h w p y),score_eq,primes]
    by_cases c : x.Prime <;> simp [c] <;> ring
  simp [Tree.Companion.component,residualSquare,y]

end
end R124.Paper.Roots
end

-- R124Port.RootResult
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Model Tree.Companion
variable {u : Input} {F : Seq} {ε : ℝ}

set_option maxHeartbeats 1200000 in
theorem slices_root (hg : Center.PrimitiveGRH) (h : u ∈ models)
    (l : List Knot) (w : ∀ k ∈ l, k ∈ u.nodes) (a : ℚ) :
    Root (fun N n => (slices u (component u N n) l a : ℂ)) := by
  induction l generalizing a with
  | nil => simpa only [slices,Complex.ofReal_zero] using zero_root
  | cons k ks ih =>
    have w₀ := fun j (hj : j ∈ ks) => w j (List.mem_cons_of_mem _ hj)
    have y : Root (fun N n => (start (component u N n) ks:ℂ)) := by
      cases ks with
      | nil => simpa only [start,Complex.ofReal_zero] using zero_root
      | cons i js => exact component_root hg h (w₀ i (by simp))
    have z := ((component_root hg h (w k (by simp))).sub y).times
      ((1/(a+increment u k):ℚ):ℂ)
    apply (z.add (ih w₀ (a+increment u k))).congr
    refine Eventually.of_forall fun N n _ _ => ?_
    rw [slices]
    push_cast
    ring

set_option maxHeartbeats 1200000 in
def companion (u : Input) : Seq := fun N n =>
  ((model u N n ^ 2 / mixture u N n : ℝ) : ℂ)

set_option maxHeartbeats 1200000 in
theorem companion_root (hg : Center.PrimitiveGRH) (h : u ∈ models) : Root (companion u) := by
  apply (slices_root hg h u.nodes (fun _ y => y) 0).congr
  filter_upwards [eventually_gt_atTop 0] with N p
  intro n _ _
  rw [partition h p]
  rfl

set_option maxHeartbeats 1200000 in
def Cancels (F : Seq) (k : ℕ) (ε : ℝ) := ∀ᶠ N : ℕ in atTop,
  ∀ q : ℕ, 0 < q → q ≤ N → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
  ∀ t : ℕ, t ≤ N → ∀ v : ℝ, |v| ≤ (N:ℝ)^k →
    ‖∑ n ∈ box t, F N n * χ n * ((n:ℂ) ^ Twist.iv v)‖ ≤ (N:ℝ)^ε * √(t:ℝ)

set_option maxHeartbeats 1200000 in
theorem Root.cancels (h : Root F) (k : ℕ) (e : 0 < ε) : Cancels F k ε := by
  filter_upwards [h _ e k] with N t
  intro q p b χ c n l v y
  simpa only [capsule,ite_false,add_zero,initial,measureBlock,tw,tone,Minor.cost] using
    t.2 q p b χ c n l v y

set_option maxHeartbeats 1200000 in
theorem quadratic (hg : Center.PrimitiveGRH) (h : u ∈ models) (k : ℕ) (e : 0 < ε) :
    Cancels (companion u) k ε ∧
      ∀ j ∈ u.nodes, Cancels (fun N n => (component u N n j:ℂ)) k ε :=
  ⟨(companion_root hg h).cancels k e,fun _ v => (component_root hg h v).cancels k e⟩

end
end R124.Paper.Roots
end

-- R124Port.RootAP
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Dispersion Moment
variable {w b q c N t : ℕ} {f : Wave} {A : ℝ}

set_option maxHeartbeats 1200000 in
theorem orthogonal [NeZero q] (h : c ∈ units q) (I : Finset ℕ) (f : Wave) :
    (q.totient:ℂ)*(row I f q c - Dispersion.mean I f q) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((c:ZMod q)⁻¹) * (∑ i ∈ I, f i*χ i) := by
  obtain ⟨l,p⟩ := unit_mem.mp h
  have y := (ZMod.isUnit_iff_coprime c q).mpr p
  have r (i : ℕ) : (c:ZMod q) = ↑i ↔ i % q=c := by
    rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt l,eq_comm]
  have m : (1:DirichletCharacter ℂ q) (c:ZMod q)⁻¹ = 1 := by
    rw [←conj_inv _ y,MulChar.one_apply y,map_one]
  have g (i : ℕ) : (1:DirichletCharacter ℂ q) i = if i.Coprime q then 1 else 0 := by
    by_cases u : i.Coprime q
    · exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr u)).trans (ite_eq_left u).symm
    rw [ite_eq_right u]
    exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp u)
  rw [Finset.sum_erase_eq_sub (mem_univ (1 : DirichletCharacter ℂ q)),m,one_mul,
    row,Dispersion.mean,mul_sub,mul_div_cancel₀ _ (by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne')]
  congr 1
  · simp only [mul_sum]
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun i _ => ?_
    rw [show ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹ * (f i*χ i) =
      f i * ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹ * χ i by
        rw [mul_sum];exact sum_congr rfl fun χ _ => mul_left_comm _ _ _]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ y]
    by_cases v : i % q=c <;> simp [r,v,mul_comm]
  simp only [g,mul_ite,mul_one,mul_zero]

set_option maxHeartbeats 1200000 in
theorem deviation (a : Test N 0 A f) (z : 0 ≤ A) (p : 0 < q) (r : q ≤ N)
    (h : c ∈ units q) (l : t ≤ N) :
    ‖row (box t) f q c - Dispersion.mean (box t) f q‖ ≤ A * √(t:ℝ) := by
  let _ : NeZero q := ⟨p.ne'⟩
  have d := Nat.totient_pos.mpr p
  apply le_of_mul_le_mul_left _ (show 0 < (q.totient:ℝ) by positivity)
  rw [←Complex.norm_natCast,←norm_mul,orthogonal h,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (A*√(t:ℝ)) ?_).trans ?_)
  · intro χ y
    have k := a.2 q p r χ (mem_erase.mp y).1 _ l 0 (by simp)
    simp only [initial,measureBlock,tw,at_zero,mul_one,capsule,ite_false,add_zero] at k
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans k
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr ((card_le_card (erase_subset _ _)).trans_eq
    (card_univ.trans (chars_card _)))

set_option maxHeartbeats 1200000 in
theorem restrict (a : Test N 0 A f) (z : 0 ≤ A) (u : 0 < w) (p : 0 < q) (r : w*q ≤ N)
    (v : b ∈ units w) (h : c ∈ units q) (y : w.Coprime q) (l : t ≤ N) :
    ‖row (box t) (restrictTo w b f) q c - Dispersion.mean (box t) (restrictTo w b f) q‖ ≤
      2 * A * √(t:ℝ) := by
  let X := Dispersion.mean (box t) f (w*q)
  let L := row (box t) (restrictTo w b f) q
  have g (d : ℕ) (hd : d ∈ units q) : ‖L d - X‖ ≤ A*√(t:ℝ) := by
    rw [show L d = _ from lift_row (box t) f u p y v hd]
    exact deviation a z (by positivity) r (lift_mem u p y v hd) l
  have r₀ : (0:ℝ) < #(units q) := by rw [unit_card];exact_mod_cast Nat.totient_pos.mpr p
  have m : ‖Dispersion.mean (box t) (restrictTo w b f) q - X‖ ≤ A*√(t:ℝ) := by
    rw [←row_mean _ _ p]
    change ‖(∑ d ∈ units q, L d)/_ - X‖ ≤ _
    rw [div_sub' (by rw [unit_card];exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr p)) : (#(units q):ℂ) ≠ 0)]
    rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ r₀]
    exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ g).trans_eq (by rw [nsmul_eq_mul,mul_comm]))
  exact (norm_sub_le_norm_sub_add_norm_sub _ X _).trans (by
    rw [norm_sub_rev X]
    linarith only [g c h,m])

end
end R124.Paper.Roots
end

-- R124Port.RootClass
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open R124.Paper.Local Model Tree.Companion Center Moment Dispersion
variable {N b : ℕ} {u : Input} {k : Knot} {v : Knot → ℝ}

set_option maxHeartbeats 1200000 in
def full (u : Input) (N : ℕ) (k : Knot) :=
  (∑ x ∈ box N, component u N x k)/((N:ℝ)*Real.log N)

set_option maxHeartbeats 1200000 in
def Moments (u : Input) (v : Knot → ℝ) :=
  ∀ k ∈ u.nodes, Tendsto (fun N => full u N k) atTop (𝓝 (v k))

set_option maxHeartbeats 1200000 in
theorem hist_gap (hg : PrimitiveGRH) (h : u ∈ models) (w : k ∈ u.nodes) :
    ∀ᶠ N : ℕ in atTop, ∀ b ∈ units W,
      |hist u N b k - full u N k| ≤ W.totient*(N:ℝ)^(-(1/4):ℝ) := by
  have a := (component_root hg h w) (1/4) (by norm_num) 0
  filter_upwards [a,unit_support h,eventually_ge_atTop W,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with N c s y l
  intro b v
  have lp : 1 ≤ Real.log N := l
  have pp : 0 < N := lt_of_lt_of_le W_pos y
  have pn : 0 < (N:ℝ) := by exact_mod_cast pp
  have φp := Nat.totient_pos.mpr W_pos
  let F : Wave := fun i => component u N i k
  have e := deviation c (by unfold Minor.cost;positivity) W_pos y v le_rfl
  have r : row (box N) F W b = ↑(∑ x ∈ cell N b, component u N x k) := by
    rw [row,cell,sum_filter,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp [F]
  have m : Dispersion.mean (box N) F W =
      ((↑((∑ i ∈ box N, component u N i k)/(W.totient:ℝ))):ℂ) := by
    rw [Dispersion.mean,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    by_cases q : i.Coprime W
    · simp [q,F]
    simp [q,component,(s i hi q).1]
  change ‖row (box N) F W b - Dispersion.mean (box N) F W‖ ≤ _ at e
  rw [r,m,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at e
  have x : hist u N b k - full u N k = Tree.Companion.norm N *
      ((∑ i ∈ cell N b, component u N i k) - (∑ i ∈ box N, component u N i k)/(W.totient:ℝ)) := by
    unfold hist full Tree.Companion.norm
    rw [mul_sub,div_mul_eq_mul_div (W.totient:ℝ) _ ((∑ i ∈ box N, component u N i k) / _),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr φp.ne')]
  rw [x,abs_mul,abs_of_nonneg (by unfold Tree.Companion.norm;positivity :
    0 ≤ Tree.Companion.norm N)]
  refine (mul_le_mul_of_nonneg_left e (by unfold Tree.Companion.norm;positivity)).trans ?_
  rw [Tree.Companion.norm,Minor.cost,Real.sqrt_eq_rpow,←Real.rpow_add pn,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have g : (N:ℝ)^((1:ℝ)/4+1/2) = (N:ℝ)^(-(1/4):ℝ)*N := by
    rw [←Real.rpow_add_one pn.ne'];norm_num
  rw [g,←mul_assoc,←mul_assoc]
  exact le_mul_of_one_le_right (by positivity) lp

set_option maxHeartbeats 1200000 in
theorem classes (hg : PrimitiveGRH) (h : u ∈ models) (a : Moments u v) :
    ClassLimits u v := by
  intro k w b t c
  have p := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have z := p.const_mul (W.totient:ℝ)
  rw [mul_zero] at z
  have d : Tendsto (fun N => hist u N b k - full u N k) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ z
    filter_upwards [hist_gap hg h w] with N r
    simpa only [Real.norm_eq_abs,Function.comp_apply] using r b (unit_mem.mpr ⟨mem_range.mp t,c⟩)
  simpa only [sub_add_cancel,zero_add] using d.add (a k w)

set_option maxHeartbeats 1200000 in
theorem progression (hg : PrimitiveGRH) (h : u ∈ models) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → W*q ≤ N → W.Coprime q →
      ∀ b ∈ units W, ∀ c ∈ units q, ∀ t : ℕ, t ≤ N →
        ‖row (box t) (restrictTo W b (companion u N)) q c -
          Dispersion.mean (box t) (restrictTo W b (companion u N)) q‖ ≤ 2*(N:ℝ)^ε*√(t:ℝ) := by
  filter_upwards [companion_root hg h _ e 0] with N z
  exact fun _ p r y _ v _ w _ l => Roots.restrict z (by positivity) W_pos p r v w y l

end
end R124.Paper.Roots
end

-- R124Port.RootSmallLevel
section
namespace R124.Paper.Roots
open Wedge Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open R124.Paper.Local Model Tree.Companion Center Moment Dispersion
variable {u : Input} {F : Seq} {δ : ℝ}

set_option maxHeartbeats 1200000 in
def gap (F : Seq) (N b t q : ℕ) (x : ℕ → ℕ) :=
  row (box t) (restrictTo W b (F N)) q (x q) -
    Dispersion.mean (box t) (restrictTo W b (F N)) q

set_option maxHeartbeats 1200000 in
def admitted (N : ℕ) (δ : ℝ) (Q : Finset ℕ) (x : ℕ → ℕ) :=
  ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-δ) ∧ W.Coprime q ∧ x q ∈ units q

set_option maxHeartbeats 1200000 in
theorem space (d : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-δ) → W*q ≤ N := by
  filter_upwards [(Sift.pow_top (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop W,
    eventually_ge_atTop 1] with N w h
  have g : 1 ≤ (N:ℝ) := by exact_mod_cast h
  intro q r
  have x := r.trans (Real.rpow_le_rpow_of_exponent_le g (by linarith : 1/2-δ ≤ (1:ℝ)/2))
  have z := mul_le_mul w x (Nat.cast_nonneg _) (by positivity)
  change (W:ℝ)*q ≤ (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ) at z
  rw [←Real.rpow_add (by positivity),show (1:ℝ)/2+1/2=1 by norm_num,Real.rpow_one] at z
  exact_mod_cast z

set_option maxHeartbeats 1200000 in
theorem low (h : Root F) (d : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ b ∈ units W, ∀ Q : Finset ℕ, ∀ x t : ℕ → ℕ,
      ∀ w : ℕ → ℂ, admitted N δ Q x → (∀ q ∈ Q, t q ≤ N) →
      (∀ q ∈ Q, ‖w q‖ ≤ (N:ℝ)^(δ/4)) →
      (∑ q ∈ Q, ‖w q * gap F N b (t q) q x‖) ≤ 2*(N:ℝ)^(1-δ/2) := by
  have p : 0 < δ/4 := by positivity
  filter_upwards [h _ p 0,space d,eventually_gt_atTop 0] with N a r z
  intro b hb Q x t w i u m
  have H : Q ⊆ box ⌊(N:ℝ)^((1:ℝ)/2-δ)⌋₊ := by
    intro q v
    exact mem_Icc.mpr ⟨(i q v).1,Nat.le_floor (i q v).2.1⟩
  have c : (#Q:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-δ) := by
    have j := card_le_card H
    rw [card_box] at j
    exact (Nat.cast_le.mpr j).trans (Nat.floor_le (by positivity))
  let U := (N:ℝ)^(δ/4)
  have p' : 0 ≤ U := by unfold U; positivity
  refine (sum_le_card_nsmul _ _ (U*(2*U*√(N:ℝ))) ?_).trans ?_
  · intro q v
    obtain ⟨e,f,g,y⟩ := i q v
    rw [norm_mul]
    exact mul_le_mul (m q v) ((Roots.restrict a p' W_pos e (r q f) hb y g (u q v)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (u q v))) (mul_nonneg (by norm_num) p')))
        (norm_nonneg _) p'
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
  unfold U
  have v : 0 < (N:ℝ) := by positivity
  rw [Real.sqrt_eq_rpow]
  calc
    _ = 2*(((N:ℝ)^(1/2-δ)*(N:ℝ)^(δ/4))*(N:ℝ)^(δ/4)*(N:ℝ)^((1:ℝ)/2)) := by ring
    _ = _ := by rw [←Real.rpow_add v,←Real.rpow_add v,←Real.rpow_add v];congr 2;ring

set_option maxHeartbeats 1200000 in
theorem low_companion (hg : PrimitiveGRH) (h : u ∈ models) (d : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ b ∈ units W, ∀ Q : Finset ℕ, ∀ x t : ℕ → ℕ,
      ∀ w : ℕ → ℂ, admitted N δ Q x → (∀ q ∈ Q, t q ≤ N) →
      (∀ q ∈ Q, ‖w q‖ ≤ (N:ℝ)^(δ/4)) →
      (∑ q ∈ Q, ‖w q * gap (companion u) N b (t q) q x‖) ≤ 2*(N:ℝ)^(1-δ/2) :=
  low (companion_root hg h) d

end
end R124.Paper.Roots
end

-- R124Port.CompanionGcd
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section
open Minor Goldbach GoldbachSmoothing Model Dispersion Moment
variable {N q : ℕ} {A B : ℝ} {f : ℕ → ℂ} {u : Model.Input}

set_option maxHeartbeats 1000000 in
theorem bad_mass (hp : 0 < N) (p : 0 < q) (pb : 0 < B) (h : Bounded N A f) (g : Rough N B f) :
    (∑ i ∈ Ioc 0 N, ‖bad q f i‖) ≤ #q.divisors * ((N:ℝ)/B*A) := by
  have ap : 0 ≤ A := by have := h N (mem_Ioc.mpr ⟨hp,le_rfl⟩);exact (norm_nonneg _).trans this
  let D := q.divisors.filter (fun d : ℕ => B < (d:ℝ))
  have v (n : ℕ) (hn : n ∈ Ioc 0 N) :
      ‖bad q f n‖ ≤ ∑ d ∈ D, if d ∣ n then A else 0 := by
    rw [bad_norm]
    have z : 0 ≤ ∑ d ∈ D, if d ∣ n then A else 0 :=
      sum_nonneg fun i _ => by split <;> positivity
    split
    · simpa using z
    rename_i b
    by_cases e : f n = 0
    · simpa [e] using z
    obtain ⟨d,m,i,j⟩ := Nat.Prime.not_coprime_iff_dvd.mp b
    have u : d ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨j,p.ne'⟩,g n hn e d m i⟩
    exact (h n hn).trans
      (by simpa only [ite_eq_left i] using
        (single_le_sum (f:=fun r => if r ∣ n then A else 0)
          (fun r _ => by split <;> positivity) u))
  apply (sum_le_sum v).trans
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((N:ℝ)/B*A) ?_).trans ?_
  · intro d hd
    have e := (mem_filter.mp hd).2
    rw [← sum_filter,sum_const,nsmul_eq_mul,multiple_size]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) pb e.le)) ap
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)

set_option maxHeartbeats 1000000 in
theorem support_rough (h : u ∈ models) (n : 1 < N) :
    Minor.Rough N ((N:ℝ)^η) (Roots.companion u N) := by
  intro j _ b p a v
  obtain ⟨k,y,c,_⟩ := first_ok h
  by_contra! z
  have t : ¬ rough N u.M (firstQ u) j := by
    rw [c]
    intro f
    exact excludes h n a f (((loc_le n a η).mpr z).trans (cap_ok h y).1) v
  simp [Roots.companion,Model.model,t] at b

set_option maxHeartbeats 1000000 in
theorem box_eq (N : ℕ) : box N = Ioc 0 N := by
  ext i; simp only [box,mem_Icc,mem_Ioc];omega

set_option maxHeartbeats 1000000 in
theorem dropped (hg : PrimitiveGRH) (h : u ∈ models) {α : ℝ} (a : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N → ∀ b : ℕ,
      ‖(∑ i ∈ box N, restrictTo W b (Roots.companion u N) i) -
        (∑ i ∈ box N, if i.Coprime q then restrictTo W b (Roots.companion u N) i else 0)‖ ≤
        (N:ℝ)^α * ((N:ℝ)/(N:ℝ)^η*(N:ℝ)^α) := by
  filter_upwards [eventually_gt_atTop 1,Minor.card_d a,Roots.companion_root hg h _ a 0]
    with N y k z
  intro q p l b
  have pn : 0 < N := by omega
  have e := bad_mass pn p (by positivity : 0 < (N:ℝ)^η) z.1 (support_rough h y)
  rw [←sum_sub_distrib,box_eq]
  refine (norm_sum_le _ _).trans (le_trans ?_ (e.trans
    (mul_le_mul_of_nonneg_right (k _ p l) (by unfold Minor.cost;positivity))))
  refine sum_le_sum fun i _ => ?_
  rw [bad_norm,restrictTo]
  split_ifs <;>simp

set_option maxHeartbeats 1000000 in
theorem mate_residue {s : Test N} (p : 0 < q) (h : s.a.d.Coprime q) :
    ∃ c ∈ units q, ∀ x : ℕ, 0 < x → (q ∣ s.mate x ↔ x % q=c) := by
  by_cases z : s.rev = true
  · refine ⟨s.a.d % q,unit_mem.mpr ⟨Nat.mod_lt _ p,(coprime_transfer (Nat.mod_modEq _ _)).mpr h⟩,?_⟩
    intro i _
    rw [Test.mate,ite_eq_left z]
    change _ ↔ i ≡ s.a.d [MOD q]
    rcases le_total i s.a.d with w|w
    · rw [Nat.sub_eq_zero_of_le w,zero_add]
      exact (Nat.modEq_iff_dvd' w).symm
    rw [Nat.sub_eq_zero_of_le w,add_zero]
    exact (Nat.modEq_iff_dvd' w).symm.trans ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  have d : (opposite s.a.d q).Coprime q :=
    (Nat.coprime_self_sub_left (Nat.mod_lt _ p).le).mpr
    ((coprime_transfer (Nat.mod_modEq _ _)).mpr h)
  refine ⟨opposite s.a.d q % q,unit_mem.mpr ⟨Nat.mod_lt _ p,
    (coprime_transfer (Nat.mod_modEq _ _)).mpr d⟩,?_⟩
  intro i t
  rw [Test.mate,ite_eq_right z]
  exact tracks_plus 0 i s.a.d i (mem_Ioc.mpr ⟨t,le_rfl⟩) q p

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionDeviation
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Model Dispersion Moment
variable {N q c : ℕ} {α ξ : ℝ} {u : Model.Input}
set_option maxHeartbeats 1000000 in
def wholeClass (h : u ∈ models) (a : Row N) (r : Bool) :=
  restrictTo W (onRow h a r).residue (Roots.companion u N)

set_option maxHeartbeats 1000000 in
theorem weight_scale (h : u ∈ models) (a : Row N) (r : Bool) (i : ℕ) :
    wholeClass h a r i = if i % W = (onRow h a r).residue then
      ((2*(N:ℝ)*(onRow h a r).f i:ℝ):ℂ) else 0 := by
  have p : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := a.big;omega)
  unfold wholeClass restrictTo
  refine if_congr Iff.rfl ?_ rfl
  change ((Model.model u N i ^ 2 / mixture u N i : ℝ) : ℂ) = ((2*(N:ℝ)*beta u N i:ℝ):ℂ)
  rw [beta,mul_div_cancel₀ _ (by positivity)]

set_option maxHeartbeats 1000000 in
theorem sum_scale (h : u ∈ models) (a : Row N) (r : Bool) :
    ∑ i ∈ box N, wholeClass h a r i =
      ((2*(N:ℝ)*(onRow h a r).mass : ℝ) : ℂ) := by
  rw [Test.mass,Test.domain,sum_filter,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [weight_scale]
  split_ifs <;> simp

set_option maxHeartbeats 1000000 in
theorem row_scale (h : u ∈ models) (a : Row N) (r : Bool)
    (w : ∀ x : ℕ, 0 < x → (q ∣ (onRow h a r).mate x ↔ x % q=c)) :
    row (box N) (wholeClass h a r) q c = ((2*(N:ℝ)*(onRow h a r).raw q:ℝ) : ℂ) := by
  rw [row,Test.raw,Test.domain,sum_filter,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i v
  simp only [weight_scale,w i (mem_Icc.mp v).1]
  split_ifs <;> simp

set_option maxHeartbeats 1000000 in
theorem bare_gap (hg : PrimitiveGRH) (h : u ∈ models) (x : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ r : Bool, ∀ q : ℕ, 0 < q → W*q ≤ N →
      proper a.ij q →
      let s := onRow h a r
      2*(N:ℝ)*|s.raw q - s.mass/(q.totient:ℝ)| ≤
        2*(N:ℝ)^α*√(N:ℝ) + (N:ℝ)^α*((N:ℝ)/(N:ℝ)^η*(N:ℝ)^α)/q.totient := by
  filter_upwards [Roots.progression hg h x,dropped hg h x] with N t z
  intro a r q p v y s
  obtain ⟨c,uc,w⟩ := mate_residue (s:=s) p y.2
  obtain ⟨k,l⟩ := residue_unit h a r
  have g := t q p v y.1 _ (unit_mem.mpr ⟨mem_range.mp k,l⟩) _ uc N le_rfl
  have rn : q ≤ N := (Nat.le_mul_of_pos_left _ W_pos).trans v
  have b := z q p rn s.residue
  let f := wholeClass h a r
  have d : ‖Dispersion.mean (box N) f q - (∑ i ∈ box N, f i)/(q.totient:ℂ)‖ ≤
      (N:ℝ)^α*((N:ℝ)/(N:ℝ)^η*(N:ℝ)^α)/q.totient := by
    rw [Dispersion.mean,←sub_div,norm_div,norm_sub_rev,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right b (by positivity)
  have e := (norm_sub_le_norm_sub_add_norm_sub (row (box N) f q c)
    (Dispersion.mean (box N) f q) ((∑ i ∈ box N, f i)/(q.totient:ℂ))).trans (add_le_add g d)
  unfold f at e
  rw [row_scale h a r w,sum_scale,←Complex.ofReal_natCast,←Complex.ofReal_div,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_inv,mul_assoc (2*(N:ℝ)) _ ((q.totient:ℝ)⁻¹),←mul_sub,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*N)] at e
  simpa only [div_eq_mul_inv] using e

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionBudget
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube Model
variable {N m n : ℕ} {α : ℝ}

set_option maxHeartbeats 1000000 in
theorem product_level (p : 1 ≤ N)
    (h : (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α)) (d : (n:ℝ) ≤ ((N:ℝ)^α)^3) :
    ((m*n:ℕ):ℝ) ≤ (N:ℝ)^((1:ℝ)/2-3*α) := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast p
  have y := mul_le_mul h d (Nat.cast_nonneg _) (by positivity)
  rw [← Real.rpow_mul_natCast pn.le,←Real.rpow_add pn] at y
  rw [Nat.cast_mul]
  refine y.trans_eq ?_
  congr 1
  push_cast;ring

set_option maxHeartbeats 1000000 in
theorem payment_factor (p : 1 ≤ N) (h : (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α)) :
    (N:ℝ)^(α-1/2)*(m.totient:ℝ) ≤ (N:ℝ)^(-5*α) := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast p
  apply (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (Nat.totient_le _)).trans h)
    (by positivity : (0:ℝ) ≤ (N:ℝ)^(α-1/2))).trans_eq
  rw [←Real.rpow_add pn]
  congr 1
  ring

set_option maxHeartbeats 1000000 in
theorem clean_error (p : 1 ≤ N) (small : α < 1/1000) :
    (N:ℝ)^α*((N:ℝ)/(N:ℝ)^η*(N:ℝ)^α) ≤ (N:ℝ)*(N:ℝ)^(-5*α) := by
  have pn : 1 ≤ (N:ℝ) := by exact_mod_cast p
  have u := zero_lt_one.trans_le pn
  rw [show (N:ℝ)^α*((N:ℝ)/(N:ℝ)^η*(N:ℝ)^α) =
    (N:ℝ)*((N:ℝ)^α*(N:ℝ)^α/(N:ℝ)^η) by ring,←Real.rpow_add u,←Real.rpow_sub u]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le pn (by unfold η;linarith)) u.le

set_option maxHeartbeats 1000000 in
theorem relative {y : ℝ} (p : 1 ≤ N) (small : α < 1/1000) (d : 0 < m)
    (e : 0 < n) (co : m.Coprime n)
    (h : (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α))
    (v : 2*(N:ℝ)*|y| ≤ 2*(N:ℝ)^α*√(N:ℝ) +
      (N:ℝ)^α*((N:ℝ)/(N:ℝ)^η*(N:ℝ)^α)/(m*n).totient) :
    |y| ≤ 2*(N:ℝ)^(-5*α)*(1/(m.totient:ℝ)) := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast p
  have a := Nat.totient_pos.mpr d
  have b := Nat.totient_pos.mpr e
  have z : 0 < (m.totient:ℝ) := by positivity
  have u : 1 ≤ (n.totient:ℝ) := by exact_mod_cast b
  have k : 2*(N:ℝ)*(N:ℝ)^(α-1/2) = 2*(N:ℝ)^α*√(N:ℝ) := by
    rw [Real.sqrt_eq_rpow,mul_assoc,mul_assoc,
      mul_comm (N:ℝ),←Real.rpow_add_one pn.ne',←Real.rpow_add pn]
    congr 2;ring
  rw [Nat.totient_mul co,Nat.cast_mul,←k] at v
  have t := div_le_div_of_nonneg_left (by positivity : 0 ≤ (N:ℝ)^α*((N:ℝ)/(N:ℝ)^η*(N:ℝ)^α))
    z (le_mul_of_one_le_right z.le u)
  have i := v.trans (add_le_add le_rfl t)
  rw [←sub_le_iff_le_add',le_div_iff₀ z] at i
  rw [←mul_div_assoc,mul_one,le_div_iff₀ z]
  apply le_of_mul_le_mul_left _ pn
  linarith only [i,clean_error p small,
    mul_le_mul_of_nonneg_left (payment_factor p h) pn.le,
    mul_nonneg pn.le (by positivity : 0 ≤ (N:ℝ)^(-5*α))]

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionLow
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
theorem companion_low (hg : PrimitiveGRH) (h : u ∈ models)
    (r : Ready α ξ) (small : α < 1/1000) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ rev : Bool,
      NodeError N a ξ α (onRow h a rev).discrepancy := by
  have ap := r.reduced
  filter_upwards [bare_gap hg h ap, Roots.space (by positivity : 0 < 3*α)] with N x y
  intro a rev m A sub p Q d l
  obtain ⟨u₀,v⟩ := a.proper_mark m sub
  have u₁ : proper a.ij (Euler.pack Q) :=
    ((eligible_proper _ a.ij).sub d)
  have z := y _ (product_level m.big.le p l)
  have c := (a.actual m).sound.sub sub
  have t := (tiny a r).primes.sub d
  have b := x a rev _ (Nat.mul_pos c.pos t.pos) z (u₀.mul u₁)
  have co := cop_sub v d
  have g := relative m.big.le small c.pos t.pos co p b
  rw [Test.discrepancy,mult,mult,prod_g c,prod_g t]
  rw [Nat.totient_mul co,Nat.cast_mul] at g
  simpa only [div_eq_mul_inv,one_mul,mul_inv_rev,←mul_assoc,
    mul_right_comm _ ((↑(Euler.pack Q).totient:ℝ)⁻¹) ((↑(Euler.pack A).totient:ℝ)⁻¹)] using g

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
    ((payment_factor m.big.le p).trans ?_)
  linarith only [show 0 ≤ (N:ℝ)^(-5*α) by positivity]

end
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionTrim
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
  fun k A => if (Euler.pack A:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α) then 0 else f k A

set_option maxHeartbeats 1000000 in
def CloseTo (T : Sample) (f g : Signal) (ε : ℝ) :=
  ∀ k A, A ⊆ T.P → |f k A - g k A| ≤ ε * mult A

set_option maxHeartbeats 1000000 in
theorem trim_size {a : Row N} {V : Point → Point → ℝ}
    (r : Ready α ξ) (t : NodeError N a ξ α V)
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
    refine (weighted_size (tiny a r) r.tiny h (by positivity :
      0 ≤ 2*(N:ℝ)^(-5*α)*mult A) (t m A b w) k).trans_eq ?_
    rw [←Real.rpow_mul_natCast pn.le]
    push_cast
    rw [show -(2*α) = α*3+(-5)*α by ring,Real.rpow_add pn]
    ring
  rw [sub_self,abs_zero]
  positivity

end
end R124.Paper.Tree.Companion
end
