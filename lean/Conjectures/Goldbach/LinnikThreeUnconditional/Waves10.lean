import Conjectures.Goldbach.LinnikThreeUnconditional.Waves09
import Mathlib.NumberTheory.LSeries.WeakPNT

-- R124Port.CompanionMass
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
  have q := T.sample.square Gain.mu (x.trans ημ) μ1 0
  change (∑ p ∈ T.P.erase 0, _) ≤ _ at q
  rw [erase_eq_of_notMem z] at q
  rw [breadth,le_div_iff₀ (by positivity),sum_mul]
  have e (p : ℕ) (v : p ∈ T.P) := (T.eligible.mp v).2.2.1
  refine (sum_le_sum_of_subset_of_nonneg b (fun i _ _ => mul_nonneg (g_nn _) (sq_nonneg _))).trans ?_
  refine (sum_le_sum (fun p v => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le (e p v).le 2)
    (g_nn p))).trans (q.trans ?_)
  nlinarith [sq_nonneg T.ξ, show Gain.mu^2 ≤ 1 by norm_num [Gain.mu]]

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
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionStability
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
    (v : y ≤ Gain.mu) (α : ℝ) :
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
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionHigh
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
theorem prime_full (hg : PrimitiveGRH) (r : Ready α ξ) (l : ξ ≤ η) (e : highPrime α ξ) :
    Density.Fixed α ξ := by
  intro ε ep
  filter_upwards [prime_low hg r,e _ (half_pos ep),shrinking r.reduced ep (chargeP ξ)] with N t v z
  intro a m u h
  have c := trim_size r (t a) h m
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
      (trim N α (S.signal α ξ u₀)) (4*(N:ℝ)^(-(2*α))) := trim_size r (t a rev) b m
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
  Density.off hg (shrink (C:=Density.Fixed) p (fun _ _ r l _ => prime_full hg r l))

set_option maxHeartbeats 1000000 in
def HighSquare (h : u ∈ models) :=
  ∀ k ∈ u.nodes, Available (highSquare h k)

set_option maxHeartbeats 1000000 in
theorem square_all (hg : PrimitiveGRH) (h : u ∈ models) (e : HighSquare h) :
    Distribution h := fun k w => shrink (C:=Fixed h k) (e k w) (fun _ _ => square_full hg h w)

set_option maxHeartbeats 1000000 in
def ConstantMoments (u : Model.Input) :=
  ∃ v, Roots.Moments u v ∧ Encloses u v

set_option maxHeartbeats 1000000 in
theorem hist_all (hg : PrimitiveGRH) (h : u ∈ models) (e : ConstantMoments u) :
    Histogram u := by
  obtain ⟨v,x,c⟩ := e
  exact ⟨v,Roots.classes hg h x,c⟩

set_option maxHeartbeats 1000000 in
structure Needs : Prop where
  localFactors : Center.FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  primes : Available highPrime
  weights : ∀ u (h : u ∈ models), Subtable.small u.pos = true → HighSquare h
  limits : ∀ u ∈ models, Subtable.small u.pos = true → ConstantMoments u

set_option maxHeartbeats 1000000 in
theorem sufficient (hg : PrimitiveGRH) (h : Needs) : Existence :=
  existence hg ⟨h.localFactors,h.diagonal,h.differences,
    shrink (C:=Density.Fixed) h.primes (fun _ _ r l _ => prime_full hg r l),
    fun u a v => square_all hg a (h.weights u a v),
    fun u a v => hist_all hg a (h.limits u a v)⟩

end
end R124.Paper.Tree.Companion
end

-- R124Port.HighWindow
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube
variable {T : Sample} {A : Point} {p q l z : ℕ} {k : Bool} {α R y : ℝ} {f : Signal}

set_option maxHeartbeats 1000000 in
def exponent (N : ℕ) (A : Point) := ∑ p ∈ A, loc N p

set_option maxHeartbeats 1000000 in
theorem loc_count (a : A ⊆ T.P) :
    exponent T.N A ≤ (#A:ℝ)*Gain.mu := by
  simpa only [exponent,nsmul_eq_mul] using sum_le_card_nsmul A (loc T.N)
    Gain.mu (fun p hp => (T.eligible.mp (a hp)).2.2.2)

set_option maxHeartbeats 1000000 in
theorem pow_exponent (a : A ⊆ T.P) : (T.N:ℝ)^(exponent T.N A) = Euler.pack A := by
  have l := T.sample.big
  have y : 1 < (T.N:ℝ) := by exact_mod_cast l
  unfold exponent loc
  rw [←sum_div,←Sift.log_pack (T.sound.sub a)]
  exact Real.rpow_logb (zero_lt_one.trans y) y.ne' (Nat.cast_pos.mpr (T.sound.sub a).pos)

set_option maxHeartbeats 1000000 in
def inWindow (N : ℕ) (α : ℝ) (A : Point) : Prop :=
  4 ≤ #A ∧ 1/2-6*α < exponent N A ∧ exponent N A ≤ 153/256-ρ

set_option maxHeartbeats 1000000 in
def window (N : ℕ) (α : ℝ) (g : Signal) : Signal :=
  fun k A => if inWindow N α A then g k A else 0

set_option maxHeartbeats 1000000 in
structure Inside (T : Sample) (k : Bool) (A : Point) (z : ℕ) (y R : ℝ) : Prop where
  node : T.Node A z y
  level : exponent T.N A + R ≤ 153/256-ρ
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
    unfold Gain.mu at d
    linarith
  have f := a.three (by omega)
  have l : 2*y < R := by simpa [active,f] using e
  have t : (#(A.erase z):ℝ) = 2 := by
    exact_mod_cast (show #(A.erase z) = 2 by rw [card_erase_of_mem a.last];omega)
  have m := loc_count ((erase_subset z A).trans a.node.sub)
  rw [t,Gain.mu] at m
  have d : exponent T.N (A.erase z)+y = exponent T.N A := by
    rw [←a.height,exponent,exponent,sum_erase_add _ _ a.last]
  linarith only [d,m,l,b,s,a.level,rp]

set_option maxHeartbeats 1000000 in
theorem Inside.compare (a : Inside T k A z y R) (e : active k R y) (s : α < 1/1000) :
    trim T.N α f k A = window T.N α f k A := by
  have x : 1 < (T.N:ℝ) := by exact_mod_cast T.sample.big
  have g : ((Euler.pack A:ℝ) ≤ (T.N:ℝ)^((1:ℝ)/2-6*α)) ↔ exponent T.N A ≤ 1/2-6*α := by
    rw [←pow_exponent a.node.sub,Real.rpow_le_rpow_left_iff x]
  by_cases t : 1/2-6*α < exponent T.N A
  · rw [trim,ite_eq_right (mt g.mp (not_le.mpr t)),window,ite_eq_left (a.cut e s t)]
  rw [trim,ite_eq_left (g.mpr (le_of_not_gt t)),window,ite_eq_right (fun h => t h.2.1)]

end
end R124.Paper.Tree.Companion
end

-- R124Port.HighChains
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
  unfold Gain.mu at v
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
    have e (t : ℝ) : Switch.v t ≤ 153/256 := (Gain.v_cap t).trans (by norm_num [Gain.mu])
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
      exact Real.rpow_le_rpow_of_exponent_le b (by linarith)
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
  refine Real.rpow_le_rpow_of_exponent_le b ?_
  have e := loc_count a
  have w : (#A:ℝ) ≤ 2 := by exact_mod_cast h
  unfold Gain.mu at e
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
theorem costs_short (x : T.ξ ≤ η) (s : α < 1/1000) (f : Signal) (v : y ≤ Gain.mu) :
    costs T α y (trim T.N α f) = squareBlocks T y (window T.N α f) := by
  have z : chain T (trim T.N α f) true ∅ (stop T.N η) η (1/2-6*α) = 0 :=
    sum_eq_zero fun i _ => vanish_base (Sample.root x ημ) (by simp [exponent]) i
  rw [costs,z,zero_add]
  exact sum_congr rfl fun p hp => sum_congr rfl fun i _ =>
    (Inside.single (in_p x (subs v hp))).branch_eq s i

end
end R124.Paper.Tree.Companion
end

-- R124Port.HighCenter
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube Model Moment Dispersion
variable {N q : ℕ} {u : Model.Input} {α : ℝ}

set_option maxHeartbeats 1000000 in
def Test.reduced (s : Test N) (q : ℕ) := ∑ i ∈ s.domain, if i.Coprime q then s.f i else 0
set_option maxHeartbeats 1000000 in
def Test.delta (s : Test N) (q : ℕ) := s.raw q - s.reduced q / q.totient

set_option maxHeartbeats 1000000 in
theorem reduced_scale (h : u ∈ models) (a : Row N) (r : Bool) (q : ℕ) :
    (∑ i ∈ box N, if i.Coprime q then wholeClass h a r i else 0) =
      ((2*(N:ℝ)*(onRow h a r).reduced q : ℝ) : ℂ) := by
  rw [Test.reduced,Test.domain,sum_filter,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [weight_scale]
  split_ifs <;> simp

set_option maxHeartbeats 1000000 in
theorem mass_adjust (hg : PrimitiveGRH) (h : u ∈ models) (a : 0 < α) (v : α < 1/1000) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Row N, ∀ r : Bool, ∀ q : ℕ, 0 < q → q ≤ N →
      |(onRow h b r).mass - (onRow h b r).reduced q| ≤ (N:ℝ)^(-5*α) := by
  filter_upwards [dropped hg h a] with N d
  intro b r q p l
  have x := (d q p l (onRow h b r).residue).trans (clean_error (by have := b.big;omega : 1 ≤ N) v)
  change ‖(∑ i ∈ box N, wholeClass h b r i) -
    (∑ i ∈ box N, if i.Coprime q then wholeClass h b r i else 0)‖ ≤ _ at x
  rw [sum_scale,reduced_scale,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ←mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*N)] at x
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := b.big;omega)
  apply le_of_mul_le_mul_left _ pn
  linarith only [x,show 0 ≤ (N:ℝ)*(N:ℝ)^(-5*α) by positivity]

set_option maxHeartbeats 1000000 in
def onPrime (a : Row N) : Test N :=
  ⟨a,false,fun i => if i.Prime ∧ i ≤ endpoint N a.ij then Sift.unit N else 0,
    fun i => by split;exact unit_nn N;exact le_rfl⟩

set_option maxHeartbeats 1000000 in
theorem prime_eq (a : Row N) (q : ℕ) :
    (onPrime a).raw q = normCount N a.ij a.b q := by
  let t (i : ℕ) := i % W=a.b ∧ q ∣ i+a.d ∧ i.Prime ∧ i ≤ endpoint N a.ij
  have z : (onPrime a).raw q = (∑ i ∈ box N, if t i then Sift.unit N else 0) := by
    rw [Test.raw,Test.domain,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [onPrime,Test.residue,Test.mate,Bool.false_eq_true,ite_false,t]
    split_ifs <;> tauto
  rw [z,←sum_filter,sum_const,nsmul_eq_mul,normCount,raw_eq a.side]
  congr 3
  ext i
  have l := Nat.sub_le N (Euler.shift a.ij)
  rw [mem_filter,mem_filter,box_eq,mem_Ioc,mem_Ioc]
  unfold t Row.d endpoint
  constructor
  · rintro ⟨_,v,w,i₀,r⟩
    exact ⟨⟨i₀.one_lt,r⟩,i₀,v,w⟩
  rintro ⟨⟨_,s⟩,p,b,h⟩
  exact ⟨⟨p.one_le,s.trans l⟩,b,h,p,s⟩

set_option maxHeartbeats 1000000 in
theorem prime_total (a : Row N) :
    (onPrime a).mass = normCount N a.ij a.b 1 := by
  rw [←prime_eq]
  simp [Test.raw,Test.mass]

set_option maxHeartbeats 1000000 in
theorem prime_removed (a : Row N) (p : 0 < q) :
    |(onPrime a).mass - (onPrime a).reduced q| ≤ #q.divisors*Sift.unit N := by
  let s := onPrime a
  let E := s.domain.filter (fun i => ¬ i.Coprime q ∧ s.f i ≠ 0)
  have e : E ⊆ q.divisors := by
    intro i hi
    obtain ⟨_,b,w⟩ := mem_filter.mp hi
    have c : i.Prime := by
      by_contra d
      simp [s,onPrime,d] at w
    exact Nat.mem_divisors.mpr ⟨not_not.mp (mt c.coprime_iff_not_dvd.mpr b),p.ne'⟩
  have eq : s.mass - s.reduced q = ∑ i ∈ E, s.f i := by
    rw [Test.mass,Test.reduced,←sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp_all
  rw [eq,abs_of_nonneg (sum_nonneg fun i _ => s.nn i)]
  refine (sum_le_card_nsmul _ _ (Sift.unit N) (fun i _ => ?_)).trans ?_
  · unfold s onPrime;simp only
    split;exact le_rfl;exact unit_nn N
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card e)) (unit_nn N)

end
end R124.Paper.Tree.Companion
end

-- R124Port.HighCorrection
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube Model Moment Dispersion
variable {N m q : ℕ} {α ξ : ℝ} {u : Model.Input}

set_option maxHeartbeats 1000000 in
theorem prime_adjust (hg : PrimitiveGRH) (a : 0 < α) (v : α < 1/1000) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Row N, ∀ q : ℕ, 0 < q → q ≤ N →
      |ref N b.ij * Sift.unit N - (onPrime b).reduced q| ≤ 2*(N:ℝ)^(-5*α) := by
  filter_upwards [Sift.point hg a,Minor.card_d a,logSaving 2 a zero_lt_one] with N z w l
  intro b q p r
  have pn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from p.trans_le r)
  have n := zero_lt_one.trans_le pn
  have c := z b.ij b.key b.side b.b (unit_mem.mpr ⟨mem_range.mp b.wheel,b.x⟩) 1
    (mem_Icc.mpr ⟨le_rfl,p.trans_le r⟩) (Nat.coprime_one_right _) (Nat.coprime_one_right _)
  rw [bias,Nat.totient_one,Nat.cast_one,div_one,←prime_total,abs_sub_comm] at c
  have t := c.trans (Real.rpow_le_rpow_of_exponent_le pn (by linarith : α-1/2 ≤ -5*α))
  have y : |(onPrime b).mass - (onPrime b).reduced q| ≤ (N:ℝ)^(-5*α) := by
    refine (prime_removed b p).trans ?_
    rw [Sift.unit,←mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [one_mul] at l
    have f := mul_le_mul (w _ p r) l (sq_nonneg _) (by unfold Minor.cost;positivity)
    rw [Minor.cost,←Real.rpow_add n] at f
    have g := f.trans (Real.rpow_le_rpow_of_exponent_le pn (by linarith : α+α ≤ -5*α+1))
    rw [Real.rpow_add_one n.ne'] at g
    linarith only [g,mul_nonneg (by positivity : 0 ≤ (N:ℝ)^(-5*α)) n.le]
  linarith only [t,y,abs_sub_le (ref N b.ij*Sift.unit N) (onPrime b).mass ((onPrime b).reduced q)]

set_option maxHeartbeats 1000000 in
def compDelta (s : Test N) (A Q : Point) := s.delta (Euler.pack A * Euler.pack Q)

set_option maxHeartbeats 1000000 in
def Aligned (s : Test N) (α : ℝ) (V : Point → Point → ℝ) :=
  ∀ A Q : Point, Euler.sound A → Euler.sound Q → (Euler.pack A).Coprime (Euler.pack Q) →
    Euler.pack A * Euler.pack Q ≤ N →
      |V A Q - compDelta s A Q| ≤ 2*(N:ℝ)^(-5*α)*mult A

set_option maxHeartbeats 1000000 in
theorem align_price {x : ℝ} {A Q : Point} (c : Euler.sound A) (t : Euler.sound Q)
    (v : (Euler.pack A).Coprime (Euler.pack Q)) (g : |x| ≤ 2*(N:ℝ)^(-5*α)) :
    |x / ((Euler.pack A * Euler.pack Q).totient:ℝ)| ≤ 2*(N:ℝ)^(-5*α)*mult A := by
  have d : (1:ℝ) ≤ (Euler.pack Q).totient := by exact_mod_cast Nat.totient_pos.mpr t.pos
  have a := Nat.totient_pos.mpr c.pos
  rw [Nat.totient_mul v,Nat.cast_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ ((Euler.pack A).totient:ℝ)*(Euler.pack Q).totient),mult,prod_g c,
    ←mul_div_assoc,mul_one]
  exact (div_le_div_of_nonneg_left (abs_nonneg x) (by positivity)
    (le_mul_of_one_le_right (by positivity) d)).trans (div_le_div_of_nonneg_right g (by positivity))

set_option maxHeartbeats 1000000 in
theorem aligned_prime (hg : PrimitiveGRH) (a : 0 < α) (v : α < 1/1000) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Row N, Aligned (onPrime b) α (Density.discrepancy b) := by
  filter_upwards [prime_adjust hg a v] with N z
  intro b A Q c t r l
  have h := z b _ (Nat.mul_pos c.pos t.pos) l
  rw [Density.discrepancy,bias,compDelta,Test.delta,prime_eq,sub_sub_sub_cancel_left,
    ←sub_div,abs_div,abs_sub_comm,←abs_div]
  exact align_price c t r h

set_option maxHeartbeats 1000000 in
theorem aligned_square (hg : PrimitiveGRH) (h : u ∈ models) (a : 0 < α) (v : α < 1/1000) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Row N, ∀ r : Bool,
      Aligned (onRow h b r) α (onRow h b r).discrepancy := by
  filter_upwards [mass_adjust hg h a v] with N z
  intro b r A Q c t d l
  let s := onRow h b r
  have w := z b r _ (Nat.mul_pos c.pos t.pos) l
  have k : s.mass * mult A * mult Q = s.mass / ((Euler.pack A * Euler.pack Q).totient:ℝ) := by
    rw [mult,mult,prod_g c,prod_g t,Nat.totient_mul d,Nat.cast_mul]
    field_simp
  change |s.discrepancy A Q - compDelta s A Q| ≤ _
  rw [Test.discrepancy,compDelta,Test.delta,k,sub_sub_sub_cancel_left,←sub_div,abs_div,
    abs_sub_comm,←abs_div]
  exact align_price c t d (w.trans (by linarith only [show 0 ≤ (N:ℝ)^(-5*α) by positivity]))

end
end R124.Paper.Tree.Companion
end

-- R124Port.HighActual
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube
variable {N : ℕ} {α ξ : ℝ}

set_option maxHeartbeats 1000000 in
theorem modulus_lt {T : Sample} {A Q : Point} (s : α < 1/1000)
    (p : A ⊆ T.P) (w : inWindow T.N α A) (d : (Euler.pack Q:ℝ) ≤ ((T.N:ℝ)^α)^3) :
    ((Euler.pack A * Euler.pack Q:ℕ):ℝ) ≤ (T.N:ℝ)^(153/256-ρ+3*α) ∧
    Euler.pack A * Euler.pack Q ≤ T.N := by
  have pn : 1 ≤ (T.N:ℝ) := by exact_mod_cast T.sample.big.le
  have x := zero_lt_one.trans_le pn
  have h := Real.rpow_le_rpow_of_exponent_le pn w.2.2
  rw [pow_exponent p] at h
  have k := mul_le_mul h d (Nat.cast_nonneg _) (by positivity)
  rw [←Real.rpow_mul_natCast x.le,←Real.rpow_add x,←Nat.cast_mul,Nat.cast_ofNat,mul_comm α] at k
  refine ⟨k,?_⟩
  have i := k.trans (Real.rpow_le_rpow_of_exponent_le pn
    (by linarith only [s,rp] : 153/256-ρ+3*α ≤ (1:ℝ)))
  rw [Real.rpow_one] at i
  exact_mod_cast i

set_option maxHeartbeats 1000000 in
def driven {N : ℕ} (a : Row N) (α ξ : ℝ) (u : Point → ℝ) (V : Point → Point → ℝ) : Signal :=
  fun k A => applyWeights (table a ξ) (scale N α) u (V A) (tail (ξ/α)) k

set_option maxHeartbeats 1000000 in
theorem linear {P : Point} {w : ℕ → ℝ} {u v v' : Point → ℝ} {r : ℝ} {k : Bool} :
    applyWeights P w u v r k - applyWeights P w u v' r k =
      applyWeights P w u (fun i => v i-v' i) r k := by
  have t (Q : Point) :
      Density.evaluate P w u (fun i => v i-v' i) Q =
      Density.evaluate P w u v Q - Density.evaluate P w u v' Q := by
    simp only [Density.evaluate,mul_sub,sum_sub_distrib]
  cases k <;>simp only [applyWeights,t,sum_sub_distrib,Bool.false_eq_true,ite_false,ite_true] <;> ring

set_option maxHeartbeats 1000000 in
theorem alignment {S : Test N} {V : Point → Point → ℝ} {u : Point → ℝ}
    (r : Ready α ξ) (s : α < 1/1000) (e : Aligned S α V)
    (m : Mesh N S.a.d ξ (ξ^3))
    (h : ∀ B ∈ support (table S.a ξ) (scale N α), |u B| ≤ 1) :
    CloseTo (S.a.actual m) (window N α (driven S.a α ξ u V))
      (window N α (driven S.a α ξ u (compDelta S))) (4*(N:ℝ)^(-(2*α))) := by
  intro k A b
  have c := (S.a.actual m).sound.sub b
  have g := mult_pos c
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_trans Nat.one_pos m.big)
  rw [window,window]
  split
  · next w =>
    have y := tiny S.a r
    have l (Q : Point) (d : Q ⊆ table S.a ξ) (v : (Euler.pack Q:ℝ) ≤ ((N:ℝ)^α)^3) :=
      e A Q c (y.primes.sub d) (cop_sub (S.a.proper_mark m b).2 d) (modulus_lt s b w v).2
    rw [driven,driven,linear]
    refine (weighted_size y r.tiny h (by positivity : 0 ≤ 2*(N:ℝ)^(-5*α)*mult A) l k).trans_eq ?_
    rw [←Real.rpow_mul_natCast pn.le]
    push_cast
    rw [show -(2*α) = α*3+(-5)*α by ring,Real.rpow_add pn]
    ring
  rw [sub_self,abs_zero]
  positivity

set_option maxHeartbeats 1000000 in
theorem twice (T : Sample) (α : ℝ) (f : Signal) :
    window T.N α (window T.N α f) = window T.N α f := by
  funext k A
  simp only [window];split <;> rfl

set_option maxHeartbeats 1000000 in
theorem masked {T : Sample} {f g : Signal} {ε : ℝ}
    (h : CloseTo T f g ε) (e : 0 ≤ ε) (α : ℝ) :
    CloseTo T (trim T.N α f) (trim T.N α g) ε := by
  intro k A b
  rw [trim,trim]
  split
  · rw [sub_self,abs_zero]
    exact mul_nonneg e (mult_pos (T.sound.sub b)).le
  exact h _ _ b

set_option maxHeartbeats 1000000 in
theorem compare_prime {T : Sample} {f g : Signal} {ε : ℝ}
    (x : T.ξ ≤ η) (s : α < 1/1000) (e : 0 ≤ ε)
    (h : CloseTo T (window T.N α f) (window T.N α g) ε) :
    |trace T (trim T.N α f) - primeBlocks T (window T.N α g)| ≤ ε*chargeP T.ξ := by
  have w := trace_error x e (masked h e α)
  rw [trace_short x s,trace_short x s,twice,twice] at w
  rwa [trace_short x s]

set_option maxHeartbeats 1000000 in
theorem compare_square {T : Sample} {f g : Signal} {ε y : ℝ}
    (x : T.ξ ≤ η) (s : α < 1/1000) (e : 0 ≤ ε)
    (h : CloseTo T (window T.N α f) (window T.N α g) ε) (u : y ≤ Gain.mu) :
    |costs T α y (trim T.N α f) - squareBlocks T y (window T.N α g)| ≤ ε*chargeC T.ξ := by
  have w := costs_error x e (masked h e α) u α
  rw [costs_short x s _ u,costs_short x s _ u,twice,twice] at w
  rwa [costs_short x s _ u]

set_option maxHeartbeats 1000000 in
theorem raw_expression (s : Test N) (d : ℕ) :
    s.delta d = ∑ i ∈ s.domain, s.f i *
      ((if d ∣ s.mate i then (1:ℝ) else 0) -
        (if i.Coprime d then 1/(d.totient:ℝ) else 0)) := by
  rw [Test.delta,Test.raw,Test.reduced,sum_div,←sum_sub_distrib]
  refine sum_congr rfl (fun _ _ => ?_)
  split_ifs <;>ring

end
end R124.Paper.Tree.Companion
end

-- R124Port.HighResult
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube Model
variable {N : ℕ} {α ξ : ℝ} {u : Model.Input} {k : Knot}

set_option maxHeartbeats 1000000 in
def live (s : Test N) (α ξ : ℝ) (w : Point → ℝ) :=
  window N α (driven s.a α ξ w (compDelta s))

set_option maxHeartbeats 1000000 in
def primesOnly (α ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ m : Mesh N a.d ξ (ξ^3),
    ∀ w : Point → ℝ, (∀ B ∈ support (table a ξ) (scale N α), |w B| ≤ 1) →
      |primeBlocks (a.actual m) (live (onPrime a) α ξ w)| ≤ ε

set_option maxHeartbeats 1000000 in
def squaresOnly (h : u ∈ models) (k : Knot) (α ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ rev : Bool, ∀ m : Mesh N a.d ξ (ξ^3),
    ∀ w : Point → ℝ, (∀ B ∈ support (table a ξ) (scale N α), |w B| ≤ 1) →
      |squareBlocks ((onRow h a rev).actual m) (cap u k)
        (live (onRow h a rev) α ξ w)| ≤ ε

set_option maxHeartbeats 1000000 in
theorem high_of_primes (hg : PrimitiveGRH) (r : Ready α ξ) (x : ξ ≤ η)
    (s : α < 1/1000) (h : primesOnly α ξ) : highPrime α ξ := by
  intro ε e
  filter_upwards [aligned_prime hg r.reduced s,h _ (half_pos e),
    shrinking r.reduced e (chargeP ξ)] with N d p o
  intro a m w v
  have l := alignment r s (d a) m v
  have t := compare_prime (T:=a.actual m) x s (by positivity : 0 ≤ 4*(N:ℝ)^(-(2*α))) l
  exact squeeze t o (p a m w v)

set_option maxHeartbeats 1000000 in
theorem high_of_squares (hg : PrimitiveGRH) (h : u ∈ models) (b : k ∈ u.nodes)
    (r : Ready α ξ) (x : ξ ≤ η) (s : α < 1/1000) (t : squaresOnly h k α ξ) :
    highSquare h k α ξ := by
  intro ε e
  filter_upwards [aligned_square hg h r.reduced s,t _ (half_pos e),
    shrinking r.reduced e (chargeC ξ)] with N d p o
  intro a rev m w v
  let S := onRow h a rev
  have l : CloseTo (S.actual m)
      (window N α (S.signal α ξ w)) (live S α ξ w) (4*(N:ℝ)^(-(2*α))) :=
    alignment r s (d a rev) m v
  have z := compare_square (T:=S.actual m) (g:=driven S.a α ξ w (compDelta S))
    x s (by positivity : 0 ≤ 4*(N:ℝ)^(-(2*α))) l (cap_ok h b).2.2
  exact squeeze z o (p a rev m w v)

set_option maxHeartbeats 1000000 in
def LargeSquares (h : u ∈ models) := ∀ k ∈ u.nodes, Available (squaresOnly h k)

set_option maxHeartbeats 1000000 in
structure Outstanding : Prop where
  localFactors : Center.FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  primes : Available primesOnly
  weights : ∀ u (h : u ∈ models), Subtable.small u.pos = true → LargeSquares h
  limits : ∀ u ∈ models, Subtable.small u.pos = true → ConstantMoments u

set_option maxHeartbeats 1000000 in
theorem large_suffices (hg : PrimitiveGRH) (h : Outstanding) : Existence :=
  sufficient hg ⟨h.localFactors,h.diagonal,h.differences,
    shrink h.primes (fun _ _ => high_of_primes hg),
    fun u a v k b => shrink (h.weights u a v k b) (fun _ _ => high_of_squares hg a b),
    h.limits⟩

end
end R124.Paper.Tree.Companion
end

-- R124Port.RoughBase
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

set_option maxHeartbeats 1400000 in
structure Param where
  M : ℕ
  q : ℕ
  mp : 0 < M
  qp : 0 < q

set_option maxHeartbeats 1400000 in
def Param.s (T : Param) := (T.q:ℝ)/T.M
set_option maxHeartbeats 1400000 in
theorem Param.sp (T : Param) : 0 < T.s := div_pos (Nat.cast_pos.mpr T.qp) (Nat.cast_pos.mpr T.mp)
set_option maxHeartbeats 1400000 in
def ids (X : ℝ) := Ioc 0 ⌊X⌋₊
set_option maxHeartbeats 1400000 in
def rest (X : ℝ) := Ioc 1 ⌊X⌋₊
set_option maxHeartbeats 1400000 in
def powN (N : ℕ) (x : ℝ) := (N:ℝ)^x
set_option maxHeartbeats 1400000 in
def sgn (k : Bool) : ℝ := if k then 1 else -1
set_option maxHeartbeats 1400000 in
def atom (k : Bool) (n : ℕ) : ℝ :=
  if k then 1 else ((ArithmeticFunction.moebius n : ℤ) : ℝ)
set_option maxHeartbeats 1400000 in
def val (T : Param) (k : Bool) (N n : ℕ) :=
  if rough N T.M T.q n then atom k n else 0
set_option maxHeartbeats 1400000 in
def wheel (T : Param) (N d : ℕ) :=
  if rough N T.M T.q d then Λ d else 0
set_option maxHeartbeats 1400000 in
def psi (T : Param) (N : ℕ) (X : ℝ) := ∑ d ∈ ids X, wheel T N d
set_option maxHeartbeats 1400000 in
def count (T : Param) (k : Bool) (N : ℕ) (X : ℝ) := ∑ n ∈ rest X, val T k N n
set_option maxHeartbeats 1400000 in
def rate (T : Param) (k : Bool) (N : ℕ) (x : ℝ) :=
  Real.log N * count T k N (powN N x) / powN N x
set_option maxHeartbeats 1400000 in
def cum (T : Param) (k : Bool) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ ids (powN N x), val T k N n / n
set_option maxHeartbeats 1400000 in
def marked (T : Param) (k : Bool) (N : ℕ) (x : ℝ) :=
  (∑ n ∈ ids (powN N x), Real.log n * val T k N n) / powN N x

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

set_option maxHeartbeats 1400000 in
theorem mem_ids (h : 0 ≤ X) : n ∈ ids X ↔ 0 < n ∧ (n:ℝ) ≤ X :=
  mem_Ioc.trans (and_congr_right fun _ => Nat.le_floor_iff h)
set_option maxHeartbeats 1400000 in
theorem mem_rest (h : 0 ≤ X) : n ∈ rest X ↔ 1 < n ∧ (n:ℝ) ≤ X :=
  mem_Ioc.trans (and_congr_right fun _ => Nat.le_floor_iff h)
set_option maxHeartbeats 1400000 in
theorem split_one (h : 1 ≤ X) : ids X = insert 1 (rest X) := by
  have e : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using h)
  ext n;rw [mem_insert,ids,rest,mem_Ioc,mem_Ioc];omega
set_option maxHeartbeats 1400000 in
theorem one_out (X : ℝ) : 1 ∉ rest X := by simp [rest]
set_option maxHeartbeats 1400000 in
theorem pN (h : 1 < N) : 1 < (N:ℝ) := by exact_mod_cast h
set_option maxHeartbeats 1400000 in
theorem pn (h : 1 < N) : 0 < (N:ℝ) := zero_lt_one.trans (pN h)
set_option maxHeartbeats 1400000 in
theorem powp (h : 1 < N) (x : ℝ) : 0 < powN N x := Real.rpow_pos_of_pos (pn h) _
set_option maxHeartbeats 1400000 in
theorem pow1 (h : 1 < N) (e : 0 ≤ x) : 1 ≤ powN N x := Real.one_le_rpow (pN h).le e
set_option maxHeartbeats 1400000 in
theorem powmono (h : 1 < N) (e : x ≤ y) : powN N x ≤ powN N y :=
  Real.rpow_le_rpow_of_exponent_le (pN h).le e
set_option maxHeartbeats 1400000 in
theorem lp (h : 1 < N) : 0 < Real.log N := Real.log_pos (pN h)
set_option maxHeartbeats 1400000 in
theorem powtop (v : 0 < x) : Tendsto (fun N : ℕ => powN N x) atTop atTop :=
  (tendsto_rpow_atTop v).comp tendsto_natCast_atTop_atTop
set_option maxHeartbeats 1400000 in
theorem logtop : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
set_option maxHeartbeats 1400000 in
theorem powdiff (h : 1 < N) (x y : ℝ) :
    powN N (x-y) = powN N x / powN N y := Real.rpow_sub (pn h) _ _
set_option maxHeartbeats 1400000 in
theorem logpow (h : 1 < N) (x : ℝ) :
    Real.log (powN N x) = x * Real.log N := Real.log_rpow (pn h) _

set_option maxHeartbeats 1400000 in
@[simp] theorem sgn_abs (k : Bool) : |sgn k|=1 := by cases k <;>simp [sgn]
set_option maxHeartbeats 1400000 in
@[simp] theorem val_one (T : Param) (k : Bool) (N : ℕ) : val T k N 1 = 1 := by
  simp [val,rough,atom]
set_option maxHeartbeats 1400000 in
theorem val_nn (T : Param) (N n : ℕ) : 0 ≤ val T true N n := by unfold val atom;split <;> simp
set_option maxHeartbeats 1400000 in
theorem val_abs (T : Param) (N n : ℕ) (k : Bool) : |val T k N n| ≤ val T true N n := by
  have u : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  unfold val atom
  split <;> cases k <;> simp
  exact u
set_option maxHeartbeats 1400000 in
theorem count_nn (T : Param) (N : ℕ) (X : ℝ) : 0 ≤ count T true N X :=
  sum_nonneg fun _ _ => val_nn _ _ _
set_option maxHeartbeats 1400000 in
theorem rate_nn (T : Param) (h : 1 < N) (x : ℝ) : 0 ≤ rate T true N x :=
  div_nonneg (mul_nonneg (lp h).le (count_nn _ _ _)) (powp h _).le
set_option maxHeartbeats 1400000 in
theorem rate_abs (T : Param) (h : 1 < N) (x : ℝ) (k : Bool) :
    |rate T k N x| ≤ rate T true N x := by
  simp only [rate,abs_div,abs_mul,abs_of_pos (lp h),abs_of_pos (powp h x)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => val_abs T N i k)) (lp h).le) (powp h _).le
set_option maxHeartbeats 1400000 in
theorem val_large (a : val T k N n ≠ 0) (b : n ≠ 1) : powN N T.s < n := by
  by_cases t : rough N T.M T.q n
  · exact (Wedge.powered T.mp).mp (Wedge.rough_big b t)
  simp [val,t] at a

set_option maxHeartbeats 1400000 in
theorem wheel_large (a : wheel T N d ≠ 0) : powN N T.s < d := by
  have b : d ≠ 1 := by intro t;simp [wheel,t] at a
  by_cases t : rough N T.M T.q d
  · exact (Wedge.powered T.mp).mp (Wedge.rough_big b t)
  simp [wheel,t] at a

set_option maxHeartbeats 1400000 in
theorem short (T : Param) (k : Bool) (h : 1 < N) (z : x ≤ T.s) :
    rate T k N x = 0 := by
  have a : count T k N (powN N x) = 0 := by
    refine sum_eq_zero fun n b => ?_
    obtain ⟨p,r⟩ := (mem_rest (powp h _).le).mp b
    exact not_not.mp fun y => not_lt.mpr (r.trans (powmono h z)) (val_large y p.ne')
  rw [rate,a,mul_zero,zero_div]

end
end R124.Paper.Rough
end

-- R124Port.RoughConv
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

set_option maxHeartbeats 1400000 in
theorem raw (k : Bool) (h : 0 < n) : Real.log n * atom k n =
    sgn k * ∑ d ∈ n.divisors, Λ d * atom k (n/d) := by
  apply Complex.ofReal_injective
  cases k
  · simpa [atom,sgn,Complex.ofReal_sum,Wedge.mob] using Wedge.mob_law.2 n h
  · simp [atom,sgn,ArithmeticFunction.vonMangoldt_sum]

set_option maxHeartbeats 1400000 in
theorem law (T : Param) (k : Bool) (N : ℕ) (h : 0 < n) : Real.log n * val T k N n =
    sgn k * ∑ d ∈ n.divisors, wheel T N d * val T k N (n/d) := by
  have e : ∀ d ∈ n.divisors, wheel T N d * val T k N (n/d) =
      if rough N T.M T.q n then Λ d * atom k (n/d) else 0 := by
    intro d hd
    simp only [Wedge.split_factors h hd,wheel,val]
    by_cases v : rough N T.M T.q d <;>simp [v,mul_ite]
  rw [sum_congr rfl e,val]
  split
  · exact raw k h
  simp

set_option maxHeartbeats 1400000 in
theorem rectangle (h : 0 ≤ X) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ ids X, ∑ d ∈ n.divisors, f d (n/d)) =
    ∑ m ∈ ids X, ∑ d ∈ ids (X/m), f d m := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1 / a.2,a.2⟩) (fun b _ => ⟨b.1*b.2,b.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ u
    obtain ⟨b,y⟩ := mem_sigma.mp u
    obtain ⟨p,r⟩ := (mem_ids h).mp b
    have z := (Nat.mem_divisors.mp y).1
    have w := Nat.pos_of_mem_divisors y
    have c : 0 < n/d := Nat.div_pos (Nat.le_of_dvd p z) w
    refine mem_sigma.mpr ⟨(mem_ids h).mpr ⟨c,(Nat.cast_le.mpr (Nat.div_le_self n d)).trans r⟩,
      (mem_ids (div_nonneg h (Nat.cast_nonneg _))).mpr ⟨w,?_⟩⟩
    change (d:ℝ) ≤ X / ↑(n/d)
    rw [le_div_iff₀ (Nat.cast_pos.mpr c),← Nat.cast_mul,Nat.mul_div_cancel' z];exact r
  · rintro ⟨m,d⟩ u
    obtain ⟨b,y⟩ := mem_sigma.mp u
    obtain ⟨p,_⟩ := (mem_ids h).mp b
    obtain ⟨w,r⟩ := (mem_ids (div_nonneg h (Nat.cast_nonneg m))).mp y
    have z := Nat.mul_pos p w
    refine mem_sigma.mpr ⟨(mem_ids h).mpr ⟨z,?_⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left d m,z.ne'⟩⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr p),mul_comm,← Nat.cast_mul] at r
    exact r
  · rintro ⟨n,d⟩ u
    have z := (Nat.mem_divisors.mp (mem_sigma.mp u).2).1
    simp [Nat.div_mul_cancel z]
  · rintro ⟨m,d⟩ u
    have p : 0 < d := (mem_Ioc.mp (mem_sigma.mp u).2).1
    simp [Nat.mul_div_cancel _ p]
  rintro ⟨n,d⟩ _;rfl

set_option maxHeartbeats 1400000 in
theorem roll (T : Param) (k : Bool) (h : 1 < N) (x : ℝ) :
    marked T k N x = sgn k * (∑ m ∈ ids (powN N (x-T.s)),
      psi T N (powN N x/m) * val T k N m) / powN N x := by
  have p := powp h x
  have v := powp h (x-T.s)
  have w := powp h T.s
  have mt := powmono h (sub_le_self x T.sp.le)
  unfold marked
  rw [sum_congr rfl fun n hn => law T k N ((mem_ids p.le).mp hn).1,← mul_sum,
    rectangle p.le (fun d m => wheel T N d * val T k N m)]
  congr 2
  simp only [psi,← Finset.sum_mul]
  symm
  refine sum_subset (fun i hi => (mem_ids p.le).mpr
    ⟨((mem_ids v.le).mp hi).1,((mem_ids v.le).mp hi).2.trans mt⟩) fun m hm u => ?_
  have a := ((mem_ids p.le).mp hm).1
  have b : powN N (x-T.s) < m := lt_of_not_ge fun t => u ((mem_ids v.le).mpr ⟨a,t⟩)
  have c := Nat.cast_pos (α:=ℝ) |>.mpr a
  rw [powdiff h,div_lt_iff₀ w,mul_comm,← div_lt_iff₀ c] at b
  refine mul_eq_zero_of_left (sum_eq_zero fun d hd => not_not.mp fun e => ?_) _
  exact not_lt.mpr (((mem_ids (div_pos p c).le).mp hd).2.trans b.le) (wheel_large e)

end
end R124.Paper.Rough
end

-- R124Port.RoughPnt
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

set_option maxHeartbeats 1400000 in
theorem split_sum (h : Y ≤ X) (a : ℕ → ℝ) :
    ∑ i ∈ Ioc ⌊Y⌋₊ ⌊X⌋₊, a i = ∑ i ∈ ids X, a i - ∑ i ∈ ids Y, a i := by
  have z := Nat.floor_mono h
  have m : ids X = ids Y ∪ Ioc ⌊Y⌋₊ ⌊X⌋₊ := by ext i;simp only [ids,mem_union,mem_Ioc];omega
  have d : Disjoint (ids Y) (Ioc ⌊Y⌋₊ ⌊X⌋₊) := by
    rw [disjoint_left];intro i hi hi';simp only [ids,mem_Ioc] at hi hi';omega
  rw [m,sum_union d];ring

set_option maxHeartbeats 1400000 in
theorem psi_sandwich (T : Param) (h : 1 < N) (r : powN N T.s ≤ X) :
    Chebyshev.theta X - Chebyshev.theta (powN N T.s) ≤ psi T N X ∧
    psi T N X ≤ Chebyshev.psi X - Chebyshev.psi (powN N T.s) := by
  have z := powp h T.s
  have w : psi T N (powN N T.s) = 0 := by
    refine sum_eq_zero fun i hi => not_not.mp fun u => ?_
    exact not_lt.mpr ((mem_ids z.le).mp hi).2 (wheel_large u)
  have e := split_sum r (wheel T N)
  change _ = psi T N X - psi T N (powN N T.s) at e
  rw [w,sub_zero] at e
  unfold Chebyshev.theta Chebyshev.psi
  rw [sum_filter,sum_filter,← e]
  change ∑ i ∈ ids X, (if Nat.Prime i then Real.log i else 0) -
    ∑ i ∈ ids (powN N T.s), (if Nat.Prime i then Real.log i else 0) ≤ _ ∧
    _ ≤ ∑ i ∈ ids X, Λ i - ∑ i ∈ ids (powN N T.s), Λ i
  rw [← split_sum r,← split_sum r]
  constructor
  · refine sum_le_sum fun i hi => ?_
    have b := (mem_Ioc.mp hi).1
    by_cases v : Nat.Prime i
    · have u : rough N T.M T.q i := by
        refine Or.inr ⟨v.pos,?_⟩
        rw [v.minFac_eq,Wedge.powered T.mp]
        exact (Nat.floor_lt z.le).mp b
      simp [wheel,u,v,ArithmeticFunction.vonMangoldt_apply_prime v]
    rw [ite_eq_right v]
    unfold wheel;split
    · exact ArithmeticFunction.vonMangoldt_nonneg
    exact le_rfl
  refine sum_le_sum fun i _ => ?_
  unfold wheel;split
  · exact le_rfl
  exact ArithmeticFunction.vonMangoldt_nonneg

set_option maxHeartbeats 1400000 in
theorem pnt_error (v : 0 < ε) {g : ℝ → ℝ}
    (l : Tendsto (fun x => g x/x) atTop (𝓝 1)) :
    ∀ᶠ x : ℝ in atTop, |g x-x| ≤ ε*x := by
  filter_upwards [Metric.tendsto_nhds.mp l ε v,eventually_gt_atTop 0] with x a h
  rw [Real.dist_eq,div_sub_one h.ne',abs_div,abs_of_pos h] at a
  exact ((div_lt_iff₀ h).mp a).le

set_option maxHeartbeats 1400000 in
theorem psi_scale (T : Param) (v : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ X : ℝ,
    powN N T.s ≤ X → |psi T N X - (X - powN N T.s)| ≤ ε*X := by
  obtain ⟨a,ha⟩ := eventually_atTop.1
    ((pnt_error (half_pos v) Chebyshev.tendsto_theta_div_atTop).and
     (pnt_error (half_pos v) Chebyshev.tendsto_psi_div_atTop))
  filter_upwards [(powtop T.sp).eventually (eventually_ge_atTop a),eventually_gt_atTop 1] with N b h
  intro X r
  obtain ⟨lo,hi⟩ := psi_sandwich T h r
  have x := abs_le.mp (ha X (b.trans r)).1
  have y := abs_le.mp (ha X (b.trans r)).2
  have m := abs_le.mp (ha _ b).1
  have n := abs_le.mp (ha _ b).2
  have e := mul_le_mul_of_nonneg_left r v.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end R124.Paper.Rough
end

-- R124Port.RoughMark
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

set_option maxHeartbeats 1400000 in
theorem cum_nn (T : Param) (N : ℕ) (x : ℝ) : 0 ≤ cum T true N x :=
  sum_nonneg fun _ _ => div_nonneg (val_nn _ _ _) (Nat.cast_nonneg _)
set_option maxHeartbeats 1400000 in
theorem counted (T : Param) (k : Bool) (N : ℕ) (h : 1 ≤ X) :
    ∑ n ∈ ids X, val T k N n = 1 + count T k N X := by
  rw [split_one h,sum_insert (one_out _),val_one,count]
set_option maxHeartbeats 1400000 in
theorem marked_floor (T : Param) (h : 1 < N) (z : 0 ≤ x) :
    T.s * rate T true N x ≤ marked T true N x := by
  unfold rate marked
  have p := powp h x
  rw [← mul_div_assoc,split_one (pow1 h z),sum_insert (one_out _),Nat.cast_one,Real.log_one,
    zero_mul,zero_add,← mul_assoc,count,mul_sum]
  apply div_le_div_of_nonneg_right _ p.le
  refine sum_le_sum fun n hn => ?_
  by_cases u : val T true N n = 0
  · simp [u]
  have v := val_large u ((mem_Ioc.mp hn).1.ne')
  have w := Real.log_le_log (powp h _) v.le
  rw [logpow h] at w
  exact mul_le_mul_of_nonneg_right w (val_nn _ _ _)

set_option maxHeartbeats 1400000 in
theorem relate (T : Param) (h : 1 < N)
    (w : ∀ X : ℝ, powN N T.s ≤ X → |psi T N X - (X - powN N T.s)| ≤ ε*X)
    (k : Bool) (z : T.s ≤ x) :
    |marked T k N x - sgn k * (cum T k N (x-T.s) - powN N (T.s-x) -
      rate T k N (x-T.s)/Real.log N)| ≤ ε*cum T true N (x-T.s) := by
  have p := powp h x
  have b := powp h T.s
  have l := lp h
  have c := powp h (x-T.s)
  have a : powN N (T.s-x) + rate T k N (x-T.s) / Real.log N =
      powN N T.s * (∑ m ∈ ids (powN N (x-T.s)), val T k N m) / powN N x := by
    rw [counted T k N (pow1 h (sub_nonneg.mpr z)),rate,powdiff h,powdiff h]
    field_simp
  rw [roll T k h,sub_sub, a,mul_div_assoc,← mul_sub,abs_mul,sgn_abs,one_mul,cum,cum,
    mul_sum,mul_sum,sum_div,sum_div,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  obtain ⟨f,e⟩ := (mem_ids c.le).mp hm
  have i : (0:ℝ) < m := Nat.cast_pos.mpr f
  rw [powdiff h,le_div_iff₀ b,mul_comm,← le_div_iff₀ i] at e
  have t := w _ e
  have eq : psi T N (powN N x/m) * val T k N m / powN N x -
      (val T k N m / m - powN N T.s * val T k N m / powN N x) =
      (psi T N (powN N x/m)-(powN N x/m - powN N T.s)) * val T k N m / powN N x := by
    field_simp
  rw [eq,abs_div,abs_mul,abs_of_pos p]
  refine (div_le_div_of_nonneg_right (mul_le_mul t (val_abs T N m k) (abs_nonneg _)
    ((abs_nonneg _).trans t)) p.le).trans_eq ?_
  field_simp

set_option maxHeartbeats 1400000 in
theorem master (T : Param) (v : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ k : Bool, ∀ x : ℝ, T.s ≤ x →
    |marked T k N x - sgn k * (cum T k N (x-T.s) - powN N (T.s-x) -
      rate T k N (x-T.s)/Real.log N)| ≤ ε*cum T true N (x-T.s) := by
  filter_upwards [eventually_gt_atTop 1,psi_scale T v] with N h w k x z using relate T h w k z

set_option maxHeartbeats 1400000 in
theorem dominates (T : Param) : ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, T.s ≤ x →
    T.s * rate T true N x ≤ 2 * cum T true N (x-T.s) := by
  filter_upwards [eventually_gt_atTop 1,master T one_pos] with N h w x z
  have p := (abs_le.mp (w true x z)).2
  have b : sgn true = 1 := rfl
  rw [b] at p
  have t := div_nonneg (rate_nn T h (x-T.s)) (lp h).le
  linarith [powp h (T.s-x),marked_floor T h (T.sp.le.trans z)]

end
end R124.Paper.Rough
end

-- R124Port.RoughSweep
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

set_option maxHeartbeats 1400000 in
def loc (N n : ℕ) : ℝ := Real.log n / Real.log N
set_option maxHeartbeats 1400000 in
theorem loc_nn (h : 1 < N) (v : 0 < n) : 0 ≤ loc N n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from v))) (lp h).le
set_option maxHeartbeats 1400000 in
theorem locpow (h : 1 < N) (v : 0 < n) : powN N (loc N n) = n :=
  Real.rpow_logb (pn h) (pN h).ne' (Nat.cast_pos.mpr v)
set_option maxHeartbeats 1400000 in
theorem loc_le (h : 1 < N) (v : 0 < n) : loc N n ≤ x ↔ (n:ℝ) ≤ powN N x := by
  rw [loc,div_le_iff₀ (lp h),← logpow h,Real.log_le_log_iff (Nat.cast_pos.mpr v) (powp h x)]
set_option maxHeartbeats 1400000 in
theorem lt_loc (h : 1 < N) (v : 0 < n) : x < loc N n ↔ powN N x < n :=
  lt_iff_lt_of_le_iff_le (loc_le h v)
set_option maxHeartbeats 1400000 in
theorem loc_lt (h : 1 < N) (v : 0 < n) : loc N n < x ↔ (n:ℝ) < powN N x := by
  rw [loc,div_lt_iff₀ (lp h),← logpow h,Real.log_lt_log_iff (Nat.cast_pos.mpr v) (powp h x)]

set_option maxHeartbeats 1400000 in
theorem pc (h : 1 < N) : Continuous (powN N) := by
  unfold powN
  exact continuous_const.rpow continuous_id (fun _ => Or.inl (pn h).ne')

set_option maxHeartbeats 1400000 in
theorem split_rest (h : 1 < N) (xy : x ≤ y) :
    rest (powN N x) = (rest (powN N y)).filter fun n => loc N n ≤ x := by
  ext n
  rw [mem_filter,mem_rest (powp h _).le,mem_rest (powp h _).le]
  by_cases w : 1 < n
  · rw [loc_le h (by omega)]
    exact ⟨fun z => ⟨⟨w,z.2.trans (powmono h xy)⟩,z.2⟩,fun z => ⟨w,z.2⟩⟩
  simp [w]

set_option maxHeartbeats 1400000 in
theorem ending (p : 0 ≤ y) (q : y ≤ x) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..x, (Set.Ici y).indicator f t) = ∫ t in y..x, f t := by
  have e : Set.Icc 0 x ∩ Set.Ici y = Set.Icc y x := by
    ext; simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici]
    constructor <;>intro v
    · exact ⟨v.2,v.1.2⟩
    exact ⟨⟨p.trans v.1,v.2⟩,v.1⟩
  rw [intervalIntegral.integral_of_le (p.trans q),← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ici,e,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le q]

set_option maxHeartbeats 1400000 in
theorem sweep (h : 1 < N) (p : 0 ≤ x) (v : ℕ → ℝ) {f : ℝ → ℝ} (c : Continuous f) :
    IntervalIntegrable (fun t => (∑ n ∈ rest (powN N t), v n) * f t) volume 0 x ∧
    (∫ t in (0:ℝ)..x, (∑ n ∈ rest (powN N t), v n) * f t) =
      ∑ n ∈ rest (powN N x), v n * ∫ t in loc N n..x, f t := by
  let S := rest (powN N x)
  let a (n : ℕ) := (Set.Ici (loc N n)).indicator fun t => v n * f t
  have i : ∀ n ∈ S, IntervalIntegrable (a n) volume 0 x := by
    intro n _
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp ((continuous_const.mul c).intervalIntegrable 0 x)).indicator
      measurableSet_Ici
  have e : ∀ t ≤ x, (∑ n ∈ rest (powN N t), v n) * f t = ∑ n ∈ S, a n t := by
    intro t b
    rw [split_rest h b,sum_filter,sum_mul]
    exact sum_congr rfl fun n _ => by simp [a,Set.indicator,ite_mul]
  constructor
  · refine (IntervalIntegrable.sum S i).congr ?_
    rw [Set.uIoc_of_le p]
    intro t ht
    simp only [Finset.sum_apply]
    exact (e t ht.2).symm
  have y : (∫ t in (0:ℝ)..x, (∑ n ∈ rest (powN N t), v n)*f t) =
      ∫ t in (0:ℝ)..x, ∑ n ∈ S, a n t := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le p]
    exact fun t ht => e t ht.2
  rw [y,intervalIntegral.integral_finsetSum i]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨r,d⟩ := (mem_rest (powp h _).le).mp hn
  have w : 0 < n := by omega
  unfold a
  rw [ending (loc_nn h w) ((loc_le h w).mpr d),intervalIntegral.integral_const_mul]

end
end R124.Paper.Rough
end

-- R124Port.RoughAbel
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

set_option maxHeartbeats 1400000 in
theorem int_decay (h : 1 < N) (x y a : ℝ) :
    (∫ t in y..x, powN N (a-t)) = (powN N (a-y)-powN N (a-x))/Real.log N := by
  have i : Continuous (fun t => powN N (a-t)) := (pc h).comp (continuous_const.sub continuous_id)
  have e : ∀ t : ℝ, HasDerivAt (fun z => -powN N (a-z) /Real.log N) (powN N (a-t)) t := by
    intro t
    have w := (HasDerivAt.const_rpow (pn h) ((hasDerivAt_id' t).const_sub a)).neg.div_const (Real.log N)
    convert! w using 1
    unfold powN;field_simp [(lp h).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e t) (i.intervalIntegrable y x)]
  ring

set_option maxHeartbeats 1400000 in
theorem int_growth (h : 1 < N) (x y a : ℝ) :
    (∫ t in y..x, powN N (t-a)) = (powN N (x-a)-powN N (y-a))/Real.log N := by
  have i : Continuous (fun t => powN N (t-a)) := (pc h).comp (continuous_id.sub continuous_const)
  have e : ∀ t : ℝ, HasDerivAt (fun z => powN N (z-a) /Real.log N) (powN N (t-a)) t := by
    intro t
    have w := (HasDerivAt.const_rpow (pn h) ((hasDerivAt_id' t).sub_const a)).div_const (Real.log N)
    convert! w using 1
    unfold powN;field_simp [(lp h).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e t) (i.intervalIntegrable y x)]
  ring

set_option maxHeartbeats 1400000 in
@[simp] theorem p0 (N : ℕ) : powN N 0 = 1 := Real.rpow_zero _

set_option maxHeartbeats 1400000 in
theorem harmonic (T : Param) (k : Bool) (h : 1 < N) (p : 0 ≤ x) :
    IntervalIntegrable (rate T k N) volume 0 x ∧
    cum T k N x = 1 + rate T k N x / Real.log N + ∫ t in (0:ℝ)..x, rate T k N t := by
  let f (t : ℝ) := Real.log N * powN N (0-t)
  have c : Continuous f := continuous_const.mul ((pc h).comp (continuous_const.sub continuous_id))
  obtain ⟨i,r⟩ := sweep h p (val T k N) c
  have u : rate T k N = fun t => (∑ n ∈ rest (powN N t),val T k N n) * f t := by
    funext t
    unfold f
    rw [rate,count,powdiff h,p0];ring
  refine ⟨u.symm ▸ i,?_⟩
  have s : rate T k N x / Real.log N = ∑ n ∈ rest (powN N x), val T k N n/powN N x := by
    rw [← sum_div,rate,count];field_simp [(lp h).ne']
  rw [s,u,r,cum,split_one (pow1 h p),sum_insert (one_out _),val_one,Nat.cast_one,div_one, add_assoc,← sum_add_distrib]
  refine congrArg (fun t => 1 + t) (sum_congr rfl fun n hn => ?_)
  unfold f
  have a := powp h x
  have v : 0 < n := by have := (mem_Ioc.mp hn).1;omega
  rw [intervalIntegral.integral_const_mul,int_decay h,powdiff h,powdiff h,p0,locpow h v]
  field_simp [(lp h).ne']
  ring

set_option maxHeartbeats 1400000 in
theorem weighted (T : Param) (k : Bool) (h : 1 < N) (p : 0 ≤ x) :
    IntervalIntegrable (fun t => rate T k N t * powN N (t-x)) volume 0 x ∧
    x * rate T k N x - marked T k N x = ∫ t in (0:ℝ)..x, rate T k N t * powN N (t-x) := by
  obtain ⟨i,r⟩ := sweep h p (val T k N)
    (continuous_const (y:=Real.log N / powN N x))
  have u : (fun t => rate T k N t * powN N (t-x)) =
      fun t => (∑ n ∈ rest (powN N t),val T k N n) * (Real.log N / powN N x) := by
    funext t
    rw [rate,count,powdiff h];field_simp [(powp h t).ne']
  refine ⟨u.symm ▸ i,?_⟩
  rw [u,r,marked,rate,count,split_one (pow1 h p),sum_insert (one_out _),Nat.cast_one,Real.log_one,
    zero_mul,zero_add,mul_sum,sum_div,sum_div,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,loc]
  field_simp [(lp h).ne']

end
end R124.Paper.Rough
end

-- R124Port.RoughRates
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {C : ℝ}

set_option maxHeartbeats 1400000 in
theorem init (T : Param) (k : Bool) (h : 1 < N) (z : 0 ≤ x) (w : x ≤ T.s) :
    cum T k N x = 1 := by
  rw [(harmonic T k h z).2,short T k h w,zero_div,add_zero]
  have e : Set.EqOn (rate T k N) (fun _ => (0:ℝ)) [[0,x]] := by
    rw [Set.uIcc_of_le z]
    exact fun _ ht => short T k h (ht.2.trans w)
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_zero,add_zero]

set_option maxHeartbeats 1400000 in
theorem cum_bound (T : Param) (h : 1 < N) (l : 1 ≤ Real.log N) (z : 0 ≤ x) (r : x ≤ X)
    (b : ∀ y : ℝ, 0 ≤ y → y ≤ X → rate T true N y ≤ C) :
    cum T true N x ≤ 1+C+C*X := by
  have e := (rate_nn T h x).trans (b x z r)
  have i := intervalIntegral.norm_integral_le_of_norm_le_const (f:=rate T true N) (a:=0) (b:=x)
    (C:=C) (by
      rw [Set.uIoc_of_le z]
      intro t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (rate_nn T h _)]
      exact b t ht.1.le (ht.2.trans r))
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg z] at i
  rw [(harmonic T true h z).2]
  exact add_le_add (add_le_add le_rfl ((div_le_self (rate_nn T h _) l).trans (b x z r)))
    (((le_abs_self _).trans i).trans (mul_le_mul_of_nonneg_left r e))

set_option maxHeartbeats 1400000 in
theorem bounded (T : Param) (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
    0 ≤ x → x ≤ (j:ℝ) * T.s → rate T true N x ≤ C ∧ cum T true N x ≤ C := by
  induction j with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_gt_atTop 1] with N h x z r
    have w : x ≤ T.s := r.trans (by simpa using T.sp.le)
    rw [short T true h w,init T true h z w];simp
  | succ j ih =>
    obtain ⟨C,c,b⟩ := ih
    let D := 2*C/T.s
    have v : 0 ≤ D := div_nonneg (by positivity) T.sp.le
    let A := ((j.succ:ℕ):ℝ)*T.s
    have a : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) T.sp.le
    refine ⟨1+D+D*A,by positivity,?_⟩
    filter_upwards [eventually_gt_atTop 1,logtop.eventually (eventually_ge_atTop 1),dominates T,b]
      with N h l t u
    have q : ∀ x : ℝ, 0 ≤ x → x ≤ A → rate T true N x ≤ D := by
      intro x _ r
      rcases le_total x T.s with w|w
      · rw [short T true h w];exact v
      have i : x-T.s ≤ j*T.s := by unfold A at r;push_cast at r;linarith
      rw [show D=2*C/T.s from rfl,le_div_iff₀ T.sp,mul_comm]
      exact (t x w).trans (mul_le_mul_of_nonneg_left (u _ (sub_nonneg.mpr w) i).2 (by norm_num))
    intro x z r
    refine ⟨(q x z r).trans ?_,cum_bound T h l z r q⟩
    change D ≤ 1+D+D*A
    linarith [mul_nonneg v a]

set_option maxHeartbeats 1400000 in
theorem bounds (T : Param) (X : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
    0 ≤ x → x ≤ X → rate T true N x ≤ C ∧ cum T true N x ≤ C := by
  obtain ⟨j,r⟩ := exists_nat_ge (X/T.s)
  obtain ⟨C,c,b⟩ := bounded T j
  exact ⟨C,c,b.mono fun _ t x z u => t x z (u.trans ((div_le_iff₀ T.sp).mp r))⟩

set_option maxHeartbeats 1400000 in
theorem weighted_small (T : Param) (k : Bool) (h : 1 < N) (z : 0 ≤ x)
    (b : ∀ y : ℝ, 0 ≤ y → y ≤ x → rate T true N y ≤ C) :
    |x * rate T k N x - marked T k N x| ≤ C / Real.log N := by
  have a := (rate_nn T h x).trans (b x z le_rfl)
  have c : Continuous (fun t => C * powN N (t-x)) :=
    continuous_const.mul ((pc h).comp (continuous_id.sub continuous_const))
  rw [(weighted T k h z).2,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le z ?_ (c.intervalIntegrable 0 x)).trans ?_
  · exact Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (powp h _)]
      exact mul_le_mul_of_nonneg_right ((rate_abs T h _ k).trans (b t ht.1.le ht.2)) (powp h _).le
  · rw [intervalIntegral.integral_const_mul,int_growth h,sub_self,p0,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right a
      (sub_le_self _ (powp h _).le)) (lp h).le

end
end R124.Paper.Rough
end

-- R124Port.RoughDelay
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

set_option maxHeartbeats 1400000 in
theorem delay (T : Param) (X : ℝ) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : Bool, ∀ x : ℝ, T.s ≤ x → x ≤ X →
    |x * rate T k N x - sgn k * (cum T k N (x-T.s) - powN N (T.s-x))| ≤ ε := by
  obtain ⟨C,c,b⟩ := bounds T X
  have e : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop 1,b,master T (div_pos e c),
    (logtop.const_div_atTop C).eventually (gt_mem_nhds e)] with N h t w a k x r v
  have A : C/Real.log N < ε/3 := a
  have z := sub_nonneg.mpr r
  have o := (sub_le_self x T.sp.le).trans v
  have i := weighted_small T k h (T.sp.le.trans r)
    (fun y u yx => (t y u (yx.trans v)).1)
  have j := (w k x r).trans (mul_le_mul_of_nonneg_left (t _ z o).2 (div_pos e c).le)
  rw [div_mul_cancel₀ _ c.ne'] at j
  have u := (rate_abs T h (x-T.s) k).trans (t _ z o).1
  have f : |sgn k * (cum T k N (x-T.s)-powN N (T.s-x)-rate T k N (x-T.s)/Real.log N) -
      sgn k * (cum T k N (x-T.s)-powN N (T.s-x))| ≤ C/Real.log N := by
    rw [← mul_sub,sub_right_comm,sub_self,zero_sub,abs_mul,sgn_abs,one_mul,abs_neg,abs_div,
      abs_of_pos (lp h)]
    exact div_le_div_of_nonneg_right u (lp h).le
  refine (abs_sub_le _ (marked T k N x) _).trans ?_
  exact (add_le_add i ((abs_sub_le _ _ _).trans (add_le_add j f))).trans (by linarith)

set_option maxHeartbeats 1400000 in
def dens (T : Param) (k : Bool) (g : ℝ → ℝ) (x : ℝ) :=
  sgn k * g (max T.s x - T.s) / max T.s x

set_option maxHeartbeats 1400000 in
def flow (T : Param) (k : Bool) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | j+1 => fun x => 1 + ∫ t in T.s..max T.s x, dens T k (flow T k j) t

set_option maxHeartbeats 1400000 in
theorem dens_cont (T : Param) (k : Bool) {g : ℝ → ℝ} (c : Continuous g) :
    Continuous (dens T k g) := by
  have m : Continuous (fun x => max T.s x) := continuous_const.max continuous_id
  exact (continuous_const.mul (c.comp (m.sub continuous_const))).div m
    fun _ => (T.sp.trans_le (le_max_left _ _)).ne'

set_option maxHeartbeats 1400000 in
theorem flow_cont (T : Param) (k : Bool) (j : ℕ) : Continuous (flow T k j) := by
  induction j with
  | zero => exact continuous_const
  | succ j c =>
    rw [flow]
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (dens_cont T k c).intervalIntegrable _).comp
        (continuous_const.max continuous_id))

set_option maxHeartbeats 1400000 in
theorem density_error {g : ℝ → ℝ} (h : 1 < N) (r : T.s ≤ x)
    (d : |x * rate T k N x - sgn k * (cum T k N (x-T.s) - powN N (T.s-x))| ≤ ε)
    (b : |cum T k N (x-T.s) - g (x-T.s)| ≤ ε) :
    |rate T k N x - dens T k g x| ≤ (2*ε + powN N (T.s-x))/T.s := by
  have a := powp h (T.s-x)
  have i := (abs_nonneg _).trans d
  have xx := T.sp.trans_le r
  have y : |sgn k * (cum T k N (x-T.s)-powN N (T.s-x)) - sgn k * g (x-T.s)| ≤
      ε + powN N (T.s-x) := by
    rw [← mul_sub,abs_mul,sgn_abs,one_mul,sub_right_comm,sub_eq_add_neg _ (powN N _)]
    exact (abs_add_le _ _).trans (add_le_add b (by rw [abs_neg,abs_of_pos a]))
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) T.sp r)
  rw [le_div_iff₀ xx,mul_comm,← abs_of_pos xx,← abs_mul,mul_sub,abs_of_pos xx,dens,max_eq_right r,mul_div_cancel₀ _ xx.ne']
  exact ((abs_sub_le _ _ _).trans (add_le_add d y)).trans (by linarith)

end
end R124.Paper.Rough
end

-- R124Port.RoughRenew
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {C : ℝ}

set_option maxHeartbeats 1400000 in
theorem int_error (h : 1 < N) (p : 0 < ε) (r : T.s ≤ x) (q : x ≤ X) {f : ℝ → ℝ}
    (u : ∀ t : ℝ, T.s ≤ t → t ≤ x → |f t| ≤ (2*ε+powN N (T.s-t))/T.s) :
    |∫ t in T.s..x, f t| ≤ (2*ε*X + 1/Real.log N)/T.s := by
  have d : Continuous (fun t => powN N (T.s-t)) := (pc h).comp (continuous_const.sub continuous_id)
  have g := (continuous_const (y:=2*ε) |>.add d).div_const T.s
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le r ?_ (g.intervalIntegrable T.s x)).trans ?_
  · exact Eventually.of_forall fun t ht => by rw [Real.norm_eq_abs];exact u t ht.1.le ht.2
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add intervalIntegrable_const
    (d.intervalIntegrable T.s x),intervalIntegral.integral_const,int_decay h,sub_self,p0,smul_eq_mul,
    mul_comm (x-T.s)]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ((sub_le_self x T.sp.le).trans q) (by positivity))
    (div_le_div_of_nonneg_right (sub_le_self _ (powp h _).le) (lp h).le)) T.sp.le

set_option maxHeartbeats 1400000 in
theorem cut_harmonic (h : 1 < N) (k : Bool) (r : T.s ≤ x) :
    IntervalIntegrable (rate T k N) volume T.s x ∧
    cum T k N x = 1 + rate T k N x / Real.log N + ∫ t in T.s..x, rate T k N t := by
  obtain ⟨i,d⟩ := harmonic T k h (T.sp.le.trans r)
  have v : IntervalIntegrable (rate T k N) volume T.s x := by
    apply i.mono_set
    rw [Set.uIcc_of_le r,Set.uIcc_of_le (T.sp.le.trans r)]
    exact Set.Icc_subset_Icc T.sp.le le_rfl
  have e : (∫ t in (0:ℝ)..T.s, rate T k N t) = 0 := by
    have b : Set.EqOn (rate T k N) (fun _ => (0:ℝ)) [[0,T.s]] := by
      rw [Set.uIcc_of_le T.sp.le]
      exact fun _ ht => short T k h ht.2
    rw [intervalIntegral.integral_congr b,intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (harmonic T k h T.sp.le).1 v,e,zero_add] at d
  exact ⟨v,d⟩

set_option maxHeartbeats 1400000 in
theorem compare {j : ℕ} (h : 1 < N) (p : 0 < ε) (r : T.s ≤ x) (q : x ≤ X)
    (i : rate T true N x ≤ C)
    (d : ∀ t : ℝ, T.s ≤ t → t ≤ x →
      |t*rate T k N t - sgn k * (cum T k N (t-T.s) - powN N (T.s-t))| ≤ ε)
    (b : ∀ t : ℝ, T.s ≤ t → t ≤ x → |cum T k N (t-T.s)-flow T k j (t-T.s)| ≤ ε) :
    |cum T k N x - flow T k (j+1) x| ≤ C/Real.log N + (2*ε*X + 1/Real.log N)/T.s := by
  have u := int_error h p r q (f:=fun t => rate T k N t - dens T k (flow T k j) t)
    (fun t a z => density_error h a (d t a z) (b t a z))
  obtain ⟨v,o⟩ := cut_harmonic h k r
  rw [intervalIntegral.integral_sub v ((dens_cont T k (flow_cont T k j)).intervalIntegrable _ _)] at u
  simp only [o,flow,max_eq_right r]
  rw [add_assoc,add_sub_add_left_eq_sub,add_sub_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ u)
  rw [abs_div,abs_of_pos (lp h)]
  exact div_le_div_of_nonneg_right ((rate_abs T h x k).trans i) (lp h).le

set_option maxHeartbeats 1400000 in
theorem uniform_flow (T : Param) (j : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k : Bool, ∀ x : ℝ,
    0 ≤ x → x ≤ j*T.s → |cum T k N x-flow T k j x| ≤ ε := by
  induction j with
  | zero =>
    intro ε p
    filter_upwards [eventually_gt_atTop 1] with N h k x z r
    have w : x ≤ T.s := r.trans (by simpa using T.sp.le)
    rw [init T k h z w,flow,sub_self,abs_zero]
    exact p.le
  | succ j ih =>
    intro ε p
    let X := ((j.succ:ℕ):ℝ)*T.s
    have a : 0 < X := mul_pos (by positivity) T.sp
    let δ := ε*T.s/(4*X)
    have g := T.sp
    have v : 0 < δ := by unfold δ;positivity
    obtain ⟨C,c,b⟩ := bounds T X
    have e : 0 < ε/4 := by positivity
    have o : 0 < ε*T.s/4 := by positivity
    filter_upwards [eventually_gt_atTop 1,b,ih δ v,delay T X v,
      (logtop.const_div_atTop C).eventually (gt_mem_nhds e),
      (logtop.const_div_atTop 1).eventually (gt_mem_nhds o)] with N h m i d r l k x z q
    rcases le_total x T.s with w|w
    · simp only [init T k h z w,flow,max_eq_left w,intervalIntegral.integral_same,add_zero,sub_self,abs_zero]
      exact p.le
    refine (compare (j:=j) (X:=X) h v w q (m x z q).1
      (fun t u y => d k t u (y.trans q)) (fun t u y => i k _ (sub_nonneg.mpr u)
        (by push_cast at q;linarith))).trans ?_
    have R : C/Real.log N < ε/4 := r
    have L : 1/Real.log N < ε*T.s/4 := l
    have Z : 2*δ*X = ε*T.s/2 := by unfold δ;field_simp;ring
    rw [Z,← le_sub_iff_add_le',div_le_iff₀ g]
    nlinarith [mul_lt_mul_of_pos_right R g]

end
end R124.Paper.Rough
end

-- R124Port.RoughDensity
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

set_option maxHeartbeats 1400000 in
def curve (T : Param) (k : Bool) := dens T k (flow T k T.M)

set_option maxHeartbeats 1400000 in
theorem curve_cont (T : Param) (k : Bool) : Continuous (curve T k) :=
  dens_cont T k (flow_cont T k T.M)

set_option maxHeartbeats 1400000 in
theorem horizon (T : Param) : 1 ≤ (T.M:ℝ)*T.s := by
  have v : (0:ℝ) < T.M := Nat.cast_pos.mpr T.mp
  unfold Param.s
  rw [mul_div_cancel₀ _ v.ne']
  exact_mod_cast (show 1 ≤ T.q from T.qp)

set_option maxHeartbeats 1400000 in
theorem rate_curve (T : Param) (p : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ k : Bool, ∀ x : ℝ, T.s ≤ x → x ≤ 1 →
    |rate T k N x - curve T k x| ≤ ε + powN N (T.s-x)/T.s := by
  have a := T.sp
  have b : 0 < ε*T.s/2 := by positivity
  filter_upwards [uniform_flow T T.M _ b,delay T 1 b,eventually_gt_atTop 1] with N i d h k x u w
  refine (density_error (g:=flow T k T.M) h u (d k x u w)
    (i k _ (sub_nonneg.mpr u) ((sub_le_self x a.le).trans (w.trans (horizon T))))).trans_eq ?_
  field_simp

set_option maxHeartbeats 1400000 in
theorem interior (T : Param) (a : T.s < X) (p : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ k : Bool, ∀ x : ℝ, X ≤ x → x ≤ 1 →
    |rate T k N x - curve T k x| ≤ ε := by
  have u := ((powtop (sub_pos.mpr a)).const_div_atTop 1).eventually
    (gt_mem_nhds (mul_pos (half_pos p) T.sp))
  filter_upwards [rate_curve T (half_pos p),u,eventually_gt_atTop 1] with N b d h k x r w
  have o : powN N (T.s-X) < ε/2*T.s := by
    rw [show T.s-X = 0-(X-T.s) by ring,powdiff h,p0]
    exact d
  have t := (div_lt_iff₀ T.sp).mpr ((powmono h (sub_le_sub_left r T.s)).trans_lt o)
  exact (b k x (a.le.trans r) w).trans (by linarith)

set_option maxHeartbeats 1400000 in
def wt (T : Param) (k : Bool) (N n : ℕ) := val T k N n / n
set_option maxHeartbeats 1400000 in
def mass (T : Param) (k : Bool) (N : ℕ) (x : ℝ) := ∑ n ∈ rest (powN N x), wt T k N n
set_option maxHeartbeats 1400000 in
def start (T : Param) (k : Bool) (x : ℝ) := ∫ t in T.s..max T.s x, curve T k t

set_option maxHeartbeats 1400000 in
theorem wt_abs (T : Param) (N n : ℕ) (k : Bool) :
    |wt T k N n| ≤ wt T true N n := by
  rw [wt,wt,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (val_abs T N n k) (Nat.cast_nonneg _)

set_option maxHeartbeats 1400000 in
theorem mass_eq (T : Param) (k : Bool) (h : 1 < N) (z : 0 ≤ x) :
    cum T k N x = 1 + mass T k N x := by
  rw [cum,split_one (pow1 h z),sum_insert (one_out _),val_one,Nat.cast_one,div_one]
  rfl

set_option maxHeartbeats 1400000 in
theorem mass_agree (T : Param) (k : Bool) (h : 1 < N) (w : x ≤ T.s) :
    mass T k N x = start T k x := by
  rw [start,max_eq_left w,intervalIntegral.integral_same]
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨i,d⟩ := (mem_rest (powp h _).le).mp hn
  have e : val T k N n = 0 :=
    not_not.mp fun b => not_lt.mpr (d.trans (powmono h w)) (val_large b i.ne')
  rw [wt,e,zero_div]

set_option maxHeartbeats 1400000 in
theorem mass_uniform (T : Param) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : Bool, ∀ x : ℝ, x ≤ 1 →
    |mass T k N x - start T k x| ≤ ε := by
  filter_upwards [uniform_flow T (T.M+1) _ p,eventually_gt_atTop 1] with N i h k x r
  rcases le_total x T.s with u|u
  · rw [mass_agree T k h u,sub_self,abs_zero];exact p.le
  have b := i k x (T.sp.le.trans u) (r.trans ((horizon T).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) T.sp.le)))
  simpa only [flow,mass_eq T k h (T.sp.le.trans u),add_sub_add_left_eq_sub,start,curve] using b

set_option maxHeartbeats 1400000 in
theorem start_cont (T : Param) (k : Bool) : Continuous (start T k) :=
  (intervalIntegral.continuous_primitive (curve_cont T k).intervalIntegrable _).comp
    (continuous_const.max continuous_id)

end
end R124.Paper.Rough
end

-- R124Port.RoughWindow
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}

set_option maxHeartbeats 1400000 in
def win (N : ℕ) (u v : ℝ) := (Ioc 1 N).filter fun n => u < loc N n ∧ loc N n ≤ v
set_option maxHeartbeats 1400000 in
def strictWin (N : ℕ) (u v : ℝ) := (Ioc 1 N).filter fun n => u < loc N n ∧ loc N n < v

set_option maxHeartbeats 1400000 in
def pay (T : Param) (k : Bool) (N : ℕ) (u v : ℝ) (f : ℝ → ℝ) :=
  ∑ n ∈ win N u v, wt T k N n * f (loc N n)
set_option maxHeartbeats 1400000 in
def takePay (T : Param) (k : Bool) (N : ℕ) (u v : ℝ) (f : ℝ → ℝ) :=
  ∑ n ∈ strictWin N u v, wt T k N n * f (loc N n)
set_option maxHeartbeats 1400000 in
def size (T : Param) (N : ℕ) (u v : ℝ) := ∑ n ∈ win N u v, wt T true N n
set_option maxHeartbeats 1400000 in
def base (T : Param) (k : Bool) (u v : ℝ) (f : ℝ → ℝ) :=
  ∫ t in u..v, curve T k t * f t

set_option maxHeartbeats 1400000 in
theorem win_iff : n ∈ win N u v ↔ (1 < n ∧ n ≤ N) ∧ u < loc N n ∧ loc N n ≤ v := by
  simp only [win,mem_filter,mem_Ioc]
set_option maxHeartbeats 1400000 in
theorem strict_iff :
    n ∈ strictWin N u v ↔ (1 < n ∧ n ≤ N) ∧ u < loc N n ∧ loc N n < v := by
  simp only [strictWin,mem_filter,mem_Ioc]

set_option maxHeartbeats 1400000 in
theorem val_away (h : 1 < N) (a : 1 < n) (w : wt T k N n ≠ 0) : T.s < loc N n := by
  refine (lt_loc h (by omega)).mpr (val_large (k:=k) ?_ a.ne')
  exact fun r => w (by rw [wt,r,zero_div])

set_option maxHeartbeats 1400000 in
theorem loc_top (h : 1 < N) (a : 0 < n) (b : n ≤ N) : loc N n ≤ 1 := by
  rw [loc_le h a,powN,Real.rpow_one]
  exact_mod_cast b

set_option maxHeartbeats 1400000 in
theorem win_part (h : 1 < N) (r : v ≤ 1) :
    win N u v = (rest (powN N v)).filter fun n => u < loc N n := by
  have t := powmono h r
  change powN N v ≤ (N:ℝ)^(1:ℝ) at t
  rw [Real.rpow_one] at t
  ext n
  rw [win_iff,mem_filter,mem_rest (powp h _).le]
  by_cases i : 1 < n
  · rw [loc_le h (by omega)]
    exact ⟨fun a => ⟨⟨i,a.2.2⟩,a.2.1⟩,fun a => ⟨⟨i,Nat.cast_le.mp (a.1.2.trans t)⟩,a.2,a.1.2⟩⟩
  simp [i]

set_option maxHeartbeats 1400000 in
theorem interval_mass (h : 1 < N) (T : Param) (k : Bool) (a : u ≤ v) (r : v ≤ 1) :
    ∑ n ∈ win N u v, wt T k N n = mass T k N v - mass T k N u := by
  rw [mass,mass,win_part h r,split_rest h a,eq_sub_iff_add_eq,add_comm]
  simpa only [not_le] using sum_filter_add_sum_filter_not (rest (powN N v))
    (fun n => loc N n ≤ u) (wt T k N)

set_option maxHeartbeats 1400000 in
theorem base_mass (T : Param) (k : Bool) (a : T.s ≤ u) (b : u ≤ v) :
    (∫ t in u..v, curve T k t) = start T k v - start T k u := by
  rw [start,start,max_eq_right a,max_eq_right (a.trans b),← intervalIntegral.integral_add_adjacent_intervals
    ((curve_cont T k).intervalIntegrable T.s u) ((curve_cont T k).intervalIntegrable u v)]
  ring

set_option maxHeartbeats 1400000 in
theorem win_split (N : ℕ) (a : u ≤ v) (b : v ≤ w) (f : ℕ → ℝ) :
    ∑ n ∈ win N u w, f n = ∑ n ∈ win N u v, f n + ∑ n ∈ win N v w, f n := by
  have e : win N u w = win N u v ∪ win N v w := by
    ext n;rw [mem_union,win_iff,win_iff,win_iff]
    constructor
    · intro t
      rcases le_or_gt (loc N n) v with y|y
      · exact Or.inl ⟨t.1,t.2.1,y⟩
      exact Or.inr ⟨t.1,y,t.2.2⟩
    rintro (t|t)
    · exact ⟨t.1,t.2.1,t.2.2.trans b⟩
    exact ⟨t.1,a.trans_lt t.2.1,t.2.2⟩
  rw [e,sum_union]
  exact disjoint_left.mpr fun _ m n => not_lt.mpr (win_iff.mp m).2.2 (win_iff.mp n).2.1

set_option maxHeartbeats 1400000 in
theorem wt_nn (T : Param) (N n : ℕ) : 0 ≤ wt T true N n :=
  div_nonneg (val_nn _ _ _) (Nat.cast_nonneg _)

set_option maxHeartbeats 1400000 in
theorem stable (T : Param) (k : Bool) (N : ℕ)
    (h : ∀ x ∈ Set.Icc u v, |f x - g x| ≤ e) :
    |pay T k N u v f - pay T k N u v g| ≤ size T N u v * e := by
  rw [pay,pay,←sum_sub_distrib,size,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  obtain ⟨a,b⟩ := (win_iff.mp hn).2
  rw [←mul_sub,abs_mul]
  exact mul_le_mul (wt_abs _ _ _ _) (h _ ⟨a.le,b⟩) (abs_nonneg _) (wt_nn _ _ _)

set_option maxHeartbeats 1400000 in
theorem win_limit (T : Param) (p : 0 < τ) : ∀ᶠ N : ℕ in atTop, ∀ k : Bool,
    ∀ u v, T.s ≤ u → u ≤ v → v ≤ 1 →
    |(∑ n ∈ win N u v, wt T k N n) - ∫ t in u..v, curve T k t| ≤ τ := by
  filter_upwards [mass_uniform T (half_pos p),eventually_gt_atTop 1] with N b h k u v a c d
  rw [interval_mass h T k c d,base_mass T k a c,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (b k v d) (b k u (c.trans d))).trans_eq (add_halves τ))

end
end R124.Paper.Rough
end

-- R124Port.RoughQuad
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
def cell := Set.Icc (0:ℝ) 1
set_option maxHeartbeats 1400000 in
theorem compact_cell : IsCompact cell := isCompact_Icc
set_option maxHeartbeats 1400000 in
theorem envelope (T : Param) (k : Bool) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ cell, |curve T k x| ≤ C := by
  obtain ⟨C,b⟩ := compact_cell.exists_bound_of_continuousOn (curve_cont T k).continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun x hx => ?_⟩
  simpa only [Real.norm_eq_abs] using (b x hx).trans (le_max_right 1 C)

set_option maxHeartbeats 1400000 in
theorem size_bound (T : Param) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ u v : ℝ,
    size T N u v ≤ C := by
  obtain ⟨C,_,b⟩ := bounds T 1
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  filter_upwards [b,eventually_gt_atTop 1] with N t h u v
  have r := (t 1 zero_le_one le_rfl).2
  rw [mass_eq T true h zero_le_one,mass,powN,Real.rpow_one,rest,Nat.floor_natCast] at r
  refine le_trans ?_ (le_max_right 1 C)
  refine le_trans ?_ ((le_add_of_nonneg_left zero_le_one).trans r)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => wt_nn T N n)

set_option maxHeartbeats 1400000 in
theorem tight (T : Param) (p : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ u v : ℝ, T.s ≤ u → v ≤ 1 → v-u ≤ δ → size T N u v ≤ ε := by
  obtain ⟨C,c,b⟩ := envelope T true
  have a := zero_lt_one.trans_le c
  let δ := ε/2/C
  refine ⟨δ,div_pos (half_pos p) a,?_⟩
  filter_upwards [win_limit T (half_pos p)] with N h u v s r e
  rcases le_total u v with l|l
  · have t := (abs_le.mp (h true u v s l r)).2
    have d := intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=v)
      (f:=curve T true) (C:=C) (by
        rw [Set.uIoc_of_le l]
        intro x hx
        rw [Real.norm_eq_abs]
        exact b x ⟨T.sp.le.trans (s.trans hx.1.le),hx.2.trans r⟩)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l)] at d
    have j := (le_div_iff₀ a).mp e
    unfold size
    linarith [(abs_le.mp d).2]
  have f : win N u v = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn =>
    not_lt.mpr l ((win_iff.mp hn).2.1.trans_le (win_iff.mp hn).2.2)
  rw [size,f,sum_empty];exact p.le

set_option maxHeartbeats 1400000 in
theorem quad (T : Param) (k : Bool) (_p : 0 < e)
    (t : ∀ u v, T.s ≤ u → u ≤ v → v ≤ 1 →
      |(∑ n ∈ win N u v, wt T k N n) - ∫ t in u..v, curve T k t| ≤ τ)
    (c : Continuous f) (b : ∀ x ∈ cell, |f x| ≤ C)
    (d : ∀ x ∈ cell, |curve T k x| ≤ D)
    (osc : ∀ x ∈ cell, ∀ y ∈ cell, |x-y| < δ → |f x - f y| ≤ e)
    (j : ℕ) (a : T.s ≤ u) (l : u ≤ v) (r : v ≤ 1)
    (h : (v-u)*(1/2:ℝ)^j < δ) :
    |pay T k N u v f - base T k u v f| ≤
      (size T N u v + D*(v-u)) * e + 2^j * (τ*C) := by
  have cc := curve_cont T k
  have m1 : Continuous (fun t => curve T k t * f t) := cc.mul c
  induction j generalizing u v with
  | zero =>
    simp only [pow_zero,mul_one,one_mul] at h ⊢
    have hu : u ∈ cell := ⟨T.sp.le.trans a,l.trans r⟩
    have mem : ∀ x ∈ Set.Icc u v, x ∈ cell := fun _ hx => ⟨hu.1.trans hx.1,hx.2.trans r⟩
    have near : ∀ x ∈ Set.Icc u v, |f x - f u| ≤ e := by
      intro x hx
      refine osc _ (mem _ hx) _ hu ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact lt_of_le_of_lt (by linarith [hx.2]) h
    have s := stable T k N (g:=fun _ => f u) near
    have m : pay T k N u v (fun _ => f u) = (∑ n ∈ win N u v, wt T k N n) * f u :=
      (sum_mul _ _ _).symm
    rw [m] at s
    have o := t _ _ a l r
    have w := mul_le_mul o (b _ hu) (abs_nonneg _) ((abs_nonneg _).trans o)
    rw [←abs_mul,sub_mul] at w
    have g := intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=v)
      (f:=fun x => curve T k x * f x - curve T k x * f u) (C:=D*e) (by
        rw [Set.uIoc_of_le l]
        intro x hx
        have y := Set.Ioc_subset_Icc_self hx
        rw [Real.norm_eq_abs,←mul_sub,abs_mul]
        have q := d _ (mem _ y)
        exact mul_le_mul q (near _ y) (abs_nonneg _) ((abs_nonneg _).trans q))
    have m2 : Continuous (fun t => curve T k t * f u) := cc.mul continuous_const
    rw [Real.norm_eq_abs,intervalIntegral.integral_sub (m1.intervalIntegrable _ _)
      (m2.intervalIntegrable _ _),intervalIntegral.integral_mul_const,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)] at g
    unfold base
    refine (le_trans (le_of_eq ?_) ((abs_add_three _ _ _).trans
      ((add_le_add (add_le_add s w) g).trans (le_of_eq ?_))))
    · congr 1;ring
    ring
  | succ j ih =>
    let z := (u+v)/2
    have i : u ≤ z := by unfold z;linarith
    have g : z ≤ v := by unfold z;linarith
    rw [pow_succ] at h
    have lt := ih a i (g.trans r) (by unfold z;linarith)
    have gt := ih (a.trans i) g r (by unfold z;linarith)
    unfold base pay size at lt gt ⊢
    rw [win_split N i g,← intervalIntegral.integral_add_adjacent_intervals
      (m1.intervalIntegrable u z) (m1.intervalIntegrable z v), add_sub_add_comm,win_split N i g (wt T true N)]
    refine (abs_add_le _ _).trans ((add_le_add lt gt).trans (le_of_eq ?_))
    ring

end
end R124.Paper.Rough
end

-- R124Port.RoughUniform
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
variable {Z : Type} [PseudoMetricSpace Z] {K : Set Z} {F : Z → ℝ → ℝ}

set_option maxHeartbeats 1400000 in
theorem uniform_quad (T : Param) (k : Bool) (b : IsCompact K)
    (c : Continuous (Function.uncurry F)) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ u v, T.s ≤ u → u ≤ v → v ≤ 1 →
      |pay T k N u v (F z) - base T k u v (F z)| ≤ ε := by
  have m := b.prod compact_cell
  obtain ⟨y,hy⟩ := m.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨D,d,hd⟩ := envelope T k
  obtain ⟨A,a,ha⟩ := size_bound T
  have ap := zero_lt_one.trans_le a
  have dp := zero_lt_one.trans_le d
  let C := max 1 y
  have cy : y ≤ C := le_max_right _ _
  have cp : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let e := ε/2/(A+D)
  have ep : 0 < e := by unfold e;positivity
  obtain ⟨δ,hδ,t⟩ := Metric.uniformContinuousOn_iff.mp
    (m.uniformContinuousOn_of_continuous c.continuousOn) e ep
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  let τ := ε/2/(2^j*C)
  have tp : 0 < τ := by unfold τ;positivity
  have te : 2^j * (τ*C) = ε/2 := by unfold τ;field_simp
  filter_upwards [win_limit T tp,ha] with N ac bd z hz u v l₀ l₁ l₂
  have z₀ := T.sp.le.trans l₀
  have len : v-u ≤ 1 := (sub_le_self _ z₀).trans l₂
  refine (quad T k ep (ac k) (c.uncurry_left z) (C:=C) ?_ hd (δ:=δ) ?_ j l₀ l₁ l₂
    ((mul_le_of_le_one_left (by positivity) len).trans_lt hj)).trans ?_
  · intro w hw
    simpa only [Function.uncurry,Real.norm_eq_abs] using (hy (z,w) ⟨hz,hw⟩).trans cy
  · intro r hr s hs h
    have w : dist (z,r) (z,s) < δ := by simp [Prod.dist_eq,Real.dist_eq,h]
    simpa only [Real.dist_eq,Function.uncurry] using (t (z,r) ⟨hz,hr⟩ (z,s) ⟨hz,hs⟩ w).le
  rw [te]
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add (bd u v) (mul_le_of_le_one_right dp.le len)) ep.le) le_rfl).trans_eq ?_
  rw [show e = _ from (rfl : e = ε/2/(A+D)),mul_div_cancel₀ _ (add_pos ap dp).ne',add_halves]

set_option maxHeartbeats 1400000 in
theorem strict_sub : strictWin N u v ⊆ win N u v :=
  fun _ a => win_iff.mpr ⟨(strict_iff.mp a).1,(strict_iff.mp a).2.1,(strict_iff.mp a).2.2.le⟩

set_option maxHeartbeats 1400000 in
theorem single_edge (T : Param) (k : Bool) (a : T.s ≤ u) (r : v ≤ 1)
    (d : 0 < δ) (p : 0 < C) (b : ∀ t ∈ cell, |f t| ≤ C) :
    |takePay T k N u v f - pay T k N u v f| ≤ size T N (max u (v-δ)) v * C := by
  have e : win N u v \ strictWin N u v ⊆ win N (max u (v-δ)) v := by
    intro n hn
    obtain ⟨h,t⟩ := mem_sdiff.mp hn
    obtain ⟨o,i,j⟩ := win_iff.mp h
    have eq := not_lt.mp fun q => t (strict_iff.mpr ⟨o,i,q⟩)
    exact win_iff.mpr ⟨o,max_lt i ((sub_lt_self v d).trans_le eq),j⟩
  unfold takePay pay size
  rw [abs_sub_comm,← sum_sdiff_eq_sub (strict_sub (N:=N) (u:=u) (v:=v)),sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (f:=fun n => wt T true N n * C) e
      (fun n _ _ => mul_nonneg (wt_nn _ _ _) p.le)))
  intro n hn
  obtain ⟨_,i,j⟩ := win_iff.mp (mem_sdiff.mp hn).1
  rw [abs_mul]
  exact mul_le_mul (wt_abs _ _ _ _) (b _ ⟨T.sp.le.trans (a.trans i.le),j.trans r⟩)
    (abs_nonneg _) (wt_nn _ _ _)

set_option maxHeartbeats 1400000 in
theorem strict_quad (T : Param) (k : Bool) (b : IsCompact K)
    (c : Continuous (Function.uncurry F)) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ u v, T.s ≤ u → u ≤ v → v ≤ 1 →
      |takePay T k N u v (F z) - base T k u v (F z)| ≤ ε := by
  obtain ⟨y,hy⟩ := (b.prod compact_cell).exists_bound_of_continuousOn c.continuousOn
  let C := max 1 y
  have cp : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨δ,d,t⟩ := tight T (div_pos (half_pos p) cp)
  filter_upwards [uniform_quad T k b c (half_pos p),t] with N h a z hz u v l m r
  have B : ∀ t ∈ cell, |F z t| ≤ C := by
    intro w hw
    simpa only [Function.uncurry,Real.norm_eq_abs] using (hy (z,w) ⟨hz,hw⟩).trans (le_max_right 1 y)
  have i := (le_div_iff₀ cp).mp (a (max u (v-δ)) v (l.trans (le_max_left _ _)) r
    (by linarith [le_max_right u (v-δ)]))
  exact (abs_sub_le _ _ _).trans ((add_le_add ((single_edge T k l r d cp B).trans i)
    (h z hz _ _ l m r)).trans_eq (add_halves _))

end
end R124.Paper.Rough
end

-- R124Port.RoughPort
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
variable {Z : Type} [PseudoMetricSpace Z] {K : Set Z} {F : Z → ℝ → ℝ}

set_option maxHeartbeats 1400000 in
def block (T : Param) (k : Bool) (N : ℕ) (u v : ℝ) (f : ℝ → ℝ) :=
  takePay T k N (max T.s u) v f
set_option maxHeartbeats 1400000 in
def whole (T : Param) (k : Bool) (N : ℕ) (v : ℝ) (f : ℝ → ℝ) :=
  f 0 + block T k N 0 v f
set_option maxHeartbeats 1400000 in
def line (T : Param) (k : Bool) (u v : ℝ) (f : ℝ → ℝ) :=
  base T k (max T.s u) (max (max T.s u) v) f
set_option maxHeartbeats 1400000 in
def full (T : Param) (k : Bool) (v : ℝ) (f : ℝ → ℝ) :=
  f 0 + line T k 0 v f

set_option maxHeartbeats 1400000 in
theorem line_cont (T : Param) (k : Bool) {a b : Z → ℝ} (ca : Continuous a) (cb : Continuous b)
    (c : Continuous (Function.uncurry F)) :
    Continuous (fun z => line T k (a z) (b z) (F z)) := by
  let H (z : _) (t : ℝ) := curve T k t * F z t
  have h : Continuous (Function.uncurry H) := ((curve_cont T k).comp continuous_snd).mul c
  have A := continuous_const (y:=T.s) |>.max ca
  have g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) h (A.max cb)
  have d := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) h A
  refine (g.sub d).congr (fun z => ?_)
  simp only [Pi.sub_apply,line,base]
  have i := (h.uncurry_left z).intervalIntegrable (μ:=volume)
  have e := intervalIntegral.integral_add_adjacent_intervals (i 0 (max T.s (a z)))
    (i (max T.s (a z)) (max (max T.s (a z)) (b z)))
  exact sub_eq_of_eq_add (e.symm.trans (add_comm _ _))

set_option maxHeartbeats 1400000 in
theorem full_cont (T : Param) (k : Bool) {b : Z → ℝ} (cb : Continuous b)
    (c : Continuous (Function.uncurry F)) :
    Continuous (fun z => full T k (b z) (F z)) := by
  have h : Continuous (fun z => F z 0) := c.comp (continuous_id.prodMk continuous_const)
  exact h.add (line_cont T k continuous_const cb c)

set_option maxHeartbeats 1400000 in
theorem block_zero (T : Param) (k : Bool) (N : ℕ) (a : v ≤ u) (f : ℝ → ℝ) :
    takePay T k N u v f = 0 := by
  have e : strictWin N u v = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn =>
    not_lt.mpr a ((strict_iff.mp hn).2.1.trans (strict_iff.mp hn).2.2)
  rw [takePay,e,sum_empty]

set_option maxHeartbeats 1400000 in
theorem block_quad (T : Param) (k : Bool) (b : IsCompact K)
    (c : Continuous (Function.uncurry F)) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ u v : ℝ, v ≤ 1 →
      |block T k N u v (F z) - line T k u v (F z)| ≤ ε := by
  filter_upwards [strict_quad T k b c p] with N a z hz u v r
  unfold block line
  rcases le_total (max T.s u) v with w|w
  · rw [max_eq_right w]
    exact a z hz _ _ (le_max_left _ _) w r
  rw [max_eq_left w,block_zero T k N w,base,intervalIntegral.integral_same,sub_self,abs_zero]
  exact p.le

set_option maxHeartbeats 1400000 in
theorem strict_stable (T : Param) (k : Bool) (N : ℕ) (p : 0 ≤ e)
    (h : ∀ t : ℝ, u < t → t < v → |f t - g t| ≤ e) :
    |takePay T k N u v f - takePay T k N u v g| ≤ size T N u v * e := by
  rw [takePay,takePay,←sum_sub_distrib,size,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (f:=fun n => wt T true N n * e) strict_sub
      (fun n _ _ => mul_nonneg (wt_nn _ _ _) p)))
  intro n hn
  obtain ⟨a,b⟩ := (strict_iff.mp hn).2
  rw [←mul_sub,abs_mul]
  exact mul_le_mul (wt_abs _ _ _ _) (h _ a b) (abs_nonneg _) (wt_nn _ _ _)

set_option maxHeartbeats 1400000 in
def Approaches (K : Set Z) (f : ℕ → Z → ℝ) (g : Z → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, |f N z - g z| ≤ ε

set_option maxHeartbeats 1400000 in
theorem block_limit (T : Param) (k : Bool) (b : IsCompact K)
    (c : Continuous (Function.uncurry F)) {G : ℕ → Z → ℝ → ℝ}
    (t : Approaches (K ×ˢ cell) (fun N => Function.uncurry (G N)) (Function.uncurry F))
    (a : Z → ℝ) {l : Z → ℝ} (h : ∀ z ∈ K, l z ≤ 1) :
    Approaches K (fun N z => block T k N (a z) (l z) (G N z))
      (fun z => line T k (a z) (l z) (F z)) := by
  intro ε p
  obtain ⟨C,y,w⟩ := size_bound T
  have m := zero_lt_one.trans_le y
  have v := div_pos (half_pos p) m
  filter_upwards [block_quad T k b c (half_pos p),w,t _ v] with N i d u z hz
  have E := h z hz
  have q := strict_stable T k N (u:=max T.s (a z)) (v:=l z) (f:=G N z) (g:=F z) v.le
    (fun x j r => u (z,x) ⟨hz,T.sp.le.trans ((le_max_left _ _).trans j.le),r.le.trans E⟩)
  have y' := q.trans (mul_le_mul_of_nonneg_right (d _ _) v.le)
  rw [mul_div_cancel₀ _ m.ne'] at y'
  exact (abs_sub_le _ _ _).trans ((add_le_add y' (i z hz (a z) _ E)).trans_eq (add_halves _))

omit [PseudoMetricSpace Z] in
set_option maxHeartbeats 1400000 in
theorem Approaches.add {G H : ℕ → Z → ℝ} {A B : Z → ℝ} (g : Approaches K G A)
    (h : Approaches K H B) : Approaches K (fun N z => G N z + H N z) (fun z => A z + B z) := by
  intro ε p
  filter_upwards [g _ (half_pos p),h _ (half_pos p)] with N i j z hz
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (i z hz) (j z hz)).trans_eq (add_halves _))

omit [PseudoMetricSpace Z] in
set_option maxHeartbeats 1400000 in
theorem Approaches.atPt {G : ℕ → Z → ℝ} {A : Z → ℝ} (g : Approaches K G A)
    {z : Z} (i : z ∈ K) : Tendsto (fun N => G N z) atTop (𝓝 (A z)) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [g _ (half_pos p)] with N d
  rw [Real.dist_eq]
  exact (d z i).trans_lt (half_lt_self p)

set_option maxHeartbeats 1400000 in
theorem zero_cell : (0:ℝ) ∈ cell := ⟨le_rfl,zero_le_one⟩

set_option maxHeartbeats 1400000 in
theorem whole_limit (T : Param) (k : Bool) (b : IsCompact K)
    (c : Continuous (Function.uncurry F)) {G : ℕ → Z → ℝ → ℝ}
    (t : Approaches (K ×ˢ cell) (fun N => Function.uncurry (G N)) (Function.uncurry F))
    {l : Z → ℝ} (h : ∀ z ∈ K, l z ≤ 1) :
    Approaches K (fun N z => whole T k N (l z) (G N z))
      (fun z => full T k (l z) (F z)) := by
  have a : Approaches K (fun N z => G N z 0) (fun z => F z 0) :=
    fun ε p => (t ε p).mono fun _ u z hz => u (z,0) ⟨hz,zero_cell⟩
  exact a.add (block_limit T k b c t (fun _ => 0) h)

set_option maxHeartbeats 1400000 in
theorem whole_point (T : Param) (k : Bool) (c : Continuous f) {G : ℕ → ℝ → ℝ}
    (t : Approaches cell G f) (h : v ≤ 1) :
    Tendsto (fun N => whole T k N v (G N)) atTop (𝓝 (full T k v f)) := by
  have d : Approaches (cell ×ˢ cell) (fun N p => G N p.2) (fun p => f p.2) :=
    fun ε p => (t ε p).mono fun _ u z hz => u z.2 hz.2
  exact (whole_limit T k compact_cell (F:=fun _ => f) (G:=fun N _ => G N)
    (c.comp continuous_snd) d (l:=fun _ => v) (fun _ _ => h)).atPt zero_cell

end
end R124.Paper.Rough
end

-- R124Port.RoughStrip
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
theorem strip_cost (T : Param) (k : Bool) (N : ℕ) (p : 0 ≤ e) (a : 0 ≤ C)
    (b : ∀ t : ℝ, u < t → t < v → |f t - g t| ≤ C)
    (d : ∀ t : ℝ, u < t → t < v → (t ≤ w-δ ∨ w < t) → |f t - g t| ≤ e) :
    |takePay T k N u v f - takePay T k N u v g| ≤ size T N u v * e +
      size T N (max u (w-δ)) (min v w) * C := by
  let A := strictWin N u v
  let S := A.filter fun n => w-δ < loc N n ∧ loc N n ≤ w
  have sub : S ⊆ win N (max u (w-δ)) (min v w) := by
    intro n hn
    obtain ⟨o,m,t⟩ := mem_filter.mp hn
    obtain ⟨q,i,j⟩ := strict_iff.mp o
    exact win_iff.mpr ⟨q,max_lt i m,le_min j.le t⟩
  have ee := sum_le_sum_of_subset_of_nonneg (f:=fun n => wt T true N n * e)
    (strict_sub (u:=u) (v:=v) (N:=N)) (fun n _ _ => mul_nonneg (wt_nn _ _ _) p)
  have cc := sum_le_sum_of_subset_of_nonneg (f:=fun n => wt T true N n * C)
    sub (fun n _ _ => mul_nonneg (wt_nn _ _ _) a)
  rw [takePay,takePay,←sum_sub_distrib,size,size,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (add_le_add ee cc))
  unfold S
  rw [sum_filter,←sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have q := (strict_iff.mp hn).2
  rw [← mul_sub,abs_mul]
  split
  · exact (mul_le_mul (wt_abs _ _ _ _) (b _ q.1 q.2) (abs_nonneg _) (wt_nn _ _ _)).trans
      (le_add_of_nonneg_left (mul_nonneg (wt_nn _ _ _) p))
  · rename_i y
    have s : loc N n ≤ w-δ ∨ w < loc N n :=
      or_iff_not_imp_left.mpr fun e => not_le.mp fun l => y ⟨not_le.mp e,l⟩
    rw [add_zero]
    exact mul_le_mul (wt_abs _ _ _ _) (d _ q.1 q.2 s) (abs_nonneg _) (wt_nn _ _ _)

set_option maxHeartbeats 1400000 in
theorem strip (T : Param) (p : 0 < ε) (a : 0 < C) :
    ∃ e δ : ℝ, 0 < e ∧ 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (k : Bool) (u v w : ℝ) (f g : ℝ → ℝ), T.s ≤ u → v ≤ 1 →
    (∀ t : ℝ, u < t → t < v → |f t-g t| ≤ C) →
    (∀ t : ℝ, u < t → t < v → (t ≤ w-δ ∨ w < t) → |f t-g t| ≤ e) →
    |takePay T k N u v f - takePay T k N u v g| ≤ ε := by
  obtain ⟨A,h,H⟩ := size_bound T
  have j := zero_lt_one.trans_le h
  obtain ⟨δ,l,L⟩ := tight T (div_pos (half_pos p) a)
  have o := div_pos (half_pos p) j
  refine ⟨_,δ,o,l,?_⟩
  filter_upwards [L,H] with N i t k u v w f g y z b d
  have m := i (max u (w-δ)) (min v w) (y.trans (le_max_left _ _))
    ((min_le_left _ _).trans z) (by linarith [min_le_right v w,le_max_right u (w-δ)])
  have s := mul_le_mul_of_nonneg_right (t u v) o.le
  rw [mul_div_cancel₀ _ j.ne'] at s
  exact (strip_cost T k N o.le a.le b d).trans
    ((add_le_add s ((le_div_iff₀ a).mp m)).trans_eq (add_halves _))

set_option maxHeartbeats 1400000 in
theorem take_trim (T : Param) (k : Bool) (N : ℕ) (u v w : ℝ)
    (f : ℝ → ℝ) (s : ∀ t : ℝ, w ≤ t → f t = 0) :
    takePay T k N u v f = takePay T k N u (min v w) f := by
  symm
  refine sum_subset (fun n hn => ?_) fun n hn no => ?_
  · obtain ⟨a,b,d⟩ := strict_iff.mp hn
    exact strict_iff.mpr ⟨a,b,(lt_min_iff.mp d).1⟩
  obtain ⟨a,b,d⟩ := strict_iff.mp hn
  have z := le_of_not_gt fun y => no (strict_iff.mpr ⟨a,b,lt_min d y⟩)
  rw [s _ z,mul_zero]

set_option maxHeartbeats 1400000 in
theorem take_sub (T : Param) (k : Bool) (N : ℕ) (u v w : ℝ)
    (f : ℝ → ℝ) :
    takePay T k N u v f - takePay T k N (max u w) v f =
    takePay T k N u v (fun t => if t ≤ w then f t else 0) := by
  simp only [takePay,strictWin,sum_filter,←sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases t : loc N n ≤ w
  · simp [t,max_lt_iff,not_lt.mpr t]
  simp [t,max_lt_iff,not_le.mp t]

end
end R124.Paper.Rough
end

-- R124Port.RoughLast
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
variable {Z : Type} [PseudoMetricSpace Z] {K : Set Z} {F : Z → ℝ → ℝ}

set_option maxHeartbeats 1400000 in
def leg (T : Param) (k r : Bool) (N : ℕ) (u v x : ℝ) :=
  block T k N u v (fun t => rate T r N (x-t))

set_option maxHeartbeats 1400000 in
def way (T : Param) (k r : Bool) (u v x : ℝ) :=
  line T k u (min v (x-T.s)) (fun t => curve T r (x-t))

set_option maxHeartbeats 1400000 in
theorem way_cont (T : Param) (k r : Bool) {a b c : Z → ℝ}
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) :
    Continuous (fun z => way T k r (a z) (b z) (c z)) :=
  line_cont T k ca (cb.min (cc.sub continuous_const))
    (F:=fun z t => curve T r (c z-t))
    ((curve_cont T r).comp ((cc.comp continuous_fst).sub continuous_snd))

set_option maxHeartbeats 1400000 in
theorem leg_limit (T : Param) (k r : Bool) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u v x : ℝ, v ≤ 1 → x ≤ 1 →
      |leg T k r N u v x - way T k r u v x| ≤ ε := by
  obtain ⟨C,c,b⟩ := bounds T 1
  obtain ⟨D,m,d⟩ := envelope T r
  obtain ⟨e,δ,w,z,t⟩ := strip T (half_pos p) (add_pos c (zero_lt_one.trans_le m))
  have l := interior T (show T.s < T.s+δ by linarith) w
  have q := block_quad T k compact_cell (F:=fun x t => curve T r (x-t))
    ((curve_cont T r).comp (continuous_fst.sub continuous_snd)) (half_pos p)
  filter_upwards [b,l,t,q,eventually_gt_atTop 1] with N B L P Q h u v x g a
  have A := le_max_left T.s u
  have V := (min_le_left v (x-T.s)).trans g
  rw [leg,block,take_trim T k N _ _ (x-T.s) _ (fun _ y => short T r h (by linarith)),way]
  rcases le_total (min v (x-T.s)) (max T.s u) with j|j
  · rw [block_zero T k N j,line,max_eq_left j,base,intervalIntegral.integral_same,sub_self,abs_zero]
    exact p.le
  have x₀ : 0 ≤ x := by linarith [T.sp,min_le_right v (x-T.s)]
  have tx : ∀ t, max T.s u < t → t < min v (x-T.s) → x-t ∈ cell := by
    intro s i y
    exact ⟨by linarith [(lt_min_iff.mp y).2,T.sp],by linarith [T.sp]⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add
    (P k _ _ (x-T.s) (fun s => rate T r N (x-s)) (fun s => curve T r (x-s)) A V ?_ ?_)
    (Q x ⟨x₀,a⟩ u _ V)).trans_eq (add_halves _))
  · intro s i y
    have M := tx _ i y
    exact (abs_sub _ _).trans (add_le_add ((rate_abs T h _ r).trans (B _ M.1 M.2).1) (d _ M))
  intro s i y o
  exact L r _ (by rcases o with o|o <;> linarith [(lt_min_iff.mp y).2]) (tx _ i y).2

set_option maxHeartbeats 1400000 in
theorem leg_point (T : Param) (k r : Bool) (u : ℝ) (a : v ≤ 1) (b : x ≤ 1) :
    Tendsto (fun N => leg T k r N u v x) atTop (𝓝 (way T k r u v x)) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [leg_limit T k r (half_pos p)] with N i
  rw [Real.dist_eq]
  exact (i _ _ _ a b).trans_lt (half_lt_self p)

set_option maxHeartbeats 1400000 in
theorem top_point (T : Param) (r : Bool) (a : T.s < 1) :
    Tendsto (fun N => rate T r N 1) atTop (𝓝 (curve T r 1)) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [interior T a (half_pos p)] with N i
  rw [Real.dist_eq]
  exact (i r _ le_rfl le_rfl).trans_lt (half_lt_self p)

end
end R124.Paper.Rough
end

-- R124Port.RoughD
section
namespace R124.Paper.Rough
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section

variable {T : Param} {N n m d : ℕ} {x y X Y ε : ℝ} {k : Bool}

variable {u v w e δ C D τ : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 1400000 in
theorem whole_split (T : Param) (k : Bool) (N : ℕ) (v : ℝ) (f g : ℝ → ℝ) :
    whole T k N v (fun t => f t + g t) = whole T k N v f + whole T k N v g := by
  simp only [whole,block,takePay,mul_add,sum_add_distrib];ring

set_option maxHeartbeats 1400000 in
theorem whole_congr (T : Param) (k : Bool) (N : ℕ) (v : ℝ) {f g : ℝ → ℝ}
    (e : ∀ t : ℝ, f t = g t) : whole T k N v f = whole T k N v g := by rw [funext e]

set_option maxHeartbeats 1400000 in
def dRaw (T : Param) (N : ℕ) (u v : ℝ) :=
  whole T true N (min u v) fun x =>
    whole T false N (u-x) fun y =>
      whole T false N (v-x) fun z =>
        rate T true N (1-x-y-z)

set_option maxHeartbeats 1400000 in
def dLeft (T : Param) (N : ℕ) (u v x : ℝ) :=
  leg T false true N 0 (u-x) (1-x) +
    whole T false N (u-x) (fun y => leg T false true N 0 (v-x) (1-x-y))

set_option maxHeartbeats 1400000 in
def dLeftInt (T : Param) (u v x : ℝ) :=
  way T false true 0 (u-x) (1-x) +
    full T false (u-x) (fun y => way T false true 0 (v-x) (1-x-y))

set_option maxHeartbeats 1400000 in
def dInt (T : Param) (u v : ℝ) :=
  curve T true 1 + way T true true 0 (min u v) 1 +
    full T true (min u v) (dLeftInt T u v)

set_option maxHeartbeats 1400000 in
theorem dUnwrap (T : Param) (N : ℕ) (u v : ℝ) :
    dRaw T N u v = rate T true N 1 + leg T true true N 0 (min u v) 1 +
      whole T true N (min u v) (dLeft T N u v) := by
  have t : ∀ k : Bool, ∀ a x : ℝ, whole T k N a (fun z => rate T true N (x-z)) =
      rate T true N x + leg T k true N 0 a x := by
    intro k a x
    rw [whole,sub_zero];rfl
  have i : ∀ x : ℝ, (whole T false N (u-x) fun y =>
      whole T false N (v-x) fun z => rate T true N (1-x-y-z)) =
        rate T true N (1-x) + dLeft T N u v x := by
    intro x
    simp only [t,whole_split,dLeft,add_assoc]
  rw [dRaw,whole_congr T true N (min u v) i,whole_split,t]

set_option maxHeartbeats 1400000 in
theorem dLeft_cont (T : Param) (u v : ℝ) : Continuous (dLeftInt T u v) := by
  have a : Continuous (Function.uncurry (fun x y => way T false true 0 (v-x) (1-x-y))) := by
    change Continuous (fun p : ℝ × ℝ => way T false true 0 (v-p.1) (1-p.1-p.2))
    have r124Fact0 := @way_cont; fun_prop
  exact (way_cont T false true continuous_const (continuous_const.sub continuous_id)
    (continuous_const.sub continuous_id)).add
    (full_cont T false (continuous_const.sub continuous_id) a)

set_option maxHeartbeats 1400000 in
theorem dLeft_limit (T : Param) (a : u ≤ 1) (b : v ≤ 1) :
    Approaches cell (fun N => dLeft T N u v) (dLeftInt T u v) := by
  have y : Continuous (Function.uncurry (fun x y => way T false true 0 (v-x) (1-x-y))) := by
    change Continuous (fun p : ℝ × ℝ => way T false true 0 (v-p.1) (1-p.1-p.2))
    have r124Fact0 := @way_cont; fun_prop
  have i : Approaches (cell ×ˢ cell)
      (fun N (p : ℝ × ℝ) => leg T false true N 0 (v-p.1) (1-p.1-p.2))
      (fun p => way T false true 0 (v-p.1) (1-p.1-p.2)) := by
    intro ε p
    filter_upwards [leg_limit T false true p] with N h z hz
    exact h 0 _ _ ((sub_le_self _ hz.1.1).trans b)
      ((sub_le_self _ hz.2.1).trans (sub_le_self _ hz.1.1))
  have j : Approaches cell
      (fun N x => leg T false true N 0 (u-x) (1-x))
      (fun x => way T false true 0 (u-x) (1-x)) := by
    intro ε p
    filter_upwards [leg_limit T false true p] with N h z hz
    exact h 0 _ _ ((sub_le_self _ hz.1).trans a) (sub_le_self _ hz.1)
  exact j.add (whole_limit T false compact_cell y
    (G:=fun N x y => leg T false true N 0 (v-x) (1-x-y))
    i (l:=fun x => u-x) (fun _ hx => (sub_le_self _ hx.1).trans a))

set_option maxHeartbeats 1400000 in
theorem d_limit (T : Param) (s : T.s < 1) (a : u ≤ 1) (b : v ≤ 1) :
    Tendsto (fun N => dRaw T N u v) atTop (𝓝 (dInt T u v)) := by
  simp_rw [dUnwrap]
  have h := (min_le_left u v).trans a
  exact ((top_point T true s).add (leg_point T true true 0 h le_rfl)).add
    (whole_point T true (dLeft_cont T u v) (dLeft_limit T a b) h)

end
end R124.Paper.Rough
end
