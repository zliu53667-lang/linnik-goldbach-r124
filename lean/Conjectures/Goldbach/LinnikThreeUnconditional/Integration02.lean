import Conjectures.Goldbach.LinnikThreeUnconditional.Integration01
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket01
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket02
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket03
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket04
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket05
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket06
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket07
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket08
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket09
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket10
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket11
import Conjectures.Goldbach.LinnikThreeUnconditional.Ticket12

-- R124Port.CubePane
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def pane (T : Param) (v i j : ℕ) (d : Face) (x y : ℝ) :=
  partialDuo T false true 0 v i (i+j) (Site.abcd.rightShift d) d.carry x (x+y)
    (d.l' x y) (d.h' x y)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem pane_eq (T : Param) (v i j : ℕ) (d : Face) (e : Site.abcd.allowed d)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (d.l x) (d.h x)) :
    pane T v i j d x y =
    ∑ k ∈ range (T.M+1), row T false true 0 v i (i+j) k x (x+y) (d.l' x y) (d.h' x y) := by
  have h : 0 ≤ d.l' x y ∧ Zone (d.l' x y) (d.h' x y) x (Site.abcd.rightShift d) ∧
      Last (d.l' x y) (d.h' x y) (x+y) d.carry := by
    cases d <;> simp [Site.allowed,Site.rightShift,Site.useA,Site.useC,Face.l,Face.h,
      Face.l',Face.h',Face.carry] at e hy ⊢
    all_goals
      repeat' first | apply And.intro | apply Zone.mk | apply Last.mk
    all_goals norm_num
    all_goals linarith only [hx.1,hx.2,hy.1,hy.2]
  exact (half_duo T false true 0 v i (i+j) h.1 (d.wvalid x y hx hy) h.2.1 h.2.2).symm

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem split_lower (T : Param) (v i j : ℕ) (hv : v ≤ T.M)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) (1-x)) :
    duo T false true 0 (gate v i x) (event T (i+j) (x+y)) =
      pane T v i j .low4 x y + pane T v i j .left x y + pane T v i j .ac x y := by
  have h := duo_cells T false true 0 v i (i+j) hv hx.1 (x+y)
  rw [Nat.cast_zero] at h
  rw [h,pane_eq T v i j .low4 trivial hx hy,pane_eq T v i j .left trivial hx hy,
    pane_eq T v i j .ac trivial hx hy,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [Face.l',Face.h',row_join]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem split_upper (T : Param) (v i j : ℕ) (hv : v ≤ T.M)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (1-x) 1) :
    duo T false true 0 (gate v i x) (event T (i+j) (x+y)) =
      pane T v i j .ab x y + pane T v i j .right x y + pane T v i j .high4 x y := by
  have h := duo_cells T false true 0 v i (i+j) hv hx.1 (x+y)
  rw [Nat.cast_zero] at h
  rw [h,pane_eq T v i j .ab trivial hx hy,pane_eq T v i j .right trivial hx hy,
    pane_eq T v i j .high4 trivial hx hy,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [Face.l',Face.h',row_join]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem pane_cont {Z : Type} [TopologicalSpace Z] (T v i j d)
    {a b : Z → ℝ} (e : Continuous a) (h : Continuous b) :
    Continuous (fun z => pane T v i j d (a z) (b z)) := by
  unfold pane partialDuo
  have r124Fact0 := @mask_cont; have r124Fact1 := @sliceAt_cont; have r124Fact2 := @Face.l'cont; have r124Fact3 := @Face.h'cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def leaf (T : Param) (v i j : ℕ) (d : Face) (x : ℝ) :=
  run (d.l x) (d.h x) fun y => localF T false j y * pane T v i j d x y

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem leaf_cont (T v i j d) : Continuous (leaf T v i j d) := by
  unfold leaf
  have r124Fact0 := @run_cont; have r124Fact1 := @Face.lcont; have r124Fact2 := @Face.hcont; have r124Fact3 := @localF_cont; have r124Fact4 := @pane_cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def hinge (T : Param) (_i j n l : ℕ) (d : Face) (x : ℝ) :=
  run (d.l x) (d.h x) fun y =>
    localF T false j y * sliceAt T false true n l d.carry (x+y) (d.l' x y) (d.h' x y)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem hinge_cont (T i j n l d) : Continuous (hinge T i j n l d) := by
  unfold hinge;have r124Fact0 := @run_cont; have r124Fact1 := @Face.lcont; have r124Fact2 := @Face.hcont; have r124Fact3 := @localF_cont; have r124Fact4 := @sliceAt_cont; have r124Fact5 := @Face.l'cont; have r124Fact6 := @Face.h'cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem leaf_eq (T : Param) (v i j : ℕ) (d : Face) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    leaf T v i j d x =
     ∑ n ∈ range (T.M+1), ∑ l ∈ range (T.M+1),
       mask (0 ≤ n ∧ i+n+Site.abcd.rightShift d ≤ v ∧ (i+j)+n+l+d.carry = T.M)
         (hinge T i j n l d x) := by
  exact sum_two (G:=fun n l y =>
    sliceAt T false true n l d.carry (x+y) (d.l' x y) (d.h' x y))
    (P:=fun n l => 0 ≤ n ∧ i+n+Site.abcd.rightShift d ≤ v ∧ (i+j)+n+l+d.carry = T.M)
    (d.vvalid x hx) (localF_cont T false j) (fun _ _ => by have r124Fact0 := @sliceAt_cont; have r124Fact1 := @Face.l'cont; have r124Fact2 := @Face.h'cont; fun_prop) (fun _ _ => rfl)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def side (T : Param) (u v i j : ℕ) (d : Face) (x : ℝ) :=
  mask (i+j+Site.abcd.leftShift d ≤ u) (leaf T v i j d x)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem side_cont (T u v i j d) : Continuous (side T u v i j d) := by
  unfold side;have r124Fact0 := @mask_cont; have r124Fact1 := @leaf_cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def fsum {α : Type} [Add α] (F : Face → α) :=
  (F .low4 + F .left + F .ac) + (F .ab + F .right + F .high4)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def inside (T : Param) (v i : ℕ) (x y : ℝ) :=
  duo T false true 0 (gate v i x) (event T i x-y)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem inside_cont (T v i x) : Continuous (inside T v i x) := by
  unfold inside;have r124Fact0 := @duo_cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem inside_at (T : Param) (v i j : ℕ) (x y : ℝ) :
    inside T v i x (j+y) = duo T false true 0 (gate v i x) (event T (i+j) (x+y)) := by
  unfold inside
  rw [show event T i x-(j+y) = event T (i+j) (x+y) by unfold event;push_cast;ring]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_lower (T : Param) (v i j : ℕ) (hv : v ≤ T.M) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    run 0 (1-x) (fun y => localF T false j y * inside T v i x (j+y)) =
      leaf T v i j .low4 x + leaf T v i j .left x + leaf T v i j .ac x := by
  simp only [leaf,Face.l,Face.h]
  rw [← run_add (by have r124Fact0 := @localF_cont; have r124Fact1 := @pane_cont; fun_prop) (by have r124Fact0 := @localF_cont; have r124Fact1 := @pane_cont; fun_prop), ← run_add (by have r124Fact0 := @localF_cont; have r124Fact1 := @pane_cont; fun_prop) (by have r124Fact0 := @localF_cont; have r124Fact1 := @pane_cont; fun_prop)]
  refine run_ext (sub_nonneg.mpr hx.2) fun y hy => ?_
  rw [inside_at,split_lower T v i j hv hx hy,mul_add,mul_add]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem run_upper (T : Param) (v i j : ℕ) (hv : v ≤ T.M) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    run (1-x) 1 (fun y => localF T false j y * inside T v i x (j+y)) =
      leaf T v i j .ab x + leaf T v i j .right x + leaf T v i j .high4 x := by
  simp only [leaf,Face.l,Face.h]
  rw [← run_add (by have r124Fact0 := @localF_cont; have r124Fact1 := @pane_cont; fun_prop) (by have r124Fact0 := @localF_cont; have r124Fact1 := @pane_cont; fun_prop), ← run_add (by have r124Fact0 := @localF_cont; have r124Fact1 := @pane_cont; fun_prop) (by have r124Fact0 := @localF_cont; have r124Fact1 := @pane_cont; fun_prop)]
  refine run_ext (sub_le_self _ hx.1) fun y hy => ?_
  rw [inside_at,split_upper T v i j hv hx hy,mul_add,mul_add]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem middle_split (T : Param) (u v i j : ℕ) (hv : v ≤ T.M)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    slab T false 0 (gate u i x) (inside T v i x) j 0 1 =
    fsum (fun d => side T u v i j d x) := by
  have lo : Zone 0 (1-x) x 0 := by constructor <;> norm_num; linarith [hx.1]
  have hi : Zone (1-x) 1 x 1 := by constructor <;> norm_num; linarith [hx.2]
  have uy := sub_nonneg.mpr hx.2
  rw [← slab_join _ _ _ _ _ _ (1-x) _ (inside_cont T v i x),
    slab_gate le_rfl uy lo, slab_gate uy (sub_le_self _ hx.1) hi,
    run_lower T v i j hv hx,run_upper T v i j hv hx,mask_eq,mask_eq]
  simp [fsum,side,mask_add,Site.leftShift,Site.useA,Site.useB]

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeFours
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def innerBand (T : Param) (u v : ℕ) (x : ℝ) :=
  stripe T false 0 ((u:ℝ)+1-x)
    (fun y => duo T false true 0 ((v:ℝ)+1-x) (sz T - x - y))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def fourfold (T : Param) (u v : ℕ) :=
  stripe T true 0 (((min u v : ℕ):ℝ)+1) (innerBand T u v)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def screen (T : Param) (u v i : ℕ) (d : Face) (x : ℝ) :=
  ∑ j ∈ range (T.M+1), side T u v i j d x

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem inner_cont (T u v) : Continuous (innerBand T u v) := by
  unfold innerBand
  have r124Fact0 := @stripe_cont; have r124Fact1 := @duo_cont; fun_prop

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem screen_cont (T u v i d) : Continuous (screen T u v i d) := by
  unfold screen
  exact continuous_finsetSum _ (fun _ _ => side_cont ..)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem inner_eq (T : Param) (u v i : ℕ) (hu : u ≤ T.M) (hv : v ≤ T.M)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    innerBand T u v (i+x) = fsum (fun d => screen T u v i d x) := by
  have b : gate u i x ≤ (T.M:ℝ)+1 := by
    unfold gate
    linarith only [hx.1,Nat.cast_nonneg (α:=ℝ) i,(show (u:ℝ) ≤ T.M by exact_mod_cast hu)]
  have e := stripe_cells T false 0 b (inside_cont T v i x)
  rw [Nat.cast_zero] at e
  have eq : innerBand T u v (i+x) = stripe T false 0 (gate u i x) (inside T v i x) := by
    unfold innerBand inside gate event
    simp only [sub_add_eq_sub_sub]
  rw [eq,e]
  simp only [middle_split T u v i _ hv hx,fsum,screen,sum_add_distrib]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def stack (T : Param) (u v : ℕ) (d : Face) :=
  ∑ i ∈ range (T.M+1), mask (i ≤ min u v)
    (run 0 1 fun x => localF T true i x * screen T u v i d x)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem fourfold_eq (T : Param) (u v : ℕ) (hu : u ≤ T.M) (hv : v ≤ T.M) :
    fourfold T u v = fsum (stack T u v) := by
  rw [fourfold,stripe_start _ _ _ ((min_le_left u v).trans hu) (inner_cont ..)]
  simp only [fsum,stack,← sum_add_distrib,← mask_add]
  apply sum_congr rfl
  intro i _
  repeat rw [← run_add (by have r124Fact0 := @localF_cont; have r124Fact1 := @screen_cont; fun_prop) (by have r124Fact0 := @localF_cont; have r124Fact1 := @screen_cont; fun_prop)]
  apply congrArg (mask _)
  refine run_ext zero_le_one fun x hx => ?_
  rw [inner_eq T u v i hu hv hx]
  simp only [fsum,mul_add]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def corner (T : Param) (i j n l : ℕ) (d : Face) :=
   run 0 1 fun x => localF T true i x * hinge T i j n l d x

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem corner_eq (T : Param) (i j n l : ℕ) (d : Face) (e : Site.abcd.allowed d) :
    corner T i j n l d = page T .abcd d i j n l := by
  unfold corner hinge sliceAt page Face.test Face.region
  cases d <;> simp only [Site.allowed] at e
  all_goals
    simp only [Site.select,tile,Face.spot,sub_add_eq_sub_sub,← run_times]
    apply congrArg (run _ _);funext x
    apply congrArg (run _ _);funext y
    apply congrArg (run _ _);funext z
    ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem lifted_leaf (T : Param) (v i j : ℕ) (d : Face) :
    run 0 1 (fun x => localF T true i x * leaf T v i j d x) =
     ∑ n ∈ range (T.M+1), ∑ l ∈ range (T.M+1),
       mask (0 ≤ n ∧ i+n+Site.abcd.rightShift d ≤ v ∧ (i+j)+n+l+d.carry = T.M)
         (corner T i j n l d) := by
  exact sum_two (G:=fun n l => hinge T i j n l d)
    (P:=fun n l => 0 ≤ n ∧ i+n+Site.abcd.rightShift d ≤ v ∧ (i+j)+n+l+d.carry = T.M)
    zero_le_one (localF_cont T true i) (fun _ _ => hinge_cont ..) (fun _ h => leaf_eq T v i j d h)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem stack_eq (T : Param) (u v : ℕ) (d : Face) (e : Site.abcd.allowed d) :
    stack T u v d = sheets T (rect u v) .abcd d := by
  simp only [stack,sheets,panel,Site.useA,Site.useB,Site.useC,Site.useD,scope,↓reduceIte]
  refine sum_congr rfl fun i _ => ?_
  have h : run 0 1 (fun x => localF T true i x * screen T u v i d x) =
      ∑ j ∈ range (T.M+1),run 0 1 (fun x => localF T true i x * side T u v i j d x) := by
    simp only [screen,mul_sum]
    exact run_sum (F:=fun j x => localF T true i x*side T u v i j d x) (by intros;have r124Fact0 := @localF_cont; have r124Fact1 := @side_cont; fun_prop)
  rw [h]
  simp only [side,scale_mask,run_mask,lifted_leaf,mask_sum,mask_mask,piece_rect]
  refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => sum_congr rfl fun l _ =>
    mask_ext _ _ (by omega) fun _ => ?_
  exact corner_eq _ _ _ _ _ _ e

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeConvert
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def point (T : Param) (u : ℕ) := ((u:ℝ)+1)/sz T

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem point_min (T u v) : point T (min u v) = min (point T u) (point T v) := by
  unfold point
  rw [min_div_div_right (sz_pos T).le,min_add_add_right,Nat.cast_min]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem complement (T : Param) {v : ℕ} (p : v < T.M) :
    ((T.M-(v+1):ℕ):ℝ) / sz T = 1 - point T v := by
  rw [Nat.cast_sub (by omega : v+1 ≤ T.M),Nat.cast_add,Nat.cast_one,sub_div,
      show (T.M:ℝ) / sz T = 1 from div_self (sz_pos T).ne']
  rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem atZero_eq (T : Param) (p : T.q ≤ T.M) :
    atZero T = Q^4/sz T * curve T true 1 := by
  have z := size_pos T
  simp only [atZero,localF,ite_eq_right (not_lt.mpr p),shapeOf,add_zero,
    div_self z.ne',Q,sz]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem as_pair (T : Param) (k l : Bool) (L u : ℕ) :
    Q^2 * duo T k l L ((u:ℝ)+1) (sz T) =
    Q^4/sz T * way T k l (L/sz T) (point T u) 1 := by
  rw [duo_change,div_self (sz_pos T).ne',point]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem as_tri (T : Param) (k l r : Bool) (U L u : ℕ) (t : Bool) :
    Q * triangle T k l r U L u t =
    Q^4/sz T * line T k 0 (point T U) (fun x =>
      way T l r (L/sz T) (point T u-branch t x) (1-x)) := by
  let F := fun x : ℝ => duo T l r L ((u:ℝ)+1-branch t x) (sz T-x)
  let G := fun x : ℝ => way T l r (L/sz T) (point T u-branch t x) (1-x)
  have p := (sz_pos T).ne'
  have e (x : ℝ) : F (sz T*x) = Q^2/sz T * G x := by
    unfold F G point
    rw [duo_change,sub_div,sub_div,div_self p,mul_div_cancel_left₀ _ p]
    cases t <;> simp [branch,mul_div_cancel_left₀ _ p]
  rw [triangle,stripe_change _ _ _ _ e,zero_div,point]
  unfold G
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem inner_change (T : Param) (u v : ℕ) (x : ℝ) :
    innerBand T u v (sz T*x) =
    Q^3/sz T * line T false 0 (point T u-x)
      (fun y => way T false true 0 (point T v-x) (1-x-y)) := by
  let F := fun y : ℝ => duo T false true 0 ((v:ℝ)+1-sz T*x) (sz T-sz T*x-y)
  let G := fun y : ℝ => way T false true 0 (point T v-x) (1-x-y)
  have p := (sz_pos T).ne'
  have e (y : ℝ) : F (sz T*y) = Q^2/sz T * G y := by
    unfold F G point
    rw [duo_change,zero_div,sub_div,sub_div,sub_div,div_self p,
      mul_div_cancel_left₀ _ p,mul_div_cancel_left₀ _ p]
  rw [innerBand,stripe_change _ _ _ _ e,zero_div,sub_div,mul_div_cancel_left₀ _ p,point]
  unfold G
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem as_four (T : Param) (u v : ℕ) :
    fourfold T u v =
      Q^4/sz T * line T true 0 (min (point T u) (point T v))
        (fun x => line T false 0 (point T u-x)
          (fun y => way T false true 0 (point T v-x) (1-x-y))) := by
  rw [fourfold,stripe_change _ _ _ _ (inner_change T u v),zero_div,← point_min,
    show Q*(Q^3/sz T) = Q^4/sz T by ring]
  rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem line_sum (T k a b) (p : Continuous f) (q : Continuous g) :
    line T k a b (fun x => f x + g x) = line T k a b f + line T k a b g := by
  unfold line base
  simp only [mul_add]
  exact intervalIntegral.integral_add (((curve_cont _ _).mul p).intervalIntegrable ..)
    (((curve_cont _ _).mul q).intervalIntegrable ..)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem raw_gram (T : Param) (u v : ℝ) :
    gram T u v =
       curve T true 1 +
       way T true true 0 (min u v) 1 +
       way T false true 0 u 1 +
       way T false true 0 v 1 +
       way T false false (1-v) u 1 +
       line T true 0 (min u v) (fun x => way T false true 0 (u-x) (1-x)) +
       line T true 0 (min u v) (fun x => way T false true 0 (v-x) (1-x)) +
       line T false 0 u (fun x => way T false true 0 v (1-x)) +
       line T true 0 (min u v) (fun x => way T false false (1-v) (u-x) (1-x)) +
       line T true 0 (min u v) (fun x => line T false 0 (u-x)
            (fun y => way T false true 0 (v-x) (1-x-y))) := by
  let F := fun (x : ℝ) => way T false true 0 (u-x) (1-x)
  let G := fun (x : ℝ) => way T false true 0 (v-x) (1-x)
  let H := fun (x : ℝ) => line T false 0 (u-x) (fun y => way T false true 0 (v-x) (1-x-y))
  have p : Continuous F := by unfold F;have r124Fact0 := @way_cont; fun_prop
  have q : Continuous G := by unfold G;have r124Fact0 := @way_cont; fun_prop
  have t : Continuous H := line_cont T false (F:=fun x y => way T false true 0 (v-x) (1-x-y))
    (by have r124Fact0 := @way_cont; fun_prop) (by have r124Fact0 := @way_cont; fun_prop) (by have r124Fact0 := @way_cont; fun_prop)
  have e : dLeftInt T u v = fun x => F x + (G x + H x) := by
    funext x; simp [dLeftInt,full,F,G,H]
  rw [gram,dInt,cInt,e,full,full,line_sum _ _ _ _ p
    (show Continuous (fun x => G x+H x) by have r124Fact0 := @way_cont; fun_prop),line_sum _ _ _ _ q t]
  unfold cWay
  simp only [F,G,H,sub_zero]
  ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeReturn
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def assembled (T : Param) (u v : ℕ) :=
  atZero T +
  Q^2 * duo T true true (0:ℕ) (((min u v : ℕ):ℝ)+1) (sz T) +
  Q^2 * duo T false true (0:ℕ) ((u:ℝ)+1) (sz T) +
  Q^2 * duo T false true (0:ℕ) ((v:ℝ)+1) (sz T) +
  Q^2 * duo T false false (T.M-(v+1):ℕ) ((u:ℝ)+1) (sz T) +
  Q * triangle T true false true (min u v) 0 u true +
  Q * triangle T true false true (min u v) 0 v true +
  Q * triangle T false false true u 0 v false +
  Q * triangle T true false false (min u v) (T.M-(v+1)) u true +
  fourfold T u v

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem assembled_gram (T : Param) (u v : ℕ) (h : T.q ≤ T.M) (w : v < T.M) :
    assembled T u v = Q^4 / sz T * gram T (point T u) (point T v) := by
  rw [assembled,raw_gram,atZero_eq T h,as_pair,as_pair,as_pair,as_pair,
    as_tri,as_tri,as_tri,as_tri,as_four]
  simp only [point_min,Nat.cast_zero,zero_div,complement _ w]
  simp [branch]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem assembled_total (T : Param) (u v : ℕ) (p : u ≤ T.M) (q : v ≤ T.M) :
    assembled T u v = total T (rect u v) := by
  rw [assembled,pair_ad T u v p,pair_bd T u v p,pair_cd T u v q,pair_bc T u v p,
    tri_abd T u v p,tri_acd T u v q,tri_bcd T u v p q,tri_abc T u v p,
    fourfold_eq T u v p q,fsum,stack_eq _ _ _ .low4 trivial,stack_eq _ _ _ .left trivial,
    stack_eq _ _ _ .ac trivial,stack_eq _ _ _ .ab trivial,stack_eq _ _ _ .right trivial,
    stack_eq _ _ _ .high4 trivial,total,catalogue,pages,bottomRows,topRows,
    show rect u v 0 0 = 1 by simp [rect],one_mul]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem rect_total {u v : ℕ} (h : T.q ≤ T.M) (p : u < T.M) (q : v < T.M) :
    total T (rect u v) = Q^4/sz T * gram T (point T u) (point T v) :=
  (assembled_total _ _ _ p.le q.le).symm.trans (assembled_gram _ _ _ h q)

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubePlace
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Site.order (s : Site) (v : Col → Col → Col → Col → ℤ) (A B C D : Col) : ℤ :=
  match s with
  | .ad => v A D flat flat
  | .bd => v B D flat flat
  | .cd => v C D flat flat
  | .bc => v B C flat flat
  | .abd => v A B D flat
  | .acd => v A C D flat
  | .bcd => v B C D flat
  | .abc => v A B C flat
  | .abcd => v A B C D

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem plugT (x) : plug true x = x := rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem plugF (x) : plug false x = flat := rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Site.order_eq (s : Site) (f : Face) (e : s.allowed f) (A B C D : Col) (m : Mode) :
    value m f (plug s.useA A) (plug s.useB B) (plug s.useC C) (plug s.useD D) =
      s.order (value m f) A B C D := by
  cases s <;> cases f <;> simp only [Site.allowed] at e
  all_goals try rfl
  all_goals
    cases m <;> simp only [Site.order,Site.useA,Site.useB,Site.useC,Site.useD,plugT,plugF,value,center,debt,stock,used,mono,singles,doubles]
    all_goals ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Site.order_close {A B C D : Col} {F G H K : ℝ → ℝ}
    (u : Strip F A) (v : Strip G B) (w : Strip H C) (z : Strip K D)
    (s : Site) (f : Face) (e : s.allowed f) :
    Close (120 * f.test (s.select F G H K)) (fun m => s.order (value m f) A B C D) := by
  cases s
  · exact face_close u z flat_strip flat_strip f (by cases f <;> simp [Site.allowed, Face.admissible] at e ⊢)
  · exact face_close v z flat_strip flat_strip f (by cases f <;> simp [Site.allowed, Face.admissible] at e ⊢)
  · exact face_close w z flat_strip flat_strip f (by cases f <;> simp [Site.allowed, Face.admissible] at e ⊢)
  · exact face_close v w flat_strip flat_strip f (by cases f <;> simp [Site.allowed, Face.admissible] at e ⊢)
  · exact face_close u v z flat_strip f (by cases f <;> simp [Site.allowed, Face.admissible] at e ⊢)
  · exact face_close u w z flat_strip f (by cases f <;> simp [Site.allowed, Face.admissible] at e ⊢)
  · exact face_close v w z flat_strip f (by cases f <;> simp [Site.allowed, Face.admissible] at e ⊢)
  · exact face_close u v w flat_strip f (by cases f <;> simp [Site.allowed, Face.admissible] at e ⊢)
  · exact face_close u v w z f (by cases f <;> simp [Site.allowed, Face.admissible] at e ⊢)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem page_close {s : Site} {f : Face} (w : s.allowed f) {k l : ℕ}
    (hi : i ≤ T.M) (hj : j ≤ T.M) (hk : k ≤ T.M) (hl : l ≤ T.M) :
    Close (120 * page T s f i j k l) (baseValue T s f i j k l) := by
  unfold baseValue page
  simp only [s.order_eq f w]
  exact Site.order_close (segment_strip (trace_sound T true hi))
    (segment_strip (trace_sound T false hj)) (segment_strip (trace_sound T false hk))
    (segment_strip (trace_sound T true hl)) s f w

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeNetwork
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

variable {gs : List ℤ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def cellWeight (gs : List ℤ) (s : Site) (f : Face) (i j k : ℕ) :=
  gs.getD (i+j+s.leftShift f) 0 * gs.getD (i+k+s.rightShift f) 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def track (gs : List ℤ) : Rail :=
  fun i j => ((gs.getD i 0:ℤ):ℝ) * ((gs.getD j 0:ℤ):ℝ)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def pipe (T : Param) (gs : List ℤ) (s : Site) (f : Face) (i j k l : ℕ) (m : Mode) :=
  basis m ^ (i+j+k+l+f.carry) * (cellWeight gs s f i j k * baseValue T s f i j k l m)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def boxCode (T : Param) (gs : List ℤ) (s : Site) (f : Face) (i : ℕ) (m : Mode) :=
  ∑ j ∈ scope T.M s.useB, ∑ k ∈ scope T.M s.useC, ∑ l ∈ scope T.M s.useD,
    pipe T gs s f i j k l m

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def sheetCode (T : Param) (gs : List ℤ) (s : Site) (f : Face) (m : Mode) :=
  ∑ i ∈ scope T.M s.useA, boxCode T gs s f i m

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def network (T : Param) (gs : List ℤ) (m : Mode) :=
  pages fun s f => sheetCode T gs s f m

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem free_weight (h : gs.all clear = true) (i : ℕ) : 0 ≤ gs.getD i 0 := by
  induction gs generalizing i with
  | nil => simp
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true,clear,decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem pipe_valid {s : Site} {f : Face} {k l : ℕ} (w : s.allowed f)
    (h : gs.all clear = true) (hi : i ≤ T.M) (hj : j ≤ T.M) (hk : k ≤ T.M) (hl : l ≤ T.M) :
    Covers T.M (120*piece T (track gs) s f i j k l) (pipe T gs s f i j k l) := by
  have b : 0 ≤ cellWeight gs s f i j k := mul_nonneg (free_weight h _) (free_weight h _)
  have e := ((page_close w hi hj hk hl).scale b).single (i+j+k+l+f.carry) T.M
  unfold pipe
  convert e using 1
  rw [piece]
  split
  · simp only [cellWeight,track,Int.cast_mul]; ring
  · ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Covers.pages {n : ℕ} {A : Site → Face → ℝ} {B : Site → Face → Palette}
    (h : ∀ (s : Site) (f : Face), s.allowed f → Covers n (A s f) (B s f)) :
    Covers n (Cube.pages A) (fun m => Cube.pages fun s f => B s f m) := by
  exact (((((h .bd .pair trivial).add
      (h .cd .pair trivial)).add
      (h .bc .pair trivial)).add
      (h .bcd .low3 trivial)).add
      (h .bcd .high3 trivial)).add
    ((((((h .ad .pair trivial).add
      (h .abd .low3 trivial)).add
      (h .acd .low3 trivial)).add
      (h .abc .low3 trivial)).add
      (h .abcd .low4 trivial)).add
    ((((((((h .abd .high3 trivial).add
      (h .acd .high3 trivial)).add
      (h .abc .high3 trivial)).add
      (h .abcd .left trivial)).add
      (h .abcd .ab trivial)).add
      (h .abcd .ac trivial)).add
      (h .abcd .right trivial)).add
      (h .abcd .high4 trivial)))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem Covers.scope {f : ℕ → ℝ} {g : ℕ → Palette} {u : Bool}
    (h : ∀ i ≤ n, Covers n (120*f i) (g i)) :
    Covers n (120*∑ i ∈ Cube.scope n u, f i) (fun m => ∑ i ∈ Cube.scope n u, g i m) := by
  rw [mul_sum]
  exact Covers.sum _ (g:=g) (fun i e => h i (scope_le e))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem network_valid (h : gs.all clear = true) (T : Param) :
    Covers T.M (120*catalogue T (track gs)) (network T gs) := by
  have w : 120*catalogue T (track gs) = pages (fun s f => 120*sheets T (track gs) s f) := by
    unfold catalogue pages bottomRows topRows
    simp only [mul_add]
  rw [w]
  refine Covers.pages (B:=sheetCode T gs) (fun s f e => ?_)
  unfold sheets sheetCode
  refine Covers.scope (g:=boxCode T gs s f) fun i hi => ?_
  unfold panel boxCode
  refine Covers.scope (g:=fun j m => ∑ k ∈ scope T.M s.useC, ∑ l ∈ scope T.M s.useD,
    pipe T gs s f i j k l m) fun j hj => ?_
  refine Covers.scope (g:=fun k m => ∑ l ∈ scope T.M s.useD, pipe T gs s f i j k l m)
    fun k hk => ?_
  exact Covers.scope (g:=pipe T gs s f i j k) (fun l hl => pipe_valid e h hi hj hk hl)

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeMap
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def spread (S : Finset ℕ) (w : ℕ → ℤ) (H : ℕ → Col) : Col :=
  fun i => ∑ j ∈ S, w j * H j i

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Acts (F : Col → ℤ) :=
  ∀ (S : Finset ℕ) (w : ℕ → ℤ) (H : ℕ → Col),
    F (spread S w H) = ∑ j ∈ S, w j * F (H j)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem acts_b (m f A C D) : Acts (fun B => value m f A B C D) := by
  intro S w H
  cases m <;> cases f <;>
    simp only [value,center,quart,central,debt,stock,used,mono,singles,doubles,spread,
      Finset.sum_mul, Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  all_goals refine sum_congr rfl fun i _ => ?_
  all_goals ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem acts_c (m f A B D) : Acts (fun C => value m f A B C D) := by
  intro S w H
  cases m <;> cases f <;>
    simp only [value,center,quart,central,debt,stock,used,mono,singles,doubles,spread,
      Finset.sum_mul, Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  all_goals refine sum_congr rfl fun i _ => ?_
  all_goals ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem acts_d (m f A B C) : Acts (fun D => value m f A B C D) := by
  intro S w H
  cases m <;> cases f <;>
    simp only [value,center,quart,central,debt,stock,used,mono,singles,doubles,spread,
      Finset.sum_mul, Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  all_goals refine sum_congr rfl fun i _ => ?_
  all_goals ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeWrap
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

variable (z₀ : ℤ) (ps ns : List Segment) (gs : List ℤ)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem shade_sum (c : Ink) :
    shade c z₀ ps =
     ∑ j ∈ range ps.length, z₀^j * (ps.getD j blank).col c := by
  induction ps with
  | nil => simp [shade]
  | cons p ps ih =>
    rw [shade,ih,List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,pow_zero,one_mul]
    rw [add_comm, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_succ];ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem tint_sum (c : Ink) :
    tint c z₀ ns gs =
     ∑ j ∈ range ns.length, z₀^j * gs.getD j 0 * (ns.getD j blank).col c := by
  induction ns generalizing gs with
  | nil => cases gs <;> simp [tint]
  | cons p ns ih =>
    cases gs with
    | nil => simp [tint]
    | cons g gs =>
      rw [tint,ih,List.length_cons,sum_range_succ']
      simp only [List.getD_cons_succ,List.getD_cons_zero,pow_zero,one_mul]
      rw [add_comm,mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by rw [pow_succ];ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def paint (T : Param) (gs : List ℤ) (z : ℤ) (h : Bool) (i : ℕ) : Col :=
  if h then ribbon z (trace T.q false T.M) (gs.drop i) else mulC (gs.getD i 0) flat

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def wash (T : Param) (z : ℤ) (h : Bool) : Col :=
  if h then wholeC z (trace T.q true T.M) else flat

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem paint_eq (T : Param) (h : Bool) (i : ℕ) :
    paint T gs z₀ h i = spread (scope T.M h) (fun j => z₀^j * gs.getD (i+j) 0)
      (fun j => plug h (sample T false j).col) := by
  funext c
  cases h
  · simp [paint,mulC,spread,scope,plug]
  · simp [paint,ribbon,tint_sum,trace_length,spread,scope,plug,sample,
      List.getD_eq_getElem?_getD]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem wash_eq (T : Param) (h : Bool) :
    wash T z₀ h = spread (scope T.M h) (fun j => z₀^j)
      (fun j => plug h (sample T true j).col) := by
  funext c
  cases h
  · simp [wash,spread,scope,plug]
  · simp [wash,wholeC,shade_sum,trace_length,spread,scope,plug,sample]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def bundle (T : Param) (gs : List ℤ) (s : Site) (f : Face) (i : ℕ) (m : Mode) :=
  let z := basis m
  z^i * (z^f.carry * value m f (plug s.useA (sample T true i).col)
    (paint T gs z s.useB (i+s.leftShift f)) (paint T gs z s.useC (i+s.rightShift f))
    (wash T z s.useD))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem box_eq (T : Param) (s : Site) (f : Face) (i : ℕ) (m : Mode) :
    boxCode T gs s f i m = bundle T gs s f i m := by
  rw [boxCode,bundle]
  simp only [paint_eq,wash_eq]
  rw [show ∀ A S w H C D, value m f A (spread S w H) C D =
    ∑ j ∈ S, w j*value m f A (H j) C D from fun A S w H C D => acts_b m f A C D S w H]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show ∀ A B S w H D, value m f A B (spread S w H) D =
    ∑ j ∈ S, w j*value m f A B (H j) D from fun A B S w H D => acts_c m f A B D S w H]
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show ∀ A B C S w H, value m f A B C (spread S w H) =
    ∑ j ∈ S, w j*value m f A B C (H j) from fun A B C S w H => acts_d m f A B C S w H]
  simp only [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [pipe,cellWeight,baseValue,pow_add,add_right_comm i (s.leftShift f) j, add_right_comm i (s.rightShift f) k]
  ring

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeSpectrum
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem empty_ribbon (z ns) : ribbon z ns [] = 0 := by
  funext i
  cases ns <;> rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem empty_head (z A D m) : hasA m z A (mulC 0 flat) 0 0 D = 0 := by
  cases m <;> simp [hasA,value,center,central,quart,debt,stock,used,mono,singles,doubles,mulC]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem blank_head (z G B C D m) : hasA m z blank.col G B C D = 0 := by
  cases m <;> simp [hasA,value,center,central,quart,debt,stock,used,mono,singles,doubles,
    blank,Segment.col]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def spine (m : Mode) (z : ℤ) (ns : List Segment) (D : Col) (ps : List Segment)
    (gs : List ℤ) (i : ℕ) :=
  z^i * hasA m z (ps.getD i blank).col (mulC (gs.getD i 0) flat)
    (ribbon z ns (gs.drop i)) (ribbon z ns (gs.drop (i+1))) D

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem spines (m z ns D ps gs) :
    spectrum m z ns D ps gs = ∑ i ∈ range ps.length, spine m z ns D ps gs i := by
  induction ps generalizing gs with
  | nil => cases gs <;> simp [spectrum]
  | cons p ps ih =>
    cases gs with
    | nil => simp [spectrum,spine,empty_ribbon,empty_head]
    | cons g gs =>
      have r : (∑ i ∈ range ps.length, spine m z ns D (p::ps) (g::gs) (i+1)) =
          z*(∑ i ∈ range ps.length, spine m z ns D ps gs i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [spine,List.drop_succ_cons,List.getD_cons_succ,pow_succ]
        ring
      rw [List.length_cons,sum_range_succ',r,spectrum,ih,add_comm]
      have e : spine m z ns D (p::ps) (g::gs) 0 =
          hasA m z p.col (mulC g flat) (ribbon z ns (g::gs)) (ribbon z ns gs) D := by
        simp [spine]
      rw [e]
      split
      next h => rw [beq_iff_eq.mp h,blank_head,add_zero]
      next => rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def source (T : Param) (gs : List ℤ) (m : Mode) :=
  packed m (basis m) (trace T.q true T.M) (trace T.q false T.M) gs

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem bottom_eq (T : Param) (gs : List ℤ) (m : Mode) :
    bottomRows (fun s f => sheetCode T gs s f m) =
    noA m (basis m) (mulC (gs.headD 0) flat) (ribbon (basis m) (trace T.q false T.M) gs)
      (wholeC (basis m) (trace T.q true T.M)) := by
  rw [List.headD_eq_getD]
  simp [bottomRows,sheetCode,scope,Site.useA,box_eq,bundle,paint,wash,Site.leftShift,
    Site.rightShift,Site.useB,Site.useC,Site.useD,Face.carry,plug,noA]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem top_eq (T : Param) (gs : List ℤ) (m : Mode) :
    topRows (fun s f => sheetCode T gs s f m) =
    spectrum m (basis m) (trace T.q false T.M) (wholeC (basis m) (trace T.q true T.M))
       (trace T.q true T.M) gs := by
  rw [spines,trace_length]
  simp only [topRows,sheetCode,scope,Site.useA,↓reduceIte,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [box_eq,bundle,paint,wash,Site.leftShift,Site.rightShift,Site.useA,Site.useB,Site.useC,
    Site.useD,Face.carry,plug,spine,hasA,sample]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem network_eq (T : Param) (gs : List ℤ) (m : Mode) : network T gs m = source T gs m := by
  rw [network,pages,bottom_eq,top_eq]
  rfl

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeSeal
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

variable {gs : List ℤ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def apex (T : Param) (gs : List ℤ) (m : Mode) :=
  let u := mulC (gs.headD 0) flat
  value m .pair flat u u (sample T true T.M).atEnd

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def factor (gs : List ℤ) := (120:ℝ)*(precision:ℝ)^3*((gs.getD 0 0:ℤ):ℝ)^2

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem apex_center (T : Param) (gs : List ℤ) :
    (apex T gs .main:ℝ) = factor gs * (sample T true T.M).fn 0 := by
  unfold apex factor
  rw [List.headD_eq_getD]
  simp [value,center,flat,Segment.atEnd,Segment.col,Segment.fn,cubic,coord,mulC,
    mono,singles,doubles]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem apex_error (T : Param) (gs : List ℤ) :
    (apex T gs .error:ℝ) = factor gs * (sample T true T.M).e := by
  unfold apex factor
  rw [List.headD_eq_getD]
  simp [value,debt,Face.size,stock,used,mono,singles,doubles,Segment.atEnd,Segment.col,
    mulC,flat]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem apex_valid (T : Param) (gs : List ℤ) :
    |120 * (track gs 0 0 * atZero T) - (apex T gs .main:ℝ)| ≤ (apex T gs .error:ℝ) := by
  have e : 0 ≤ factor gs := by unfold factor; positivity
  have a : 120*(track gs 0 0 * atZero T) = factor gs * localF T true T.M 0 :=
    by unfold factor track atZero;ring
  rw [a,apex_center,apex_error,← mul_sub,abs_mul,abs_of_nonneg e]
  exact mul_le_mul_of_nonneg_left ((trace_sound T true (le_refl T.M)).values _ le_rfl zero_le_one) e

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def summary (T : Param) (gs : List ℤ) := computed T.M T.q gs

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem summary_valid (h : gs.all clear = true) (u : 8 * (summary T gs).2.2 < stride) :
    |120 * total T (track gs) - ((summary T gs).1:ℝ)| ≤ ((summary T gs).2.1:ℝ) := by
  have d := network_valid h T
  rw [show network T gs = source T gs by funext m;exact network_eq T gs m] at d
  have v := d.read u
  have a : (summary T gs).1 = digit stride (source T gs .main) T.M + apex T gs .main := rfl
  have e : (summary T gs).2.1 = digit stride (source T gs .error) T.M + apex T gs .error := rfl
  rw [total, a,e, Int.cast_add,Int.cast_add,add_comm (track gs 0 0 * atZero T),
    mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add v (apex_valid T gs))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def divisor : ℝ := (10:ℝ)^14 * (precision:ℝ)^4

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem ticket_test {lo hi : ℤ} (w : Ticket T.M T.q gs lo hi) :
    (lo:ℝ)/2^58 ≤ (T.M:ℝ)*total T (track gs) / divisor ∧
     (T.M:ℝ)*total T (track gs) / divisor ≤ (hi:ℝ)/2^58 := by
  obtain ⟨e,b,j,k⟩ := ticket_data lo hi w
  have a := abs_le.mp (summary_valid (T:=T) e b)
  let c := (summary T gs).1
  let r := (summary T gs).2.1
  have N : (normalizer:ℝ) = 120 * divisor := by
    simp [normalizer,divisor];ring
  have P : 0 < divisor := by
    have q : 0 < precision := by decide
    unfold divisor; positivity
  have l : (lo:ℝ)*normalizer ≤ T.M*((c:ℝ)-r)*2^58 := by exact_mod_cast j
  have h : T.M*((c:ℝ)+r)*2^58 ≤ (hi:ℝ)*normalizer := by exact_mod_cast k
  rw [N] at l h
  have u : (c:ℝ)-r ≤ 120*total T (track gs) := by
    unfold c r;linarith only [a.1]
  have v : 120*total T (track gs) ≤ (c:ℝ)+r := by
    unfold c r;linarith only [a.2]
  rw [div_le_div_iff₀ (by norm_num) P,div_le_div_iff₀ P (by norm_num)]
  constructor
  · linarith only [l,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) T.M)]
  · linarith only [h,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) T.M)]

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeBlend
section
namespace R124.Paper.Rough.Cube
open Finset Filter MeasureTheory Model
open scoped Topology Interval Classical ArithmeticFunction.vonMangoldt
noncomputable section
variable {T : Param} {k l : Bool} {i j n m q a b c d r : ℕ}
variable {x y z t u v w h A B C D E X Y Z δ ε : ℝ}
variable {f g : ℝ → ℝ} {R : Input} {K : Knot}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def blend (S : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → Rail) : Rail :=
  fun i j => ∑ n ∈ S, w n * F n i j

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem permute (S : Finset ℕ) (w : ℕ → ℝ) (D : Finset ℕ)
    (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ D, ∑ j ∈ S, w j * F i j) = ∑ j ∈ S, w j * (∑ i ∈ D, F i j) := by
  simp only [mul_sum]
  exact sum_comm

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem piece_blend (S : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → Rail)
    (T s f i j k l) :
    piece T (blend S w F) s f i j k l =
    ∑ n ∈ S, w n * piece T (F n) s f i j k l := by
  unfold piece blend
  split
  · simp only [sum_mul,mul_assoc]
  · simp_all

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem sheets_blend (S : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → Rail)
    (T s f) :
    sheets T (blend S w F) s f = ∑ n ∈ S, w n * sheets T (F n) s f := by
  simp only [sheets,panel,piece_blend,permute S w]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem total_blend (S : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → Rail) (T : Param) :
    total T (blend S w F) = ∑ n ∈ S, w n * total T (F n) := by
  simp only [total,catalogue,pages,bottomRows,topRows,sheets_blend,blend,sum_mul,
    mul_add,sum_add_distrib,mul_assoc]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem coeff_length (h : R ∈ models) : R.g.length = R.H := by
  have v := List.all_eq_true.mp coefficients_ok.2 _ h
  simp only [Model.valid,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.1.1.2.2.2.2.1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def price (R : Input) (i : ℕ) : ℝ := 10^7 * jump R i

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem blend_price (h : R ∈ models) (j : ℕ) :
    (∑ i ∈ range R.H, if j ≤ i then price R i else 0) = ((R.g.getD j 0:ℤ):ℝ) := by
  have e : (∑ i ∈ range R.H, if j ≤ i then price R i else 0) =
      10^7 * ∑ i ∈ range R.H, if j ≤ i then jump R i else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _; split <;> simp [price]
  rw [e,telescope_jump,coef]
  split
  · field_simp
  next y =>
    rw [List.getD_eq_default _ _ ((coeff_length h).trans_le (le_of_not_gt y))]
    simp

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem blend_track (h : R ∈ models) :
    track R.g = blend (range R.H) (price R) fun u => blend (range R.H) (price R) (rect u) := by
  funext i j
  rw [track,← blend_price h,← blend_price h,blend,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [blend,mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases a : i ≤ u <;> by_cases b : j ≤ v <;> simp [a,b,rect]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem height_eq (p : T.M = R.M) (u : ℕ) : point T u = height R u := by
  rw [point,sz,p,height]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem total_matrix (h : R ∈ models) (p : T.M = R.M) (e : T.q ≤ T.M) :
    total T (track R.g) = (divisor / sz T) * matrix T R := by
  rw [blend_track h,total_blend,matrix,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [total_blend,mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have a : R.H < T.M := p.symm ▸ (length_of h).2
  rw [rect_total e ((mem_range.mp hi).trans a) ((mem_range.mp hj).trans a),
    height_eq p,height_eq p,price,price,divisor,Q]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem restore (h : R ∈ models) (p : T.M = R.M) (e : T.q ≤ T.M) :
    (T.M:ℝ)*total T (track R.g) / divisor = matrix T R := by
  have b : (T.M:ℝ) ≠ 0 := (size_pos T).ne'
  have u : divisor ≠ 0 := by
    have r : 0 < precision := by decide
    unfold divisor; positivity
  rw [total_matrix h p e,sz]
  field_simp

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem bound_ready (h : R ∈ models) (v : K ∈ R.nodes)
    (b : Ticket R.M K.q R.g K.low K.high) :
    (K.low:ℝ)/2^58 ≤ matrix (tableParam R K) R ∧
      matrix (tableParam R K) R ≤ (K.high:ℝ)/2^58 := by
  have g := table_good h v
  have e : (tableParam R K).q ≤ (tableParam R K).M := by
    have u := g.2.2
    rw [Param.s,div_lt_iff₀ (size_pos _), one_mul] at u
    exact (Nat.cast_lt (α:=ℝ) |>.mp u).le
  rw [← restore h g.1 e]
  apply ticket_test
  rw [g.1,g.2.1]
  exact b

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def RowValid (R : Input) :=
  ∀ K ∈ R.nodes, Ticket R.M K.q R.g K.low K.high

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem complete_row (h : R ∈ models) (b : RowValid R) : RangeTest R :=
  fun _ v => bound_ready h v (b _ v)

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeChoice
section
namespace R124.Paper.Rough.Cube
open Model
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
def kept : List Input :=
    [input1,input3,input5,input7,input9,input11,input13,input15,
     input17,input19,input21,input23,input26,input29,input32,input35,
     input38,input41,input44,input47,input50,input53,input56,input59,
     input62,input66,input70,input73,input76,input79,input82,input85,
     input88,input91,input94,input97,input100,input103,input107,input111,
     input115,input120,input125,input130,input135,input141,input148]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem kept_eq : models.filter (fun u => Subtable.small u.pos) = kept := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem chosen (e : ∀ R ∈ kept, RowValid R) :
    ∀ R ∈ models, Subtable.small R.pos = true → RangeTest R := by
  intro R h b
  apply complete_row h
  apply e
  rw [← kept_eq]
  exact List.mem_filter.mpr ⟨h,b⟩

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubePage0
section
namespace R124.Paper.Rough.Cube
open Model
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced1 : RowValid input1 := by
  intro K h
  simp only [input1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ticket1x0
  · exact ticket1x1
  · exact ticket1x2
  · exact ticket1x3
  · exact ticket1x4
  · exact ticket1x5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced3 : RowValid input3 := by
  intro K h
  simp only [input3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ticket3x0
  · exact ticket3x1
  · exact ticket3x2
  · exact ticket3x3
  · exact ticket3x4
  · exact ticket3x5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced5 : RowValid input5 := by
  intro K h
  simp only [input5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ticket5x0
  · exact ticket5x1
  · exact ticket5x2
  · exact ticket5x3
  · exact ticket5x4
  · exact ticket5x5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced7 : RowValid input7 := by
  intro K h
  simp only [input7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ticket7x0
  · exact ticket7x1
  · exact ticket7x2
  · exact ticket7x3
  · exact ticket7x4
  · exact ticket7x5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced9 : RowValid input9 := by
  intro K h
  simp only [input9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ticket9x0
  · exact ticket9x1
  · exact ticket9x2
  · exact ticket9x3
  · exact ticket9x4
  · exact ticket9x5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced11 : RowValid input11 := by
  intro K h
  simp only [input11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ticket11x0
  · exact ticket11x1
  · exact ticket11x2
  · exact ticket11x3
  · exact ticket11x4
  · exact ticket11x5

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubePage1
section
namespace R124.Paper.Rough.Cube
open Model
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced13 : RowValid input13 := by
  intro K h
  simp only [input13,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ticket13x0
  · exact ticket13x1
  · exact ticket13x2
  · exact ticket13x3
  · exact ticket13x4
  · exact ticket13x5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced15 : RowValid input15 := by
  intro K h
  simp only [input15,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ticket15x0
  · exact ticket15x1
  · exact ticket15x2
  · exact ticket15x3
  · exact ticket15x4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced17 : RowValid input17 := by
  intro K h
  simp only [input17,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ticket17x0
  · exact ticket17x1
  · exact ticket17x2
  · exact ticket17x3
  · exact ticket17x4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced19 : RowValid input19 := by
  intro K h
  simp only [input19,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ticket19x0
  · exact ticket19x1
  · exact ticket19x2
  · exact ticket19x3
  · exact ticket19x4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced21 : RowValid input21 := by
  intro K h
  simp only [input21,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ticket21x0
  · exact ticket21x1
  · exact ticket21x2
  · exact ticket21x3
  · exact ticket21x4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced23 : RowValid input23 := by
  intro K h
  simp only [input23,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ticket23x0
  · exact ticket23x1
  · exact ticket23x2
  · exact ticket23x3
  · exact ticket23x4

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubePage2
section
namespace R124.Paper.Rough.Cube
open Model
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced26 : RowValid input26 := by
  intro K h
  simp only [input26,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ticket26x0
  · exact ticket26x1
  · exact ticket26x2
  · exact ticket26x3
  · exact ticket26x4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced29 : RowValid input29 := by
  intro K h
  simp only [input29,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ticket29x0
  · exact ticket29x1
  · exact ticket29x2
  · exact ticket29x3
  · exact ticket29x4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced32 : RowValid input32 := by
  intro K h
  simp only [input32,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ticket32x0
  · exact ticket32x1
  · exact ticket32x2
  · exact ticket32x3
  · exact ticket32x4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced35 : RowValid input35 := by
  intro K h
  simp only [input35,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ticket35x0
  · exact ticket35x1
  · exact ticket35x2
  · exact ticket35x3

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced38 : RowValid input38 := by
  intro K h
  simp only [input38,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ticket38x0
  · exact ticket38x1
  · exact ticket38x2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced41 : RowValid input41 := by
  intro K h
  simp only [input41,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ticket41x0
  · exact ticket41x1
  · exact ticket41x2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced44 : RowValid input44 := by
  intro K h
  simp only [input44,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ticket44x0
  · exact ticket44x1
  · exact ticket44x2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced47 : RowValid input47 := by
  intro K h
  simp only [input47,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ticket47x0
  · exact ticket47x1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced50 : RowValid input50 := by
  intro K h
  simp only [input50,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ticket50x0
  · exact ticket50x1

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubePage3
section
namespace R124.Paper.Rough.Cube
open Model
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced53 : RowValid input53 := by
  intro K h
  simp only [input53,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ticket53x0
  · exact ticket53x1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced56 : RowValid input56 := by
  intro K h
  simp only [input56,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket56x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced59 : RowValid input59 := by
  intro K h
  simp only [input59,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket59x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced62 : RowValid input62 := by
  intro K h
  simp only [input62,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket62x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced66 : RowValid input66 := by
  intro K h
  simp only [input66,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket66x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced70 : RowValid input70 := by
  intro K h
  simp only [input70,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket70x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced73 : RowValid input73 := by
  intro K h
  simp only [input73,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket73x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced76 : RowValid input76 := by
  intro K h
  simp only [input76,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket76x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced79 : RowValid input79 := by
  intro K h
  simp only [input79,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket79x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced82 : RowValid input82 := by
  intro K h
  simp only [input82,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket82x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced85 : RowValid input85 := by
  intro K h
  simp only [input85,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket85x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced88 : RowValid input88 := by
  intro K h
  simp only [input88,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket88x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced91 : RowValid input91 := by
  intro K h
  simp only [input91,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket91x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced94 : RowValid input94 := by
  intro K h
  simp only [input94,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket94x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced97 : RowValid input97 := by
  intro K h
  simp only [input97,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket97x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced100 : RowValid input100 := by
  intro K h
  simp only [input100,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket100x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced103 : RowValid input103 := by
  intro K h
  simp only [input103,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket103x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced107 : RowValid input107 := by
  intro K h
  simp only [input107,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket107x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced111 : RowValid input111 := by
  intro K h
  simp only [input111,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket111x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced115 : RowValid input115 := by
  intro K h
  simp only [input115,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket115x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced120 : RowValid input120 := by
  intro K h
  simp only [input120,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket120x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced125 : RowValid input125 := by
  intro K h
  simp only [input125,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket125x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced130 : RowValid input130 := by
  intro K h
  simp only [input130,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket130x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced135 : RowValid input135 := by
  intro K h
  simp only [input135,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket135x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced141 : RowValid input141 := by
  intro K h
  simp only [input141,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket141x0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem priced148 : RowValid input148 := by
  intro K h
  simp only [input148,List.mem_cons,List.not_mem_nil,or_false] at h
  subst K
  exact ticket148x0

end
end R124.Paper.Rough.Cube
end

-- R124Port.CubeFinal
section
namespace R124.Paper.Rough.Cube
open Model
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem kept_valid : ∀ R ∈ kept, RowValid R := by
  intro R h
  simp only [kept,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact priced1
  · exact priced3
  · exact priced5
  · exact priced7
  · exact priced9
  · exact priced11
  · exact priced13
  · exact priced15
  · exact priced17
  · exact priced19
  · exact priced21
  · exact priced23
  · exact priced26
  · exact priced29
  · exact priced32
  · exact priced35
  · exact priced38
  · exact priced41
  · exact priced44
  · exact priced47
  · exact priced50
  · exact priced53
  · exact priced56
  · exact priced59
  · exact priced62
  · exact priced66
  · exact priced70
  · exact priced73
  · exact priced76
  · exact priced79
  · exact priced82
  · exact priced85
  · exact priced88
  · exact priced91
  · exact priced94
  · exact priced97
  · exact priced100
  · exact priced103
  · exact priced107
  · exact priced111
  · exact priced115
  · exact priced120
  · exact priced125
  · exact priced130
  · exact priced135
  · exact priced141
  · exact priced148

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem full_table : ∀ R ∈ models, Subtable.small R.pos = true → RangeTest R :=
  chosen kept_valid

end
end R124.Paper.Rough.Cube
end
