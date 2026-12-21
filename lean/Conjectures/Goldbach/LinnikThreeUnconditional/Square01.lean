import Conjectures.Goldbach.LinnikThreeUnconditional.Basic01
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Goldbach.LinnikThreeUnconditional.Arcs02

-- R124Port.DetLine
section
namespace R124.Paper.Det
open Finset
noncomputable section

set_option maxHeartbeats 850000 in
structure Row where
  f : ℕ
  a : ℕ
  b : ℕ
  h : ℤ
  j : ℤ
deriving DecidableEq

set_option maxHeartbeats 850000 in
theorem Row.ext {r t : Row} (ef : r.f = t.f) (ea : r.a = t.a) (eb : r.b = t.b) (eh : r.h = t.h) (ej : r.j = t.j) : r = t := by
  cases r
  cases t
  simp_all

namespace Row
set_option maxHeartbeats 850000 in
def y (r : Row) : ℤ := r.f * (r.h * r.b - r.j * r.a)
set_option maxHeartbeats 850000 in
def z (r : Row) : ℕ := r.a*r.b
set_option maxHeartbeats 850000 in
def g (r : Row) : ℕ := Nat.gcd r.a r.b

set_option maxHeartbeats 850000 in
structure Ok (F H S : ℕ) (r : Row) : Prop where
  fp : 0 < r.f
  fmax : r.f ≤ F
  amin : S ≤ r.a
  amax : r.a ≤ 2*S
  bmin : S ≤ r.b
  bmax : r.b ≤ 2*S
  hmax : r.h.natAbs ≤ H
  jmax : r.j.natAbs ≤ H
  jnz : r.j ≠ 0
  ynz : r.y ≠ 0

variable {F H S : ℕ} {r u : Row}

set_option maxHeartbeats 850000 in
theorem y_bound (h : Ok F H S r) : r.y.natAbs ≤ 4 * F * H * S := by
  rw [y,Int.natAbs_mul,Int.natAbs_natCast]
  calc
    _ ≤ r.f * ((r.h * r.b).natAbs + (r.j * r.a).natAbs) :=
      Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)
    _ ≤ F * (H * (2*S) + H * (2*S)) := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul h.fmax (add_le_add (Nat.mul_le_mul h.hmax h.bmax)
        (Nat.mul_le_mul h.jmax h.amax))
    _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem f_dvd (r : Row) : r.f ∣ r.y.natAbs :=
  Int.ofNat_dvd_left.mp (dvd_mul_right _ _)

set_option maxHeartbeats 850000 in
theorem g_dvd (r : Row) : r.g ∣ r.y.natAbs := by
  rw [← Int.ofNat_dvd_left,y]
  exact dvd_mul_of_dvd_right (dvd_sub
    (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_right r.a r.b) _)
    (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_left r.a r.b) _)) _

set_option maxHeartbeats 850000 in
theorem same_line {a b g H : ℕ} (pa : 0 < a) (pg : 0 < g) (eg : g = Nat.gcd a b)
    {h j h' j' : ℤ}
    (e : h*b-j*a=h'*b-j'*a)
    (q : ((h+H)*g)/a=((h'+H)*g)/a) : h=h' ∧ j=j' := by
  have ea : (a:ℤ) ≠ 0 := by positivity
  have d : ((h+H)*g:ℤ) ≡ (h'+H)*g [ZMOD a] := by
    rw [Int.modEq_iff_dvd,eg,Nat.gcd_eq_gcd_ab]
    refine ⟨(h'-h)*a.gcdA b + (j'-j)*a.gcdB b,?_⟩
    linear_combination -(a.gcdB b) * e
  have m := Int.emod_add_mul_ediv ((h+H)*g) (a:ℤ)
  rw [q,show ((h+H)*g) % (a:ℤ) = ((h'+H)*g) % (a:ℤ) from d,Int.emod_add_mul_ediv] at m
  have t : h = h' := add_right_cancel (mul_right_cancel₀ (by positivity : (g:ℤ) ≠ 0) m.symm)
  rw [t] at e
  exact ⟨t,mul_right_cancel₀ ea (by linarith only [e])⟩

set_option maxHeartbeats 850000 in
theorem line_bound (hs : 0 < S) (hh : H ≤ S) (T : Finset Row)
    (valid : ∀ r ∈ T, Ok F H S r)
    (u : Row) (hu : u ∈ T)
    (same : ∀ r ∈ T, r.y = u.y ∧ r.z = u.z ∧ r.f = u.f ∧ r.a = u.a) :
    Finset.card T ≤ 3*u.g := by
  have vu := valid u hu
  have pa := hs.trans_le vu.amin
  have pg : 0 < u.g := Nat.gcd_pos_of_pos_left u.b pa
  have e (r : Row) (hr : r ∈ T) :
      r.a = u.a ∧ r.b = u.b ∧ r.f = u.f ∧
      r.h*u.b-r.j*u.a = u.h*u.b-u.j*u.a := by
    obtain ⟨hy,hz,hf,ha⟩ := same r hr
    unfold z at hz
    rw [ha] at hz
    have hb := Nat.eq_of_mul_eq_mul_left pa hz
    unfold y at hy
    rw [ha,hb,hf] at hy
    exact ⟨ha,hb,hf,mul_left_cancel₀ (by exact_mod_cast vu.fp.ne') hy⟩
  let L (r : Row) := ((r.h+H)*u.g) / (u.a:ℤ)
  have c : #T ≤ #(Icc (0:ℤ) (2*u.g)) := by
    refine card_le_card_of_injOn L ?_ ?_
    · intro r hr
      have v := (valid r hr).hmax
      apply mem_Icc.mpr
      unfold L
      have h0 : 0 ≤ r.h + H := by omega
      have h1 : r.h + H ≤ 2*(u.a:ℤ) := by have := vu.amin; omega
      exact ⟨Int.ediv_nonneg (by positivity) (by positivity),
        Int.ediv_le_of_le_mul (by positivity) (by
          linarith only [mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg u.g)])⟩
    · intro r hr t ht q
      obtain ⟨ra,rb,rf,re⟩ := e r hr
      obtain ⟨ta,tb,tf,te⟩ := e t ht
      obtain ⟨ah,aj⟩ := same_line (H:=H) pa pg rfl (re.trans te.symm) q
      exact Row.ext (rf.trans tf.symm) (ra.trans ta.symm) (rb.trans tb.symm) ah aj
  rw [Int.card_Icc] at c
  omega

end Row

end
end R124.Paper.Det
end

-- R124Port.DetWeight
section
namespace R124.Paper.Det
open Finset
noncomputable section

set_option maxHeartbeats 850000 in
def DivCap (F S D : ℕ) : Prop :=
  ∀ m : ℕ, m ≠ 0 → m ≤ 4*F*S^2 → #m.divisors ≤ D

namespace Row
variable {F H S D : ℕ}

set_option maxHeartbeats 850000 in
theorem ycap (hh : H ≤ S) {r : Row} (hr : Ok F H S r) (d : DivCap F S D) :
    Finset.card r.y.natAbs.divisors ≤ D := by
  apply d _ (Int.natAbs_ne_zero.mpr hr.ynz)
  exact (y_bound hr).trans (by rw [sq,← mul_assoc];gcongr)

set_option maxHeartbeats 850000 in
theorem zcap (hs : 0 < S) {r : Row} (hr : Ok F H S r) (d : DivCap F S D) :
    Finset.card r.z.divisors ≤ D := by
  have p := hs.trans_le hr.amin
  have q := hs.trans_le hr.bmin
  have hf := hr.fp.trans_le hr.fmax
  apply d _ (by unfold z; positivity)
  calc
    r.z ≤ (2*S)*(2*S) := Nat.mul_le_mul hr.amax hr.bmax
    _ = 4*1*S^2 := by ring
    _ ≤ _ := by gcongr;omega

set_option maxHeartbeats 850000 in
def rest (r : Row) : ℤ := r.f*r.h*r.b-r.y

set_option maxHeartbeats 850000 in
theorem rest_eq (r : Row) : r.rest = (r.f:ℤ)*r.j*r.a := by unfold rest y;ring

set_option maxHeartbeats 850000 in
theorem rest_ne (hs : 0 < S) {r : Row} (hr : Ok F H S r) : r.rest ≠ 0 := by
  rw [rest_eq]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hr.fp.ne') hr.jnz)
    (by exact_mod_cast (hs.trans_le hr.amin).ne')

set_option maxHeartbeats 850000 in
theorem rest_cap (hs : 0 < S) (hh : H ≤ S) {r : Row} (hr : Ok F H S r) (d : DivCap F S D) :
    Finset.card r.rest.natAbs.divisors ≤ D := by
  apply d _ (Int.natAbs_ne_zero.mpr (rest_ne hs hr))
  rw [rest_eq,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  calc
    _ ≤ F*S*(2*S) := Nat.mul_le_mul (Nat.mul_le_mul hr.fmax (hr.jmax.trans hh)) hr.amax
    _ = 2*F*S^2 := by ring
    _ ≤ _ := by gcongr;norm_num

set_option maxHeartbeats 850000 in
theorem rest_count (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D) (T : Finset Row)
    (valid : ∀ r ∈ T, Ok F H S r)
    (same : ∀ r ∈ T, ∀ u ∈ T, r.y = u.y ∧ r.f = u.f ∧ r.h = u.h ∧ r.b = u.b) :
    Finset.card T ≤ D := by
  rcases T.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  refine le_trans ?_ (rest_cap hs hh (valid _ hu) d)
  refine card_le_card_of_injOn Row.a ?_ ?_
  · intro r hr
    obtain ⟨e1,e2,e3,e4⟩ := same r hr u hu
    have e : u.rest = r.rest := by unfold rest;rw [e1,e2,e3,e4]
    rw [mem_coe,Nat.mem_divisors,e]
    refine ⟨Int.ofNat_dvd_left.mp ?_,Int.natAbs_ne_zero.mpr (rest_ne hs (valid _ hr))⟩
    rw [rest_eq];exact dvd_mul_left _ _
  · intro r hr t ht ea
    obtain ⟨ey,ef,eh,eb⟩ := same r hr t ht
    have pa := hs.trans_le (valid _ ht).amin
    have pf := (valid _ ht).fp
    unfold y at ey
    change r.a = t.a at ea
    rw [ef,eh,eb,ea] at ey
    have z := mul_left_cancel₀ (by positivity : (t.f:ℤ) ≠ 0) ey
    exact Row.ext ef ea eb eh (mul_right_cancel₀ (by positivity : (t.a:ℤ) ≠ 0)
      (by linarith only [z]))

set_option maxHeartbeats 850000 in
theorem g_count (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D) (T : Finset Row)
    (valid : ∀ r ∈ T, Ok F H S r)
    (same : ∀ r ∈ T, ∀ u ∈ T, r.y = u.y ∧ r.f = u.f ∧ r.g = u.g) :
    ∑ r ∈ T, r.g ≤ 6 * D * H * S := by
  rcases T.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  have vu := valid _ hu
  have hp : 0 < H := (Int.natAbs_pos.mpr vu.jnz).trans_le vu.jmax
  have pg : 0 < u.g := Nat.gcd_pos_of_pos_left _ (hs.trans_le vu.amin)
  have sameg (r : Row) (hr : r ∈ T) : r.g = u.g := (same r hr u hu).2.2
  let idx (r : Row) := (r.h,r.b/u.g)
  let B := Icc (-(H:ℤ)) H ×ˢ Icc 1 (2*S/u.g)
  have c (r : Row) (hr : r ∈ T) : r.b/u.g*u.g = r.b := by
    rw [← sameg r hr]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have m (r : Row) (hr : r ∈ T) : idx r ∈ B := by
    have v := valid _ hr
    have h := v.hmax
    have p := hs.trans_le v.bmin
    have dv : u.g ∣ r.b := by rw [← sameg _ hr];exact Nat.gcd_dvd_right _ _
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [idx];omega,by dsimp [idx];omega⟩,
      mem_Icc.mpr ⟨?_, Nat.div_le_div_right v.bmax⟩⟩
    exact (Nat.le_div_iff_mul_le pg).mpr (by rw [one_mul];exact Nat.le_of_dvd p dv)
  have n : #T ≤ D * #B := by
    refine card_le_mul_card_image_of_maps_to m D ?_
    intro z _
    refine rest_count hs hh d _ (fun r hr => valid r (mem_filter.mp hr).1) ?_
    intro r hr t ht
    obtain ⟨rr,re⟩ := mem_filter.mp hr
    obtain ⟨tt,te⟩ := mem_filter.mp ht
    have eq : idx r = idx t := re.trans te.symm
    obtain ⟨e1,e2⟩ := Prod.mk.inj eq
    have be : r.b = t.b := (c _ rr).symm.trans ((congrArg (· * u.g) e2).trans (c _ tt))
    exact ⟨(same r rr t tt).1,(same r rr t tt).2.1,e1,be⟩
  have cb : #B * u.g ≤ 3*H*(2*S) := by
    unfold B
    rw [card_product,Int.card_Icc,Nat.card_Icc, Nat.add_sub_cancel, mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.div_mul_le_self _ _)
  rw [sum_congr rfl sameg,sum_const,smul_eq_mul]
  calc
    _ ≤ (D*#B)*u.g := Nat.mul_le_mul_right _ n
    _ ≤ D*(3*H*(2*S)) := by rw [mul_assoc];exact Nat.mul_le_mul_left _ cb
    _ = _ := by ring

end Row

end
end R124.Paper.Det
end

-- R124Port.DetCollision
section
namespace R124.Paper.Det
open Finset
noncomputable section

namespace Row
variable {F H S D : ℕ}

set_option maxHeartbeats 850000 in
theorem weight_per_y (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D) (T : Finset Row)
    (valid : ∀ r ∈ T, Ok F H S r)
    (same : ∀ r ∈ T, ∀ u ∈ T, r.y = u.y) :
    ∑ r ∈ T, r.g ≤ D^2 * (6 * D * H * S) := by
  rcases T.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  let A := u.y.natAbs.divisors
  have a : #A ≤ D := ycap hh (valid _ hu) d
  let key (r : Row) := (r.f,r.g)
  have has (r : Row) (hr : r ∈ T) : key r ∈ A ×ˢ A := by
    unfold A
    rw [← same r hr u hu]
    have p := Int.natAbs_ne_zero.mpr (valid r hr).ynz
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨r.f_dvd,p⟩,Nat.mem_divisors.mpr ⟨r.g_dvd,p⟩⟩
  rw [← sum_fiberwise_of_maps_to has Row.g]
  refine (sum_le_card_nsmul _ _ (6*D*H*S) ?_).trans ?_
  · intro z _
    refine g_count hs hh d _ (fun r hr => valid r (mem_filter.mp hr).1) ?_
    intro r hr t ht
    obtain ⟨rr,re⟩ := mem_filter.mp hr
    obtain ⟨tt,te⟩ := mem_filter.mp ht
    exact ⟨same r rr t tt,Prod.mk.inj (re.trans te.symm)⟩
  · rw [card_product,smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a a)

set_option maxHeartbeats 850000 in
theorem collision (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D) (T : Finset Row)
    (valid : ∀ r ∈ T, Ok F H S r)
    (same : ∀ r ∈ T, ∀ u ∈ T, r.y = u.y ∧ r.z = u.z) :
    Finset.card T ^ 2 ≤ D^2 * (3 * ∑ r ∈ T, r.g) := by
  rcases T.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  let A := u.y.natAbs.divisors ×ˢ u.z.divisors
  have a : #A ≤ D^2 := by
    rw [show A = _ from rfl, card_product,sq]
    exact Nat.mul_le_mul (ycap hh (valid _ hu) d) (zcap hs (valid _ hu) d)
  let key (r : Row) := (r.f,r.a)
  have has (r : Row) (hr : r ∈ T) : key r ∈ A := by
    unfold A
    obtain ⟨e1,e2⟩ := same r hr u hu
    rw [← e1,← e2]
    have v := valid r hr
    have pa := hs.trans_le v.amin
    have pb := hs.trans_le v.bmin
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨r.f_dvd,Int.natAbs_ne_zero.mpr v.ynz⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by unfold z;positivity⟩⟩
  let B (a : ℕ × ℕ) := T.filter (fun r => key r = a)
  have eq : #T = ∑ z ∈ A, #(B z) := card_eq_sum_card_fiberwise (f:=key) (by exact has)
  have sums : ∑ z ∈ A, #(B z)^2 ≤ 3 * ∑ r ∈ T, r.g := by
    rw [← sum_fiberwise_of_maps_to has Row.g,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    change #(B i)^2 ≤ 3 * ∑ r ∈ B i, r.g
    rcases (B i).eq_empty_or_nonempty with hi|⟨v,hv⟩
    · simp [hi]
    have fixed (r : Row) (hr : r ∈ B i) :
        r.y = v.y ∧ r.z = v.z ∧ r.f = v.f ∧ r.a = v.a := by
      obtain ⟨rr,re⟩ := mem_filter.mp hr
      obtain ⟨tt,te⟩ := mem_filter.mp hv
      exact ⟨(same r rr v tt).1,(same r rr v tt).2,Prod.mk.inj (re.trans te.symm)⟩
    have gfix (r : Row) (hr : r ∈ B i) : r.g = v.g := by
      obtain ⟨_,z,_,x⟩ := fixed r hr
      have pa := hs.trans_le (valid _ (mem_filter.mp hv).1).amin
      unfold Row.z at z
      rw [x] at z
      unfold g
      rw [x,Nat.eq_of_mul_eq_mul_left pa z]
    have h := line_bound hs hh _ (fun r hr => valid r (mem_filter.mp hr).1) v hv fixed
    rw [sum_congr rfl gfix,sum_const,smul_eq_mul,sq,mul_left_comm 3]
    exact Nat.mul_le_mul_left _ h
  have c := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) (fun i => #(B i))
  simp only [one_mul, one_pow,sum_const,smul_eq_mul,mul_one] at c
  rw [eq]
  exact c.trans (Nat.mul_le_mul a sums)

set_option maxHeartbeats 850000 in
theorem second_per_y (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D) (T : Finset Row)
    (valid : ∀ r ∈ T, Ok F H S r) (w : Row → ℂ) (hw : ∀ r ∈ T, ‖w r‖ ≤ 1)
    (y₀ : ℤ) (Z : Finset ℕ) :
    ∑ z₀ ∈ Z, ‖∑ r ∈ T with r.y = y₀ ∧ r.z = z₀, w r‖ ^ 2 ≤
      (18:ℝ)*D^5*H*S := by
  let B := T.filter (fun r => r.y = y₀)
  have validB (r : Row) (hr : r ∈ B) := valid r (mem_filter.mp hr).1
  have sameB (r : Row) (hr : r ∈ B) (u : Row) (hu : u ∈ B) : r.y = u.y :=
    (mem_filter.mp hr).2.trans (mem_filter.mp hu).2.symm
  let L (m : ℕ) := B.filter (fun r => r.z = m)
  have total : ∑ m ∈ Z, #(L m)^2 ≤ 18*D^5*H*S := by
    calc
      _ ≤ ∑ m ∈ Z, D^2 * (3 * ∑ r ∈ L m, r.g) := by
        refine sum_le_sum fun m _ => collision hs hh d _
          (fun r hr => validB r (mem_filter.mp hr).1) ?_
        intro r hr t ht
        obtain ⟨rr,re⟩ := mem_filter.mp hr
        obtain ⟨tt,te⟩ := mem_filter.mp ht
        exact ⟨sameB r rr t tt,re.trans te.symm⟩
      _ ≤ D^2 * (3 * (D^2 * (6*D*H*S))) := by
        rw [← Finset.mul_sum,← Finset.mul_sum]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans ?_
          (weight_per_y hs hh d B validB sameB)))
        unfold L
        rw [sum_fiberwise_eq_sum_filter]
        exact sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by ring
  calc
    _ ≤ ∑ m ∈ Z, (#(L m):ℝ)^2 := by
      refine sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      unfold L B
      rw [filter_filter]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1:ℝ)
        (fun r hr => hw r (mem_filter.mp hr).1)).trans_eq ?_)
      simp
    _ ≤ _ := by exact_mod_cast total
end Row

end
end R124.Paper.Det
end

-- R124Port.DetMultiplicity
section
namespace R124.Paper.Det
open Finset
noncomputable section

open R124.Paper.Det.Row

set_option maxHeartbeats 850000 in
def coeff (T : Finset Row) (w : Row → ℂ) (v : ℤ) (z : ℕ) : ℂ :=
  ∑ r ∈ T with r.y = v ∧ r.z = z, w r

set_option maxHeartbeats 850000 in
def moment (T : Finset Row) (w : Row → ℂ) (l : ℕ) (I : Finset ℤ) (Z : Finset ℕ) : ℝ :=
  ∑ v ∈ I, ∑ z ∈ Z, ‖coeff T w (l * v) z‖^2

variable {F H S D l : ℕ}

set_option maxHeartbeats 850000 in
theorem multiple_bound (hl : 0 < l) (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D)
    (T : Finset Row) (valid : ∀ r ∈ T, Ok F H S r) (w : Row → ℂ)
    (hw : ∀ r ∈ T, ‖w r‖ ≤ 1) (I : Finset ℤ) (Z : Finset ℕ) :
    (l:ℝ) * moment T w l I Z ≤ 144 * (D:ℝ)^5 * F * ((H:ℝ)*S)^2 := by
  let A := 4 * F * H * S
  let L := A/l
  let B := (Icc (-(L:ℤ)) (L:ℤ)).erase 0
  have cb : #B = 2 * L := by
    have p : (0:ℤ) ∈ Icc (-(L:ℤ)) (L:ℤ) := mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg L),Int.natCast_nonneg L⟩
    rw [card_erase_of_mem p,Int.card_Icc]
    omega
  have supp (r : Row) (hr : r ∈ T) (v : ℤ) (e : r.y = l*v) : v ∈ B := by
    have p := valid r hr
    have a : v ≠ 0 := by intro hz; apply p.ynz;rw [e,hz,mul_zero]
    have b := y_bound p
    rw [e,Int.natAbs_mul,Int.natAbs_natCast,mul_comm l] at b
    have c : v.natAbs ≤ L := (Nat.le_div_iff_mul_le hl).mpr b
    exact mem_erase.mpr ⟨a,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have only : moment T w l I Z = moment T w l (I ∩ B) Z := by
    symm
    refine sum_subset (inter_subset_left) ?_
    intro v hv hn
    refine sum_eq_zero (fun z _ => ?_)
    have em : T.filter (fun r => r.y = l*v ∧ r.z = z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨p,q,_⟩ := mem_filter.mp hr
      exact hn (mem_inter.mpr ⟨hv,supp r p v q⟩)
    rw [coeff,em,sum_empty,norm_zero];norm_num
  have ci : #(I ∩ B) ≤ 2*L := (card_le_card inter_subset_right).trans_eq cb
  have sz : (l:ℝ) * (#(I ∩ B):ℝ) ≤ 2 * (4 * F * H * (S:ℝ)) := by
    exact_mod_cast (show l * #(I ∩ B) ≤ 2*A by
      refine (Nat.mul_le_mul_left _ ci).trans ?_
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le A l))
  rw [only]
  have c : moment T w l (I ∩ B) Z ≤ (#(I ∩ B):ℝ) * (18 * (D:ℝ)^5 * H * S) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun v _ => second_per_y hs hh d T valid w hw (l*v) Z)
  refine (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg l)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right sz (show (0:ℝ) ≤ 18*D^5*H*S by positivity)).trans_eq (by ring)

end
end R124.Paper.Det
end

-- R124Port.DetSaving
section
namespace R124.Paper.Det
open Finset
noncomputable section

open Filter
open scoped Topology

set_option maxHeartbeats 850000 in
theorem prime_cap (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (a p : ℕ), 2 ≤ p →
      (a+1)^k ≤ (if p < 2^k then C else 1)*p^a := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨m^k+2,by omega,fun a p hp => ?_⟩
  split
  · by_cases h : m ≤ a+1
    · have c := hm (a+1) h
      rw [div_lt_iff₀ (by positivity),one_mul] at c
      have q : (a+1)^k ≤ 2^(a+1) := by exact_mod_cast c.le
      rw [pow_succ,mul_comm] at q
      exact q.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hp _))
    · exact (Nat.pow_le_pow_left (show a+1 ≤ m by omega) k).trans
        ((show m^k ≤ m^k+2 by omega).trans
          (Nat.le_mul_of_pos_right _ (pow_pos (by omega) a)))
  · rename_i h
    rw [one_mul]
    calc
      (a+1)^k ≤ (2^a)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2^k)^a := by rw [← pow_mul,← pow_mul,mul_comm a k]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) _

set_option maxHeartbeats 850000 in
theorem divisor_growth (k : ℕ) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → #m.divisors ^ k ≤ C * m := by
  obtain ⟨A,p,h⟩ := prime_cap k
  refine ⟨A^(2^k),fun m hm => ?_⟩
  rw [Nat.card_divisors hm,← prod_pow]
  have e : #{a ∈ m.primeFactors | a < 2^k} ≤ 2^k := by
    apply le_trans _ (card_range (2^k)).le
    exact card_le_card (fun a ha => mem_range.mpr (mem_filter.mp ha).2)
  calc
    _ ≤ ∏ a ∈ m.primeFactors, (if a < 2^k then A else 1)*a^m.factorization a :=
      Finset.prod_le_prod (fun i hi => h _ _ (Nat.prime_of_mem_primeFactors hi).two_le)
    _ ≤ _ := by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hm,
        ← prod_filter,prod_const]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p e)

set_option maxHeartbeats 850000 in
def ceiling (U : ℕ) := (Icc 1 U).sup (fun i : ℕ => #i.divisors)

set_option maxHeartbeats 850000 in
theorem ceiling_cap (F S : ℕ) : DivCap F S (ceiling (4*F*S^2)) := by
  intro m p h
  exact le_sup (f:=fun i : ℕ => #i.divisors) (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr p,h⟩)

set_option maxHeartbeats 850000 in
theorem ceiling_small (d b : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ U : ℕ, (U:ℝ) ≤ X^d → ((ceiling U):ℝ)^b ≤ X^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((↑(d+1:ℕ)):ℝ)/ε)
  rw [div_lt_iff₀ e,mul_comm _ ε] at hk
  have kp : k ≠ 0 := by
    intro z
    rw [z,Nat.cast_zero,mul_zero] at hk
    exact (not_lt_of_ge (Nat.cast_nonneg _)) hk
  obtain ⟨C,hC⟩ := divisor_growth (b*k)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C:ℝ)] with X hx cx
  intro U hu
  have xp := zero_lt_one.trans_le hx
  by_cases z' : b = 0
  · rw [z',pow_zero]; exact Real.one_le_rpow hx e.le
  have p : (ceiling U)^(b*k) ≤ C*U := by
    by_cases z : U = 0
    · subst U
      simp [ceiling,z',kp]
    obtain ⟨i,hi,m⟩ := exists_mem_eq_sup (Icc 1 U)
      ⟨U,mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr z,le_rfl⟩⟩ (fun i : ℕ => #i.divisors)
    unfold ceiling
    rw [m]
    exact (hC i (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hi).1)).trans
      (Nat.mul_le_mul_left _ (mem_Icc.mp hi).2)
  apply le_of_pow_le_pow_left₀ kp (by positivity)
  rw [← pow_mul,← Real.rpow_mul_natCast xp.le]
  calc
    _ ≤ (C:ℝ)*U := by exact_mod_cast p
    _ ≤ X*X^d := by gcongr
    _ = X^((↑(d+1:ℕ)):ℝ) := by rw [Real.rpow_natCast,pow_succ,mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx hk.le

set_option maxHeartbeats 850000 in
theorem multiplicity (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (F H S l : ℕ), 4*(F:ℝ)*S^2 ≤ X^d → 0 < l → 0 < S → H ≤ S →
    ∀ (T : Finset Row), (∀ r ∈ T, Row.Ok F H S r) → ∀ (w : Row → ℂ),
    (∀ r ∈ T, ‖w r‖ ≤ 1) → ∀ (I : Finset ℤ) (Z : Finset ℕ),
      moment T w l I Z ≤ 144 * X^ε * F * ((H:ℝ)*S)^2 / l := by
  filter_upwards [ceiling_small d 5 he] with X hc
  intro F H S l m hl hs hh T v w hw I Z
  rw [le_div_iff₀ (by positivity),mul_comm _ (l:ℝ)]
  refine (multiple_bound hl hs hh (ceiling_cap F S) T v w hw I Z).trans ?_
  have c := hc (4*F*S^2) (by exact_mod_cast m)
  gcongr

end
end R124.Paper.Det
end

-- R124Port.DetSmooth
section
namespace R124.Paper.Det
open Finset
noncomputable section

open Filter

set_option maxHeartbeats 850000 in
def psum := ∑' n : ℕ, (n:ℝ)^(-(3:ℝ)/2)

set_option maxHeartbeats 850000 in
theorem psum_nonneg : 0 ≤ psum := tsum_nonneg (fun i => by positivity)

set_option maxHeartbeats 850000 in
theorem smooth_weight {a : ℕ} (ha : 0 < a) (L : Finset ℕ)
    (allow : ∀ l ∈ L, 0 < l ∧ ∃ i : ℕ, l ∣ a^i) {θ : ℝ} (ht : θ ≤ 1/4) :
    ∑ l ∈ L, (l:ℝ)^(θ-1) ≤ (#a.divisors:ℝ) * psum := by
  classical
  have rep (l : ℕ) : ∃ d q : ℕ, l ∈ L → d ∈ a.divisors ∧ 0 < q ∧ q^2*d = l := by
    by_cases hl : l ∈ L
    · obtain ⟨p,i,h⟩ := allow l hl
      obtain ⟨d,q,pd,pq,e,sd⟩ := Nat.sq_mul_squarefree_of_pos p
      have du : d ∣ a^i := dvd_trans (e ▸ dvd_mul_left d (q^2) : d ∣ l) h
      have da : d ∣ a := by
        by_cases z : i = 0
        · rw [z,pow_zero] at du
          exact dvd_trans du (one_dvd a)
        exact (sd.dvd_pow_iff_dvd z).mp du
      exact ⟨d,q,fun _ => ⟨Nat.mem_divisors.mpr ⟨da,ha.ne'⟩,pq,e⟩⟩
    exact ⟨0,0,fun h => (hl h).elim⟩
  choose d q h using rep
  let e (l : ℕ) := (d l,q l)
  let G (z : ℕ × ℕ) := (z.2:ℝ)^(-(3:ℝ)/2)
  have hi : Set.InjOn e L := by
    intro l hl n hn r
    obtain ⟨hd,hq⟩ := Prod.mk.inj r
    rw [← (h l hl).2.2,← (h n hn).2.2,hq,hd]
  have sub : L.image e ⊆ a.divisors ×ˢ L.image q := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(h i hi).1,mem_image_of_mem _ hi⟩
  have p (l : ℕ) (hl : l ∈ L) : (l:ℝ)^(θ-1) ≤ G (e l) := by
    obtain ⟨hd,pq,eq⟩ := h l hl
    have dl : 0 < d l := Nat.pos_of_mem_divisors hd
    have x : (1:ℝ) ≤ q l := by exact_mod_cast pq
    have y : (q l:ℝ)^2 ≤ (l:ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right (q l^2) dl).trans_eq eq
    calc
      _ ≤ ((q l:ℝ)^2)^(θ-1) := Real.rpow_le_rpow_of_nonpos (by positivity) y (by linarith)
      _ = (q l:ℝ)^(2*(θ-1)) := by rw [Real.rpow_mul (by positivity),Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le x (by linarith : 2*(θ-1) ≤ -(3:ℝ)/2)
  have sm : Summable (fun n : ℕ => (n:ℝ)^(-(3:ℝ)/2)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine (sum_le_sum_of_injOn e hi sub p
    (fun i _ _ => show 0 ≤ G i by unfold G; positivity)).trans ?_
  rw [sum_product]
  unfold G
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (sm.sum_le_tsum _ (fun i _ => by positivity)) (Nat.cast_nonneg _)

set_option maxHeartbeats 850000 in
theorem smooth_moment {a : ℕ} (ha : 0 < a) (L : Finset ℕ)
    (allow : ∀ l ∈ L, 0 < l ∧ ∃ i : ℕ, l ∣ a^i) {θ : ℝ} (ht : θ ≤ 1/4)
    {F H S D : ℕ} (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D)
    (T : Finset Row) (valid : ∀ r ∈ T, Row.Ok F H S r) (w : Row → ℂ)
    (hw : ∀ r ∈ T, ‖w r‖ ≤ 1) (I : Finset ℤ) (Z : Finset ℕ) :
    (∑ l ∈ L, (l:ℝ)^θ * moment T w l I Z) ≤
      144 * (D:ℝ)^5 * F * ((H:ℝ)*S)^2 * (#a.divisors * psum) := by
  let R := 144 * (D:ℝ)^5 * F * ((H:ℝ)*S)^2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (smooth_weight ha L allow ht)
    (show 0 ≤ R by unfold R; positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun l hl => ?_
  have pl := (allow l hl).1
  rw [Real.rpow_sub_one (by positivity : (l:ℝ) ≠ 0),← mul_div_assoc,
    le_div_iff₀ (by positivity),mul_comm R]
  rw [mul_assoc,mul_comm _ (l:ℝ)]
  exact mul_le_mul_of_nonneg_left (multiple_bound pl hs hh d T valid w hw I Z) (by positivity)

end
end R124.Paper.Det
end

-- R124Port.SpectralKernel
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l b c f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}

set_option maxHeartbeats 850000 in
def kl (a : ℤ) (b c : ℕ) (y : ℤ) (z : ℕ) : ℂ :=
  if h : 0 < c ∧ (b*z).Coprime c then
    letI : NeZero c := ⟨h.1.ne'⟩
    ZMod.stdAddChar ((a:ZMod c) * (y:ZMod c) * (↑(b*z):ZMod c)⁻¹)
  else 0

set_option maxHeartbeats 850000 in
theorem kl_le (a : ℤ) (b c : ℕ) (y : ℤ) (z : ℕ) :
    ‖kl a b c y z‖ ≤ 1 := by
  unfold kl
  split
  · rename_i t
    let _ : NeZero c := ⟨t.1.ne'⟩
    exact (AddChar.norm_apply _ _).le
  · simp

set_option maxHeartbeats 850000 in
theorem join_phase {s t : ℕ} (a : ℤ) (b c f : ℕ) (h j : ℤ) :
    kl a b c (f*h) s * conj (kl a b c (f*j) t) =
    kl a b c (f * (h*t-j*s)) (s*t) := by
  unfold kl
  by_cases co : 0 < c ∧ (b*(s*t)).Coprime c
  · let _ : NeZero c := ⟨co.1.ne'⟩
    have e := co.2
    simp only [Nat.coprime_mul_iff_left] at e
    have s' := Nat.coprime_mul_iff_left.mpr (And.intro e.1 e.2.1)
    have t' := Nat.coprime_mul_iff_left.mpr (And.intro e.1 e.2.2)
    rw [dite_eq_left co, dite_eq_left ⟨co.1,s'⟩,dite_eq_left ⟨co.1,t'⟩,
      ← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
    congr 1
    apply ((ZMod.isUnit_iff_coprime _ _).mpr co.2).mul_right_inj.mp
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    rw [show (↑(b*(s*t)):ZMod c) * (↑a * (↑f * (↑h * ↑t - ↑j * ↑s)) * (↑(b*(s*t)):ZMod c)⁻¹) =
           ↑a * (↑f * (↑h * ↑t - ↑j * ↑s)) * ((↑(b*(s*t)):ZMod c) * (↑(b*(s*t)):ZMod c)⁻¹) by ring,
      ZMod.coe_mul_inv_eq_one _ co.2,mul_one]
    calc
      _ = (a:ZMod c) * (f:ZMod c) * (h:ZMod c) * (t:ZMod c) * (↑(b*s) * (↑(b*s):ZMod c)⁻¹)
            - (a:ZMod c) * (f:ZMod c) * (j:ZMod c) * (s:ZMod c) * (↑(b*t) * (↑(b*t):ZMod c)⁻¹) := by
          push_cast
          ring
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one _ s',ZMod.coe_mul_inv_eq_one _ t'];ring
  · rw [dite_eq_right co]
    by_cases u : 0 < c ∧ (b*s).Coprime c
    · have v : ¬ (0 < c ∧ (b*t).Coprime c) := by
        intro r
        exact co ⟨u.1,by simp only [Nat.coprime_mul_iff_left] at r u ⊢;tauto⟩
      rw [dite_eq_right v,map_zero,mul_zero]
    · rw [dite_eq_right u,zero_mul]

set_option maxHeartbeats 850000 in
def band (S H : ℕ) : Finset (ℕ × ℤ) :=
  {s ∈ Ioc S (2*S) | Odd s} ×ˢ (Icc (-(H:ℤ)) (H:ℤ)).erase 0

set_option maxHeartbeats 850000 in
def cells (F H S : ℕ) : Finset Det.Row :=
  ((Icc 1 F) ×ˢ band S H ×ˢ band S H).image
    (fun p => ⟨p.1,p.2.1.1,p.2.2.1,p.2.1.2,p.2.2.2⟩)

set_option maxHeartbeats 850000 in
def coeffW (ξ : ℕ → ℤ → ℂ) (r : Det.Row) : ℂ := ξ r.a r.h * conj (ξ r.b r.j)

set_option maxHeartbeats 850000 in
def linear (a : ℤ) (S H b c f : ℕ) (ξ : ℕ → ℤ → ℂ) : ℂ :=
  ∑ v ∈ band S H, ξ v.1 v.2 * kl a b c (f*v.2) v.1

set_option maxHeartbeats 850000 in
theorem square (a : ℤ) (F H S b c : ℕ) (ξ : ℕ → ℤ → ℂ) :
    ((∑ f ∈ Icc 1 F, ‖linear a S H b c f ξ‖^2 : ℝ):ℂ) =
    ∑ r ∈ cells F H S, coeffW ξ r * kl a b c r.y r.z := by
  rw [cells,sum_image (by
    intro ⟨f,⟨s,h⟩,⟨t,j⟩⟩ _ ⟨f',⟨s',h'⟩,⟨t',j'⟩⟩ _ e
    simp only [Det.Row.mk.injEq,Prod.mk.injEq] at e ⊢;tauto),
    sum_product,Complex.ofReal_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [Complex.sq_norm,← Complex.mul_conj,linear,map_sum,sum_mul,sum_product]
  refine sum_congr rfl fun ⟨s,h⟩ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ⟨t,j⟩ _ => ?_
  simp only [map_mul,coeffW,Det.Row.y,Det.Row.z]
  rw [← join_phase]
  ring

end
end R124.Paper.Spectral
end

-- R124Port.SpectralCells
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l b c f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {T : Finset Det.Row} {g : ℕ → ℕ → ℝ} {w : Det.Row → ℂ} {r : Det.Row}

set_option maxHeartbeats 850000 in
theorem info (hr : r ∈ cells F H S) : r.f ∈ Icc 1 F ∧ (r.a, r.h) ∈ band S H ∧
    (r.b, r.j) ∈ band S H := by
  obtain ⟨⟨f,⟨s,h⟩,⟨t,j⟩⟩,u,rfl⟩ := mem_image.mp hr
  simpa only [mem_product] using u

set_option maxHeartbeats 850000 in
theorem slot {s : ℕ} (hr : (s,h) ∈ band S H) :
    S < s ∧ s ≤ 2*S ∧ Odd s ∧ h ≠ 0 ∧ h.natAbs ≤ H := by
  simp only [band,mem_product,mem_filter,mem_Ioc,mem_erase,mem_Icc] at hr
  exact ⟨hr.1.1.1,hr.1.1.2,hr.1.2,hr.2.1,by omega⟩

set_option maxHeartbeats 850000 in
def good (F H S : ℕ) := (cells F H S).filter fun r => r.y ≠ 0
set_option maxHeartbeats 850000 in
def diag (F H S : ℕ) := (cells F H S).filter fun r => r.y = 0

set_option maxHeartbeats 850000 in
theorem good_ok (hr : r ∈ good F H S) : Det.Row.Ok F H S r := by
  obtain ⟨u,n⟩ := mem_filter.mp hr
  obtain ⟨p,q,t⟩ := info u
  obtain ⟨a,b,_,_,h⟩ := slot q
  obtain ⟨d,e,_,j,j'⟩ := slot t
  exact ⟨(mem_Icc.mp p).1,(mem_Icc.mp p).2,a.le,b,d.le,e,h,j',j,n⟩

set_option maxHeartbeats 850000 in
theorem good_z (hr : r ∈ good F H S) :
    r.z ∈ Ioc (S^2) (4*S^2) ∧ Odd r.z := by
  obtain ⟨_,l,t⟩ := info (mem_filter.mp hr).1
  obtain ⟨a,b,g,_⟩ := slot l
  obtain ⟨d,e,o,_⟩ := slot t
  exact ⟨mem_Ioc.mpr ⟨by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt a d,
    (Nat.mul_le_mul b e).trans_eq (by ring)⟩,g.mul o⟩

set_option maxHeartbeats 850000 in
theorem diagonal_rel (m : r ∈ diag F H S) :
    r.h * (r.b:ℤ) = r.j * (r.a:ℤ) := by
  obtain ⟨u,h⟩ := mem_filter.mp m
  have p := (mem_Icc.mp (info u).1).1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

set_option maxHeartbeats 850000 in
theorem fiber_diag (hh : H ≤ S) (d : DivCap F S D)
    (ht : T ⊆ diag F H S)
    (same : ∀ r ∈ T, ∀ t ∈ T, r.f = t.f ∧ r.h = t.h ∧ r.b = t.b) :
    Finset.card T ≤ D := by
  rcases T.eq_empty_or_nonempty with e|⟨u,hu⟩
  · simp [e]
  let v := u.h * (u.b:ℤ)
  obtain ⟨p,q,r'⟩ := info (mem_filter.mp (ht hu)).1
  obtain ⟨_,_,_,hn,h⟩ := slot q
  obtain ⟨b,t,_⟩ := slot r'
  have p' := mem_Icc.mp p
  have vp : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hn (by omega))
  have vm : v.natAbs ≤ 4*F*S^2 := by
    rw [show v = _ from rfl,Int.natAbs_mul,Int.natAbs_natCast]
    calc
      _ ≤ S * (2*S) := Nat.mul_le_mul (h.trans hh) t
      _ ≤ 4*1*S^2 := by nlinarith
      _ ≤ _ := by gcongr;omega
  refine le_trans ?_ (d _ vp vm)
  refine card_le_card_of_injOn Det.Row.a ?_ ?_
  · intro r hr
    obtain ⟨_,e,w⟩ := same u hu r hr
    apply Nat.mem_divisors.mpr
    refine ⟨Int.ofNat_dvd_left.mp ?_,vp⟩
    unfold v
    rw [e,w,diagonal_rel (ht hr)]
    exact dvd_mul_left _ _
  · intro r hr t ht' e
    obtain ⟨a,c,b⟩ := same r hr t ht'
    change r.a = t.a at e
    have v := diagonal_rel (ht hr)
    rw [b,c,e,diagonal_rel (ht ht')] at v
    have w := (slot (info (mem_filter.mp (ht ht')).1).2.1).1
    exact Det.Row.ext a e b c (mul_right_cancel₀ (by omega : (t.a:ℤ) ≠ 0) v.symm)

set_option maxHeartbeats 850000 in
theorem count_diag (hh : H ≤ S) (d : DivCap F S D) :
    #(diag F H S) ≤ 2*D*F*H*S := by
  let key (r : Det.Row) := (r.f,r.b,r.h)
  let A := Icc 1 F ×ˢ band S H
  have m (r : Det.Row) (hr : r ∈ diag F H S) : key r ∈ A := by
    obtain ⟨p,_,t⟩ := info (mem_filter.mp hr).1
    have u := (mem_product.mp t).1
    have q := (mem_product.mp (info (mem_filter.mp hr).1).2.1).2
    exact mem_product.mpr ⟨p,mem_product.mpr ⟨u,q⟩⟩
  have z : #(diag F H S) ≤ D * #A := by
    refine card_le_mul_card_image_of_maps_to m D fun v _ => ?_
    refine fiber_diag hh d (filter_subset _ _) ?_
    intro r hr u hu
    have t : key r = key u := (mem_filter.mp hr).2.trans (mem_filter.mp hu).2.symm
    simp only [key,Prod.mk.injEq] at t
    exact ⟨t.1,t.2.2,t.2.1⟩
  have e0 : (0:ℤ) ∈ Icc (-(H:ℤ)) H := mem_Icc.mpr ⟨by omega,by omega⟩
  have x : #((Icc (-(H:ℤ)) H).erase 0) = 2*H := by
    rw [card_erase_of_mem e0,Int.card_Icc];omega
  refine z.trans ?_
  unfold A band
  rw [card_product,card_product,Nat.card_Icc,x, Nat.add_sub_cancel]
  have y := card_filter_le (Ioc S (2*S)) Odd
  rw [Nat.card_Ioc] at y
  refine (Nat.mul_le_mul_left D (Nat.mul_le_mul_left F
    (Nat.mul_le_mul_right _ (y.trans (show 2*S-S ≤ S by omega))))).trans_eq ?_
  ring

end
end R124.Paper.Spectral
end

-- R124Port.SpectralForm
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l b c f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {T : Finset Det.Row} {g : ℕ → ℕ → ℝ} {w : Det.Row → ℂ} {r : Det.Row}
variable {P : ℤ → ℕ → ℂ}

set_option maxHeartbeats 850000 in
def rect (B C : ℕ) := {b ∈ Icc 1 (8*B) | Odd b} ×ˢ Icc 1 (16*C)

set_option maxHeartbeats 850000 in
def boxSum (a : ℤ) (B C : ℕ) (g : ℕ → ℕ → ℝ) (y : ℤ) (z : ℕ) : ℂ :=
  ∑ u ∈ rect B C, (g u.1 u.2:ℂ) * kl a u.1 u.2 y z

set_option maxHeartbeats 850000 in
def freq (Y : ℕ) := (Icc (-(Y:ℤ)) (Y:ℤ)).erase 0
set_option maxHeartbeats 850000 in
def productBox (Z : ℕ) := {z ∈ Ioc Z (4*Z) | Odd z}

set_option maxHeartbeats 850000 in
def form (a : ℤ) (B C Y Z : ℕ) (g : ℕ → ℕ → ℝ) (P : ℤ → ℕ → ℂ) : ℂ :=
  ∑ v ∈ freq Y, ∑ z ∈ productBox Z, P v z * boxSum a B C g v z

set_option maxHeartbeats 850000 in
def mass (Y Z l : ℕ) (P : ℤ → ℕ → ℂ) : ℝ :=
  ∑ v ∈ freq Y, ∑ z ∈ productBox Z, ‖P (l*v) z‖^2

set_option maxHeartbeats 850000 in
def W (a : ℤ) (B C F H S : ℕ) (g : ℕ → ℕ → ℝ) (ξ : ℕ → ℤ → ℂ) : ℝ :=
  ∑ u ∈ rect B C, g u.1 u.2 * ∑ f ∈ Icc 1 F, ‖linear a S H u.1 u.2 f ξ‖^2

set_option maxHeartbeats 850000 in
def Bdd (ξ : ℕ → ℤ → ℂ) := ∀ s h, ‖ξ s h‖ ≤ 1
set_option maxHeartbeats 850000 in
structure Cover (B C : ℕ) (g : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ b c, 0 ≤ g b c
  cap : ∀ b c, g b c ≤ 1
  full : ∀ b c, B ≤ b → b ≤ 4*B → C ≤ c → c ≤ 8*C → g b c = 1

set_option maxHeartbeats 850000 in
theorem coeff_le (hξ : Bdd ξ) (r : Det.Row) : ‖coeffW ξ r‖ ≤ 1 := by
  rw [coeffW,norm_mul,RCLike.norm_conj]
  simpa only [one_mul] using mul_le_mul (hξ r.a r.h) (hξ r.b r.j) (norm_nonneg _) zero_le_one

set_option maxHeartbeats 850000 in
theorem box_le (hg : Cover B C g) :
    ‖boxSum a B C g y Z‖ ≤ 128 * (B:ℝ) * C := by
  unfold boxSum
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 (fun u _ => ?_)).trans ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hg.nn _ _)]
    simpa only [one_mul] using mul_le_mul (hg.cap _ _) (kl_le a u.1 u.2 y Z)
      (norm_nonneg _) zero_le_one
  · rw [nsmul_eq_mul,mul_one]
    norm_cast
    unfold rect
    rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
    have v := card_filter_le (Icc 1 (8*B)) Odd
    rw [Nat.card_Icc,Nat.add_sub_cancel] at v
    exact (Nat.mul_le_mul_right _ v).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem transfer (a : ℤ) (B C F H S : ℕ) (g : ℕ → ℕ → ℝ) (ξ : ℕ → ℤ → ℂ) :
    (W a B C F H S g ξ:ℂ) =
    ∑ r ∈ cells F H S, coeffW ξ r * boxSum a B C g r.y r.z := by
  rw [W,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,square]
  simp only [boxSum,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

set_option maxHeartbeats 850000 in
theorem regroup (w : Det.Row → ℂ) :
    form a B C (4*F*H*S) (S^2) g (coeff (good F H S) w) =
    ∑ r ∈ good F H S, w r * boxSum a B C g r.y r.z := by
  let p (r : Det.Row) := (r.y,r.z)
  have m (r : Det.Row) (hr : r ∈ good F H S) :
      p r ∈ freq (4*F*H*S) ×ˢ productBox (S^2) := by
    have t := good_ok hr
    have u := Det.Row.y_bound t
    exact mem_product.mpr ⟨mem_erase.mpr ⟨t.ynz,mem_Icc.mpr ⟨by dsimp only [p];omega,
      by dsimp only [p];omega⟩⟩,mem_filter.mpr (good_z hr)⟩
  rw [← sum_fiberwise_of_maps_to m (fun r => w r * boxSum a B C g r.y r.z),sum_product,form]
  refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  simp only [coeff,sum_mul,p,Prod.mk.injEq]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨_,e1,e2⟩ := mem_filter.mp hr
  rw [e1,e2]

set_option maxHeartbeats 850000 in
theorem split_energy (hh : H ≤ S) (d : DivCap F S D) (hg : Cover B C g) (hξ : Bdd ξ) :
    W a B C F H S g ξ ≤ 256 * (D:ℝ) * F * H * S * B * C +
      ‖form a B C (4*F*H*S) (S^2) g (coeff (good F H S) (coeffW ξ))‖ := by
  have cap : ‖∑ r ∈ diag F H S, coeffW ξ r * boxSum a B C g r.y r.z‖ ≤
      256 * (D:ℝ) * F * H * S * B * C := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (128*(B:ℝ)*C) (fun r _ => ?_)).trans ?_
    · rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (coeff_le hξ r) (box_le (a:=a) (y:=r.y) (Z:=r.z) hg)
        (norm_nonneg _) zero_le_one
    · rw [nsmul_eq_mul]
      have r : (#(diag F H S):ℝ) ≤ 2*D*F*H*S := by exact_mod_cast count_diag hh d
      exact (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ 128*(B:ℝ)*C)).trans_eq (by ring)
  have t : W a B C F H S g ξ ≤ ‖(W a B C F H S g ξ:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  apply t.trans
  rw [transfer,← sum_filter_add_sum_filter_not _ (fun r => r.y = 0),regroup]
  exact (norm_add_le _ _).trans (add_le_add_left cap _)

end
end R124.Paper.Spectral
end

-- R124Port.SpectralInput
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l b c f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {T : Finset Det.Row} {g : ℕ → ℕ → ℝ} {w : Det.Row → ℂ} {r : Det.Row}
variable {P : ℤ → ℕ → ℂ}

set_option maxHeartbeats 850000 in
def theta : ℝ := 7/32

set_option maxHeartbeats 850000 in
def smooth (A Y : ℕ) := {l ∈ Icc 1 (2*Y) | ∃ i : ℕ, l ∣ A^i}
set_option maxHeartbeats 850000 in
def mult (A Y Z : ℕ) (P : ℤ → ℕ → ℂ) : ℝ :=
  ∑ l ∈ smooth A Y, (l:ℝ)^theta * mass Y Z l P

set_option maxHeartbeats 850000 in
def Jone (A B C Y Z : ℝ) : ℝ :=
  A^theta * (C*(Y+Z)*(C+B*Z)+A*Y*Z)

set_option maxHeartbeats 850000 in
def Jtwo (B C Y Z : ℝ) : ℝ :=
  C * (C*B*Real.sqrt Z)^(2*theta) * (Y+Z)^(1-theta) * (C+B*Z)^(1-2*theta) + B^2*Y*Z

set_option maxHeartbeats 850000 in
def Estimate (a : ℤ) (B C Y Z : ℕ) (g : ℕ → ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ P : ℤ → ℕ → ℂ,
    ‖form a B C Y Z g P‖^2 ≤ L *
      (Jone (2*a.natAbs) B C Y Z * mult (2*a.natAbs) Y Z P +
       Jtwo B C Y Z * mass Y Z 1 P)

set_option maxHeartbeats 850000 in
def Input : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∀ (a : ℤ) (B C Y Z : ℕ), a ≠ 0 → 8 ≤ B → 8 ≤ C → 0 < Y → 0 < Z →
      (2:ℝ)*a.natAbs ≤ x^d → (B:ℝ) ≤ x^d → (C:ℝ) ≤ x^d →
      (Y:ℝ) ≤ x^d → (Z:ℝ) ≤ x^d →
      ∃ g, Cover B C g ∧ Estimate a B C Y Z g (x^ε)

set_option maxHeartbeats 850000 in
theorem theta_pos : 0 ≤ theta := by norm_num [theta]
set_option maxHeartbeats 850000 in
theorem theta_le : theta ≤ 1/4 := by norm_num [theta]

set_option maxHeartbeats 850000 in
theorem mult_nn (A Y Z : ℕ) (P : ℤ → ℕ → ℂ) : 0 ≤ mult A Y Z P :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 850000 in
theorem mass_nn (Y Z l : ℕ) (P : ℤ → ℕ → ℂ) : 0 ≤ mass Y Z l P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 850000 in
theorem mult_cap (ha : 0 < A) (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D)
    (hξ : Bdd ξ) :
    mult A Y Z (coeff (good F H S) (coeffW ξ)) ≤
      144 * (D:ℝ)^5 * F * ((H:ℝ)*S)^2 * (#A.divisors * psum) := by
  exact smooth_moment ha (smooth A Y) (fun _ e =>
    ⟨(mem_Icc.mp (mem_filter.mp e).1).1,(mem_filter.mp e).2⟩)
    theta_le hs hh d _ (fun _ v => good_ok v) _ (fun r _ => coeff_le hξ r)
    (freq Y) (productBox Z)

set_option maxHeartbeats 850000 in
theorem mass_cap (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D) (hξ : Bdd ξ) :
    mass Y Z 1 (coeff (good F H S) (coeffW ξ)) ≤ 144*(D:ℝ)^5 * F * ((H:ℝ)*S)^2 := by
  have m := multiple_bound (show 0 < (1:ℕ) by decide) hs hh d (good F H S)
    (fun _ v => good_ok v) (coeffW ξ) (fun r _ => coeff_le hξ r) (freq Y) (productBox Z)
  rw [Nat.cast_one,one_mul] at m
  exact m

end
end R124.Paper.Spectral
end

-- R124Port.SpectralScale
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {A B C Y Z x L θ u v w t : ℝ}

set_option maxHeartbeats 850000 in
theorem balance (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 < w) (hx : 0 ≤ x)
    (h : u^2 ≤ x * v * w^2) :
    u^(2*theta) * v^(1-theta) * w^(1-2*theta) ≤ x^theta * v * w := by
  rw [Real.rpow_sub hv,Real.rpow_sub hw,Real.rpow_one,Real.rpow_one]
  have e := Real.rpow_le_rpow (by positivity) h theta_pos
  rw [← Real.rpow_two,← Real.rpow_two w,← Real.rpow_mul hu,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hw.le,Real.mul_rpow hx hv.le] at e
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ v/v^theta))
    (by positivity : 0 ≤ w/w^(2*theta))).trans_eq ?_
  field_simp

set_option maxHeartbeats 850000 in
structure Fits (x L A B C Y Z : ℝ) : Prop where
  hx : 1 ≤ x
  hl : 1 ≤ L
  ap : 0 ≤ A
  bp : 0 < B
  yp : 0 ≤ Y
  zp : 0 < Z
  bc : B ≤ C
  cz : C ≤ B*Z
  bs : B^2 ≤ x
  yz : Y ≤ Z
  ax : A ≤ x*L
  xy : x*Y ≤ L*C*B*Z

set_option maxHeartbeats 850000 in
theorem Fits.j1 (p : Fits x L A B C Y Z) :
    Jone A B C Y Z ≤ 5 * x^theta * L^3 * C*B*Z^2 := by
  obtain ⟨hx,hl,ap,bp,yp,zp,bc,cz,bs,yz,ax,xy⟩ := p
  have cp := bp.trans_le bc
  have e : A^theta ≤ x^theta * L := by
    apply (Real.rpow_le_rpow ap ax theta_pos).trans
    rw [Real.mul_rpow (by linarith : 0 ≤ x) (by linarith : 0 ≤ L)]
    gcongr
    exact Real.rpow_le_self_of_one_le hl (by linarith [theta_le])
  have o : A*Y*Z ≤ L^2 * C*B*Z^2 := by
    calc
      _ ≤ x*L*Y*Z := by gcongr
      _ = (x*Y)*L*Z := by ring
      _ ≤ (L*C*B*Z)*L*Z := by gcongr
      _ = _ := by ring
  have r : C*(Y+Z)*(C+B*Z) ≤ 4*L^2*C*B*Z^2 := by
    calc
      _ ≤ C*(Z+Z)*(B*Z+B*Z) := by gcongr
      _ = 4*1^2*C*B*Z^2 := by ring
      _ ≤ _ := by gcongr
  unfold Jone
  exact (mul_le_mul e (add_le_add r o) (by positivity) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem Fits.j2 (p : Fits x L A B C Y Z) :
    Jtwo B C Y Z ≤ 5 * x^theta * C*B*Z^2 := by
  obtain ⟨hx,hl,ap,bp,yp,zp,bc,cz,bs,yz,ax,xy⟩ := p
  have cp := bp.trans_le bc
  have e : (C*B*Real.sqrt Z)^2 ≤ x*(Y+Z)*(C+B*Z)^2 := by
    rw [mul_pow,Real.sq_sqrt zp.le]
    calc
      _ = B^2 * Z * C^2 := by ring
      _ ≤ x*(Y+Z)*(C+B*Z)^2 := by gcongr <;> linarith
  have t := balance (by positivity) (by positivity) (by positivity) (by positivity) e
  have u : B^2*Y*Z ≤ x^theta*C*B*Z^2 := by
    calc
      _ = 1*B*B*Y*Z := by ring
      _ ≤ x^theta*C*B*Z*Z := by gcongr;exact Real.one_le_rpow hx theta_pos
      _ = _ := by ring
  unfold Jtwo
  rw [mul_assoc C, mul_assoc C]
  refine (add_le_add (mul_le_mul_of_nonneg_left t cp.le) u).trans ?_
  calc
    _ ≤ C*(x^theta*(Z+Z)*(B*Z+B*Z))+x^theta*C*B*Z^2 := by gcongr
    _ = _ := by ring

end
end R124.Paper.Spectral
end

-- R124Port.SpectralOff
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l b c f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {T : Finset Det.Row} {g : ℕ → ℕ → ℝ} {w : Det.Row → ℂ} {r : Det.Row}
variable {P : ℤ → ℕ → ℂ}

variable {L : ℝ}

set_option maxHeartbeats 850000 in
def off (a : ℤ) (B C F H S : ℕ) (g : ℕ → ℕ → ℝ) (ξ : ℕ → ℤ → ℂ) :=
  form a B C (4*F*H*S) (S^2) g (coeff (good F H S) (coeffW ξ))

set_option maxHeartbeats 850000 in
theorem off_bound (ha : a ≠ 0) (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D) (hξ : Bdd ξ)
    (dc : (D:ℝ) ≤ L) (ac : (#(2*a.natAbs).divisors:ℝ)*psum ≤ L)
    (p : Fits x L (2*a.natAbs) B C (4*F*H*S) (S^2))
    (e : Estimate a B C (4*F*H*S) (S^2) g L) :
    ‖off a B C F H S g ξ‖^2 ≤
      1440 * x^theta * L^10 * C * B * (S:ℝ)^4 * F * ((H:ℝ)*S)^2 := by
  let A := 2*a.natAbs
  have hp : 0 < A := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr ha)
  have xl := p.hx
  have ll := p.hl
  have pn := psum_nonneg
  have m := mult_cap (Y:=4*F*H*S) (Z:=S^2) hp hs hh d hξ
  have n := mass_cap (Y:=4*F*H*S) (Z:=S^2) hs hh d hξ
  have i := p.j1
  have j := p.j2
  have z := e (coeff (good F H S) (coeffW ξ))
  push_cast at z m n
  refine z.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul i m (mult_nn _ _ _ _) (by positivity))
      (mul_le_mul j n (mass_nn _ _ _ _) (by positivity)))
    (by positivity : 0 ≤ L)).trans ?_
  have ap : 0 ≤ (#A.divisors:ℝ)*psum := by positivity
  change (#A.divisors:ℝ)*psum ≤ L at ac
  calc
    _ ≤ L * ((5*x^theta*L^3*C*B*((S:ℝ)^2)^2) *
        (144*L^5*F*((H:ℝ)*S)^2*L) +
        5*x^theta*C*B*((S:ℝ)^2)^2 * (144*L^5*F*((H:ℝ)*S)^2)) := by
      gcongr
    _ = 720 * x^theta * (L^10+L^6)*C*B*(S:ℝ)^4*F*((H:ℝ)*S)^2 := by ring
    _ ≤ 720 * x^theta * (L^10+L^10)*C*B*(S:ℝ)^4*F*((H:ℝ)*S)^2 := by gcongr; norm_num
    _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem combine (ha : a ≠ 0) (hs : 0 < S) (hh : H ≤ S) (d : DivCap F S D)
    (hg : Cover B C g) (hξ : Bdd ξ) (dc : (D:ℝ) ≤ L)
    (ac : (#(2*a.natAbs).divisors:ℝ)*psum ≤ L)
    (p : Fits x L (2*a.natAbs) B C (4*F*H*S) (S^2))
    (e : Estimate a B C (4*F*H*S) (S^2) g L) :
    W a B C F H S g ξ ≤ 256 * L * F * H * S * B * C +
      Real.sqrt (1440 * x^theta * L^10 * C * B * (S:ℝ)^4 * F * ((H:ℝ)*S)^2) :=
  (split_energy hh d hg hξ).trans
    (add_le_add (by gcongr) (Real.le_sqrt_of_sq_le (off_bound ha hs hh d hξ dc ac p e)))

end
end R124.Paper.Spectral
end

-- R124Port.SpectralBlock
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {x L V A U R K S F H : ℝ}

set_option maxHeartbeats 850000 in
structure Block (x L V A U R K S F H : ℝ) : Prop where
  hx : 1 ≤ x
  ll : 1440 ≤ L
  vl : 1 ≤ V
  a0 : 0 ≤ A
  ax : A ≤ x*L
  up : 1 ≤ U
  rp : 1 ≤ R
  kp : 1 ≤ K
  sp : 1 ≤ S
  fp : 1 ≤ F
  hp : 1 ≤ H
  fk : F*K ≤ 4*U
  hh : 16*H*x ≤ L*K*U*R^2*S^2
  d : (U*R)^2*S*L^14*V^2 ≤ x
  e : x^theta*U*K*R^2*S^5*L^14*V^2 ≤ x^2

namespace Block
variable (m : Block x L V A U R K S F H)
include m

set_option maxHeartbeats 850000 in
theorem power (i j : ℕ) (hi : i ≤ 14) (hj : j ≤ 2) :
    (U*R)^2*S*L^i*V^j ≤ x := by
  have p := m.ll
  have l : 1 ≤ L := by linarith
  have v := m.vl
  have s := m.sp
  exact le_trans (by gcongr) m.d

set_option maxHeartbeats 850000 in
theorem freq_bound :
    x * (4*F*H*S) ≤ L * (U*R*S) * (U*R) * S^2 := by
  obtain ⟨hx,ll,vl,a0,ax,up,rp,kp,sp,fp,hp,fk,hh,d,e⟩ := id m
  apply le_of_mul_le_mul_right _ (by positivity : 0 < K)
  calc
    _ = (F*K)*(16*H*x)*S/4 := by ring
    _ ≤ (4*U)*(L*K*U*R^2*S^2)*S/4 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem small :
    4*F*H*S ≤ S^2 := by
  have h := m.power 1 0 (by decide) (by decide)
  rw [pow_one,pow_zero,mul_one] at h
  have hx := m.hx
  apply le_of_mul_le_mul_left _ (by positivity : 0 < x)
  exact m.freq_bound.trans (le_trans (by apply le_of_eq;ring)
    (mul_le_mul_of_nonneg_right h (sq_nonneg S)))

set_option maxHeartbeats 850000 in
theorem hcap : H ≤ S := by
  have h := m.small
  have f := m.fp
  have u := m.hp
  have s := m.sp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < S)
  rw [← sq]
  exact le_trans (show H*S ≤ 4*F*H*S by
    conv_lhs => rw [← one_mul H]
    gcongr
    linarith) h

set_option maxHeartbeats 850000 in
theorem fit :
    Fits x L A (U*R) (U*R*S) (4*F*H*S) (S^2) := by
  have h := m.power 0 0 (by decide) (by decide)
  rw [pow_zero,pow_zero,mul_one,mul_one] at h
  obtain ⟨hx,ll,vl,a0,ax,up,rp,kp,sp,fp,hp,fk,hh,d,e⟩ := id m
  refine ⟨hx,by linarith,a0,by positivity,by positivity,by positivity,?_,?_,?_,
    m.small,ax,m.freq_bound⟩
  · exact le_mul_of_one_le_right (by positivity) sp
  · gcongr;exact le_self_pow₀ sp (by decide)
  · exact (le_mul_of_one_le_right (sq_nonneg _) sp).trans h

set_option maxHeartbeats 850000 in
theorem diag_bound :
    256 * L * F * H * S * (U*R) * (U*R*S) * V ≤ (U*R)^2 * S^3 := by
  have h := m.power 3 1 (by decide) (by decide)
  obtain ⟨hx,ll,vl,a0,ax,up,rp,kp,sp,fp,hp,fk,hh,d,e⟩ := id m
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x)
  calc
    _ = 64*L*(x*(4*F*H*S))*(U*R)*(U*R*S)*V := by ring
    _ ≤ L*L*(L*(U*R*S)*(U*R)*S^2)*(U*R)*(U*R*S)*V := by
      have b := m.freq_bound
      have u : 64 ≤ L := by linarith
      gcongr
    _ = (U*R)^2*S^3*((U*R)^2*S*L^3*V^1) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 850000 in
theorem off_bound :
    (1440*x^theta*L^10*(U*R*S)*(U*R)*S^4*F*(H*S)^2)*V^2 ≤
      ((U*R)^2*S^3)^2 := by
  obtain ⟨hx,ll,vl,a0,ax,up,rp,kp,sp,fp,hp,fk,hh,d,e⟩ := id m
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x^2*K)
  calc
    _ = (45/8)*x^theta*L^10*(U*R*S)*(U*R)*S^6*V^2*(F*K)*(16*H*x)^2 := by ring
    _ ≤ (L^2/4)*x^theta*L^10*(U*R*S)*(U*R)*S^6*V^2*(4*U)*(L*K*U*R^2*S^2)^2 := by
      have b : 45/8 ≤ L^2/4 := by nlinarith
      gcongr
    _ = ((U*R)^2*S^3)^2*((x^theta*U*K*R^2*S^5*L^14*V^2)*K) := by ring
    _ ≤ _ := by gcongr

end Block

end
end R124.Paper.Spectral
end

-- R124Port.SpectralEnergy
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l b c f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {T : Finset Det.Row} {g : ℕ → ℕ → ℝ} {w : Det.Row → ℂ} {r : Det.Row}
variable {P : ℤ → ℕ → ℂ}

variable {K U R : ℕ} {L V : ℝ}
set_option maxHeartbeats 850000 in
theorem energy (ha : a ≠ 0) (d : DivCap F S D) (hg : Cover (U*R) (U*R*S) g) (hξ : Bdd ξ)
    (dc : (D:ℝ) ≤ L) (ac : (#(2*a.natAbs).divisors:ℝ)*psum ≤ L)
    (m : Block x L V (2*a.natAbs) U R K S F H)
    (e : Estimate a (U*R) (U*R*S) (4*F*H*S) (S^2) g L) :
    W a (U*R) (U*R*S) F H S g ξ * V ≤ 2*((U:ℝ)*R)^2*S^3 := by
  have hh : H ≤ S := by exact_mod_cast m.hcap
  have hs : 0 < S := by exact_mod_cast (zero_lt_one.trans_le m.sp)
  have p : Fits x L (2*a.natAbs) (↑(U*R:ℕ)) (↑(U*R*S:ℕ)) (4*F*H*S) ((S:ℝ)^2) := by
    push_cast
    exact m.fit
  have w := combine ha hs hh d hg hξ dc ac p e
  have v := m.vl
  refine (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ V)).trans ?_
  push_cast
  rw [add_mul,show 2*((U:ℝ)*R)^2*S^3 = ((U:ℝ)*R)^2*S^3 + ((U:ℝ)*R)^2*S^3 by ring]
  refine add_le_add m.diag_bound ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by have := m.hx;have := m.ll;positivity)]
  exact m.off_bound

set_option maxHeartbeats 850000 in
theorem small_constants {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ A : ℕ, 0 < A → (A:ℝ) ≤ x^4 →
      (#A.divisors:ℝ)*psum ≤ x^ε := by
  filter_upwards [ceiling_small 4 1 (half_pos e),
    (tendsto_rpow_atTop (half_pos e)).eventually (eventually_ge_atTop psum),
    eventually_ge_atTop (1:ℝ)] with x h hp hx
  intro A ap ac
  have m := h A ac
  rw [pow_one] at m
  have i : #A.divisors ≤ ceiling A :=
    le_sup (f:=fun i : ℕ => #i.divisors) (mem_Icc.mpr ⟨ap,le_rfl⟩)
  have j : (#A.divisors:ℝ) ≤ x^(ε/2) := (Nat.cast_le.mpr i).trans m
  exact (mul_le_mul j hp psum_nonneg (by positivity)).trans_eq
    (by rw [← Real.rpow_add (by positivity : 0 < x),add_halves])

set_option maxHeartbeats 850000 in
theorem block_sizes (m : Block x L V (2*a.natAbs) U R K S F H) :
    ((U*R:ℕ):ℝ) ≤ x^4 ∧ ((U*R*S:ℕ):ℝ) ≤ x^4 ∧
    ((4*F*H*S:ℕ):ℝ) ≤ x^4 ∧ ((S^2:ℕ):ℝ) ≤ x^4 ∧ 4*(F:ℝ)*S^2 ≤ x^4 := by
  have h := m.power 0 0 (by decide) (by decide)
  rw [pow_zero,pow_zero,mul_one,mul_one] at h
  have up := m.up
  have rp := m.rp
  have sp := m.sp
  have fp := m.fp
  have kp := m.kp
  have hx := m.hx
  have br : 1 ≤ (U:ℝ)*R := one_le_mul_of_one_le_of_one_le up rp
  have bx : (U:ℝ)*R*S ≤ x :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ br (by decide : 2 ≠ 0))
      (Nat.cast_nonneg S)).trans h
  have s : (S:ℝ) ≤ x := (le_mul_of_one_le_left (by positivity) br).trans bx
  have f : 4 * (F:ℝ) ≤ S := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (S:ℝ))
    rw [← sq]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) m.hp)
      (by positivity : 0 ≤ (S:ℝ))).trans m.small
  have c : (S:ℝ)^2 ≤ x^4 :=
    (pow_le_pow_left₀ (by positivity) s 2).trans (pow_le_pow_right₀ hx (by decide))
  have d : x ≤ x^4 := le_self_pow₀ hx (by decide)
  push_cast
  refine ⟨(le_mul_of_one_le_right (by positivity) sp).trans (bx.trans d),bx.trans d,
    m.small.trans c,c,?_⟩
  calc
    _ ≤ (S:ℝ)*S^2 := by gcongr
    _ = (S:ℝ)^3 := by ring
    _ ≤ x^4 := (pow_le_pow_left₀ (by positivity) s 3).trans (pow_le_pow_right₀ hx (by decide))

set_option maxHeartbeats 850000 in
theorem rectangle_min (m : Block x L V (2*a.natAbs) U R K S F H) :
    8 ≤ U*R ∧ 8 ≤ U*R*S := by
  have t := m.freq_bound
  obtain ⟨hx,ll,vl,a0,ax,up,rp,kp,sp,fp,hp,fk,hh,d,e⟩ := m
  have v : 8 ≤ (U:ℝ)*R := by
    by_contra! b
    have h : x ≤ L*64*S^2 := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (S:ℝ))
      calc
        _ ≤ x*(4*F*H*S) := by
          have h' : 1 ≤ (4:ℝ)*F*H := one_le_mul_of_one_le_of_one_le (by linarith) hp
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h') (by positivity)
        _ ≤ L * (U*R*S) * (U*R) * (S:ℝ)^2 := t
        _ ≤ L * (8*S) * 8 * (S:ℝ)^2 := by gcongr
        _ = _ := by ring
    have e' : x^2 < x^theta*U*K*R^2*S^5*L^14*V^2 := by
      calc
        _ ≤ (L*64*S^2)^2 := by gcongr
        _ = 1*1*1*1^2*(S:ℝ)^4*(64^2*L^2)*1^2 := by ring
        _ < 1*1*1*1^2*(S:ℝ)^4*(L^2*L^2)*1^2 := by gcongr;linarith
        _ ≤ x^theta*U*K*R^2*(S:ℝ)^5*L^14*V^2 := by
          rw [← pow_add]
          have l : 1 ≤ L := by linarith
          gcongr <;> first | exact Real.one_le_rpow hx theta_pos | norm_num
    exact not_lt_of_ge e e'
  have p : 8 ≤ U*R := by exact_mod_cast v
  exact ⟨p,p.trans (Nat.le_mul_of_pos_right _ (by exact_mod_cast zero_lt_one.trans_le sp))⟩

set_option maxHeartbeats 850000 in
theorem uniform_energy (q : Input) (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ (a : ℤ) (U R K S F H : ℕ) (V : ℝ), a ≠ 0 →
    Block x (x^ε) V (2*a.natAbs) U R K S F H →
    ∃ g, Cover (U*R) (U*R*S) g ∧ ∀ ξ, Bdd ξ →
      W a (U*R) (U*R*S) F H S g ξ * V ≤ 2*((U:ℝ)*R)^2*S^3 := by
  filter_upwards [q 4 ε e,small_constants e,ceiling_small 4 1 e] with x u v w
  intro a U R K S F H V ha m
  have xp := m.hx
  have ap : 0 < 2*a.natAbs := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr ha)
  have ac : (2:ℝ)*a.natAbs ≤ x^4 := by
    refine m.ax.trans ?_
    calc
      _ ≤ x*x := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le xp e1) (by positivity)
      _ = x^2 := by ring
      _ ≤ x^4 := pow_le_pow_right₀ xp (by decide)
  obtain ⟨b,c,y,z,d⟩ := block_sizes m
  have sp : 0 < S := by exact_mod_cast zero_lt_one.trans_le m.sp
  have fp : 0 < F := by exact_mod_cast zero_lt_one.trans_le m.fp
  have hp : 0 < H := by exact_mod_cast zero_lt_one.trans_le m.hp
  obtain ⟨g,hg,hh⟩ := u a (U*R) (U*R*S) (4*F*H*S) (S^2) ha
    (rectangle_min m).1 (rectangle_min m).2 (by positivity) (by positivity) ac b c y z
  have cd := w (4*F*S^2) (by exact_mod_cast d)
  rw [pow_one] at cd
  exact ⟨g,hg,fun _ hz => energy ha (ceiling_cap F S) hg hz cd
    (v (2*a.natAbs) ap (by push_cast;exact ac)) m hh⟩

end
end R124.Paper.Spectral
end

-- R124Port.SpectralMotion
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section

variable {ι : Type} {T : Finset ι} {L D A B : ℝ} {G : ι → ℝ → ℂ}

set_option maxHeartbeats 850000 in
theorem moving_aux (p : 0 ≤ D) (base : ∀ t, ∑ i ∈ T, ‖G i t‖ ≤ L)
    (step : ∀ u v : ℝ, u ≤ v → ∑ i ∈ T, ‖G i u-G i v‖ ≤ D*(v-u))
    (s : Finset ℝ) (range : ∀ t ∈ s, A ≤ t ∧ t ≤ B) (ab : A ≤ B)
    (z : ι → ℝ) (hz : ∀ i ∈ T, z i ∈ s) :
    ∑ i ∈ T, ‖G i (z i)‖ ≤ L+D*(B-A) := by
  induction s using Finset.induction_on_max generalizing z B with
  | empty =>
    have t : T = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => notMem_empty _ (hz i hi)
    have h := base 0
    rw [t,sum_empty] at h ⊢
    exact h.trans (le_add_of_nonneg_right (mul_nonneg p (sub_nonneg.mpr ab)))
  | insert r s top ih =>
    obtain ⟨ar,rb⟩ := range r (mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      have t (i : ι) (hi : i ∈ T) : z i = r := by simpa using hz i hi
      rw [sum_congr rfl (fun i hi => congrArg (fun u => ‖G i u‖) (t i hi))]
      exact (base _).trans (le_add_of_nonneg_right (mul_nonneg p (sub_nonneg.mpr ab)))
    let u := s.max' h
    have hu : u ∈ s := max'_mem _ _
    have ur := (top u hu).le
    let y (i : ι) := if z i = r then u else z i
    have ym (i : ι) (hi : i ∈ T) : y i ∈ s := by
      unfold y
      split
      · exact hu
      · rename_i e
        exact (mem_insert.mp (hz i hi)).resolve_left e
    have rs (t : ℝ) (ht : t ∈ s) : A ≤ t ∧ t ≤ u :=
      ⟨(range t (mem_insert_of_mem ht)).1,le_max' _ _ ht⟩
    have v := ih rs (rs u hu).1 y ym
    calc
      _ ≤ ∑ i ∈ T, (‖G i (y i)‖ + ‖G i u - G i r‖) := by
        refine sum_le_sum fun i _ => ?_
        unfold y
        by_cases e : z i = r
        · rw [ite_eq_left e,e]; exact norm_le_norm_add_norm_sub _ _
        · rw [ite_eq_right e]; exact le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ (L+D*(u-A)) + D*(r-u) := by rw [sum_add_distrib];exact add_le_add v (step u r ur)
      _ ≤ _ := by nlinarith

set_option maxHeartbeats 850000 in
theorem moving (p : 0 ≤ D) (base : ∀ t, ∑ i ∈ T, ‖G i t‖ ≤ L)
    (step : ∀ u v : ℝ, u ≤ v → ∑ i ∈ T, ‖G i u-G i v‖ ≤ D*(v-u))
    (ab : A ≤ B) (z : ι → ℝ) (hz : ∀ i ∈ T, A ≤ z i ∧ z i ≤ B) :
    ∑ i ∈ T, ‖G i (z i)‖ ≤ L+D*(B-A) := by
  apply moving_aux p base step (T.image z) _ ab z (fun _ hi => mem_image_of_mem _ hi)
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact hz i hi

set_option maxHeartbeats 850000 in
theorem tone_lip (x y : ℝ) :
    ‖osc 1 x - osc 1 y‖ ≤ 8*|x-y| := by
  have h : osc 1 x - osc 1 y =
      osc 1 y * (Complex.exp (Complex.I * ↑(2 * Real.pi * (x-y))) - 1) := by
    rw [mul_sub,mul_one,osc,osc,← Complex.exp_add]
    push_cast
    ring_nf
  rw [h,norm_mul,osc_norm,one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

end
end R124.Paper.Spectral
end

-- R124Port.SpectralModulation
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l b c f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}

variable {s : ℕ} {u v : ℝ}
set_option maxHeartbeats 850000 in
def ratio (S H s : ℕ) (h : ℤ) : ℝ :=
  if (s,h) ∈ band S H then ((h:ℝ)/H)*(S/s) else 0

set_option maxHeartbeats 850000 in
def shifted (S H : ℕ) (ξ : ℕ → ℤ → ℂ) (u : ℝ) (s : ℕ) (h : ℤ) :=
  ξ s h * osc 1 (u * ratio S H s h)

set_option maxHeartbeats 850000 in
theorem ratio_cap (S H s : ℕ) (h : ℤ) : |ratio S H s h| ≤ 1 := by
  unfold ratio
  split
  · rename_i e
    obtain ⟨a,_,_,z,b⟩ := slot e
    have hp : 0 < H := (Int.natAbs_pos.mpr z).trans_le b
    have sp : 0 < s := (Nat.zero_le S).trans_lt a
    rw [abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (S:ℝ)/s)]
    have t : |(h:ℝ)| ≤ (H:ℝ) := by
      rw [← Int.cast_abs,← Int.natCast_natAbs];exact_mod_cast b
    simpa only [one_mul] using mul_le_mul ((div_le_one (by positivity)).mpr t)
      ((div_le_one (by positivity : 0 < (s:ℝ))).mpr (Nat.cast_le.mpr a.le))
      (by positivity) zero_le_one
  · simp

set_option maxHeartbeats 850000 in
theorem bdd_shift (hξ : Bdd ξ) (u : ℝ) : Bdd (shifted S H ξ u) := by
  intro s h
  rw [shifted,norm_mul,osc_norm,mul_one]
  exact hξ s h

set_option maxHeartbeats 850000 in
theorem diff (hξ : Bdd ξ) (p : u < v) :
    Bdd (fun s h => (shifted S H ξ u s h - shifted S H ξ v s h) / (↑(8*(v-u)) : ℂ)) := by
  intro s h
  have hp : 0 < 8*(v-u) := by linarith
  unfold shifted
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_one hp,← mul_sub,norm_mul]
  refine (mul_le_mul (hξ s h) (tone_lip _ _) (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul,← sub_mul,abs_mul,abs_of_neg (sub_neg.mpr p),neg_sub]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by linarith) (ratio_cap _ _ _ _)) (by norm_num)

variable {ι : Type} {T : Finset ι} {L D : ℝ}

set_option maxHeartbeats 850000 in
theorem modulation (hξ : Bdd ξ) (p : 0 ≤ L) (hp : 0 ≤ D)
    (b c f : ι → ℕ)
    (base : ∀ η, Bdd η → ∑ i ∈ T, ‖linear a S H (b i) (c i) (f i) η‖ ≤ L)
    (z : ι → ℝ) (hz : ∀ i ∈ T, |z i| ≤ D) :
    ∑ i ∈ T, ‖linear a S H (b i) (c i) (f i) (shifted S H ξ (z i))‖ ≤
      (1+16*D)*L := by
  let G (i : ι) (v : ℝ) := linear a S H (b i) (c i) (f i) (shifted S H ξ v)
  have m (t : ℝ) : ∑ i ∈ T, ‖G i t‖ ≤ L := base _ (bdd_shift hξ t)
  have step (u v : ℝ) (hu : u ≤ v) : ∑ i ∈ T, ‖G i u - G i v‖ ≤ 8*L*(v-u) := by
    rcases hu.eq_or_lt with rfl|lt
    · simp
    have e := base _ (diff (S:=S) (H:=H) hξ lt)
    let t := 8*(v-u)
    have pt : 0 < t := by unfold t;linarith
    suffices r : ∑ i ∈ T, ‖G i u - G i v‖ / t ≤ L by
      rw [← Finset.sum_div,div_le_iff₀ pt] at r
      exact r.trans_eq (by unfold t;ring)
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) e
    unfold G linear
    simp only [div_mul_eq_mul_div,← Finset.sum_div,sub_mul,sum_sub_distrib]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg pt.le]
  exact (moving (by positivity) m step (by linarith : -D ≤ D) z
    (fun i hi => abs_le.mp (hz i hi))).trans_eq (by ring)

end
end R124.Paper.Spectral
end

-- R124Port.SpectralReciprocity
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l b c f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}

variable {k u v r s t : ℕ} {d j' w σ : ℤ}

set_option maxHeartbeats 850000 in
theorem phase_kl (cp : 0 < c) (z : (b*s).Coprime c)
    (eq : d*((b*s:ℕ):ℤ) ≡ a*(f:ℤ) [ZMOD (c:ℤ)]) (h : ℤ) :
    osc h (d/(c:ℝ)) = kl a b c (f*h) s := by
  let _ : NeZero c := ⟨cp.ne'⟩
  have e := (ZMod.intCast_eq_intCast_iff _ _ _).mpr eq
  push_cast at e
  have ed : (↑(h*d):ZMod c) =
      (a:ZMod c) * ((↑f*h:ℤ):ZMod c) * (↑(b*s):ZMod c)⁻¹ := by
    apply ((ZMod.isUnit_iff_coprime _ _).mpr z).mul_left_inj.mp
    rw [mul_assoc ((a:ZMod c) * _),ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr z),
      mul_one]
    push_cast
    linear_combination (h:ZMod c) * e
  rw [kl,dite_eq_left ⟨cp,z⟩,← ed,ZMod.stdAddChar_coe,osc]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 850000 in
theorem reciprocity (kp : 0 < k) (p : 0 < u) (rp : 0 < r) (tp : 0 < t)
    (hp : 0 < H) (sp : 0 < S) (sl : (s,h) ∈ band S H)
    (cop : (v*r*s).Coprime (u*t)) (delta : (u:ℤ)-v=k*σ*f)
    (x : (u:ℤ)*w-a=(k:ℤ)*(r*s:ℕ)*d)
    (y : (v:ℤ)*w-a=(k:ℤ)*t*j') (m : ℝ) :
    osc h (((w:ℝ)-m)/((k:ℝ)*(r*s)*t)) =
      osc 1 ((((a:ℝ)/u-m)*H/((k:ℝ)*r*t*S)) * ratio S H s h) *
        kl (a*σ) (v*r) (u*t) (f*h) s := by
  have q : d*((v*r*s:ℕ):ℤ) ≡ a*σ*(f:ℤ) [ZMOD ((u*t:ℕ):ℤ)] := by
    symm
    apply Int.modEq_iff_dvd.mpr
    refine ⟨j',?_⟩
    push_cast at x ⊢
    apply mul_left_cancel₀ (by positivity : (k:ℤ) ≠ 0)
    linear_combination -(v:ℤ)*x+(u:ℤ)*y+a*delta
  rw [← phase_kl (by positivity) cop q h,ratio,ite_eq_left sl]
  have e : (u:ℝ)*w-a=k*(r*s:ℝ)*d := by exact_mod_cast x
  have sq := (slot sl).1
  have ps : 0 < s := sp.trans sq
  have id :
      ((w:ℝ)-m)/((k:ℝ)*(r*s)*t) =
      ((a:ℝ)/u-m)/((k:ℝ)*r*s*t) + (d:ℝ)/(u*t) := by
    field_simp
    linear_combination e
  rw [id,osc,osc,osc,← Complex.exp_add]
  push_cast
  congr 1
  have sC : (S:ℂ) ≠ 0 := by exact_mod_cast sp.ne'
  have hC : (H:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

end
end R124.Paper.Spectral
end

-- R124Port.SpectralRows
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {U K R M : ℕ} {L G V : ℝ} {σ : ℤ}

set_option maxHeartbeats 850000 in
structure Outer where
  u : ℕ
  v : ℕ
  r : ℕ
  t : ℕ
  s : ℕ
  k : ℕ
  f : ℕ
  deriving DecidableEq

set_option maxHeartbeats 850000 in
theorem Outer.ext {r t : Outer} (eu : r.u = t.u) (ev : r.v = t.v) (er : r.r = t.r) (et : r.t = t.t) (es : r.s = t.s) (ek : r.k = t.k) (ef : r.f = t.f) : r = t := by
  cases r
  cases t
  simp_all

namespace Outer
set_option maxHeartbeats 850000 in
def b (o : Outer) := o.v*o.r
set_option maxHeartbeats 850000 in
def c (o : Outer) := o.u*o.t*o.s
set_option maxHeartbeats 850000 in
def gap (o : Outer) := ((o.u:ℤ)-o.v).natAbs
set_option maxHeartbeats 850000 in
def key (o : Outer) := (o.u,o.v,o.r,o.t,o.s)
set_option maxHeartbeats 850000 in
def tag (o : Outer) := ((o.b,o.c),o.f)

set_option maxHeartbeats 850000 in
structure Ok (U R S K F : ℕ) (σ : ℤ) (o : Outer) : Prop where
  u1 : U ≤ o.u
  u2 : o.u ≤ 2*U
  v1 : U ≤ o.v
  v2 : o.v ≤ 2*U
  r1 : R ≤ o.r
  r2 : o.r ≤ 2*R
  t1 : R ≤ o.t
  t2 : o.t ≤ 2*R
  s1 : S < o.s
  s2 : o.s ≤ 2*S
  k1 : K ≤ o.k
  f1 : 1 ≤ o.f
  f2 : o.f ≤ F
  sig : σ.natAbs = 1
  delta : (o.u:ℤ)-o.v = o.k*σ*o.f
  odd : Odd o.b

variable {o i : Outer} {T : Finset Outer}
set_option maxHeartbeats 850000 in
theorem Ok.gap_eq (q : o.Ok U R S K F σ) : o.gap = o.k*o.f := by
  rw [gap,q.delta,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    q.sig,mul_one]

set_option maxHeartbeats 850000 in
theorem Ok.gap_pos (q : o.Ok U R S K F σ) (kp : 0 < K) : 0 < o.gap := by
  rw [q.gap_eq]
  exact Nat.mul_pos (kp.trans_le q.k1) q.f1

set_option maxHeartbeats 850000 in
theorem Ok.gap_le (q : o.Ok U R S K F σ) : o.gap ≤ 2*U := by
  have u := q.u2
  have v := q.v2
  unfold gap
  omega

set_option maxHeartbeats 850000 in
theorem Ok.bounds (q : o.Ok U R S K F σ) :
    U*R ≤ o.b ∧ o.b ≤ 4*(U*R) ∧ U*R*S ≤ o.c ∧ o.c ≤ 8*(U*R*S) :=
  ⟨Nat.mul_le_mul q.v1 q.r1,
    (Nat.mul_le_mul q.v2 q.r2).trans_eq (by ring),
    Nat.mul_le_mul (Nat.mul_le_mul q.u1 q.t1) q.s1.le,
    (Nat.mul_le_mul (Nat.mul_le_mul q.u2 q.t2) q.s2).trans_eq (by ring)⟩

set_option maxHeartbeats 850000 in
theorem Ok.tag_in (q : o.Ok U R S K F σ) (up : 0 < U) (rp : 0 < R) (sp : 0 < S) :
    o.tag ∈ rect (U*R) (U*R*S) ×ˢ Icc 1 F := by
  obtain ⟨b1,b2,c1,c2⟩ := q.bounds
  exact mem_product.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(by positivity : 0 < U*R).trans_le b1,b2.trans (by omega)⟩,q.odd⟩,
      mem_Icc.mpr ⟨(by positivity : 0 < U*R*S).trans_le c1,c2.trans (by omega)⟩⟩,mem_Icc.mpr ⟨q.f1,q.f2⟩⟩

set_option maxHeartbeats 850000 in
theorem same_uk (q : o.Ok U R S K F σ) (p : i.Ok U R S K F σ)
    (kp : 0 < K) (e : o.key = i.key) (k : o.k = i.k) : o = i := by
  simp only [key,Prod.mk.injEq] at e
  obtain ⟨a,b,c,d,f⟩ := e
  refine Outer.ext a b c d f k (Nat.eq_of_mul_eq_mul_left (kp.trans_le q.k1) ?_)
  rw [← q.gap_eq,k,← p.gap_eq,gap,gap,a,b]

set_option maxHeartbeats 850000 in
theorem same_bcs (q : o.Ok U R S K F σ) (p : i.Ok U R S K F σ)
    (rp : 0 < R) (eq : o.tag = i.tag)
    (same : (o.r,o.t,o.s) = (i.r,i.t,i.s)) : o = i := by
  simp only [tag,Prod.mk.injEq,b,c] at eq
  simp only [Prod.mk.injEq] at same
  obtain ⟨r,t,s⟩ := same
  obtain ⟨⟨b,c⟩,f⟩ := eq
  rw [r] at b
  rw [t,s] at c
  have ip : 0 < i.s := (Nat.zero_le _).trans_lt p.s1
  have v := Nat.eq_of_mul_eq_mul_right (rp.trans_le p.r1) b
  have u := Nat.eq_of_mul_eq_mul_right (rp.trans_le p.t1)
    (Nat.eq_of_mul_eq_mul_right ip c)
  refine Outer.ext u v r t s (Nat.eq_of_mul_eq_mul_right q.f1 ?_) f
  rw [← q.gap_eq,f,← p.gap_eq,gap,gap,u,v]

end Outer

end
end R124.Paper.Spectral
end

-- R124Port.SpectralCount
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {U K R M : ℕ} {L G V : ℝ} {σ : ℤ}

variable {T : Finset Outer} {g : ℕ → ℕ → ℝ}
set_option maxHeartbeats 850000 in
def Valid (T : Finset Outer) (U R S K F : ℕ) (σ : ℤ) :=
  ∀ o ∈ T, o.Ok U R S K F σ

set_option maxHeartbeats 850000 in
def Factors (U R S D : ℕ) :=
  ∀ n : ℕ, 0 < n → n ≤ 8*(U*R*S) → #n.divisors ≤ D

set_option maxHeartbeats 850000 in
theorem count_rows (up : 0 < U) (rp : 0 < R) (sp : 0 < S) (kp : 0 < K)
    (h : Valid T U R S K F σ) (dc : Factors U R S D) :
    Finset.card T ≤ 32*D*(U*R)^2*S := by
  let keybox := Icc 1 (2*U) ×ˢ Icc 1 (2*U) ×ˢ Icc 1 (2*R) ×ˢ Icc 1 (2*R) ×ˢ Icc 1 (2*S)
  have has (o : Outer) (ho : o ∈ T) : o.key ∈ keybox := by
    have q := h o ho
    simp only [keybox,Outer.key,mem_product,mem_Icc]
    exact ⟨⟨up.trans_le q.u1,q.u2⟩,⟨up.trans_le q.v1,q.v2⟩,⟨rp.trans_le q.r1,q.r2⟩,
      ⟨rp.trans_le q.t1,q.t2⟩,⟨sp.trans_le q.s1.le,q.s2⟩⟩
  have c : #T ≤ D * #(keybox) := by
    refine card_le_mul_card_image_of_maps_to has D fun y _ => ?_
    let z := ((y.1:ℤ)-y.2.1).natAbs
    have eq (o : Outer) (e : o.key = y) : z = o.gap := by
      subst y
      rfl
    rcases (T.filter (fun o => o.key = y)).eq_empty_or_nonempty with r|⟨i,hi⟩
    · simp [r]
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have p : 0 < z := (eq _ b).symm ▸ (h i a).gap_pos kp
    have s : z ≤ 8*(U*R*S) := by
      rw [eq _ b]
      have m := Nat.le_mul_of_pos_right (U*R) sp
      have n := Nat.le_mul_of_pos_right U rp
      exact (h i a).gap_le.trans (by omega)
    refine le_trans ?_ (dc z p s)
    refine card_le_card_of_injOn Outer.k ?_ ?_
    · intro o t
      obtain ⟨u,v⟩ := mem_filter.mp t
      refine Nat.mem_divisors.mpr ⟨?_,p.ne'⟩
      rw [eq _ v,(h _ u).gap_eq]
      exact dvd_mul_right _ _
    · intro o ho i hi e
      obtain ⟨u,v⟩ := mem_filter.mp ho
      obtain ⟨j,l⟩ := mem_filter.mp hi
      exact Outer.same_uk (h _ u) (h _ j) kp (v.trans l.symm) e
  refine c.trans_eq ?_
  simp only [keybox,card_product,Nat.card_Icc,Nat.add_sub_cancel]
  ring

set_option maxHeartbeats 850000 in
theorem tag_count (up : 0 < U) (rp : 0 < R) (sp : 0 < S)
    (h : Valid T U R S K F σ) (dc : Factors U R S D)
    (z : (ℕ × ℕ) × ℕ) :
    #{o ∈ T | o.tag = z} ≤ D^3 := by
  let Y := T.filter (fun o => o.tag = z)
  rcases Y.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [show T.filter (fun o => o.tag = z) = ∅ from e]
  obtain ⟨a,b⟩ := mem_filter.mp hi
  subst z
  have q := h i a
  obtain ⟨b1,b2,c1,c2⟩ := q.bounds
  have pb := (Nat.mul_pos up rp).trans_le b1
  have pc := (Nat.mul_pos (Nat.mul_pos up rp) sp).trans_le c1
  have d1 := dc _ pb (b2.trans (by have := Nat.le_mul_of_pos_right (U*R) sp;omega))
  have d2 := dc _ pc c2
  let Z := i.b.divisors ×ˢ i.c.divisors ×ˢ i.c.divisors
  have cap : #Z ≤ D^3 := by
    unfold Z
    rw [card_product,card_product,show D^3=D*(D*D) by ring]
    exact Nat.mul_le_mul d1 (Nat.mul_le_mul d2 d2)
  refine le_trans ?_ cap
  refine card_le_card_of_injOn (fun o => (o.r,o.t,o.s)) ?_ ?_
  · intro o ho
    have eq : o.tag = i.tag := (mem_filter.mp ho).2
    simp only [Outer.tag,Prod.mk.injEq] at eq
    simp only [mem_coe,Z,mem_product,Nat.mem_divisors]
    refine ⟨⟨?_,pb.ne'⟩,⟨?_,pc.ne'⟩,⟨?_,pc.ne'⟩⟩
    · rw [← eq.1.1];exact dvd_mul_left _ _
    · rw [← eq.1.2];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · rw [← eq.1.2];exact dvd_mul_left _ _
  · intro o ho j hj e
    obtain ⟨u,v⟩ := mem_filter.mp ho
    obtain ⟨w,x⟩ := mem_filter.mp hj
    exact Outer.same_bcs (h _ u) (h _ w) rp (v.trans x.symm) e

end
end R124.Paper.Spectral
end

-- R124Port.SpectralCauchy
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {U K R M : ℕ} {L G V : ℝ} {σ : ℤ}

variable {T : Finset Outer} {g : ℕ → ℕ → ℝ}
variable {o : Outer}

set_option maxHeartbeats 850000 in
theorem W_nonneg (hg : Cover B C g) :
    0 ≤ W a B C F H S g ξ := by
  exact sum_nonneg fun u _ => mul_nonneg (hg.nn _ _) (sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 850000 in
theorem second_count (up : 0 < U) (rp : 0 < R) (sp : 0 < S)
    (h : Valid T U R S K F σ) (dc : Factors U R S D)
    (hg : Cover (U*R) (U*R*S) g) :
    ∑ i ∈ T, ‖linear a S H i.b i.c i.f ξ‖^2 ≤
      (D:ℝ)^3 * W a (U*R) (U*R*S) F H S g ξ := by
  let Q := rect (U*R) (U*R*S) ×ˢ Icc 1 F
  let p (z : (ℕ × ℕ) × ℕ) := g z.1.1 z.1.2 * ‖linear a S H z.1.1 z.1.2 z.2 ξ‖^2
  have e : W a (U*R) (U*R*S) F H S g ξ = ∑ z ∈ Q, p z := by
    simp only [W,Q,p,sum_product,mul_sum]
  have q (i : Outer) (hi : i ∈ T) : i.tag ∈ Q := (h _ hi).tag_in up rp sp
  have r (i : Outer) (hi : i ∈ T) : ‖linear a S H i.b i.c i.f ξ‖^2 = p i.tag := by
    obtain ⟨b1,b2,c1,c2⟩ := (h i hi).bounds
    simp only [p,Outer.tag,hg.full _ _ b1 b2 c1 c2,one_mul]
  rw [sum_congr rfl r,← sum_fiberwise_of_maps_to' q p,e,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tag_count up rp sp h dc z)
    (mul_nonneg (hg.nn _ _) (sq_nonneg _))

set_option maxHeartbeats 850000 in
def Total (a : ℤ) (S H : ℕ) (ξ : ℕ → ℤ → ℂ) (T : Finset Outer) :=
  ∑ i ∈ T, ‖linear a S H i.b i.c i.f ξ‖

set_option maxHeartbeats 850000 in
theorem cauchy (up : 0 < U) (rp : 0 < R) (sp : 0 < S) (kp : 0 < K) (vp : 0 < V)
    (h : Valid T U R S K F σ) (dc : Factors U R S D)
    (hg : Cover (U*R) (U*R*S) g)
    (e : W a (U*R) (U*R*S) F H S g ξ * V ≤ 2*((U:ℝ)*R)^2*S^3) :
    Total a S H ξ T ≤ 8*(D:ℝ)^2*((U:ℝ)*R)^2*S^2/Real.sqrt V := by
  have c := count_rows up rp sp kp h dc
  have q := second_count (ξ:=ξ) (H:=H) (a:=a) up rp sp h dc hg
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ))
    (fun i => ‖linear a S H i.b i.c i.f ξ‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at cs
  have t : (#T:ℝ) ≤ 32*D*((U:ℝ)*R)^2*S := by exact_mod_cast c
  have w := W_nonneg (a:=a) (F:=F) (H:=H) (S:=S) (ξ:=ξ) hg
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt vp.le]
  calc
    _ ≤ ((32*D*((U:ℝ)*R)^2*S)*((D:ℝ)^3 * W a (U*R) (U*R*S) F H S g ξ))*V :=
      mul_le_mul_of_nonneg_right (cs.trans
        (mul_le_mul t q (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))) vp.le
    _ = 32*D^4*((U:ℝ)*R)^2*S*(W a (U*R) (U*R*S) F H S g ξ*V) := by ring
    _ ≤ 32*D^4*((U:ℝ)*R)^2*S*(2*((U:ℝ)*R)^2*S^3) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem common (q : Input) (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ (a : ℤ) (U R K S F H : ℕ) (V : ℝ), a ≠ 0 →
    Block x (x^ε) V (2*a.natAbs) U R K S F H →
    ∀ (σ : ℤ) (T : Finset Outer), Valid T U R S K F σ →
    ∀ (ξ : ℕ → ℤ → ℂ), Bdd ξ →
      Total a S H ξ T ≤ 8*(x^ε)^2*((U:ℝ)*R)^2*S^2/Real.sqrt V := by
  filter_upwards [uniform_energy q e e1,ceiling_small 4 1 e,eventually_ge_atTop (8:ℝ)]
    with x u d hx
  intro a U R K S F H V ha m σ T valid ξ hξ
  have up : 0 < U := by exact_mod_cast zero_lt_one.trans_le m.up
  have rp : 0 < R := by exact_mod_cast zero_lt_one.trans_le m.rp
  have sp : 0 < S := by exact_mod_cast zero_lt_one.trans_le m.sp
  have kp : 0 < K := by exact_mod_cast zero_lt_one.trans_le m.kp
  have p := m.power 0 0 (by decide) (by decide)
  rw [pow_zero,pow_zero,mul_one,mul_one] at p
  have h : (↑(8*(U*R*S):ℕ):ℝ) ≤ x^4 := by
    have br : 1 ≤ (U:ℝ)*R := one_le_mul_of_one_le_of_one_le m.up m.rp
    have bx : (U:ℝ)*R*S ≤ x :=
      (mul_le_mul_of_nonneg_right (le_self_pow₀ br (by decide : 2 ≠ 0))
        (Nat.cast_nonneg S)).trans p
    push_cast
    exact (mul_le_mul hx bx (by positivity) (by positivity)).trans
      (by rw [← sq];exact pow_le_pow_right₀ m.hx (by decide))
  have dc := d _ h
  rw [pow_one] at dc
  have z : Factors U R S (ceiling (8*(U*R*S))) := fun n pn en =>
    le_sup (f:=fun i : ℕ => #i.divisors) (mem_Icc.mpr ⟨pn,en⟩)
  obtain ⟨g,hg,w⟩ := u a U R K S F H V ha m
  exact (cauchy up rp sp kp (zero_lt_one.trans_le m.vl) valid z hg (w ξ hξ)).trans (by gcongr)

end
end R124.Paper.Spectral
end

-- R124Port.SpectralWaves
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {U K R M : ℕ} {L G V : ℝ} {σ : ℤ}

variable {T : Finset Outer} {g : ℕ → ℕ → ℝ}
variable {o : Outer}

variable {w : Outer → ℕ → ℤ} {ρ : ℕ → ℂ}

set_option maxHeartbeats 850000 in
def length (o : Outer) (s : ℕ) := o.k * (o.r*s) * (o.t*o.s)
set_option maxHeartbeats 850000 in
def allow (o : Outer) (s : ℕ) := (o.b*s).Coprime o.c
set_option maxHeartbeats 850000 in
def CRT (a : ℤ) (o : Outer) (s : ℕ) (z : ℤ) :=
  ((o.k:ℤ) * (o.r*s:ℕ) ∣ (o.u:ℤ)*z-a) ∧
  ((o.k:ℤ) * (o.t*o.s:ℕ) ∣ (o.v:ℤ)*z-a)

set_option maxHeartbeats 850000 in
def raw (_a : ℤ) (o : Outer) (s : ℕ) (h w : ℤ) (m : ℝ) :=
  if (o.b*s).Coprime o.c then osc h (((w:ℝ)-m) / length o s) else 0

set_option maxHeartbeats 850000 in
def bend (H S : ℕ) (a : ℤ) (o : Outer) (m : ℝ) :=
  ((a:ℝ)/o.u-m)*H/((o.k:ℝ)*o.r*(o.t*o.s)*S)

set_option maxHeartbeats 850000 in
theorem exact_bend (up : 0 < U) (rp : 0 < R) (sp : 0 < S) (kp : 0 < K) (hp : 0 < H)
    (ho : o.Ok U R S K F σ) {s : ℕ} (q : (s,h) ∈ band S H) (m : ℝ)
    (z : ℤ) (hz : allow o s → CRT a o s z) :
    raw a o s h z m = osc 1 (bend H S a o m * ratio S H s h) *
      kl (a*σ) o.b o.c (o.f*h) s := by
  unfold raw
  have e : 0 < o.c := (Nat.mul_pos (Nat.mul_pos up rp) sp).trans_le ho.bounds.2.2.1
  split
  · rename_i ok
    obtain ⟨⟨d,p⟩,⟨j,r⟩⟩ := hz ok
    have t := reciprocity (kp.trans_le ho.k1) (up.trans_le ho.u1) (rp.trans_le ho.r1)
      (Nat.mul_pos (rp.trans_le ho.t1) (sp.trans_le ho.s1.le)) hp sp q
      (by rwa [Outer.c,mul_assoc o.u] at ok) ho.delta p r m
    simp only [Outer.c,Outer.b,bend,length,Nat.cast_mul,mul_assoc] at t ⊢
    exact t
  · rename_i n
    rw [kl,dite_eq_right (fun u => n u.2),mul_zero]

set_option maxHeartbeats 850000 in
def waveCoeff (S : ℕ) (ρ : ℕ → ℂ) (s : ℕ) (_ : ℤ) : ℂ :=
  if S < s then ρ s * (S:ℂ)/s else 0

set_option maxHeartbeats 850000 in
def front (S : ℕ) (o : Outer) : ℝ := 1/((o.k:ℝ)*o.r*(o.t*o.s)*S)

set_option maxHeartbeats 850000 in
def packet (a : ℤ) (S H : ℕ) (w : Outer → ℕ → ℤ) (ρ : ℕ → ℂ) (o : Outer) (m : ℝ) :=
  ∑ v ∈ band S H, ρ v.1 / length o v.1 * raw a o v.1 v.2 (w o v.1) m

set_option maxHeartbeats 850000 in
theorem packet_eq (up : 0 < U) (rp : 0 < R) (sp : 0 < S) (kp : 0 < K) (hp : 0 < H)
    (ho : o.Ok U R S K F σ) (m : ℝ)
    (hz : ∀ s, S < s → s ≤ 2*S → Odd s → allow o s → CRT a o s (w o s)) :
    packet a S H w ρ o m = (front S o:ℂ) *
      linear (a*σ) S H o.b o.c o.f (shifted S H (waveCoeff S ρ) (bend H S a o m)) := by
  rw [packet,linear,mul_sum]
  refine sum_congr rfl fun ⟨s,h⟩ hs => ?_
  obtain ⟨lo,hi,odd,_⟩ := slot hs
  simp only [exact_bend up rp sp kp hp ho hs m (w o s) (hz s lo hi odd),shifted,waveCoeff,
    ite_eq_left lo,front,length,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_natCast,Nat.cast_mul]
  have k := kp.trans_le ho.k1
  have r := rp.trans_le ho.r1
  have t := rp.trans_le ho.t1
  have s' := sp.trans_le ho.s1.le
  have s1 := sp.trans lo
  have nz : (S:ℂ) ≠ 0 := by exact_mod_cast sp.ne'
  field_simp

set_option maxHeartbeats 850000 in
theorem wave_bdd (hr : ∀ s, ‖ρ s‖ ≤ 1) : Bdd (waveCoeff S ρ) := by
  intro s h
  unfold waveCoeff
  split
  · rename_i e
    have p := (Nat.zero_le S).trans_lt e
    rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (hr s)).trans (Nat.cast_le.mpr e.le)
  · simp

set_option maxHeartbeats 850000 in
theorem front_cap (rp : 0 < R) (sp : 0 < S) (kp : 0 < K) (q : o.Ok U R S K F σ) :
    ‖(front S o:ℂ)‖ ≤ 1/((K:ℝ)*R^2*S^2) := by
  rw [Complex.norm_real,front,Real.norm_of_nonneg (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [show (K:ℝ)*R^2*S^2 = (K:ℝ)*R*(R*S)*S by ring]
  gcongr
  · exact q.k1
  · exact q.r1
  · exact q.t1
  · exact q.s1.le

end
end R124.Paper.Spectral
end

-- R124Port.SpectralSave
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {U K R M : ℕ} {L G V : ℝ} {σ : ℤ}

variable {T : Finset Outer} {g : ℕ → ℕ → ℝ}
variable {o : Outer}

variable {w : Outer → ℕ → ℤ} {ρ : ℕ → ℂ}

variable {m : ℝ}

set_option maxHeartbeats 850000 in
theorem bend_bound (p : Block x L V (2*a.natAbs) U R K S F H)
    (eq : x = (U:ℝ)*M) (q : o.Ok U R S K F σ) (t : |m| ≤ 4*(M:ℝ)) :
    |bend H S a o m| ≤ L^2 := by
  have u := p.up
  have r := p.rp
  have s := p.sp
  have k := p.kp
  have ll := p.ll
  have up : 0 < (o.u:ℝ) := (zero_lt_one.trans_le u).trans_le (Nat.cast_le.mpr q.u1)
  have kp : 0 < (o.k:ℝ) := (zero_lt_one.trans_le k).trans_le (Nat.cast_le.mpr q.k1)
  have rp : 0 < (o.r:ℝ) := (zero_lt_one.trans_le r).trans_le (Nat.cast_le.mpr q.r1)
  have tp : 0 < (o.t:ℝ) := (zero_lt_one.trans_le r).trans_le (Nat.cast_le.mpr q.t1)
  have sp : 0 < (o.s:ℝ) := (zero_lt_one.trans_le s).trans_le (Nat.cast_le.mpr q.s1.le)
  have h : |(a:ℝ)/o.u| ≤ L*M := by
    rw [abs_div,abs_of_pos up,div_le_iff₀ up,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    calc
      _ ≤ (2:ℝ)*a.natAbs := by linarith [Nat.cast_nonneg (α:=ℝ) a.natAbs]
      _ ≤ x*L := p.ax
      _ = L*M*U := by rw [eq];ring
      _ ≤ _ := by gcongr;exact q.u1
  have b : |(a:ℝ)/o.u-m| ≤ 16*L*M := by
    refine (abs_sub _ _).trans ((add_le_add h t).trans ?_)
    nlinarith [Nat.cast_nonneg (α:=ℝ) M]
  rw [bend,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H),
    abs_of_nonneg (by positivity : 0 ≤ (o.k:ℝ)*o.r*(o.t*o.s)*S),
    div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (U:ℝ))
  calc
    _ ≤ (U:ℝ)*(16*L*M*H) := by gcongr
    _ = L*(16*H*x) := by rw [eq]; ring
    _ ≤ L*(L*K*U*R^2*S^2) := mul_le_mul_of_nonneg_left p.hh (by positivity)
    _ = (U:ℝ)*(L^2*(K*R*(R*S)*S)) := by ring
    _ ≤ _ := by
      gcongr
      · exact q.k1
      · exact q.r1
      · exact q.t1
      · exact q.s1.le

set_option maxHeartbeats 850000 in
def Solves (T : Finset Outer) (S : ℕ) (a : ℤ) (w : Outer → ℕ → ℤ) :=
  ∀ o ∈ T, ∀ s, S < s → s ≤ 2*S → Odd s → allow o s → CRT a o s (w o s)

set_option maxHeartbeats 850000 in
def Uniform (a : ℤ) (T : Finset Outer) (U R S H : ℕ) (L V : ℝ) :=
  ∀ ξ, Bdd ξ → Total a S H ξ T ≤ 8*L^2*((U:ℝ)*R)^2*S^2/Real.sqrt V

set_option maxHeartbeats 850000 in
theorem save (p : Block x L V (2*a.natAbs) U R K S F H)
    (eq : x = (U:ℝ)*M) (valid : Valid T U R S K F σ)
    (t : |m| ≤ 4*(M:ℝ)) (hr : ∀ s, ‖ρ s‖ ≤ 1) (sol : Solves T S a w)
    (q : Uniform (a*σ) T U R S H L V) :
    ∑ i ∈ T, ‖packet a S H w ρ i m‖ ≤ L^5 * (U:ℝ)^2 / (K*Real.sqrt V) := by
  have u : 0 < U := by exact_mod_cast zero_lt_one.trans_le p.up
  have r : 0 < R := by exact_mod_cast zero_lt_one.trans_le p.rp
  have s : 0 < S := by exact_mod_cast zero_lt_one.trans_le p.sp
  have k : 0 < K := by exact_mod_cast zero_lt_one.trans_le p.kp
  have h : 0 < H := by exact_mod_cast zero_lt_one.trans_le p.hp
  have l := p.ll
  have v := p.vl
  have z := modulation (a:=a*σ) (S:=S) (H:=H) (T:=T) (wave_bdd (S:=S) hr)
    (by positivity : 0 ≤ 8*L^2*((U:ℝ)*R)^2*S^2/Real.sqrt V)
    (sq_nonneg L) Outer.b Outer.c Outer.f q (fun i => bend H S a i m)
    (fun i hi => bend_bound p eq (valid i hi) t)
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left z
    (by positivity : 0 ≤ 1/((K:ℝ)*R^2*S^2))) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [packet_eq u r s k h (valid i hi) m (sol i hi),norm_mul]
    exact mul_le_mul_of_nonneg_right (front_cap r s k (valid i hi)) (norm_nonneg _)
  · have y : (1+16*L^2)*8 ≤ L^3 := by
      have a : 1 ≤ L^2 := one_le_pow₀ (by linarith)
      rw [pow_succ]
      nlinarith
    calc
      _ = ((1+16*L^2)*8)*L^2*(U:ℝ)^2/(K*Real.sqrt V) := by field_simp
      _ ≤ L^3*L^2*(U:ℝ)^2/(K*Real.sqrt V) := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem all_packets (h : Input) (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ (a σ : ℤ) (U R K S F H M : ℕ) (V : ℝ), a ≠ 0 →
    σ.natAbs = 1 → Block x (x^ε) V (2*a.natAbs) U R K S F H → x = (U:ℝ)*M →
    ∀ (T : Finset Outer), Valid T U R S K F σ →
    ∀ (w : Outer → ℕ → ℤ), Solves T S a w →
    ∀ (ρ : ℕ → ℂ), (∀ s, ‖ρ s‖ ≤ 1) → ∀ (m : ℝ), |m| ≤ 4*(M:ℝ) →
      ∑ i ∈ T, ‖packet a S H w ρ i m‖ ≤ (x^ε)^5 * (U:ℝ)^2 / (K*Real.sqrt V) := by
  filter_upwards [common h e e1] with x q
  intro a σ U R K S F H M V ha z p eq T val w sol ρ hr m t
  have e : (a*σ).natAbs = a.natAbs := by rw [Int.natAbs_mul,z,mul_one]
  have nz : a*σ ≠ 0 := Int.natAbs_ne_zero.mp (by rw [e];exact Int.natAbs_ne_zero.mpr ha)
  exact save p eq val t hr sol
    (q (a*σ) U R K S F H V nz (by rw [e]; exact p) σ T val)

end
end R124.Paper.Spectral
end

-- R124Port.SpectralBlend
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {M d l N j m t H : ℕ} {v y h : ℤ} {x L ε : ℝ}

set_option maxHeartbeats 850000 in
def blend (M d : ℕ) : ℕ → ℕ → ℝ
  | 0,m => if m ∈ box (2*M) then 1 else 0
  | j+1,m => (∑ t ∈ box d, if t < m then blend M d j (m-t) else 0) / d

set_option maxHeartbeats 850000 in
def domain (M d j : ℕ) := box (2*M+j*d)

set_option maxHeartbeats 850000 in
theorem blend_range (dp : 0 < d) (M j m : ℕ) :
    0 ≤ blend M d j m ∧ blend M d j m ≤ 1 := by
  induction j generalizing m with
  | zero => rw [blend]; split <;> simp
  | succ j ih =>
    rw [blend]
    refine ⟨div_nonneg (sum_nonneg fun t _ => ite_nonneg (ih _).1 le_rfl) (by positivity), (div_le_one (by positivity)).mpr ?_⟩
    refine (sum_le_card_nsmul _ _ 1 (fun t _ => ?_)).trans ?_
    · split
      · exact (ih _).2
      · exact zero_le_one
    · rw [box,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 850000 in
theorem plateau (dp : 0 < d) (lo : j*d < m) (hi : m ≤ 2*M) : blend M d j m = 1 := by
  induction j generalizing m with
  | zero =>
    rw [blend,ite_eq_left (show m ∈ box (2*M) from mem_Icc.mpr ⟨by omega,hi⟩)]
  | succ j ih =>
    rw [blend]
    have h (t : ℕ) (ht : t ∈ box d) : (if t < m then blend M d j (m-t) else 0) = 1 := by
      have e := (mem_Icc.mp ht).2
      rw [Nat.succ_mul j d] at lo
      rw [ite_eq_left (by omega : t < m),ih (by omega) (by omega)]
    rw [sum_congr rfl h,sum_const,box,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,
      mul_one,div_self (by positivity)]

set_option maxHeartbeats 850000 in
theorem blend_zero (h : 2*M+j*d < m) : blend M d j m = 0 := by
  induction j generalizing m with
  | zero =>
    rw [blend,ite_eq_right (fun u => by have := (mem_Icc.mp u).2;omega)]
  | succ j ih =>
    rw [blend,sum_eq_zero,zero_div]
    intro t ht
    have e := (mem_Icc.mp ht).2
    rw [Nat.succ_mul j d] at h
    split
    · exact ih (by omega)
    · rfl

set_option maxHeartbeats 850000 in
def transform (M d j : ℕ) (x : ℝ) :=
  ∑ m ∈ domain M d j, (blend M d j m:ℂ) * osc m x

set_option maxHeartbeats 850000 in
theorem push_interval (q : t ∈ box d) (M j : ℕ) (f : ℕ → ℂ)
    (z : ∀ a, 2*M+j*d < a → f a = 0) :
    (∑ m ∈ domain M d (j+1), if t < m then f (m-t) else 0) =
      ∑ n ∈ domain M d j, f n := by
  rw [← sum_filter]
  let T := {m ∈ domain M d (j+1) | t < m ∧ m-t ≤ 2*M+j*d}
  have a : T ⊆ {m ∈ domain M d (j+1) | t < m} :=
    fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩
  rw [← sum_subset a (f:=fun m => f (m-t)) (fun m hm hn => z _ (by
    obtain ⟨p,q⟩ := mem_filter.mp hm
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨p,q,h⟩)))]
  symm
  refine sum_bij (fun n _ => n+t) ?_ ?_ ?_ (by intros; rw [Nat.add_sub_cancel])
  · intro n hn
    obtain ⟨u,v⟩ := mem_Icc.mp hn
    have e := (mem_Icc.mp q).2
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,?_⟩,by omega,by omega⟩
    rw [Nat.succ_mul j d]; omega
  · intro n _ m _ e;omega
  · intro n hn
    obtain ⟨_,p,r⟩ := mem_filter.mp hn
    exact ⟨n-t,mem_Icc.mpr ⟨by omega,r⟩,by omega⟩

set_option maxHeartbeats 850000 in
theorem blend_succ (M d j : ℕ) (x : ℝ) :
    transform M d (j+1) x = transform M d j x * (Major.dirichlet d x / d) := by
  rw [transform,Major.dirichlet_eq,← mul_div_assoc,mul_sum]
  simp only [blend,Complex.ofReal_sum,Complex.ofReal_div,div_mul_eq_mul_div,
    ← sum_div,sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  let f (n : ℕ) := (blend M d j n:ℂ) * osc n x * osc t x
  have z (n : ℕ) (e : 2*M+j*d < n) : f n = 0 := by simp [f,blend_zero e]
  rw [transform,sum_mul,← push_interval ht M j f z]
  refine sum_congr rfl fun n _ => ?_
  split
  · rename_i p
    unfold f
    rw [mul_assoc,←osc_add,← Nat.cast_add,Nat.sub_add_cancel p.le]
  · simp

set_option maxHeartbeats 850000 in
theorem transform_eq (M d j : ℕ) (x : ℝ) :
    transform M d j x = Major.dirichlet (2*M) x * (Major.dirichlet d x / d)^j := by
  induction j with
  | zero =>
    simp only [transform,domain,zero_mul,add_zero,Major.dirichlet_eq,pow_zero,mul_one]
    exact sum_congr rfl fun n hn => by rw [blend,ite_eq_left hn,Complex.ofReal_one,one_mul]
  | succ j ih =>
    rw [blend_succ,ih,pow_succ,mul_assoc]

set_option maxHeartbeats 850000 in
theorem total_blend (dp : 0 < d) (M j : ℕ) :
    ∑ m ∈ domain M d j, blend M d j m = (2:ℝ)*M := by
  have h := transform_eq M d j 0
  have e (m : ℕ) : Major.dirichlet m 0 = (m:ℂ) := by
    simp [Major.dirichlet_eq,osc,box]
  rw [e,e,div_self (by exact_mod_cast dp.ne'),one_pow,mul_one] at h
  apply Complex.ofReal_injective
  simpa [transform,osc] using h

end
end R124.Paper.Spectral
end

-- R124Port.SpectralFinite
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {M d l N j m t H : ℕ} {v y h : ℤ} {x L ε : ℝ}

set_option maxHeartbeats 850000 in
def balanced (l : ℕ) : Finset ℤ :=
  Icc (-(↑((l-1)/2:ℕ):ℤ)) (↑(l/2:ℕ):ℤ)

set_option maxHeartbeats 850000 in
theorem balanced_mem (lp : 0 < l) :
    h ∈ balanced l ↔ -(l:ℤ) < 2*h ∧ 2*h ≤ l := by
  rw [balanced,mem_Icc]
  omega

set_option maxHeartbeats 850000 in
theorem balanced_card (lp : 0 < l) : #(balanced l) = l := by
  rw [balanced,Int.card_Icc]
  omega

set_option maxHeartbeats 850000 in
theorem balanced_ortho (lp : 0 < l) (y : ℤ) :
    ∑ h ∈ balanced l, osc h ((y:ℝ)/l) =
      if (l:ℤ) ∣ y then (l:ℂ) else 0 := by
  let _ : NeZero l := ⟨lp.ne'⟩
  have u : (∑ z : ZMod l, ZMod.stdAddChar ((y:ZMod l)*z)) =
      if (l:ℤ) ∣ y then (l:ℂ) else 0 := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    split
    · rename_i e
      simp only [e,zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,ZMod.card,
        nsmul_eq_mul,mul_one]
    · rename_i e
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar l e)
  rw [← u]
  refine sum_bij (fun h _ => (h:ZMod l)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro h a j b e
    obtain ⟨l1,r1⟩ := (balanced_mem lp).mp a
    obtain ⟨l2,r2⟩ := (balanced_mem lp).mp b
    have d := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp e)
    by_contra q
    have r := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm q)))
      (Int.ofNat_dvd_left.mp d)
    omega
  · intro z _
    by_cases e : 2*z.val ≤ l
    · exact ⟨z.val,(balanced_mem lp).mpr ⟨by omega,by omega⟩,by simp⟩
    · have r := z.val_lt
      exact ⟨(z.val:ℤ)-l,(balanced_mem lp).mpr ⟨by omega,by omega⟩,by simp⟩
  · intro h _
    rw [← Int.cast_mul,ZMod.stdAddChar_coe,osc]
    push_cast
    congr 1
    ring

set_option maxHeartbeats 850000 in
def line (M d j l : ℕ) (v h : ℤ) :=
  ∑ m ∈ domain M d j, (blend M d j m:ℂ) * osc h (((v:ℝ)-m)/l)

set_option maxHeartbeats 850000 in
def amount (M d j l : ℕ) (v : ℤ) : ℂ :=
  ∑ m ∈ domain M d j, if (l:ℤ) ∣ v-m then (blend M d j m:ℂ) else 0

set_option maxHeartbeats 850000 in
theorem finite_formula (lp : 0 < l) (v : ℤ) (M d j : ℕ) :
    amount M d j l v = (∑ h ∈ balanced l, line M d j l v h) / l := by
  unfold amount line
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum,← Int.cast_natCast (R:=ℝ) m,← Int.cast_sub,balanced_ortho lp]
  split
  · rw [mul_div_cancel_right₀ _ (by exact_mod_cast lp.ne')]
  · simp

set_option maxHeartbeats 850000 in
theorem line_zero (dp : 0 < d) (l M j : ℕ) (v : ℤ) :
    line M d j l v 0 = 2*(M:ℂ) := by
  simp only [line,osc_zero,mul_one,← Complex.ofReal_sum,total_blend dp]
  push_cast
  rfl

set_option maxHeartbeats 850000 in
theorem line_transform (l M d j : ℕ) (v h : ℤ) :
    line M d j l v h = osc h ((v:ℝ)/l) * transform M d j (-(h:ℝ)/l) := by
  rw [line,transform,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [osc,osc,osc,← Complex.exp_add]
  push_cast
  congr 1
  ring

end
end R124.Paper.Spectral
end

-- R124Port.SpectralCut
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {M d l N j m t H : ℕ} {v y h : ℤ} {x L ε : ℝ}

set_option maxHeartbeats 850000 in
structure Cut (l H d : ℕ) (L : ℝ) : Prop where
  short : 2*H < l
  far : (l:ℝ)*L ≤ (H+1:ℝ)*d

set_option maxHeartbeats 850000 in
theorem on_balanced (lp : 0 < l) (e : h ∈ balanced l) :
    round (-(h:ℝ)/l) = 0 := by
  obtain ⟨p,q⟩ := (balanced_mem lp).mp e
  have a : -(l:ℝ) < 2*h := by exact_mod_cast p
  have b : 2*(h:ℝ) ≤ l := by exact_mod_cast q
  rw [round_eq_zero_iff]
  exact ⟨(le_div_iff₀ (by positivity : 0 < (l:ℝ))).mpr (by linarith),
    (div_lt_iff₀ (by positivity : 0 < (l:ℝ))).mpr (by linarith)⟩

set_option maxHeartbeats 850000 in
theorem dir_small (dp : 0 < d) (p : 0 < L) (q : Cut l H d L)
    (e : h ∈ balanced l) (t : H < h.natAbs) :
    ‖Major.dirichlet d (-(h:ℝ)/l) / (d:ℂ)‖ ≤ 1/L := by
  have lp := lt_of_le_of_lt (Nat.zero_le _) q.short
  let v := Major.dirichlet d (-(h:ℝ)/l)
  have b := Major.dirichlet_bound d (-(h:ℝ)/l)
  rw [on_balanced lp e,Int.cast_zero,sub_zero,abs_div,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (l:ℝ)),← Int.cast_abs,← Int.natCast_natAbs,
    Int.cast_natCast] at b
  have qh : (H:ℝ)+1 ≤ h.natAbs := by exact_mod_cast t
  have ll : L ≤ h.natAbs*(d:ℝ)/l := (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm];exact q.far.trans (by gcongr))
  rw [norm_div,Complex.norm_natCast,div_le_div_iff₀ (by positivity) p,one_mul]
  calc
    _ ≤ ‖v‖*(h.natAbs*(d:ℝ)/l) := mul_le_mul_of_nonneg_left ll (norm_nonneg _)
    _ = (4*(h.natAbs/(l:ℝ))*‖v‖)*d/4 := by ring
    _ ≤ 2*d/4 := by gcongr
    _ ≤ _ := by linarith [Nat.cast_nonneg (α:=ℝ) d]

set_option maxHeartbeats 850000 in
theorem line_cap (dp : 0 < d) (p : 0 < L) (q : Cut l H d L)
    (e : h ∈ balanced l) (t : H < h.natAbs) (M j : ℕ) (v : ℤ) :
    ‖line M d j l v h‖ ≤ 2*M*(1/L)^j := by
  rw [line_transform,norm_mul,osc_norm,one_mul,transform_eq,norm_mul,norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (dir_small dp p q e t) j)
    (by positivity) (by positivity)
  rw [Major.dirichlet_eq]
  refine (norm_sum_le _ _).trans ?_
  simp [box]

set_option maxHeartbeats 850000 in
def bandzero (H : ℕ) := Icc (-(H:ℤ)) H

set_option maxHeartbeats 850000 in
theorem truncated (dp : 0 < d) (p : 0 < L) (q : Cut l H d L)
    (M j : ℕ) (v : ℤ) :
    ‖amount M d j l v -
      (2*(M:ℂ) + ∑ h ∈ freq H, line M d j l v h) / l‖ ≤ 2*M*(1/L)^j := by
  have lp := lt_of_le_of_lt (Nat.zero_le _) q.short
  have r : 0 ∈ bandzero H := mem_Icc.mpr ⟨by omega,by omega⟩
  have s : bandzero H ⊆ balanced l := by
    intro h hh
    obtain ⟨a,b⟩ := mem_Icc.mp hh
    rw [balanced_mem lp];have := q.short;omega
  rw [finite_formula lp,← line_zero dp l M j v,show freq H = (bandzero H).erase 0 from rfl, add_sum_erase _ _ r,← sub_div,← sum_sdiff_eq_sub s,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (2*M*(1/L)^j) (fun h hh => ?_)).trans ?_
  · obtain ⟨e,t⟩ := mem_sdiff.mp hh
    exact line_cap dp p q e (by by_contra! ht; exact t (mem_Icc.mpr ⟨by omega,by omega⟩)) M j v
  · rw [nsmul_eq_mul,mul_comm _ (l:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card sdiff_subset).trans_eq (balanced_card lp))) (by positivity)

set_option maxHeartbeats 850000 in
theorem short_amount (dp : 0 < d) (p : 0 < L) (q : Cut l 0 d L)
    (M j : ℕ) (v : ℤ) :
    ‖amount M d j l v - 2*(M:ℂ) / l‖ ≤ 2*M*(1/L)^j := by
  simpa [freq] using truncated dp p q M j v

end
end R124.Paper.Spectral
end

-- R124Port.SpectralCRT
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {M d l N j m t H : ℕ} {v y h : ℤ} {x L ε : ℝ}
variable {u w g k r s t : ℕ} {a z : ℤ}

set_option maxHeartbeats 850000 in
theorem integer_cop (p : u.Coprime k) : IsCoprime (u:ℤ) (k:ℤ) := by
  refine ⟨u.gcdA k,u.gcdB k,?_⟩
  have e := Nat.gcd_eq_gcd_ab u k
  rw [p.gcd_eq_one,Nat.cast_one] at e
  linear_combination -e

set_option maxHeartbeats 850000 in
theorem join_div (kp : 0 < k) (p : r.Coprime t) :
    ((k*r*t:ℕ):ℤ) ∣ z ↔ ((k*r:ℕ):ℤ) ∣ z ∧ ((k*t:ℕ):ℤ) ∣ z := by
  push_cast
  constructor
  · exact fun h => ⟨dvd_trans (dvd_mul_right _ _) h,
      dvd_trans (by rw [mul_right_comm];exact dvd_mul_right _ _) h⟩
  · rintro ⟨e,f⟩
    obtain ⟨y,rfl⟩ := dvd_trans (dvd_mul_right _ _) e
    rw [mul_assoc]
    exact mul_dvd_mul_left _ ((integer_cop p).mul_dvd
      ((mul_dvd_mul_iff_left (by positivity : (k:ℤ) ≠ 0)).mp e)
      ((mul_dvd_mul_iff_left (by positivity : (k:ℤ) ≠ 0)).mp f))

set_option maxHeartbeats 850000 in
theorem class_eq (p : u.Coprime k) (e : (k:ℤ) ∣ (u:ℤ)*z-a) (m : ℤ) :
    (k:ℤ) ∣ (u:ℤ)*m-a ↔ (k:ℤ) ∣ z-m := by
  constructor
  · intro f
    apply (integer_cop p.symm).dvd_of_dvd_mul_left
    rw [show (u:ℤ)*(z-m) = (u*z-a)-(u*m-a) by ring]
    exact dvd_sub e f
  · intro f
    rw [show (u:ℤ)*m-a = (u*z-a)-u*(z-m) by ring]
    exact dvd_sub e (dvd_mul_of_dvd_right f _)

set_option maxHeartbeats 850000 in
theorem lift_one (a : ℤ) (p : 0 < k) (q : u.Coprime k) :
    ∃ w : ℕ, (k:ℤ) ∣ (u:ℤ)*w-a := by
  let _ : NeZero k := ⟨p.ne'⟩
  let x : ZMod k := (u:ZMod k)⁻¹ * (a:ZMod k)
  refine ⟨x.val,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold x
  rw [← mul_assoc,ZMod.coe_mul_inv_eq_one _ q,one_mul,sub_self]

set_option maxHeartbeats 850000 in
theorem lift_crt (a : ℤ) (kp : 0 < k) (rp : 0 < r) (tp : 0 < t)
    (p : u.Coprime (k*r)) (q : w.Coprime (k*t)) (co : r.Coprime t)
    (dd : (k:ℤ) ∣ (u:ℤ)-w) :
    ∃ z : ℤ, (((k*r:ℕ):ℤ) ∣ (u:ℤ)*z-a) ∧ (((k*t:ℕ):ℤ) ∣ (w:ℤ)*z-a) := by
  obtain ⟨i,e⟩ := lift_one a (Nat.mul_pos kp rp) p
  obtain ⟨j,f⟩ := lift_one a (Nat.mul_pos kp tp) q
  have eq : i ≡ j [MOD Nat.gcd (k*r) (k*t)] := by
    rw [Nat.gcd_mul_left,co.gcd_eq_one,mul_one,← Int.natCast_modEq_iff]
    symm
    rw [Int.modEq_iff_dvd]
    apply (class_eq (Nat.coprime_mul_iff_right.mp p).1
      (dvd_trans (by push_cast;exact dvd_mul_right _ _) e) j).mp
    rw [show (u:ℤ)*j-a=((w:ℤ)*j-a)+(u-w)*j by ring]
    exact dvd_add (dvd_trans (by push_cast;exact dvd_mul_right _ _) f)
      (dvd_mul_of_dvd_left dd _)
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder' eq
  exact ⟨z,(class_eq p e z).mpr (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hz)),
    (class_eq q f z).mpr (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hz'))⟩

set_option maxHeartbeats 850000 in
def hit (u k : ℕ) (a : ℤ) (m : ℕ) : ℂ :=
  if (k:ℤ) ∣ (u:ℤ)*m-a then 1 else 0

set_option maxHeartbeats 850000 in
def center (u k r : ℕ) (a : ℤ) (m : ℕ) : ℂ :=
  hit u (k*r) a m - hit u k a m / r

set_option maxHeartbeats 850000 in
def delta (k : ℕ) (z : ℤ) (m : ℕ) : ℂ :=
  if (k:ℤ) ∣ z-m then 1 else 0

set_option maxHeartbeats 850000 in
theorem center_eq (p : u.Coprime (k*r)) (e : ((k*r:ℕ):ℤ) ∣ (u:ℤ)*z-a) (m : ℕ) :
    center u k r a m = delta (k*r) z m - delta k z m / r := by
  have d : (k:ℤ) ∣ (u:ℤ)*z-a := dvd_trans (by push_cast;exact dvd_mul_right _ _) e
  simp only [center,hit,delta,class_eq p e, class_eq (Nat.coprime_mul_iff_right.mp p).1 d]

set_option maxHeartbeats 850000 in
theorem delta_pair (kp : 0 < k) (co : r.Coprime t) (m : ℕ) (z : ℤ) :
    delta (k*r) z m * delta (k*t) z m = delta (k*r*t) z m := by
  simp only [delta,join_div kp co,ite_mul,one_mul,zero_mul,ite_and]

set_option maxHeartbeats 850000 in
theorem delta_base (k r m : ℕ) (z : ℤ) :
    delta (k*r) z m * delta k z m = delta (k*r) z m := by
  unfold delta
  split
  · rename_i e
    rw [ite_eq_left (dvd_trans (by push_cast;exact dvd_mul_right _ _) e),mul_one]
  · rw [zero_mul]

end
end R124.Paper.Spectral
end

-- R124Port.SpectralPair
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {M d l N j m t H : ℕ} {v y h : ℤ} {x L ε : ℝ}
variable {u w g k r s t : ℕ} {a z : ℤ}

set_option maxHeartbeats 850000 in
def pair (M d j u w k r t : ℕ) (a : ℤ) :=
  ∑ m ∈ domain M d j,
    (blend M d j m:ℂ)*(center u k r a m * conj (center w k t a m))

set_option maxHeartbeats 850000 in
@[simp] theorem hit_conj (u k : ℕ) (a : ℤ) (m : ℕ) : conj (hit u k a m) = hit u k a m := by
  unfold hit
  split <;> simp

set_option maxHeartbeats 850000 in
@[simp] theorem center_conj (u k r : ℕ) (a : ℤ) (m : ℕ) :
    conj (center u k r a m) = center u k r a m := by simp [center]

set_option maxHeartbeats 850000 in
theorem delta_sum (M d j k : ℕ) (z : ℤ) :
    ∑ m ∈ domain M d j, (blend M d j m:ℂ) * delta k z m = amount M d j k z := by
  simp only [delta,amount,mul_ite,mul_one,mul_zero]

set_option maxHeartbeats 850000 in
theorem center_expand (kp : 0 < k) (co : r.Coprime t)
    (p : u.Coprime (k*r)) (q : w.Coprime (k*t))
    (e : ((k*r:ℕ):ℤ) ∣ (u:ℤ)*z-a) (f : ((k*t:ℕ):ℤ) ∣ (w:ℤ)*z-a) (m : ℕ) :
    center u k r a m * conj (center w k t a m) =
    delta (k*r*t) z m - delta (k*r) z m / t - delta (k*t) z m / r +
      delta k z m /(r*t:ℂ) := by
  have g : delta k z m * delta k z m = delta k z m := by
    unfold delta
    split <;> simp
  rw [center_conj,center_eq p e,center_eq q f,← delta_pair kp co m z]
  rw [sub_mul,mul_sub,mul_sub,div_mul_eq_mul_div,
    div_mul_eq_mul_div,← mul_div_assoc,← mul_div_assoc,delta_base]
  rw [mul_comm (delta k z m) (delta (k*t) z m),delta_base,g]
  ring

set_option maxHeartbeats 850000 in
theorem expand (kp : 0 < k) (co : r.Coprime t)
    (p : u.Coprime (k*r)) (q : w.Coprime (k*t))
    (e : ((k*r:ℕ):ℤ) ∣ (u:ℤ)*z-a) (f : ((k*t:ℕ):ℤ) ∣ (w:ℤ)*z-a)
    (M d j : ℕ) :
    pair M d j u w k r t a =
      amount M d j (k*r*t) z - amount M d j (k*r) z / t - amount M d j (k*t) z / r +
        amount M d j k z / (r*t:ℂ) := by
  simp only [pair,center_expand kp co p q e f,mul_add,mul_sub,← mul_div_assoc,
    sum_add_distrib,sum_sub_distrib,← sum_div,delta_sum]

set_option maxHeartbeats 850000 in
def waves (M d j H l : ℕ) (z : ℤ) :=
  (∑ h ∈ freq H, line M d j l z h)/l

set_option maxHeartbeats 850000 in
theorem four_errors {u v w z : ℂ} {b : ℝ} (u1 : ‖u‖ ≤ b) (v1 : ‖v‖ ≤ b)
    (w1 : ‖w‖ ≤ b) (z1 : ‖z‖ ≤ b) (rp : 0 < r) (tp : 0 < t) :
    ‖u - v/t - w/r + z/(r*t:ℂ)‖ ≤ 4*b := by
  have h (x : ℂ) (k : ℕ) (e : 0 < k) (p : ‖x‖ ≤ b) : ‖x / k‖ ≤ b := by
    rw [norm_div,Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (show (1:ℝ) ≤ k by exact_mod_cast e)).trans p
  have y : ‖z/(r*t:ℂ)‖ ≤ b := by
    rw [← Nat.cast_mul];exact h _ _ (Nat.mul_pos rp tp) z1
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add u1 (h _ _ tp v1))) (h _ _ rp w1))) y).trans_eq ?_
  ring

set_option maxHeartbeats 850000 in
theorem trunc_pair (kp : 0 < k) (rp : 0 < r) (tp : 0 < t) (co : r.Coprime t)
    (p : u.Coprime (k*r)) (q : w.Coprime (k*t))
    (e : ((k*r:ℕ):ℤ) ∣ (u:ℤ)*z-a) (f : ((k*t:ℕ):ℤ) ∣ (w:ℤ)*z-a)
    (dp : 0 < d) (lp : 0 < L) (cr : Cut (k*r) 0 d L)
    (ct : Cut (k*t) 0 d L) (ch : Cut (k*r*t) H d L) (M j : ℕ) :
    ‖pair M d j u w k r t a - waves M d j H (k*r*t) z‖ ≤ 8*M*(1/L)^j := by
  have ck : Cut k 0 d L := by
    refine ⟨by omega,le_trans ?_ cr.far⟩
    gcongr
    exact Nat.le_mul_of_pos_right k rp
  have h := four_errors (truncated dp lp ch M j z) (short_amount dp lp cr M j z)
    (short_amount dp lp ct M j z) (short_amount dp lp ck M j z) rp tp
  rw [expand kp co p q e f,waves]
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.trans_eq (by ring))
  push_cast
  ring

end
end R124.Paper.Spectral
end

-- R124Port.SpectralGather
section
namespace R124.Paper.Spectral
open Finset Filter MeasureTheory Det
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {F S H D Y Z A B C l f : ℕ} {a y j h : ℤ} {ξ : ℕ → ℤ → ℂ} {x ε δ θ : ℝ}
variable {U K R M : ℕ} {L G V : ℝ} {σ : ℤ}

variable {T : Finset Outer} {g : ℕ → ℕ → ℝ}
variable {o : Outer}

variable {w : Outer → ℕ → ℤ} {ρ : ℕ → ℂ}

variable {j d : ℕ}

set_option maxHeartbeats 850000 in
def odds (S : ℕ) := {s ∈ Ioc S (2*S) | Odd s}
set_option maxHeartbeats 850000 in
def permitted (S : ℕ) (o : Outer) := {s ∈ odds S | (o.b*s).Coprime o.c}

set_option maxHeartbeats 850000 in
def group (M d j S : ℕ) (a : ℤ) (ρ : ℕ → ℂ) (o : Outer) :=
  ∑ s ∈ permitted S o, ρ s * pair M d j o.u o.v o.k (o.r*s) (o.t*o.s) a

set_option maxHeartbeats 850000 in
def waveSum (M d j S H : ℕ) (ρ : ℕ → ℂ) (w : Outer → ℕ → ℤ) (o : Outer) :=
  ∑ s ∈ permitted S o, ρ s * waves M d j H (length o s) (w o s)

set_option maxHeartbeats 850000 in
theorem wave_join (M d j S H : ℕ) (ρ : ℕ → ℂ) (w : Outer → ℕ → ℤ) (o : Outer) (a : ℤ) :
    waveSum M d j S H ρ w o =
    ∑ m ∈ domain M d j, (blend M d j m:ℂ) * packet a S H w ρ o m := by
  unfold waveSum packet
  simp only [band,sum_product,mul_sum]
  rw [sum_comm]
  unfold permitted
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  by_cases u : (o.b*s).Coprime o.c
  · rw [ite_eq_left u,waves,Finset.sum_div,mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [line,Finset.sum_div,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [raw,ite_eq_left u]
    ring
  · simp [raw,u]

set_option maxHeartbeats 850000 in
theorem wave_aggregate (dp : 0 < d) (dj : j*d ≤ M) {b : ℝ}
    (h : ∀ m : ℝ, |m| ≤ 4*(M:ℝ) → ∑ i ∈ T, ‖packet a S H w ρ i m‖ ≤ b) :
    ∑ i ∈ T, ‖waveSum M d j S H ρ w i‖ ≤ (2:ℝ)*M*b := by
  simp only [wave_join M d j S H ρ w _ a]
  refine (sum_le_sum (fun i _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm,← total_blend dp M j,sum_mul]
  refine sum_le_sum fun m hm => ?_
  have p := (blend_range dp M j m).1
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg p,← mul_sum]
  refine mul_le_mul_of_nonneg_left (h m ?_) p
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast ((mem_Icc.mp hm).2.trans (by omega) : m ≤ 4*M)

set_option maxHeartbeats 850000 in
structure Allowed (U R S K F : ℕ) (σ : ℤ) (o : Outer) : Prop extends o.Ok U R S K F σ where
  uu : o.u.Coprime (o.k*o.r)
  vv : o.v.Coprime (o.k*(o.t*o.s))
  max : o.k ≤ 4*K

set_option maxHeartbeats 850000 in
theorem Allowed.unit {s : ℕ} (p : Allowed U R S K F σ o) (q : allow o s) :
    o.u.Coprime (o.k*(o.r*s)) ∧ (o.r*s).Coprime (o.t*o.s) := by
  have u := p.uu
  simp only [allow,Outer.b,Outer.c,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_left] at q u ⊢
  grind [Nat.Coprime.symm]

set_option maxHeartbeats 850000 in
theorem choose_lifts (up : 0 < K) (rp : 0 < R) (sp : 0 < S)
    (p : ∀ i ∈ T, Allowed U R S K F σ i) (a : ℤ) :
    ∃ w, Solves T S a w := by
  have e (i : Outer) (s : ℕ) : ∃ z : ℤ, i ∈ T → S < s → allow i s → CRT a i s z := by
    by_cases h : i ∈ T ∧ S < s ∧ allow i s
    · obtain ⟨m,l,c⟩ := h
      have q := p i m
      obtain ⟨u,r⟩ := q.unit c
      have dd : (i.k:ℤ) ∣ (i.u:ℤ)-i.v := by
        rw [q.delta,mul_assoc];exact dvd_mul_right _ _
      obtain ⟨z,f,g⟩ := lift_crt a (up.trans_le q.k1)
        (Nat.mul_pos (rp.trans_le q.r1) (sp.trans l))
        (Nat.mul_pos (rp.trans_le q.t1) (sp.trans q.s1)) u q.vv r dd
      rw [Nat.cast_mul] at f g
      exact ⟨z,fun _ _ _ => ⟨f,g⟩⟩
    exact ⟨0,fun m l c => (h ⟨m,l,c⟩).elim⟩
  choose w hw using e
  exact ⟨w,fun i hi s l _ _ c => hw i s hi l c⟩

set_option maxHeartbeats 850000 in
structure Cutoffs (K R S H d : ℕ) (G : ℝ) : Prop where
  low : (16:ℝ)*K*R*S*G ≤ d
  short : 2*H < K*R^2*S^2
  far : 64*(K:ℝ)*R^2*S^2*G ≤ (H+1:ℝ)*d

end
end R124.Paper.Spectral
end
