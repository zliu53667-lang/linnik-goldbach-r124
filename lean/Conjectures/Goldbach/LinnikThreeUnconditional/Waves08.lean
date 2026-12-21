import Conjectures.Goldbach.LinnikThreeUnconditional.Waves07
import Conjectures.Goldbach.LinnikThreeUnconditional.RadialTable

-- R124Port.OrbitLine
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1400000 in
def interp {X : Type*} [Mul X] [Add X] [One X] [Sub X] (t a b : X) := (1-t)*a+t*b

set_option maxHeartbeats 1400000 in
def radial (y : ℕ) (r : Root) (x : ℝ) :=
  (x^2 - (realB r.rad)^2)/((realB y)^2-(realB r.rad)^2)
set_option maxHeartbeats 1400000 in
def high (y : ℕ) (r : Root) :=
  ((51/49)^2+(realB r.rad)^2)/((realB y)^2-(realB r.rad)^2)

variable {r : Root} {t x : ℝ} {a b l u y : ℕ}
set_option maxHeartbeats 1400000 in
theorem Wpos : 0 < (Wt:ℝ) := by norm_num [Wt]
set_option maxHeartbeats 1400000 in
theorem realB_nonneg (a : ℕ) : 0 ≤ realB a := by unfold realB;positivity
set_option maxHeartbeats 1400000 in
theorem realB_lt (h : a < b) : realB a < realB b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) Wpos
set_option maxHeartbeats 1400000 in
theorem dpos (hr : r.rad < y) : 0 < (realB y)^2 - (realB r.rad)^2 :=
  sub_pos.mpr (pow_lt_pow_left₀ (realB_lt hr) (realB_nonneg _) (by decide))
set_option maxHeartbeats 1400000 in
theorem dsquare (hr : r.rad < y) :
    ((y^2-r.rad^2:ℕ):ℝ) = (y:ℝ)^2 - (r.rad:ℝ)^2 := by
  rw [Nat.cast_sub (Nat.pow_le_pow_left hr.le _)]
  push_cast
  rfl

set_option maxHeartbeats 1400000 in
theorem lg_bound {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (n:ℝ)/d ≤ Real.exp ((lg n d:ℝ)/Wt) :=
  (Real.log_le_iff_le_exp (by positivity)).mp
    ((le_div_iff₀ Wpos).mpr (by rw [mul_comm];exact lg_ge hn hd))

set_option maxHeartbeats 1400000 in
theorem high_bound (hr : r.rad < y) :
    high y r ≤ Real.exp ((expense0 y r:ℝ)/Wt) := by
  have k : 0 < y^2-r.rad^2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hr (by decide))
  refine le_trans (le_of_eq ?_) (lg_bound (n:=(51*Wt)^2+(49*r.rad)^2)
    (d:=49^2*(y^2-r.rad^2)) (by unfold Wt;positivity) (by positivity))
  rw [Nat.cast_mul,dsquare hr]
  unfold high realB
  push_cast
  have w := Wpos
  field_simp
  ring

set_option maxHeartbeats 1400000 in
theorem gap_cast (a b : ℕ) : (gap a b:ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h|h
  · rw [gap,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]
  · rw [gap,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

set_option maxHeartbeats 1400000 in
theorem interp_upper {s d z k : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (a : s ≤ z) (b : d ≤ k) :
    interp t s d ≤ interp t z k := add_le_add (mul_le_mul_of_nonneg_left a (by linarith)) (mul_le_mul_of_nonneg_left b h₀)

set_option maxHeartbeats 1400000 in
theorem gupper (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (l u r : ℕ) :
    |interp t (l:ℝ) u - r| ≤ interp t (gap l r:ℝ) (gap u r) := by
  rw [gap_cast,gap_cast,show interp t (l:ℝ) u - r =
    (1-t)*((l:ℝ)-r)+t*((u:ℝ)-r) by unfold interp;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg h₀]
  rfl

set_option maxHeartbeats 1400000 in
theorem line_upper {x y a b d : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    x*y/d ≤ a*b/d * Real.exp (x/a+y/b-2) := by
  have u : x/a*(y/b) ≤ Real.exp (x/a-1) * Real.exp (y/b-1) := by
    exact mul_le_mul (by linarith [Real.add_one_le_exp (x/a-1)])
      (by linarith [Real.add_one_le_exp (y/b-1)]) (by positivity) (by positivity)
  rw [← Real.exp_add,show x/a-1+(y/b-1)=x/a+y/b-2 by ring] at u
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left u
    (by positivity : 0 ≤ a*b/d))

set_option maxHeartbeats 1400000 in
theorem radial_line (hr : r.rad < y) (ha : a ≠ r.rad)
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (l u : ℕ) :
    |radial y r (interp t (realB l) (realB u))| ≤
      Real.exp (interp t (tangent y a l r:ℝ) (tangent y a u r)/Wt) := by
  let X := interp t (l:ℝ) u
  have xp : 0 ≤ X := by unfold X interp;have w := sub_nonneg.mpr h₁;positivity
  have g : 0 < gap a r.rad := by unfold gap;omega
  have gp : 0 < (gap a r.rad:ℝ) := by exact_mod_cast g
  have v : 0 < a+r.rad := by omega
  have h : 0 < y^2-r.rad^2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hr (by decide))
  have e : |radial y r (interp t (realB l) (realB u))| =
      |X-r.rad| * (X+r.rad) / ((y^2-r.rad^2:ℕ):ℝ) := by
    rw [radial,abs_div,abs_of_pos (dpos hr),dsquare hr]
    have b : interp t (realB l) (realB u) = X/(Wt:ℝ) := by
      unfold X interp realB; ring
    rw [b,sq_sub_sq,abs_mul]
    unfold realB
    rw [← sub_div,← add_div,abs_div,abs_div,abs_of_pos Wpos,abs_of_nonneg (by positivity : 0 ≤ X + r.rad)]
    have z := Wpos
    field_simp
  rw [e]
  refine (line_upper (abs_nonneg _) (by positivity) gp
    (by exact_mod_cast v : 0 < ((a+r.rad:ℕ):ℝ)) (by exact_mod_cast h)).trans ?_
  have q := lg_bound (Nat.mul_pos g v) h
  rw [Nat.cast_mul] at q
  refine (mul_le_mul_of_nonneg_right q (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,le_div_iff₀ Wpos]
  have d (x z k : ℕ) (hi : 0 < k) :
      Wt * (interp t (x:ℝ) z) / k ≤ interp t (quo x k:ℝ) (quo z k) := by
    exact le_trans (le_of_eq (by unfold interp;ring)) (interp_upper h₀ h₁ (quo_ge x k hi) (quo_ge z k hi))
  have m := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gupper h₀ h₁ l u r.rad) Wpos.le) gp.le).trans (d _ _ _ g)
  have n := d (l+r.rad) (u+r.rad) _ v
  have f : interp t ((l+r.rad:ℕ):ℝ) (↑(u+r.rad:ℕ)) = X+r.rad := by
    unfold X interp;push_cast;ring
  rw [f] at n
  rw [add_mul,div_mul_cancel₀ _ Wpos.ne']
  simp only [tangent,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  rw [mul_div_assoc] at m n
  dsimp [X,interp] at m n ⊢
  linarith

end
end R124.Paper.Transfer
end

-- R124Port.OrbitProduct
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1400000 in
def multi (n : ℕ) (f : Root → ℝ) (s : List Root) := (s.map fun r => f r ^ (n*r.w)).prod

set_option maxHeartbeats 1400000 in
def poly (q : Shape) (n : ℕ) (x : ℝ) := multi n (fun r => radial q.y r x) q.roots

set_option maxHeartbeats 1400000 in
def splitT (q : Shape) : ℝ := realB q.s
set_option maxHeartbeats 1400000 in
def decay (q : Shape) : ℝ := ((q.s:ℝ)+100)/Wt
set_option maxHeartbeats 1400000 in
def growth (q : Shape) : ℝ := ((q.s:ℝ)-100)/Wt

variable {s : List Root} {n : ℕ} {q : Shape} {f : Root → ℝ} {x : ℝ}

set_option maxHeartbeats 1400000 in
@[simp] theorem multi_nil (n : ℕ) (f : Root → ℝ) : multi n f [] = 1 := rfl
set_option maxHeartbeats 1400000 in
@[simp] theorem multi_cons (n : ℕ) (f : Root → ℝ) (r : Root) (s : List Root) :
    multi n f (r::s) = f r ^ (n*r.w) * multi n f s := by simp [multi]

set_option maxHeartbeats 1400000 in
theorem multi_nn (hn : Even n) (f : Root → ℝ) (s : List Root) :
    0 ≤ multi n f s := by
  induction s with
  | nil => simp
  | cons r s h =>
    rw [multi_cons]
    exact mul_nonneg ((hn.mul_right r.w).pow_nonneg _) h

set_option maxHeartbeats 1400000 in
theorem multi_big (n : ℕ) (h : ∀ r ∈ s, 1 ≤ f r) : 1 ≤ multi n f s := by
  induction s with
  | nil => simp
  | cons r s hs =>
    rw [multi_cons]
    simp only [List.forall_mem_cons] at h
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.1) (hs h.2)

set_option maxHeartbeats 1400000 in
theorem multi_le (hn : Even n) {t : ℝ} {L U : Root → ℤ}
    (h : ∀ r ∈ s, |f r| ≤ Real.exp (interp t (L r:ℝ) (U r:ℝ)/Wt)) :
    multi n f s ≤ Real.exp ((n:ℝ)*interp t (total L s:ℝ) (total U s:ℝ)/Wt) := by
  induction s with
  | nil => simp [total,interp]
  | cons r s hs =>
    rw [multi_cons]
    simp only [List.forall_mem_cons] at h
    have a := pow_le_pow_left₀ (abs_nonneg _) h.1 (n*r.w)
    rw [(hn.mul_right _).pow_abs,← Real.exp_nat_mul] at a
    refine (mul_le_mul a (hs h.2) (multi_nn hn f s) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    apply congrArg Real.exp
    simp only [total,interp,List.map_cons,List.sum_cons]
    push_cast
    ring

set_option maxHeartbeats 1400000 in
theorem read_shape (h : shapeCheck q = true) :
    peakCheck q false q.neg = true ∧ peakCheck q true q.pos = true ∧
    (∀ r ∈ q.roots, r.rad < q.y) ∧
    total (expense0 q.y) q.roots ≤ ((q.s:ℤ)-100)*Wt ∧ verify q 0 q.spans = true := by
  simp only [shapeCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  tauto

set_option maxHeartbeats 1400000 in
theorem high_le (h : shapeCheck q = true) (hn : Even n) :
    multi n (high q.y) q.roots ≤ Real.exp (((n*Wt:ℕ):ℝ)*growth q) := by
  obtain ⟨_,_,r,w,_⟩ := read_shape h
  have e (u : Root) (hu : u ∈ q.roots) : |high q.y u| ≤
      Real.exp (interp (0:ℝ) (expense0 q.y u:ℝ) (expense0 q.y u:ℝ)/Wt) := by
    have t : 0 ≤ high q.y u := div_nonneg (by positivity) (dpos (r _ hu)).le
    rw [abs_of_nonneg t,show interp (0:ℝ) (expense0 q.y u:ℝ) (expense0 q.y u:ℝ) =
      (expense0 q.y u:ℝ) by simp [interp] ]
    exact high_bound (r _ hu)
  refine (multi_le hn e).trans (Real.exp_le_exp.mpr ?_)
  have a : (total (expense0 q.y) q.roots:ℝ) ≤ ((q.s:ℝ)-100)*Wt := by exact_mod_cast w
  simp only [interp,sub_zero,one_mul,zero_mul,add_zero,Nat.cast_mul,growth]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right Wpos]
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) n)]

set_option maxHeartbeats 1400000 in
theorem poly_big (h : shapeCheck q = true) (hx : realB q.y ≤ x) (n : ℕ) :
    1 ≤ poly q n x := by
  refine multi_big _ ?_
  intro r hr
  unfold radial
  apply (one_le_div (dpos ((read_shape h).2.2.1 _ hr))).mpr
  exact sub_le_sub (pow_le_pow_left₀ (realB_nonneg _) hx 2) le_rfl

end
end R124.Paper.Transfer
end

-- R124Port.OrbitSpans
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {q : Shape} {p : Bool} {t : Band} {a l u n x : ℕ}

set_option maxHeartbeats 1400000 in
theorem at_peak (h : peakCheck q p t = true) :
    t ∈ bands ∧ realB q.level ≤ expense p t (realB q.y) := by
  simp only [peakCheck,decide_eq_true_eq] at h
  have b : 50000000 * ((pick p t:ℝ) + q.level) ≤ 979999*(t.j:ℝ)*q.y := by exact_mod_cast h.2
  exact ⟨h.1,by unfold expense cost realB A Wt;push_cast;linarith only [b]⟩

set_option maxHeartbeats 1400000 in
theorem level_peaks (h : shapeCheck q = true) :
    ∀ p : Bool, ∃ t ∈ bands, realB q.level ≤ expense p t (realB q.y) := by
  obtain ⟨w,b,_⟩ := read_shape h
  rintro (_|_)
  · exact ⟨_,at_peak w⟩
  · exact ⟨_,at_peak b⟩

set_option maxHeartbeats 1400000 in
theorem at_spot (h : spot q p t a x = true) :
    (total (tangent q.y a x) q.roots:ℝ) ≤
      (Wt:ℝ)^2*(expense p t (realB x)-decay q) := by
  simp only [spot,decide_eq_true_eq] at h
  have b : 50000000*((total (tangent q.y a x) q.roots:ℝ) +
      (Wt:ℝ)*((pick p t:ℝ)+q.s+100)) ≤ 979999*(t.j:ℝ)*x*Wt := by exact_mod_cast h
  unfold expense A cost realB decay Wt at *
  push_cast at *
  linarith only [b]

set_option maxHeartbeats 1400000 in
theorem between {x : ℝ} (h : both q p t a l u = true) (hr : ∀ r ∈ q.roots, r.rad < q.y)
    (hn : Even n) (hle : realB l ≤ x) (hge : x ≤ realB u) :
    t ∈ bands ∧ poly q n x ≤ Real.exp (((n*Wt:ℕ):ℝ)*(expense p t x - decay q)) := by
  simp only [both,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨ht,hg⟩,e₁⟩,e₂⟩ := h
  obtain ⟨b,hb,hb',hx⟩ : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ x = interp b (realB l) (realB u) := by
    rcases eq_or_lt_of_le (hle.trans hge) with hh|hh
    · exact ⟨0,le_rfl,zero_le_one,by simp [interp];linarith⟩
    have hp := sub_pos.mpr hh
    refine ⟨(x-realB l)/(realB u-realB l),div_nonneg (sub_nonneg.mpr hle) hp.le,
      (div_le_one hp).mpr (by linarith),?_⟩
    unfold interp
    field_simp
    ring
  refine ⟨ht,?_⟩
  rw [hx]
  have t0 := interp_upper hb hb' (at_spot e₁) (at_spot e₂)
  have w := multi_le (f:=fun r => radial q.y r (interp b (realB l) (realB u))) (s:=q.roots)
    (L:=tangent q.y a l) (U:=tangent q.y a u) hn (t:=b)
    (fun r hq => radial_line (hr _ hq) (hg _ hq) hb hb' l u)
  refine w.trans (Real.exp_le_exp.mpr ((div_le_iff₀ Wpos).mpr ?_))
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left t0 (Nat.cast_nonneg n)).trans_eq ?_
  unfold interp expense
  ring

set_option maxHeartbeats 1400000 in
theorem progress {x : ℝ} (h : shapeCheck q = true) (hn : Even n) (h₀ : 0 ≤ x)
    (h₁ : x ≤ 51/49) (p : Bool) :
    ∃ t ∈ bands, poly q n x ≤ Real.exp (((n*Wt:ℕ):ℝ)*(expense p t x - decay q)) := by
  obtain ⟨_,_,hr,_,v⟩ := read_shape h
  suffices ∀ (s : List Span) (l : ℕ), verify q l s = true → realB l ≤ x →
      ∃ t ∈ bands, poly q n x ≤ Real.exp (((n*Wt:ℕ):ℝ)*(expense p t x - decay q)) from
    this q.spans 0 v (by simpa [realB])
  intro s
  induction s with
  | nil =>
    intro l e a
    simp only [verify,decide_eq_true_eq] at e
    have b : (105000000:ℝ) ≤ l := by exact_mod_cast e
    unfold realB Wt at a
    push_cast at a
    linarith
  | cons e s ih =>
    intro l h a
    simp only [verify,Bool.and_eq_true] at h
    rcases le_total x (realB e.right) with b|b
    · cases p
      · exact ⟨_,between h.1.1 hr hn a b⟩
      · exact ⟨_,between h.1.2 hr hn a b⟩
    · exact ih _ h.2 b

set_option maxHeartbeats 1400000 in
theorem poly_cont (q : Shape) (n : ℕ) : Continuous (poly q n) := by
  unfold poly multi radial
  fun_prop

set_option maxHeartbeats 1400000 in
theorem avg_le {C : ℝ} (he : Envelope C) (h : shapeCheck q = true) (hn : Even n)
    {m L k : ℕ} (hm : m = n*Wt) (hp : 0 < m) (hb : m ≤ L) (hk : k < L) :
    (∫ x, poly q n ‖window L m k x‖ ∂circle) ≤ C * Real.exp (-((m:ℝ)*decay q)) := by
  have h₁ := poly_cont q n
  apply he L m k hp hb hk _ _ (on_circle (by have r124Fact0 := @continuous_window; fun_prop))
  intro x p
  simpa only [hm] using progress h hn (norm_nonneg _) (window_range hp L k x) p

end
end R124.Paper.Transfer
end

-- R124Port.OrbitCost
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1400000 in
inductive Cost : (ℝ → ℂ) → ℝ → Prop where
  | atom (k : ℤ) (u : ℂ) : Cost (fun x => u * osc k x) ‖u‖
  | add {f g : ℝ → ℂ} {a b : ℝ} (h : Cost f a) (d : Cost g b) :
      Cost (fun x => f x+g x) (a+b)

namespace Cost
variable {f g : ℝ → ℂ} {a b : ℝ}

set_option maxHeartbeats 1400000 in
theorem regular (h : Cost f a) : Continuous f ∧ Function.Periodic f 1 := by
  induction h with
  | atom k u => exact ⟨by have r124Fact0 := @osc_cont; fun_prop,fun x => by simp [Orbit.osc_period]⟩
  | add _ _ r s => exact ⟨r.1.add s.1,fun x => by dsimp only;rw [r.2 x,s.2 x]⟩

set_option maxHeartbeats 1400000 in
theorem const (u : ℂ) : Cost (fun _ => u) ‖u‖ := by simpa using atom 0 u

set_option maxHeartbeats 1400000 in
theorem wave (k : ℤ) : Cost (osc k) 1 := by simpa using atom k 1

set_option maxHeartbeats 1400000 in
theorem mul_wave (k : ℤ) (u : ℂ) (h : Cost f a) :
    Cost (fun x => u * osc k x * f x) (‖u‖*a) := by
  induction h with
  | atom l v =>
    simpa only [osc_add,norm_mul,mul_mul_mul_comm u v] using atom (k+l) (u*v)
  | add _ _ r s =>
    simp only [mul_add]
    exact r.add s

set_option maxHeartbeats 1400000 in
theorem mul (h : Cost f a) (d : Cost g b) : Cost (fun x => f x*g x) (a*b) := by
  induction h with
  | atom k u => exact mul_wave k u d
  | add _ _ r s =>
    simp only [add_mul]
    exact r.add s

set_option maxHeartbeats 1400000 in
theorem power (h : Cost f a) (n : ℕ) : Cost (fun x => f x ^ n) (a^n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

set_option maxHeartbeats 1400000 in
theorem star (h : Cost f a) : Cost (fun x => conj (f x)) a := by
  induction h with
  | atom k u =>
    simp only [map_mul,osc_conj]
    simpa using atom (-k) (conj u)
  | add _ _ r s =>
    simp only [map_add]
    exact r.add s

set_option maxHeartbeats 1400000 in
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Cost (f i) (a i)) :
    Cost (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s h0 ih =>
    simp only [sum_insert h0]
    exact (h _ (mem_insert_self _ _)).add (ih (fun _ e => h _ (mem_insert_of_mem e)))

set_option maxHeartbeats 1400000 in
theorem spectrum (h : Cost f a) (U : ℕ) :
    ∑ l ∈ box U, ‖Fejer.moment f l‖ ≤ a := by
  induction h with
  | atom k u =>
    have e (l : ℕ) : Fejer.moment (fun x => u * osc k x) l =
        u * (if k+(l:ℤ)=0 then 1 else 0) := by
      unfold Fejer.moment
      simp_rw [mul_assoc,← osc_add,integral_const_mul,ortho]
    simp_rw [e]
    by_cases hp : ∃ l ∈ box U, k+(l:ℤ)=0
    · obtain ⟨l,hl,a⟩ := hp
      rw [sum_eq_single_of_mem l hl]
      · simp [a]
      · intro j _ hj
        simp [show k+(j:ℤ) ≠ 0 by omega]
    · push Not at hp
      rw [sum_eq_zero (fun i hi => by simp [hp i hi])]
      exact norm_nonneg _
  | @add f g a b hf hg r s =>
    refine le_trans ?_ (add_le_add r s)
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold Fejer.moment
    have hh := hf.regular.1
    have := hg.regular.1
    simp_rw [add_mul]
    rw [integral_add (on_circle (by have r124Fact0 := @osc_cont; fun_prop)) (on_circle (by have r124Fact0 := @osc_cont; fun_prop))]
    exact norm_add_le _ _

set_option maxHeartbeats 1400000 in
theorem spectrum' {R : ℝ → ℝ} (h : Cost (fun x => (R x:ℂ)) a) (U : ℕ) :
    Fejer.spectrum U R ≤ a := h.spectrum U

end Cost

end
end R124.Paper.Transfer
end

-- R124Port.OrbitMask
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Orbit
variable {L k m n y : ℕ} {q : Shape} {f : ℝ → ℂ} {a : ℝ}

set_option maxHeartbeats 1400000 in
theorem Cost.subC (h : Cost f a) (b : ℝ) (hb : 0 ≤ b) :
    Cost (fun x => f x - b) (a+b) := by
  simpa [sub_eq_add_neg,abs_of_nonneg hb] using h.add (Cost.const (-(b:ℂ)))

set_option maxHeartbeats 1400000 in
theorem Cost.divC (h : Cost f a) (b : ℝ) (hb : 0 ≤ b) :
    Cost (fun x => f x / b) (a/b) := by
  simpa [div_eq_mul_inv,abs_of_nonneg hb] using h.mul (Cost.const (b:ℂ)⁻¹)

set_option maxHeartbeats 1400000 in
theorem cost_window (hm : 0 < m) (L k : ℕ) :
    Cost (window L m k) (51/49) := by
  have a : Cost (run L m k) (m:ℝ) := by
    have v := Cost.sum (range m) (f:=fun i => tone ((k+i) % L)) (a:=fun _ => 1)
      (fun _ _ => Cost.wave _)
    unfold run
    simpa using v
  have b := a.divC m (by positivity)
  rw [div_self (by positivity : (m:ℝ) ≠ 0)] at b
  have e := (((Cost.const 50).mul b).subC 1 (by norm_num)).divC 49 (by norm_num)
  norm_num at e
  norm_num [window]
  exact e

set_option maxHeartbeats 1400000 in
theorem norm2 (hf : Cost f a) : Cost (fun x => ((‖f x‖^2:ℝ):ℂ)) (a^2) := by
  simpa only [Complex.normSq_eq_norm_sq,Complex.mul_conj,sq a] using hf.mul hf.star

set_option maxHeartbeats 1400000 in
theorem cost_radial {r : Root} (hr : r.rad < y) (hf : Cost f (51/49)) :
    Cost (fun x => (radial y r ‖f x‖:ℂ)) (high y r) := by
  have a := ((norm2 hf).subC ((realB r.rad)^2) (by positivity)).divC _ (dpos hr).le
  simpa only [radial,high,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow] using a

set_option maxHeartbeats 1400000 in
theorem cost_many (n : ℕ) {s : List Root} (h : ∀ r ∈ s, r.rad < y) (hf : Cost f (51/49)) :
    Cost (fun x => (multi n (fun r => radial y r ‖f x‖) s:ℂ)) (multi n (high y) s) := by
  induction s with
  | nil => simpa using Cost.const 1
  | cons r s ih =>
    simp only [List.forall_mem_cons] at h
    simp only [multi_cons,Complex.ofReal_mul,Complex.ofReal_pow]
    exact ((cost_radial h.1 hf).power _).mul (ih h.2)

set_option maxHeartbeats 1400000 in
def mask (q : Shape) (L m n : ℕ) (x : ℝ) :=
  ∑ k ∈ range L, poly q n ‖window L m k x‖

set_option maxHeartbeats 1400000 in
theorem cost_mask (h : shapeCheck q = true) (hm : 0 < m) (L n : ℕ) :
    Cost (fun x => (mask q L m n x:ℂ)) (L*multi n (high q.y) q.roots) := by
  have a := Cost.sum (range L)
    (f:=fun k x => (poly q n ‖window L m k x‖:ℂ))
    (a:=fun _ => multi n (high q.y) q.roots)
    (fun k _ => cost_many n (read_shape h).2.2.1 (cost_window hm L k))
  simpa only [mask,Complex.ofReal_sum,sum_const,card_range,nsmul_eq_mul] using a

set_option maxHeartbeats 1400000 in
theorem mask_cont (q : Shape) (L m n : ℕ) :
    Continuous (mask q L m n) := by
  have h := poly_cont q n
  unfold mask
  have r124Fact0 := @continuous_window; fun_prop

set_option maxHeartbeats 1400000 in
theorem mask_period (h : shapeCheck q = true) (hm : 0 < m) (L n : ℕ) :
    Function.Periodic (mask q L m n) 1 :=
  fun x => Complex.ofReal_injective ((cost_mask h hm L n).regular.2 x)

set_option maxHeartbeats 1400000 in
theorem mask_nn (q : Shape) (L m : ℕ) (hn : Even n) (x : ℝ) :
    0 ≤ mask q L m n x := sum_nonneg (fun _ _ => multi_nn hn _ _)

set_option maxHeartbeats 1400000 in
theorem mask_big (h : shapeCheck q = true) (hn : Even n) (hm : 0 < m) (hb : m ≤ L)
    {x : ℝ} (hx : x ∈ level L (realB q.y)) : 1 ≤ mask q L m n x := by
  obtain ⟨k,hk,w⟩ := hit hm hb (x:=x) (y:=realB q.y) hx
  exact (poly_big h w.le n).trans (single_le_sum (f:=fun i => poly q n ‖window L m i x‖)
    (fun _ _ => multi_nn hn _ _) hk)

set_option maxHeartbeats 1400000 in
theorem mask_zero {C : ℝ} (he : Envelope C) (h : shapeCheck q = true) (hn : Even n)
    (hm : m = n*Wt) (hp : 0 < m) (hb : m ≤ L) :
    Fejer.coeff (mask q L m n) 0 ≤ L * (C * Real.exp (-((m:ℝ)*decay q))) := by
  rw [Fejer.zero,abs_of_nonneg (integral_nonneg (mask_nn q L m hn))]
  unfold mask
  have h₁ := poly_cont q n
  rw [integral_finsetSum _ (fun i _ => on_circle (by have r124Fact0 := @continuous_window; fun_prop))]
  refine (sum_le_card_nsmul _ _ _ (fun i hi => avg_le he h hn hm hp hb (mem_range.mp hi))).trans_eq ?_
  rw [card_range,nsmul_eq_mul]

set_option maxHeartbeats 1400000 in
theorem mask_spectrum (h : shapeCheck q = true) (hn : Even n)
    (hm : m = n*Wt) (hp : 0 < m) (L U : ℕ) :
    Fejer.spectrum U (mask q L m n) ≤ L * Real.exp ((m:ℝ)*growth q) := by
  have b := high_le h hn
  rw [← hm] at b
  exact ((cost_mask h hp L n).spectrum' U).trans
    (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))

end
end R124.Paper.Transfer
end

-- R124Port.OrbitLink
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Margins Model

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 20000 in
def usable (u : Input) (p : Rate) (q : Shape) : Bool :=
  decide (q.y = 5000*u.pos ∧ 100 ≤ q.s ∧ q.s ≤ Wt ∧
    693148*p.J ≤ 1000000*q.level ∧
    693148*(num p*1000000000 + 2*den p)*Wt ≤
      q.s * 1000000 * 1000000000 * den p)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 20000 in
def rightRate (u : Input) (p : Rate) : Bool :=
  decide (0 < u.M ∧ 0 < den p ∧ 0 < hd p ∧ num p * u.M = firstQ u * den p ∧
    hn p * u.M = u.H * hd p) && stock.any (usable u p)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem linked : models.all (fun u => !Subtable.small u.pos || rates.any (rightRate u)) = true := by
  decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 20000 in
structure Works (p : Rate) (q : Shape) : Prop where
  ok : shapeCheck q = true
  s_pos : 0 < splitT q
  decay : (1+δ)*splitT q ≤ Transfer.decay q
  growth : Transfer.growth q ≤ (1-δ)*splitT q
  range : (t p+2*r)*0.693148 ≤ splitT q
  level : J p * 0.693148 ≤ realB q.level

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 20000 in
theorem fit {u : Input} {p : Rate} {q : Shape} (d : 0 < den p) (hq : q ∈ stock)
    (a : usable u p q = true) :
    realB q.y = u.pos/20000 ∧ Works p q := by
  simp only [usable,decide_eq_true_eq] at a
  obtain ⟨b,c,e,f,g⟩ := a
  have l : (100:ℝ) ≤ q.s := by exact_mod_cast c
  have h : (q.s:ℝ) ≤ Wt := by exact_mod_cast e
  have z : 693148*(p.J:ℝ) ≤ 1000000*q.level := by exact_mod_cast f
  have v : 693148*((num p:ℝ)*1000000000+2*den p)*Wt ≤
      (q.s:ℝ)*1000000*1000000000*den p := by exact_mod_cast g
  have u0 : (0:ℝ) < den p := by exact_mod_cast d
  unfold Wt at h v
  push_cast at h v
  refine ⟨?_,stock_ok q hq,?_,?_,?_,?_,?_⟩
  · rw [b,realB,Wt];push_cast;ring
  · unfold splitT realB Wt;push_cast;linarith
  · unfold splitT realB δ decay Wt;push_cast;linarith only [h]
  · unfold splitT realB δ growth Wt;push_cast;linarith only [h]
  · unfold splitT realB Wt t r
    push_cast
    field_simp
    linarith only [v]
  · unfold J realB Wt
    push_cast;linarith only [z]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 20000 in
theorem select {u : Input} (hu : u ∈ models) (hs : Subtable.small u.pos = true) :
    ∃ p ∈ rates, t p = (firstQ u:ℝ)/u.M ∧ h p = (u.H:ℝ)/u.M ∧
       ∃ q, realB q.y = u.pos/20000 ∧ Works p q := by
  have e := List.all_eq_true.mp linked _ hu
  simp only [hs,Bool.not_true,Bool.false_or,List.any_eq_true,rightRate,
    Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨p,hp,⟨m,d,f,c,g⟩,q,hq,a⟩ := e
  have m0 : 0 < (u.M:ℝ) := by exact_mod_cast m
  refine ⟨p,hp,(div_eq_div_iff (by exact_mod_cast d.ne' : (den p:ℝ) ≠ 0) m0.ne').mpr
    (by exact_mod_cast c),(div_eq_div_iff (by exact_mod_cast f.ne' : (hd p:ℝ) ≠ 0) m0.ne').mpr
    (by exact_mod_cast g),q,fit d hq a⟩

end
end R124.Paper.Transfer
end

-- R124Port.OrbitScale
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Margins Bridge
variable {p : Rate} {q : Shape} {N Z n m : ℕ} {C : ℝ}

set_option maxHeartbeats 1400000 in
theorem cut_scale : ∀ᶠ N : ℕ in atTop,
    1 ≤ N ∧ 0 < cutoff N ∧ Real.log N ≤ 0.693148*cutoff N ∧
    (cutoff N:ℝ) ≤ 2*Real.log N := by
  filter_upwards [eventually_ge_atTop 2,cutoff_tendsto.eventually_ge_atTop 1,
    Center.log_cut (show (0:ℝ)<0.0000001 by norm_num)] with N e g h
  have u : (2:ℝ) ≤ N := by exact_mod_cast e
  have v : 0 < (N:ℝ) := by linarith
  have b : 1 ≤ Real.logb 2 N := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by norm_num : (0:ℝ)<2) u
  have a : 1 ≤ 16*Real.logb 2 N := by linarith
  have w : 0 < 16*Real.logb 2 N := by linarith
  have l := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (N:ℝ)/(16*Real.logb 2 N)) (div_le_self v.le a)
  have t := (Nat.cast_le (α:=ℝ)).mpr (Nat.floor_mono l)
  have i : (cutoff N:ℝ) ≤ Real.logb 2 N := t.trans (Nat.floor_le (zero_le_one.trans b))
  rw [Real.logb,le_div_iff₀ (by positivity)] at i
  refine ⟨by omega,g,h.trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)),?_⟩
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (cutoff N)]

set_option maxHeartbeats 1400000 in
theorem absorbs (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, (cutoff N:ℝ)*C ≤ Fejer.loss N := by
  filter_upwards [cut_scale,Dispersion.logSaving 1 (show 0 < Fejer.η by unfold Fejer.η;positivity)
    (by positivity : 0 < 2*C)] with N a b
  rw [pow_one] at b
  unfold Fejer.loss
  linarith only [b,mul_le_mul_of_nonneg_right a.2.2.2 hc.le]

set_option maxHeartbeats 1400000 in
def spill (q : Shape) := Real.exp (2*Wt*decay q)

set_option maxHeartbeats 1400000 in
structure MatchSize (q : Shape) (L Z n m : ℕ) : Prop where
  even : Even n
  eq : m=n*Wt
  pos : 0 < m
  le : m ≤ L
  lower : (m:ℝ)*splitT q ≤ Real.log Z
  upper : Real.log Z ≤ ((m:ℝ)+2*Wt)*splitT q

set_option maxHeartbeats 1400000 in
theorem choose (w : Works p q) :
    ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ, rangeOK N p Z →
      0 < (Z:ℝ) ∧ ∃ n m, MatchSize q (cutoff N) Z n m := by
  have r0 : 0 < r/2 := by norm_num [r]
  have e := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pp := w.s_pos
  have qp := Wpos
  have a : 0 < 2*Wt*splitT q := by positivity
  filter_upwards [cut_scale,e.eventually_ge_atTop (2*Wt*splitT q/(r/2))] with N h g
  intro Z hz
  have np : (0:ℝ)<N := by exact_mod_cast h.1
  have zp : (0:ℝ)<Z := lt_of_lt_of_le (by positivity) hz.1
  have l := Real.log_le_log (by positivity) hz.1
  have u := Real.log_le_log zp hz.2
  rw [Real.log_rpow np] at l u
  change 2*Wt*splitT q / (r/2) ≤ Real.log N at g
  rw [div_le_iff₀ r0] at g
  have k : 2*Wt*splitT q ≤ Real.log Z := by linarith
  have x : Real.log Z ≤ cutoff N * splitT q := by
    have ht : 0 ≤ t p+2*r := by unfold t r;positivity
    exact u.trans ((mul_le_mul_of_nonneg_left h.2.2.1 ht).trans
      (by linarith only [mul_le_mul_of_nonneg_left w.range (Nat.cast_nonneg (α:=ℝ) (cutoff N))]))
  let d := ⌊Real.log Z/(2*Wt*splitT q)⌋₊
  have gt : 1 ≤ Real.log Z/(2*Wt*splitT q) := (one_le_div a).mpr k
  have dp : 0 < d := Nat.floor_pos.mpr gt
  have dp' : (d:ℝ) ≤ Real.log Z/(2*Wt*splitT q) := Nat.floor_le (zero_le_one.trans gt)
  have du : Real.log Z/(2*Wt*splitT q)<(d:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ a] at dp'
  rw [div_lt_iff₀ a] at du
  refine ⟨zp,2*d,2*d*Wt,even_two.mul_right _,rfl,by unfold Wt;positivity,?_,?_,?_⟩
  · suffices ((2*d*Wt:ℕ):ℝ) ≤ (cutoff N:ℝ) by exact_mod_cast this
    apply le_of_mul_le_mul_right _ pp
    push_cast
    linarith only [dp',x]
  · push_cast
    linarith only [dp']
  · push_cast
    linarith only [du]

set_option maxHeartbeats 1400000 in
theorem zero_scale (w : Works p q) (h : MatchSize q (cutoff N) Z n m) (zp : 0 < (Z:ℝ)) :
    Real.exp (-((m:ℝ)*decay q)) * (Z*(Z:ℝ)^δ) ≤ spill q := by
  rw [Real.rpow_def_of_pos zp,← Real.exp_log zp]
  simp only [Real.log_exp,← Real.exp_add,spill,Real.exp_le_exp]
  have z := mul_le_mul_of_nonneg_left h.upper (by norm_num [δ] : 0 ≤ 1+δ)
  have t := mul_le_mul_of_nonneg_left w.decay (by positivity : 0 ≤ (m:ℝ)+2*Wt)
  linarith only [z,t]

set_option maxHeartbeats 1400000 in
theorem spectrum_scale (w : Works p q) (h : MatchSize q (cutoff N) Z n m) (zp : 0 < (Z:ℝ)) :
    Real.exp ((m:ℝ)*growth q) * (Z:ℝ)^δ ≤ Z := by
  rw [Real.rpow_def_of_pos zp,← Real.exp_add]
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log zp)
  have z := mul_le_mul_of_nonneg_left h.lower (by norm_num [δ] : 0 ≤ 1-δ)
  have t := mul_le_mul_of_nonneg_left w.growth (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [z,t]

end
end R124.Paper.Transfer
end

-- R124Port.OrbitResult
section
namespace R124.Paper.Transfer
open Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Margins Bridge Minor Orbit
variable {p : Rate} {q : Shape} {N Z n m : ℕ} {C : ℝ}

set_option maxHeartbeats 1400000 in
theorem profile (w : Works p q) : ∀ᶠ N : ℕ in atTop, Profile N p (realB q.y) := by
  obtain ⟨C,c,he⟩ := envelope
  have sp : 0 < spill q := Real.exp_pos _
  filter_upwards [cut_scale,choose w,absorbs c,absorbs (C:=1) zero_lt_one,
    absorbs (mul_pos c sp)] with N hc hz g b a
  have ll : (1:ℝ) ≤ cutoff N := by exact_mod_cast hc.2.1
  have pn : (0:ℝ) < N := by exact_mod_cast hc.1
  have g' : C ≤ Fejer.loss N := (le_mul_of_one_le_left c.le ll).trans g
  have b' : (cutoff N:ℝ) ≤ Fejer.loss N := by simpa using b
  constructor
  · refine (level_moment he hc.2.1 (level_peaks w.ok)).trans
      (mul_le_mul g' ?_ (Real.exp_pos _).le (by unfold Fejer.loss;positivity))
    rw [Real.rpow_def_of_pos pn,Real.exp_le_exp]
    have j : 0 ≤ J p := by unfold J;positivity
    have e := mul_le_mul_of_nonneg_left hc.2.2.1 j
    have d := mul_le_mul_of_nonneg_left w.level (Nat.cast_nonneg (α:=ℝ) (cutoff N))
    linarith only [e,d]
  intro Z zo
  obtain ⟨zp,n,m,h⟩ := hz Z zo
  refine ⟨mask q (cutoff N) m n,mask_period w.ok h.pos _ _,mask_cont _ _ _ _,
    on_circle (mask_cont _ _ _ _),mask_nn q _ _ h.even,
    fun _ hx => mask_big w.ok h.even h.pos h.le hx,?_,?_⟩
  · refine (mask_zero he w.ok h.even h.eq h.pos h.le).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have u := mul_le_mul_of_nonneg_left (zero_scale w h zp)
      (by positivity : 0 ≤ cutoff N*C)
    linarith only [u,a]
  · refine (mask_spectrum w.ok h.even h.eq h.pos _ _).trans
      ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [mul_assoc]
    exact mul_le_mul b' (spectrum_scale w h zp) (by positivity) (by unfold Fejer.loss;positivity)

set_option maxHeartbeats 1400000 in
theorem all_windows : FourierInput := by
  intro u hu hs
  obtain ⟨p,hp,f,g,q,e,w⟩ := select hu hs
  exact ⟨p,hp,f,g,e ▸ profile w⟩

open Model Arcs Local Center

set_option maxHeartbeats 1400000 in
theorem exceptional_small (hg : PrimitiveGRH) {u : Input}
    (h : u ∈ models) (s : Subtable.small u.pos = true) : minorSmall u :=
  small_arc hg h (all_windows _ h s)

set_option maxHeartbeats 1400000 in
theorem circle_replacement (hg : PrimitiveGRH) {u : Input}
    (h : u ∈ models) (s : Subtable.small u.pos = true) :
    Upper (discrepancy weight (model u) (u.pos/(20000:ℝ))) 0 :=
  discrepancy_bound hg all_windows h s

set_option maxHeartbeats 1400000 in
structure Remaining : Prop where
  localFactors : Center.FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  fixed : Tree.Density.Input
  square : SquareInput

set_option maxHeartbeats 1400000 in
theorem existence (hg : PrimitiveGRH) (h : Remaining) : Existence :=
  Bridge.result hg ⟨h.localFactors,h.diagonal,h.differences,h.fixed,all_windows,h.square⟩

end
end R124.Paper.Transfer
end

-- R124Port.CompanionBranch
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
theorem subs (b : y ≤ Gain.mu) : band T.N T.d η y ⊆ mainBand T := by
  intro i e
  obtain ⟨w,l,u,v⟩ := (mem_band T.sample.big).mp e
  exact (mem_band T.sample.big).mpr ⟨w,l,u,v.trans b⟩

set_option maxHeartbeats 1000000 in
theorem strip (h : T.ξ ≤ η) (a : η ≤ y) (b : y ≤ Gain.mu) :
    T.topCount y = T.topCount η - ∑ p ∈ band T.N T.d η y, T.C {p} p := by
  rw [Sample.topCount,Sample.topCount,T.desc ∅ _,T.desc ∅ _,T.root_band b,T.root_band ημ]
  have w := band_split T.sample.big T.d h a (fun p => T.C {p} p)
  simp only [insert_empty_eq]
  linarith only [w]

set_option maxHeartbeats 1000000 in
theorem loss_sum (T : Sample) (b : y ≤ Gain.mu) :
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
    (t : T.e=T.ξ^3) (v : η ≤ 1/2-6*α) (p : 0 < α) (a : η ≤ y) (b : y ≤ Gain.mu) :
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
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionKnot
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1000000 in
theorem primary_cut :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N → ∀ y : ℝ, η ≤ y → y ≤ Gain.mu →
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
def cap (u : Model.Input) (k : Model.Knot) := min (fraction u k) Gain.mu
set_option maxHeartbeats 1000000 in
def upper (k : Model.Knot) : ℝ := (k.stop:ℝ)/10^13

variable {u : Model.Input} {k : Model.Knot} {α : ℝ}

set_option maxHeartbeats 1000000 in
theorem cap_ok (m : u ∈ Model.models) (h : k ∈ u.nodes) :
    η ≤ fraction u k ∧ η ≤ cap u k ∧ cap u k ≤ Gain.mu := by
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
  have f := root_identity ep l ημ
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
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionTest
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
  hit := s.marks (band N s.a.d ξ Gain.mu)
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
end R124.Paper.Tree.Companion
end

-- R124Port.CompanionCharge
section
namespace R124.Paper.Tree.Companion
open Finset Filter Curve Curve.Grid Marks Sift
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
  filter_upwards [density_uniform t (by positivity : 0 < ξ^3/4/M),
    eventually_ge_atTop 4] with N h n
  intro s b
  have v : |Sift.volume N s.a.ij 1 * Cube.density (table s.a ξ) g -
    constant/ξ*s.a.K| ≤ ξ^3/4/M*(s.a.K+1) := h _ s.a.key s.a.side _ s.a.x s.a.y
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
end R124.Paper.Tree.Companion
end
