import Conjectures.Goldbach.LinnikThreeUnconditional.Waves01

-- R124Port.WedgeBound
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {N t k M L : ℕ} {I J : Finset ℕ} {f g : ℕ → ℂ} {v A : ℝ} {b : Prop}

set_option maxHeartbeats 1050000 in
def LocalBound (N k M : ℕ) (A : ℝ) (b : Prop) (I : Finset ℕ) (f : ℕ → ℂ) :=
  ∀ w : ℝ, |w| ≤ (N:ℝ)^k → ‖measureBlock I f w‖ ≤ A * capsule b M w

set_option maxHeartbeats 1050000 in
theorem price_gate (p : 4 ≤ N) (s : GoodBox N M I) (r : GoodBox N L J)
    (u : M*L ≤ t) (d : 1 ≤ A) (h : LocalBound N (k+15) M A b I f)
    (l : LocalBound N (k+15) L A b J g) (w : |v| ≤ (N:ℝ)^k) :
    ‖wedge I J f g v (gate N M L t)‖ ≤ 3*A^2*(12*(1+Real.log (slots N))*capsule b t v) := by
  have m : (1:ℝ) ≤ M := by exact_mod_cast s.1
  have q : (1:ℝ) ≤ L := by exact_mod_cast r.1
  have nn : 0 < N := by omega
  have z := geo (show 0 < slots N by unfold slots; positivity)
    (show limit N M L t ≤ 2*slots N from cutoff_le _ _) v b (Nat.cast_nonneg (α:=ℝ) t)
  have d' := zero_lt_one.trans_le d
  rw [factor _ _ _ _ _ _ (fun _ hd => (mem_Ioc.mp (s.mem hd)).1)
    (fun _ hn => (mem_Ioc.mp (r.mem hn)).1)]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left z (by positivity)))
  simp only [mul_sum]
  refine sum_le_sum fun i hi => (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have y := shifted p w hi hj
  rw [norm_mul,norm_mul,cphase,osc_norm,mul_one,norm_mul]
  have e := mul_le_mul (h _ y) (l _ y) (norm_nonneg _)
    (mul_nonneg d'.le (simple _ _ (by positivity) _))
  set a := ‖coef _ _ _‖
  have a' : 0 ≤ a := norm_nonneg _
  calc
    _ ≤ a*(A*capsule b M (hop v i j)*(A*capsule b L (hop v i j))) :=
      mul_le_mul_of_nonneg_left e a'
    _ = a*A^2*(capsule b M (hop v i j)*capsule b L (hop v i j)) := by ring
    _ ≤ a*A^2*(3*capsule b t (hop v i j)) :=
      mul_le_mul_of_nonneg_left (product m q (by exact_mod_cast u) _ _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1050000 in
theorem restricted (p : 4 ≤ N) (e : t ≤ N) (s : GoodBox N M I) (r : GoodBox N L J)
    (d : 1 ≤ A) (h : LocalBound N (k+15) M A b I f)
    (l : LocalBound N (k+15) L A b J g) (hf : Bounded N N f) (hg : Bounded N N g)
    (w : |v| ≤ (N:ℝ)^k) :
    ‖wedge I J f g v (cutPair t)‖ ≤ 600*(1+Real.log N)*A^2*capsule b t v := by
  have nw : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have x := Real.log_nonneg nw
  have a := simple _ v (Nat.cast_nonneg (α:=ℝ) t) b
  by_cases u : M*L ≤ t
  · have e' := square_err p e s r hf hg v
    rw [norm_sub_rev] at e'
    have l' := price_gate p s r u d h l w
    have c := at_least (show (1:ℝ) ≤ t by exact_mod_cast (Nat.mul_pos s.1 r.1).trans_le u) b v
    simp only [slots,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at l'
    have o := one_le_pow₀ (n:=2) d
    have z := one_le_mul_of_one_le_of_one_le o c
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add e' l').trans (by
      linarith only [z,mul_nonneg x (show 0 ≤ A^2*capsule b t v by positivity)]))
  have q : wedge I J f g v (cutPair t) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have b' : ¬ i*j ≤ t := fun y => u ((Nat.mul_le_mul (s.2 i hi).1 (r.2 j hj).1).trans y)
    simp [cutPair,b']
  rw [q,norm_zero];positivity

end
end R124.Paper.Wedge
end

-- R124Port.WedgeConv
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1050000 in
def conv (f g : ℕ → ℂ) (n : ℕ) := ∑ d ∈ n.divisors, f d * g (n/d)
set_option maxHeartbeats 1050000 in
def initial (f : ℕ → ℂ) (v : ℝ) (t : ℕ) := measureBlock (box t) f v
set_option maxHeartbeats 1050000 in
def InitialBound (N k : ℕ) (A : ℝ) (b : Prop) (f : ℕ → ℂ) :=
  ∀ t : ℕ, t ≤ N → ∀ w : ℝ, |w| ≤ (N:ℝ)^k → ‖initial f w t‖ ≤ A * capsule b t w

variable {N k t q n d : ℕ} {f g : ℕ → ℂ} {A : ℝ}
set_option maxHeartbeats 1050000 in
theorem tw_conv (f g : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    tw (conv f g) χ = conv (tw f χ) (tw g χ) := by
  funext n
  simp only [tw,conv,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have h : χ (n:ZMod q) = χ d * χ (n/d : ℕ) := by
    rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  rw [h];ring

set_option maxHeartbeats 1050000 in
theorem child_mem (hn : n ∈ box t) (hd : d ∈ n.divisors) : d ∈ box t ∧ n/d ∈ box t := by
  obtain ⟨a,b⟩ := mem_Icc.mp hn
  have dn := (Nat.mem_divisors.mp hd).1
  have l := Nat.le_of_dvd a dn
  have p := Nat.pos_of_mem_divisors hd
  exact ⟨mem_Icc.mpr ⟨p,l.trans b⟩,mem_Icc.mpr ⟨Nat.div_pos l p,(Nat.div_le_self _ _).trans b⟩⟩

set_option maxHeartbeats 1050000 in
theorem prefix_conv (f g : ℕ → ℂ) (v : ℝ) (t : ℕ) :
    initial (conv f g) v t = wedge (box t) (box t) f g v (cutPair t) := by
  let T := ((box t) ×ˢ (box t)).filter (fun x => x.1*x.2 ≤ t)
  have eq : wedge (box t) (box t) f g v (cutPair t) =
      ∑ x ∈ T, f x.1 * g x.2 * tone v (x.1*x.2) := by
    rw [wedge,← sum_product',show T = _ from rfl,sum_filter]
    simp [cutPair,ite_mul]
  rw [eq,initial,measureBlock]
  simp only [conv,sum_mul]
  rw [sum_sigma']
  refine sum_bij' (fun x _ => (x.2,x.1/x.2)) (fun y _ => ⟨y.1*y.2,y.1⟩)
    (fun ⟨n,d⟩ h => ?_) (fun ⟨d,i⟩ h => ?_) (fun ⟨n,d⟩ h => ?_) (fun ⟨d,i⟩ h => ?_)
    (fun ⟨n,d⟩ h => ?_)
  · obtain ⟨hn,hd⟩ := mem_sigma.mp h
    exact mem_filter.mpr ⟨mem_product.mpr (child_mem hn hd),
      (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).le.trans (mem_Icc.mp hn).2⟩
  · obtain ⟨hi,e⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_product.mp hi
    have p : 0 < d*i := Nat.mul_pos (mem_Icc.mp a).1 (mem_Icc.mp b).1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨p,e⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,p.ne'⟩⟩
  · dsimp
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp h).2).1]
  · dsimp
    rw [Nat.mul_div_cancel_left _ (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).1).1]
  dsimp
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp h).2).1]

set_option maxHeartbeats 1050000 in
theorem bounded_conv (a : 0 ≤ A) (w : Bounded N A f) (z : Bounded N A g)
    (h : ∀ q : ℕ, 0 < q → q ≤ N → (#q.divisors:ℝ) ≤ A) : Bounded N (A^3) (conv f g) := by
  intro n hn
  obtain ⟨p,m⟩ := mem_Ioc.mp hn
  apply (norm_sum_le _ _).trans
  have y (d : ℕ) (hd : d ∈ n.divisors) : ‖f d*g (n/d)‖ ≤ A*A := by
    have j := child_mem (mem_Icc.mpr ⟨p,m⟩ : n ∈ box N) hd
    rw [box_ioc] at j
    rw [norm_mul];exact mul_le_mul (w _ j.1) (z _ j.2) (norm_nonneg _) a
  refine (sum_le_card_nsmul _ _ _ y).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h _ p m) (by positivity : 0 ≤ A*A)).trans_eq (by ring)

end
end R124.Paper.Wedge
end

-- R124Port.WedgeSection
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1050000 in
def edge (t i : ℕ) := min (2^i-1) t
set_option maxHeartbeats 1050000 in
def sectionAt (t i : ℕ) := Ioc (edge t i) (edge t (i+1))
set_option maxHeartbeats 1050000 in
def last (t : ℕ) := Nat.log 2 t + 1

set_option maxHeartbeats 1050000 in
theorem edge_le (t i : ℕ) : edge t i ≤ edge t (i+1) := by
  unfold edge;rw [pow_succ];omega

set_option maxHeartbeats 1050000 in
theorem split_at (t : ℕ) (F : ℕ → ℂ) :
    ∑ n ∈ box t, F n = ∑ i ∈ range (last t), ∑ n ∈ sectionAt t i, F n := by
  let W (i : ℕ) := ∑ n ∈ Ioc 0 (edge t i), F n
  have u (i : ℕ) : ∑ n ∈ sectionAt t i, F n = W (i+1) - W i :=
    eq_sub_of_add_eq' (sum_Ioc_consecutive F (Nat.zero_le _) (edge_le t i))
  simp_rw [u]
  rw [sum_range_sub]
  have e : edge t (last t) = t := by
    have r : t < 2^(last t) := Nat.lt_pow_succ_log_self (by decide) t
    unfold edge;omega
  simp [W,e,show edge t 0 = 0 by simp [edge],box_ioc]

set_option maxHeartbeats 1050000 in
theorem split_wedge (t : ℕ) (f g : ℕ → ℂ) (v : ℝ) (G : ℕ → ℕ → ℂ) :
    wedge (box t) (box t) f g v G =
      ∑ i ∈ range (last t), ∑ j ∈ range (last t),
        wedge (sectionAt t i) (sectionAt t j) f g v G := by
  unfold wedge
  rw [split_at]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=range (last t)) (t:=sectionAt t i)]
  exact sum_congr rfl fun d _ => split_at _ _

variable {N k M t a x : ℕ} {f : ℕ → ℂ} {A : ℝ} {b : Prop}
set_option maxHeartbeats 1050000 in
theorem boxed (l : t ≤ N) (i : ℕ) : GoodBox N (2^i) (sectionAt t i) := by
  refine ⟨by positivity,fun d hd => ?_⟩
  obtain ⟨p,y⟩ := mem_Ioc.mp hd
  unfold edge at p y;rw [pow_succ] at y;omega

set_option maxHeartbeats 1050000 in
theorem initial_sub (h : a ≤ x) (f : ℕ → ℂ) (v : ℝ) :
    measureBlock (Ioc a x) f v = initial f v x - initial f v a := by
  simp only [initial,measureBlock,box_ioc]
  apply eq_sub_of_add_eq'
  exact sum_Ioc_consecutive _ (Nat.zero_le _) h

set_option maxHeartbeats 1050000 in
theorem interval_bound (h : InitialBound N k A b f) (a₀ : 0 ≤ A)
    (p : a ≤ x) (r : x ≤ N) (e : x ≤ 2*M) : LocalBound N k M (4*A) b (Ioc a x) f := by
  intro v hv
  rw [initial_sub p]
  refine (norm_sub_le _ _).trans ((add_le_add (h _ r _ hv) (h _ (p.trans r) _ hv)).trans ?_)
  have e₁ := twice (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) x)
    (by exact_mod_cast e) b v
  have e₂ := mono (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_le.mpr p) b v
  linarith only [mul_le_mul_of_nonneg_left e₁ a₀,mul_le_mul_of_nonneg_left e₂ a₀]

set_option maxHeartbeats 1050000 in
theorem local_bound (h : InitialBound N k A b f) (a : 0 ≤ A) (l : t ≤ N) (i : ℕ) :
    LocalBound N k (2^i) (4*A) b (sectionAt t i) f := by
  apply interval_bound h a (edge_le _ _) ((min_le_right _ t).trans l)
  unfold edge;rw [pow_succ];omega

set_option maxHeartbeats 1050000 in
theorem all_boxes {g : ℕ → ℂ} (p : 4 ≤ N) (d : 1 ≤ A)
    (h : InitialBound N (k+15) A b f) (u : InitialBound N (k+15) A b g)
    (hf : Bounded N N f) (hg : Bounded N N g) :
    InitialBound N k (((last N : ℝ)^2)*(600*(1+Real.log N)*(4*A)^2)) b (conv f g) := by
  intro t l v hv
  rw [prefix_conv,split_wedge]
  have q := zero_le_one.trans d
  have x (i : ℕ) (_ : i ∈ range (last t)) (j : ℕ) (_ : j ∈ range (last t)) :=
    restricted p l (boxed l i) (boxed l j) (by linarith only [d] : 1 ≤ 4*A)
      (local_bound h q l i) (local_bound u q l j) hf hg hv
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun i hi =>
    (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ (x _ hi))).trans ?_)
  simp only [nsmul_eq_mul,card_range]
  rw [← mul_assoc,← sq,← mul_assoc]
  have h₁ := simple _ v (Nat.cast_nonneg (α:=ℝ) t) b
  have h₂ := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : 1 ≤ (N:ℝ))
  have n : last t ≤ last N := Nat.add_le_add_right (Nat.log_mono_right l) _
  gcongr

end
end R124.Paper.Wedge
end

-- R124Port.WedgeRegular
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1050000 in
abbrev Seq := ℕ → ℕ → ℂ

set_option maxHeartbeats 1050000 in
def Checks (N k : ℕ) (A : ℝ) (f : ℕ → ℂ) :=
  Bounded N A f ∧
    ∀ q : ℕ, 0 < q → q ≤ N → ∀ χ : DirichletCharacter ℂ q,
      InitialBound N k A (χ=1) (tw f χ)

set_option maxHeartbeats 1050000 in
def Regular (F : Seq) := ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
  ∀ᶠ N : ℕ in atTop, Checks N k (cost N ε) (F N)

variable {ε A B : ℝ} {N k q : ℕ} {f g : ℕ → ℂ} {F G : Seq}

set_option maxHeartbeats 1050000 in
theorem Checks.weaken (h : Checks N k A f) (a : A ≤ B) : Checks N k B f :=
  ⟨fun _ w => (h.1 _ w).trans a,fun q p l χ t ht v hv =>
    (h.2 q p l χ t ht v hv).trans (mul_le_mul_of_nonneg_right a (simple _ _ (by positivity) _))⟩

set_option maxHeartbeats 1050000 in
theorem bounded_tw (h : Bounded N A f) (χ : DirichletCharacter ℂ q) : Bounded N A (tw f χ) := by
  intro n hn
  rw [tw,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (h _ hn)

set_option maxHeartbeats 1050000 in
theorem reduce (j : ℕ) (_a : ε ≤ 1) (e : 0 < ε)
    (h : ∀ᶠ N : ℕ in atTop, Checks N k (cost N ε^j) (F N))
    {δ : ℝ} (d : ε*j ≤ δ) :
    ∀ᶠ N : ℕ in atTop, Checks N k (cost N δ) (F N) := by
  filter_upwards [h,basic e] with N y r
  apply y.weaken
  rw [cost,cost,← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by linarith [r.1])) d

set_option maxHeartbeats 1050000 in
theorem ready (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 8 ≤ N ∧ 160000 ≤ cost N ε ∧
      (last N:ℝ) ≤ cost N ε ∧ 1+Real.log N ≤ cost N ε ∧
      ∀ q : ℕ, 0 < q → q ≤ N → (#q.divisors:ℝ) ≤ cost N ε := by
  filter_upwards [basic e, Dispersion.logSaving 1 e (by norm_num : (0:ℝ)<2),card_d e] with N n g c
  simp only [pow_one] at g
  rw [← cost] at g
  have v := n.2.1
  refine ⟨n.1,v,?_,by linarith,c⟩
  unfold last;push_cast;linarith [n.2.2]

set_option maxHeartbeats 1050000 in
theorem Regular.conv (a : Regular F) (b : Regular G) : Regular (fun n => Wedge.conv (F n) (G n)) := by
  intro δ d k
  let ε := min 1 (δ/6)
  have e : 0 < ε := by unfold ε;positivity
  have i : ε ≤ 1 := min_le_left _ _
  apply reduce 6 i e _ (by norm_num;linarith [show ε ≤ δ/6 from min_le_right _ _])
  filter_upwards [a _ e (k+15),b _ e (k+15),ready e] with N h l y
  obtain ⟨n,hA,z,w,g⟩ := y
  have m : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have r : 1 ≤ cost N ε := by linarith
  have u := zero_lt_one.trans_le r
  refine ⟨fun x hx => (bounded_conv u.le h.1 l.1 g _ hx).trans (pow_le_pow_right₀ r (by decide)),?_⟩
  intro q p qn χ t ht v hv
  rw [tw_conv]
  have hf : Bounded N N (tw (F N) χ) :=
    fun _ x => (bounded_tw h.1 χ _ x).trans (cost_le m i)
  have hg : Bounded N N (tw (G N) χ) :=
    fun _ x => (bounded_tw l.1 χ _ x).trans (cost_le m i)
  refine (all_boxes (by omega) r (h.2 q p qn χ) (l.2 q p qn χ) hf hg _ ht _ hv).trans
    (mul_le_mul_of_nonneg_right ?_ (simple _ _ (by positivity) _))
  have p' := Real.log_nonneg m
  calc
    _ ≤ (cost N ε)^2 * (600*cost N ε*(4*cost N ε)^2) := by gcongr
    _ = 9600*(cost N ε)^5 := by ring
    _ ≤ cost N ε*(cost N ε)^5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1050000 in
theorem Regular.has (a : Regular F) (e : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    Bounded N (cost N ε) (F N) ∧ ∀ q : ℕ, 0 < q → q ≤ N → HasTwists N q (cost N ε) (F N) := by
  have d : 0 < ε/2 := by positivity
  filter_upwards [a _ d 5, basic d] with N h u
  have r : cost N ε = cost N (ε/2)^2 := by
    rw [cost,cost,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have y : 4 ≤ cost N (ε/2) := by linarith [u.2.1]
  have p : 0 ≤ cost N (ε/2) := by linarith
  have z : 4*cost N (ε/2) ≤ cost N ε := by rw [r,sq];gcongr
  have g := h.weaken (show cost N (ε/2) ≤ cost N ε by linarith)
  refine ⟨g.1,fun q v w χ => ⟨bounded_tw g.1 χ,?_⟩⟩
  intro M t _ mt tm tn x hx
  exact (interval_bound (h.2 _ v w χ) p mt tn tm _ hx).trans
    (mul_le_mul_of_nonneg_right z (simple _ _ (by positivity) _))

end
end R124.Paper.Wedge
end

-- R124Port.WedgeAbel
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1050000 in
def startSum (f : ℕ → ℂ) (t : ℕ) := ∑ i ∈ range t, f i

set_option maxHeartbeats 1050000 in
theorem drop_last (f : ℕ → ℂ) (u : ℕ → ℝ) (t : ℕ) :
    ∑ n ∈ range t, (u n:ℂ)*f n =
      (∑ n ∈ range t, ((u n:ℂ)-u (n+1)) * startSum f (n+1)) + u t * startSum f t := by
  induction t with
  | zero => simp [startSum]
  | succ t h =>
    rw [sum_range_succ,sum_range_succ (f:=fun n => ((u n:ℂ)-u (n+1))*startSum f (n+1)),h,
      show startSum f (t+1)=startSum f t+f t from sum_range_succ f t]
    ring

set_option maxHeartbeats 1050000 in
theorem positive_sum (f : ℕ → ℂ) (u : ℕ → ℝ) (p : ∀ n, 0 ≤ u n)
    (h : Antitone u) {t : ℕ} {B : ℝ} (a : ∀ j, j ≤ t → ‖startSum f j‖ ≤ B) :
    ‖∑ n ∈ range t, (u n:ℂ)*f n‖ ≤ u 0*B := by
  rw [drop_last]
  have g : ∑ n ∈ range t, (u n-u (n+1)) = u 0-u t := by
    simpa [neg_sub,← sum_neg_distrib] using congrArg Neg.neg (sum_range_sub u t)
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (∑ n ∈ range t, (u n-u (n+1))*B) + u t*B := by
        refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)) ?_
        · have z := sub_nonneg.mpr (h (show n ≤ n+1 by omega))
          rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z]
          exact mul_le_mul_of_nonneg_left (a _ (mem_range.mp hn)) z
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p t)]
        exact mul_le_mul_of_nonneg_left (a _ le_rfl) (p t)
    _ = _ := by rw [← sum_mul,g];ring

set_option maxHeartbeats 1050000 in
def ilWeight (n : ℕ) := (Real.log (max 2 n:ℕ))⁻¹

set_option maxHeartbeats 1050000 in
theorem ilWeight_pos (n : ℕ) : 0 ≤ ilWeight n := by
  have h : (1:ℝ)< (max 2 n:ℕ) := by exact_mod_cast (show 1 < max 2 n by omega)
  exact (inv_pos.mpr (Real.log_pos h)).le

set_option maxHeartbeats 1050000 in
theorem ilWeight_anti : Antitone ilWeight := by
  intro m n h
  have d (j : ℕ) : 1 < (max 2 j:ℕ) := by omega
  have x : 1 < ((max 2 m:ℕ):ℝ) := by exact_mod_cast d m
  have y : 1 < ((max 2 n:ℕ):ℝ) := by exact_mod_cast d n
  exact (inv_le_inv₀ (Real.log_pos y) (Real.log_pos x)).mpr
    (Real.log_le_log (by linarith) (by exact_mod_cast max_le_max_left 2 h))

set_option maxHeartbeats 1050000 in
theorem ilWeight_two : ilWeight 0 ≤ 2 := by
  norm_num [ilWeight]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [Real.log_two_gt_d9]

open Goldbach GoldbachSmoothing
open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 1050000 in
theorem exact_coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) (h : n ≤ 1) :
    Twist.coeff χ v n = 0 := by
  have a : Λ n = 0 := by interval_cases n <;> simp
  simp [Twist.coeff,twistedCoefficient,a]

set_option maxHeartbeats 1050000 in
theorem strip_zero_one (f : ℕ → ℂ) (h : ∀ n, n ≤ 1 → f n = 0) (t : ℕ) :
    ∑ n ∈ Ioc 1 t, f n = ∑ n ∈ range (t+1), f n := by
  by_cases ht : 1 ≤ t
  · rw [← Ico_add_one_add_one_eq_Ioc,sum_Ico_eq_sub _ (Nat.add_le_add_right ht 1)]
    simp [sum_range_succ,h 1 le_rfl,h 0 (by omega)]
  have r : t = 0 := by omega
  simp [r,h]

set_option maxHeartbeats 1050000 in
theorem prime_remove {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ) (t : ℕ) :
    ‖(∑ n ∈ box t, Twist.prime χ v n) -
      ∑ n ∈ range (t+1), (ilWeight n:ℂ)*Twist.coeff χ v n‖ ≤
    (t.sqrt:ℝ)*Nat.log 2 t := by
  have h : ∑ n ∈ box t, Twist.prime χ v n = ∑ n ∈ Ioc 1 t, Twist.prime χ v n := by
    refine (sum_subset (fun n hn => mem_Icc.mpr ⟨(mem_Ioc.mp hn).1.le,(mem_Ioc.mp hn).2⟩) ?_).symm
    intro n hn hu
    have p : ¬n.Prime := fun x => hu (mem_Ioc.mpr ⟨x.one_lt,(mem_Icc.mp hn).2⟩)
    simp [Twist.prime,p]
  rw [h,← strip_zero_one _ (fun n hn => mul_eq_zero_of_right _ (exact_coeff χ v n hn))]
  have r (n : ℕ) (hn : n ∈ Ioc 1 t) : (ilWeight n:ℂ) = Twist.il n := by
    rw [ilWeight,max_eq_right (show 2 ≤ n from (mem_Ioc.mp hn).1)];rfl
  simpa only [sum_congr rfl (fun n hn => congrArg (· * Twist.coeff χ v n) (r n hn))] using
    Twist.remove le_rfl (le_refl t) χ v

end
end R124.Paper.Wedge
end

-- R124Port.WedgePrime
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Goldbach GoldbachSmoothing
variable {N k q t n : ℕ} {v A : ℝ}

set_option maxHeartbeats 1050000 in
theorem large_height [NeZero q] (y : 8 ≤ N) (u : 1 ≤ Real.log N)
    (h : q ≤ N) (hv : |v| ≤ (N:ℝ)^k) (m : 1 ≤ n) (l : n ≤ N) :
    Twist.height q v n ≤ (k+4 : ℝ)*Real.log N := by
  have z : (8:ℝ) ≤ N := by exact_mod_cast y
  have b : (1:ℝ) ≤ N := by linarith
  have r := one_le_pow₀ (n:=k) b
  have f : (1:ℝ)+|v| ≤ 2*(N:ℝ)^k := by linarith
  have a : 2*Twist.Q q v*n ≤ (N:ℝ)^(k+3) := by
    unfold Twist.Q
    calc
      _ ≤ 2 * (2*(N:ℝ)*(2*(N:ℝ)^k)) * N := by gcongr
      _ = 8*((N:ℝ)^k*N^2) := by ring
      _ ≤ N*((N:ℝ)^k*N^2) := by gcongr
      _ = _ := by ring
  have w := NeZero.pos q
  have s := Real.log_le_log (by unfold Twist.Q; positivity) a
  rw [Real.log_pow] at s
  unfold Twist.height
  push_cast at s
  linarith only [s,u]

set_option maxHeartbeats 1050000 in
theorem pole_bound {x : ℝ} (a : 0 < x) (v : ℝ) :
    ‖Twist.primitive v x‖ ≤ 2*(x/(1+|v|)) := by
  have r : 1 ≤ ‖1+Twist.iv v‖ := by simpa [Twist.iv] using Complex.abs_re_le_norm (1+Twist.iv v)
  have w : |v| ≤ ‖1+Twist.iv v‖ := by simpa [Twist.iv] using Complex.abs_im_le_norm (1+Twist.iv v)
  rw [Twist.primitive,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos a,Complex.add_re,
    Complex.one_re,Twist.iv_re,add_zero,Real.rpow_one,← mul_div_assoc,div_le_div_iff₀ (by linarith) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left r a.le,mul_le_mul_of_nonneg_left w a.le]

set_option maxHeartbeats 1050000 in
theorem lambda (hg : Center.PrimitiveGRH) {ε : ℝ} (e : 0 < ε) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N → ∀ χ : DirichletCharacter ℂ q,
      ∀ t : ℕ, t ≤ N → ∀ v : ℝ, |v| ≤ (N:ℝ)^k →
      ∀ j : ℕ, j ≤ t+1 → ‖startSum (Twist.coeff χ v) j‖ ≤ cost N ε*capsule (χ=1) t v := by
  obtain ⟨D,p,h⟩ := Twist.sharp hg
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [basic e,lt.eventually_ge_atTop 1,
    Dispersion.logSaving 2 e (by positivity : 0 < D*(k+4:ℝ)^2)] with N y l w
  intro q pq hq χ t ht v hv j hj
  have z : 2 ≤ cost N ε := by linarith [y.2.1]
  have r : 0 ≤ cost N ε := by linarith
  have g := simple _ v (Nat.cast_nonneg (α:=ℝ) t) (χ=1)
  by_cases a : j ≤ 2
  · rw [startSum,sum_eq_zero (fun x hx => exact_coeff χ v x (by have := mem_range.mp hx;omega)),norm_zero]
    positivity
  have : NeZero q := ⟨pq.ne'⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have n₀ : 2 ≤ n := by omega
  have c : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have er := large_height y.1 l hq hv (show 1 ≤ n by omega) (by omega)
  have i := Twist.height_one q v c
  have b : D*√(n:ℝ)*Twist.height q v n^2 ≤ cost N ε * √(n:ℝ) := by
    calc
      _ ≤ D*√(n:ℝ)*((k+4:ℝ)*Real.log N)^2 := by gcongr
      _ = D*(k+4:ℝ)^2 * Real.log N^2 * √(n:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right w (by positivity)
  refine (norm_le_norm_sub_add _ _).trans
    ((add_le_add ((h q χ v n n₀).trans b) le_rfl).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mono (Nat.cast_nonneg (α:=ℝ) n)
    (show (n:ℝ) ≤ t by exact_mod_cast (show n ≤ t by omega)) (χ=1) v) r)
  unfold capsule principalFlag
  rw [mul_add]
  apply add_le_add le_rfl
  split
  · rw [one_mul]
    exact (pole_bound (zero_lt_one.trans_le c) v).trans
      (mul_le_mul_of_nonneg_right z (by positivity))
  simp

set_option maxHeartbeats 1050000 in
def primes : Seq := fun _ n => if n.Prime then 1 else 0

set_option maxHeartbeats 1050000 in
theorem prime_equal (χ : DirichletCharacter ℂ q) (v : ℝ) (N t : ℕ) :
    initial (tw (primes N) χ) v t = ∑ n ∈ box t, Twist.prime χ v n := by
  unfold initial measureBlock
  refine sum_congr rfl fun n _ => ?_
  by_cases p : n.Prime <;> simp [tw,primes,Twist.prime,p,tone]

set_option maxHeartbeats 1050000 in
theorem regular_primes (hg : Center.PrimitiveGRH) : Regular primes := by
  intro δ d k
  let ε := min 1 (δ/2)
  have e : 0 < ε := by unfold ε; positivity
  apply reduce 2 (min_le_left _ _) e _ (by norm_num; linarith [show ε ≤ δ/2 from min_le_right _ _])
  filter_upwards [lambda hg e k,basic e] with N r h
  have z : 3 ≤ cost N ε := by linarith [h.2.1]
  have y : 1 ≤ cost N ε^2 := by nlinarith
  have c : 0 ≤ cost N ε := by linarith
  refine ⟨fun i _ => ?_,fun q p qn χ t ht v hv => ?_⟩
  · unfold primes
    split
    · rw [norm_one];exact y
    rw [norm_zero];positivity
  have : NeZero q := ⟨p.ne'⟩
  have m := positive_sum _ _ ilWeight_pos ilWeight_anti (r _ p qn χ _ ht _ hv)
  have s := simple _ v (Nat.cast_nonneg (α:=ℝ) t) (χ=1)
  have a : (t.sqrt:ℝ) ≤ capsule (χ=1) t v := by
    refine le_trans ?_ (root_le (Nat.cast_nonneg (α:=ℝ) t) _ _)
    apply Real.le_sqrt_of_sq_le
    rw [pow_two];exact_mod_cast Nat.sqrt_le t
  have b : (Nat.log 2 t:ℝ) ≤ cost N ε := by
    have w : (Nat.log 2 t:ℝ) ≤ Nat.log 2 N := by exact_mod_cast Nat.log_mono_right ht
    linarith [h.2.2]
  rw [prime_equal]
  apply (norm_le_norm_sub_add _ _).trans
  refine (add_le_add (prime_remove χ v t) m).trans ?_
  have j := mul_le_mul a b (by positivity) s
  linarith only [j,mul_le_mul_of_nonneg_right ilWeight_two (mul_nonneg c s),
    mul_le_mul_of_nonneg_right z (mul_nonneg c s)]

end
end R124.Paper.Wedge
end

-- R124Port.WedgeLinear
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {F G : Seq} {N t k q : ℕ} {b : Prop} {A : ℝ}

set_option maxHeartbeats 1050000 in
theorem Regular.congr (h : Regular F)
    (u : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ N → F N n = G N n) : Regular G := by
  intro ε e k
  filter_upwards [h _ e k,u] with N y w
  refine ⟨fun n hn => ?_,fun q p l χ t ht v hv => ?_⟩
  · obtain ⟨a,c⟩ := mem_Ioc.mp hn
    rw [← w _ a c];exact y.1 _ hn
  have r : initial (tw (G N) χ) v t = initial (tw (F N) χ) v t := by
    unfold initial measureBlock
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨a,c⟩ := mem_Icc.mp hn
    simp only [tw,w _ a (c.trans ht)]
  rw [r]
  exact y.2 _ p l χ _ ht _ hv

set_option maxHeartbeats 1050000 in
theorem square_cost {ε : ℝ} (N : ℕ) : cost N (ε/2)^2 = cost N ε := by
  rw [cost,cost,← Real.rpow_mul_natCast (by positivity)]
  norm_num

set_option maxHeartbeats 1050000 in
def Slow (a : ℕ → ℂ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ‖a N‖ ≤ cost N ε

set_option maxHeartbeats 1050000 in
theorem constant (a : ℂ) : Slow (fun _ => a) := by
  intro ε e
  exact ((tendsto_rpow_atTop e).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _

set_option maxHeartbeats 1050000 in
theorem log_slow : Slow (fun N => (Real.log N:ℂ)) := by
  intro ε e
  filter_upwards [Dispersion.logSaving 1 e zero_lt_one,eventually_ge_atTop 1] with N h n
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast n))]
  simpa only [pow_one,one_mul,cost] using h

set_option maxHeartbeats 1050000 in
theorem Regular.scale (h : Regular F) {a : ℕ → ℂ} (v : Slow a) : Regular (fun N n => a N * F N n) := by
  intro ε e k
  have d : 0 < ε/2 := by positivity
  filter_upwards [h _ d k,v _ d] with N y w
  have u := (norm_nonneg _).trans w
  rw [← square_cost,sq]
  refine ⟨fun n hn => ?_,fun q p l χ t ht x hx => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul w (y.1 _ hn) (norm_nonneg _) u
  simp only [initial,measureBlock,tw,mul_assoc,← mul_sum]
  rw [norm_mul]
  refine mul_le_mul w ?_ (norm_nonneg _) u
  simpa only [initial,measureBlock,tw,mul_assoc] using y.2 q p l χ t ht x hx

set_option maxHeartbeats 1050000 in
theorem Regular.times (h : Regular F) (a : ℂ) : Regular (fun N n => a * F N n) :=
  h.scale (constant a)

set_option maxHeartbeats 1050000 in
theorem Regular.add (h : Regular F) (v : Regular G) : Regular (fun N n => F N n + G N n) := by
  intro ε e k
  have d : 0 < ε/2 := by positivity
  filter_upwards [h _ d k,v _ d k,basic d] with N y w u
  have p : cost N (ε/2)+cost N (ε/2) ≤ cost N ε := by
    rw [← square_cost (ε:=ε)]
    nlinarith [u.2.1]
  refine ⟨fun n hn => (norm_add_le _ _).trans ((add_le_add (y.1 _ hn) (w.1 _ hn)).trans p),
    fun q r l χ t ht x hx => ?_⟩
  simp only [initial,measureBlock,tw,add_mul,sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add (y.2 q r l χ t ht x hx)
    (w.2 q r l χ t ht x hx)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right p (simple _ _ (by positivity) _)

set_option maxHeartbeats 1050000 in
theorem Regular.sub (h : Regular F) (v : Regular G) : Regular (fun N n => F N n - G N n) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (v.times (-1))

set_option maxHeartbeats 1050000 in
theorem zero_regular : Regular (fun _ _ => 0) := by
  intro ε e k
  filter_upwards [basic e] with N h
  have z : 0 ≤ cost N ε := by linarith [h.2.1]
  refine ⟨by intro i _;simpa,fun q p l χ t ht x hx => ?_⟩
  simp only [initial,measureBlock,tw,zero_mul,sum_const_zero,norm_zero]
  exact mul_nonneg z (simple _ _ (by positivity) _)

set_option maxHeartbeats 1050000 in
theorem many {ι : Type*} (I : Finset ι) (f : ι → Seq) (h : ∀ i ∈ I, Regular (f i)) :
    Regular (fun N n => ∑ i ∈ I, f i N n) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero_regular
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

set_option maxHeartbeats 1050000 in
theorem Regular.cut (h : Regular F) (r : ℕ → ℕ → Prop)
    (p : ∀ N : ℕ, ∀ i j : ℕ, 0 < i → i ≤ j → r N j → r N i) :
    Regular (fun N n => if r N n then F N n else 0) := by
  intro ε e k
  filter_upwards [h _ e k,basic e] with N y z
  have g : 0 ≤ cost N ε := by linarith [z.2.1]
  refine ⟨fun n hn => ?_,fun q a l χ t ht x hx => ?_⟩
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
  exact (y.2 _ a l χ _ (it.trans ht) _ hx).trans (mul_le_mul_of_nonneg_left
    (mono (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_le.mpr it) _ _) g)

set_option maxHeartbeats 1050000 in
theorem Regular.after (h : Regular F) (r : ℕ → ℕ → Prop)
    (p : ∀ N : ℕ, ∀ i j : ℕ, 0 < i → i ≤ j → r N i → r N j) :
    Regular (fun N n => if r N n then F N n else 0) := by
  apply (h.sub (h.cut (fun N n => ¬r N n) (fun N i j a b => mt (p N i j a b)))).congr
  exact Eventually.of_forall fun N n _ _ => by by_cases v : r N n <;>simp [v]

end
end R124.Paper.Wedge
end

-- R124Port.WedgeSmooth
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {F G : Seq} {N t k q : ℕ} {b : Prop} {A : ℝ}

set_option maxHeartbeats 1050000 in
def extAtom (f : ℕ → ℂ) (v : ℝ) (n : ℕ) := if 0 < n then f n*tone v n else 0
set_option maxHeartbeats 1050000 in
theorem to_range (f : ℕ → ℂ) (v : ℝ) (t : ℕ) :
    initial f v t = startSum (extAtom f v) (t+1) := by
  have e : (range (t+1)).filter (fun i => 0 < i) = box t := by
    ext i; simp only [mem_filter,mem_range,box,mem_Icc];omega
  simp only [initial,measureBlock,startSum,extAtom,← sum_filter,e]

set_option maxHeartbeats 1050000 in
theorem Regular.inverse (h : Regular F) :
    Regular (fun N n => (ilWeight n:ℂ)*F N n) := by
  intro ε e k
  have d : 0 < ε/2 := by positivity
  filter_upwards [h _ d k,basic d] with N y z
  have a : 2 ≤ cost N (ε/2) := by linarith [z.2.1]
  have c := (show 0 ≤ (2:ℝ) by norm_num).trans a
  rw [← square_cost (ε:=ε),sq]
  refine ⟨fun n hn => ?_,fun q p l χ t ht v hv => ?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ilWeight_pos _)]
    exact mul_le_mul ((ilWeight_anti (Nat.zero_le _)).trans (ilWeight_two.trans a))
      (y.1 _ hn) (norm_nonneg _) c
  have g := simple _ v (Nat.cast_nonneg (α:=ℝ) t) (χ=1)
  let f := extAtom (tw (F N) χ) v
  have bound (j : ℕ) (hj : j ≤ t+1) :
      ‖startSum f j‖ ≤ cost N (ε/2)*capsule (χ=1) t v := by
    cases j with
    | zero => simp only [startSum,range_zero,sum_empty,norm_zero];positivity
    | succ j =>
      have r : j ≤ t := by omega
      dsimp only [f]
      rw [← to_range]
      exact (y.2 _ p l χ j (r.trans ht) _ hv).trans (mul_le_mul_of_nonneg_left
        (mono (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_le.mpr r) _ _) c)
  have i := positive_sum f _ ilWeight_pos ilWeight_anti bound
  rw [to_range,mul_assoc]
  have b : extAtom (tw (fun n => (ilWeight n:ℂ)*F N n) χ) v =
      fun n => (ilWeight n:ℂ) * f n := by
    funext n
    simp [f,extAtom,tw,mul_ite,mul_assoc]
  rw [b]
  exact i.trans (mul_le_mul_of_nonneg_right (ilWeight_two.trans a) (by positivity))

set_option maxHeartbeats 1050000 in
def unit : Seq := fun _ n => if n=1 then 1 else 0
set_option maxHeartbeats 1050000 in
theorem regular_unit : Regular unit := by
  intro ε e k
  filter_upwards [basic e] with N y
  have a : 1 ≤ cost N ε := by linarith [y.2.1]
  have c := zero_le_one.trans a
  refine ⟨fun n hn => ?_,fun q p l χ t ht v hv => ?_⟩
  · unfold unit
    split <;>simp only [norm_one,norm_zero] <;>assumption
  have g := simple _ v (Nat.cast_nonneg (α:=ℝ) t) (χ=1)
  have b := tone_norm (show 0 < 1 by omega) v
  simp only [initial,measureBlock,tw,unit,ite_mul,zero_mul,one_mul,sum_ite_eq',Nat.cast_one,map_one]
  split
  · next ht =>
    rw [b]
    exact one_le_mul_of_one_le_of_one_le a
      (at_least (by exact_mod_cast (mem_Icc.mp ht).2 : (1:ℝ) ≤ t) (χ=1) v)
  rw [norm_zero];positivity

open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 1050000 in
def mangoldt : Seq := fun _ n => (Λ n:ℂ)
set_option maxHeartbeats 1050000 in
theorem regular_mangoldt (hg : Center.PrimitiveGRH) : Regular mangoldt := by
  intro ε e k
  filter_upwards [lambda hg e k,Dispersion.logSaving 1 e zero_lt_one] with N r h
  refine ⟨fun n hn => ?_, fun q p l χ t ht v hv => ?_⟩
  · have g := mem_Ioc.mp hn
    rw [mangoldt,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log
      (by have := g.1;positivity) (Nat.cast_le.mpr g.2)).trans (by simpa [cost] using h))
  have w : extAtom (tw (mangoldt N) χ) v = Twist.coeff χ v := by
    funext n
    by_cases z : 0 < n
    · simp only [extAtom,ite_eq_left z,tw,mangoldt,tone,Twist.coeff,GoldbachSmoothing.twistedCoefficient,Pi.mul_apply]
      ring
    rw [extAtom,ite_eq_right z,exact_coeff χ v _ (by omega)]
  rw [to_range,w]
  exact r _ p l χ t ht _ hv _ le_rfl

end
end R124.Paper.Wedge
end

-- R124Port.WedgeWheel
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Model
open scoped ArithmeticFunction.vonMangoldt

variable {M q N d n : ℕ}

set_option maxHeartbeats 1050000 in
theorem all_factors (p : 0 < n) :
    rough N M q n ↔ ∀ l : ℕ, l.Prime → l ∣ n → N^q < l^M := by
  constructor
  · rintro (rfl|⟨_,a⟩) l hl h
    · exact (hl.not_dvd_one h).elim
    exact a.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hl.two_le h) _)
  intro h
  by_cases a : n=1
  · exact Or.inl a
  exact Or.inr ⟨p,h _ (Nat.minFac_prime a) (Nat.minFac_dvd _)⟩

set_option maxHeartbeats 1050000 in
theorem both (a : 0 < d) (b : 0 < n) :
    rough N M q (d*n) ↔ rough N M q d ∧ rough N M q n := by
  rw [all_factors (Nat.mul_pos a b),all_factors a,all_factors b]
  exact ⟨fun h => ⟨fun _ p v => h _ p (dvd_mul_of_dvd_left v _),
    fun _ p v => h _ p (dvd_mul_of_dvd_right v _)⟩,
    fun h _ p v => (p.dvd_mul.mp v).elim (h.1 _ p) (h.2 _ p)⟩

set_option maxHeartbeats 1050000 in
theorem split_factors (hn : 0 < n) (hd : d ∈ n.divisors) :
    rough N M q n ↔ rough N M q d ∧ rough N M q (n/d) := by
  have dh := (Nat.mem_divisors.mp hd).1
  have p := Nat.pos_of_mem_divisors hd
  have r := both (N:=N) (M:=M) (q:=q) p (Nat.div_pos (Nat.le_of_dvd hn dh) p)
  rwa [Nat.mul_div_cancel' dh] at r

set_option maxHeartbeats 1050000 in
theorem rough_big (a : n ≠ 1) (h : rough N M q n) : N^q < n^M := by
  obtain ⟨p,w⟩ := h.resolve_left a
  exact w.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd p (Nat.minFac_dvd _)) _)

set_option maxHeartbeats 1050000 in
theorem spare {F : Seq} (s : ∀ N n : ℕ, F N n ≠ 0 → IsPrimePow n ∧ ¬n.Prime)
    (a : ∀ N n : ℕ, ‖F N n‖ ≤ Λ n) : Regular F := by
  intro ε e k
  have z : 0 < ε/2 := by positivity
  filter_upwards [basic z,Dispersion.logSaving 1 z zero_lt_one] with N h r
  have c : 1 ≤ cost N (ε/2) := by linarith [h.2.1]
  have p := zero_lt_one.trans_le c
  have y (n : ℕ) (v : 0 < n) (l : n ≤ N) : ‖F N n‖ ≤ cost N (ε/2) :=
    (a _ _).trans (ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log
      (by positivity) (Nat.cast_le.mpr l)).trans (by simpa [Minor.cost] using r)))
  rw [← square_cost (ε:=ε)]
  refine ⟨fun n hn => (y _ (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2).trans (by nlinarith),
    fun q b l χ t ht v _ => ?_⟩
  let I := (box t).filter (fun i => F N i ≠ 0)
  have d : I ⊆ highPowers t := by
    intro i hi
    obtain ⟨w,z⟩ := mem_filter.mp hi
    exact mem_highPowers (mem_Icc.mp w).2 (s _ _ z).1 (s _ _ z).2
  have z' : (#I:ℝ) ≤ capsule (χ=1) t v * cost N (ε/2) := by
    have o : #I ≤ Nat.sqrt t * Nat.log 2 t := (card_le_card d).trans (by
      unfold highPowers;exact card_image_le.trans_eq (by rw [card_product,card_box,card_box]))
    apply (Nat.cast_le.mpr o).trans
    rw [Nat.cast_mul]
    have i : (t.sqrt:ℝ) ≤ capsule (χ=1) t v := by
      refine le_trans ?_ (root_le (Nat.cast_nonneg (α:=ℝ) t) _ _)
      apply Real.le_sqrt_of_sq_le
      rw [pow_two];exact_mod_cast Nat.sqrt_le t
    have j : (Nat.log 2 t:ℝ) ≤ cost N (ε/2) := by
      have w : (Nat.log 2 t:ℝ) ≤ Nat.log 2 N := by exact_mod_cast Nat.log_mono_right ht
      linarith [h.2.2]
    exact mul_le_mul i j (by positivity) (simple _ _ (by positivity) _)
  have eq : initial (tw (F N) χ) v t = measureBlock I (tw (F N) χ) v := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hu
    have x : F N i=0 := by by_contra ne; exact hu (mem_filter.mpr ⟨hi,ne⟩)
    simp [x,tw]
  rw [eq]
  have o (i : ℕ) (hi : i ∈ I) : ‖tw (F N) χ i * tone v i‖ ≤ cost N (ε/2) := by
    obtain ⟨u,m⟩ := mem_Icc.mp (mem_filter.mp hi).1
    rw [norm_mul,tone_norm u,mul_one,tw,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (y _ u (m.trans ht))
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ o).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right z' p.le).trans_eq (by ring)

set_option maxHeartbeats 1050000 in
def wheel (M q : ℕ) : Seq := fun N n => if rough N M q n then (Λ n:ℂ) else 0
set_option maxHeartbeats 1050000 in
def bigWheel (M q : ℕ) : Seq := fun N n => if N^q < n^M then (Λ n:ℂ) else 0

set_option maxHeartbeats 1050000 in
theorem regular_wheel (hg : Center.PrimitiveGRH) (M q : ℕ) : Regular (wheel M q) := by
  have t : Regular (bigWheel M q) := by
    apply ((regular_mangoldt hg).after (fun N n => N^q < n^M)
      (fun _ _ _ _ h v => v.trans_le (Nat.pow_le_pow_left h _))).congr
    exact Eventually.of_forall fun N n _ _ => by by_cases v : N^q < n^M <;>simp [v,bigWheel,mangoldt]
  have d : Regular (fun N n => wheel M q N n-bigWheel M q N n) := by
    apply spare
    · intro N n h
      have s : Λ n ≠ 0 := by
        intro a;apply h;simp [wheel,bigWheel,a]
      refine ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.mp s,fun p => h ?_⟩
      have w : rough N M q n ↔ N^q < n^M := by simp [rough,p.ne_one,p.pos,p.minFac_eq]
      simp [wheel,bigWheel,w]
    intro N n
    have y := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
    unfold wheel bigWheel
    split_ifs <;> simp [abs_of_nonneg y,y]
  apply (d.add t).congr
  exact Eventually.of_forall fun _ _ _ _ => by abel

end
end R124.Paper.Wedge
end

-- R124Port.WedgeDeriv
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Model
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
variable {M q N d n j : ℕ}

set_option maxHeartbeats 1050000 in
def Law (a : ℕ → ℂ) (z : ℂ) := a 1 = 1 ∧ ∀ n : ℕ, 0 < n →
  (Real.log n:ℂ) * a n = z * ∑ d ∈ n.divisors, (Λ d:ℂ) * a (n/d)

set_option maxHeartbeats 1050000 in
theorem simple_law : Law (fun _ => 1) 1 := by
  refine ⟨rfl,fun n _ => ?_⟩
  simp only [mul_one,one_mul,← Complex.ofReal_sum,ArithmeticFunction.vonMangoldt_sum]

set_option maxHeartbeats 1050000 in
def mob (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)

set_option maxHeartbeats 1050000 in
theorem mob_law : Law mob (-1) := by
  refine ⟨by simp [mob], fun n h => ?_⟩
  have v : ∀ i : ℕ, 0 < i → ∑ d ∈ i.divisors,
      (ArithmeticFunction.moebius d:ℝ) * Real.log d = -Λ i :=
    fun _ _ => ArithmeticFunction.sum_moebius_mul_log_eq
  have eq := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp v n h
  rw [Nat.sum_divisorsAntidiagonal' (fun i d => (ArithmeticFunction.moebius i : ℝ) * -Λ d)] at eq
  have o := congrArg Complex.ofReal eq
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_intCast] at o
  rw [mul_comm,mob,← o,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  unfold mob;ring

set_option maxHeartbeats 1050000 in
def filtered (M q : ℕ) (a : ℕ → ℂ) : Seq :=
  fun N n => if rough N M q n then a n else 0
set_option maxHeartbeats 1050000 in
def stage (M q j : ℕ) (a : ℕ → ℂ) : Seq :=
  fun N n => if n^M ≤ (N^q)^j then filtered M q a N n else 0

set_option maxHeartbeats 1050000 in
theorem descend (_p : 0 < n) (u : n^M ≤ (N^q)^(j+1))
    (hd : d ∈ n.divisors) (l : N^q < d^M) : (n/d)^M ≤ (N^q)^j := by
  have m := (Nat.mem_divisors.mp hd).1
  have e : d^M*(n/d)^M ≤ N^q*(N^q)^j := by
    rw [← mul_pow,Nat.mul_div_cancel' m,← pow_succ']
    exact u
  exact Nat.le_of_mul_le_mul_left
    (e.trans (Nat.mul_le_mul_right _ l.le)) (by have := Nat.pos_of_mem_divisors hd;positivity)

set_option maxHeartbeats 1050000 in
theorem factor_eq {a : ℕ → ℂ} (p : 0 < n) (u : n^M ≤ (N^q)^(j+1))
    (hd : d ∈ n.divisors) :
    wheel M q N d*stage M q j a N (n/d) =
      (if rough N M q n then (Λ d:ℂ)*a (n/d) else 0) := by
  by_cases x : d=1
  · simp [wheel,x]
  simp only [split_factors p hd,wheel]
  by_cases h : rough N M q d
  · rw [ite_eq_left h,stage,ite_eq_left (descend p u hd (rough_big x h))]
    simp [filtered,h,mul_ite]
  simp [h]

set_option maxHeartbeats 1050000 in
theorem chain {a : ℕ → ℂ} {z : ℂ} (h : Law a z)
    (p : 0 < n) (u : n^M ≤ (N^q)^(j+1)) :
    (Real.log n:ℂ)*filtered M q a N n =
    z * conv (wheel M q N) (stage M q j a N) n := by
  unfold conv
  rw [sum_congr rfl (fun d hd => factor_eq (a:=a) p u (d:=d) (hd:d ∈ n.divisors))]
  by_cases r : rough N M q n
  · simpa only [filtered,ite_eq_left r] using h.2 n p
  simp [filtered,r]

set_option maxHeartbeats 1050000 in
theorem step_stage {a : ℕ → ℂ} {z : ℂ} (h : Law a z) (y : 0 < N)
    (p : 0 < n) :
    stage M q (j+1) a N n = unit N n +
      (if n^M ≤ (N^q)^(j+1) then
        z * ((ilWeight n:ℂ)*conv (wheel M q N) (stage M q j a N) n) else 0) := by
  by_cases e : n=1
  · have w : 1 ≤ (N^q)^(j+1) := Nat.one_le_pow _ _ (by positivity)
    simp [stage,e,unit,filtered,rough,h.1,w,conv,wheel]
  have g : 2 ≤ n := by omega
  simp only [unit,ite_eq_right e,zero_add]
  by_cases u : n^M ≤ (N^q)^(j+1)
  · rw [stage,ite_eq_left u,ite_eq_left u,mul_left_comm,← chain h p u,← mul_assoc]
    have a' : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [ilWeight,max_eq_right g,← Complex.ofReal_mul,inv_mul_cancel₀ a'.ne',Complex.ofReal_one,one_mul]
  rw [stage,ite_eq_right u,ite_eq_right u]

end
end R124.Paper.Wedge
end

-- R124Port.WedgeFiltered
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Model
variable {M q : ℕ}

set_option maxHeartbeats 1050000 in
theorem regular_stage (hg : Center.PrimitiveGRH) {a : ℕ → ℂ} {z : ℂ} (h : Law a z)
    (m : 0 < M) (q j : ℕ) : Regular (stage M q j a) := by
  induction j with
  | zero =>
    apply regular_unit.congr
    refine Eventually.of_forall fun N n p _ => ?_
    by_cases e : n=1
    · simp [unit,e,stage,filtered,rough,h.1]
    have y : 1 < n^M := (one_pow M).symm.trans_lt
      ((Nat.pow_lt_pow_iff_left m.ne').mpr (show 1 < n by omega))
    simp [unit,e,stage,y.not_ge]
  | succ j h₁ =>
    have y := (((regular_wheel hg M q).conv h₁).inverse.times z).cut
      (fun N n => n^M ≤ (N^q)^(j+1)) (fun _ _ _ _ a b => (Nat.pow_le_pow_left a _).trans b)
    apply (regular_unit.add y).congr
    filter_upwards [eventually_gt_atTop 0] with N l
    intro n p _
    convert (step_stage (M:=M) (q:=q) (j:=j) h (N:=N) l p).symm using 1
    split_ifs <;>rfl

set_option maxHeartbeats 1050000 in
theorem regular_filtered (hg : Center.PrimitiveGRH) {a : ℕ → ℂ} {z : ℂ} (h : Law a z)
    (m : 0 < M) (b : 0 < q) : Regular (filtered M q a) := by
  apply (regular_stage hg h m q M).congr
  filter_upwards [eventually_gt_atTop 0] with N u
  intro n p l
  have y : N ≤ N^q := by simpa only [pow_one] using Nat.pow_le_pow_right u b
  exact ite_eq_left (Nat.pow_le_pow_left (l.trans y) _)

set_option maxHeartbeats 1050000 in
def plain (M q : ℕ) := filtered M q (fun _ => 1)
set_option maxHeartbeats 1050000 in
def signed (M q : ℕ) := filtered M q mob

set_option maxHeartbeats 1050000 in
theorem regular_plain (hg : Center.PrimitiveGRH) (m : 0 < M) (b : 0 < q) :
    Regular (plain M q) := regular_filtered hg simple_law m b

set_option maxHeartbeats 1050000 in
theorem regular_signed (hg : Center.PrimitiveGRH) (m : 0 < M) (b : 0 < q) :
    Regular (signed M q) := regular_filtered hg mob_law m b

set_option maxHeartbeats 1050000 in
def entryAt (u : Input) (j : ℕ) := ((u.g.getD j 0 : ℤ) : ℂ) / 10^7

set_option maxHeartbeats 1050000 in
def slotAt (u : Input) (j : ℕ) : Seq := fun N d =>
  if Nat.log N (d^u.M) = j then entryAt u j * signed u.M (firstQ u) N d else 0

set_option maxHeartbeats 1050000 in
def first (u : Input) : Seq := fun N d =>
  if d^u.M < N^u.H then entryAt u (Nat.log N (d^u.M)) * signed u.M (firstQ u) N d else 0

set_option maxHeartbeats 1050000 in
theorem regular_slot (hg : Center.PrimitiveGRH) (u : Input) (m : 0 < u.M)
    (b : 0 < firstQ u) (j : ℕ) : Regular (slotAt u j) := by
  have h := (regular_signed hg m b).times (entryAt u j)
  have a := h.cut (fun N n => Nat.log N (n^u.M) ≤ j)
    (fun _ _ _ _ x y => (Nat.log_mono_right (Nat.pow_le_pow_left x _)).trans y)
  have y := a.after (fun N n => j ≤ Nat.log N (n^u.M))
    (fun _ _ _ _ x y => y.trans (Nat.log_mono_right (Nat.pow_le_pow_left x _)))
  apply y.congr
  refine Eventually.of_forall fun N n _ _ => ?_
  unfold slotAt
  split_ifs <;>first | rfl | omega

set_option maxHeartbeats 1050000 in
theorem regular_first (hg : Center.PrimitiveGRH) (u : Input) (m : 0 < u.M)
    (b : 0 < firstQ u) : Regular (first u) := by
  apply (many (range u.H) (slotAt u) (fun j _ => regular_slot hg u m b j)).congr
  filter_upwards [eventually_gt_atTop 1] with N p
  intro d h _
  simp only [slotAt,sum_ite_eq,mem_range,first,Nat.log_lt_iff_lt_pow p
    (pow_ne_zero u.M h.ne')]

set_option maxHeartbeats 1050000 in
theorem powered {N p : ℕ} (m : 0 < M) :
    N^q < p^M ↔ (N:ℝ)^((q:ℝ)/M) < p := by
  have y : 0 < (M:ℝ) := by exact_mod_cast m
  rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) y,← Real.rpow_mul
    (Nat.cast_nonneg _), div_mul_cancel₀ _ y.ne',Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast Iff.rfl

end
end R124.Paper.Wedge
end

-- R124Port.WedgeActual
section
namespace R124.Paper.Wedge
open Minor Major Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Model Margins

set_option maxHeartbeats 1050000 in
def actual (u : Input) : Seq := fun N n => (Arcs.divisorPart u N n:ℂ)
set_option maxHeartbeats 1050000 in
def core (u : Input) : Seq := fun N => conv (first u N) (plain u.M (firstQ u) N)
set_option maxHeartbeats 1050000 in
def weightAt (u : Input) (N d : ℕ) := mob d * entryAt u (Nat.log N (d^u.M))

set_option maxHeartbeats 1050000 in
theorem row_member {u : Input} (h : u ∈ models) :
    0 < u.M ∧ 0 < firstQ u := by
  obtain ⟨p,hp,g,w,_,y,_⟩ := row_for_model h
  have a : 0 < t p := by unfold Margins.r δ at y;linarith
  rw [w] at a
  exact ⟨Nat.pos_of_ne_zero (fun z => by rw [z,Nat.cast_zero,div_zero] at a;exact lt_irrefl _ a),
    g.1 ▸ g.2.2.2⟩

set_option maxHeartbeats 1050000 in
theorem core_at (u : Input) {N n d : ℕ} (p : 0 < n) (hd : d ∈ n.divisors) :
    first u N d * plain u.M (firstQ u) N (n/d) =
      if rough N u.M (firstQ u) n then (if d^u.M < N^u.H then weightAt u N d else 0) else 0 := by
  simp only [first,plain,signed,filtered,weightAt,split_factors p hd]
  by_cases hd₀ : rough N u.M (firstQ u) d <;>
    by_cases ht : rough N u.M (firstQ u) (n/d) <;>
    by_cases e : d^u.M < N^u.H <;>simp [e,hd₀,ht,mul_comm]

set_option maxHeartbeats 1050000 in
theorem core_eq (u : Input) (N n : ℕ) (p : 0 < n) :
    (Real.log N:ℂ) * core u N n = actual u N n := by
  rw [core,conv,sum_congr rfl (fun d hd => core_at (N:=N) u p hd),actual,Arcs.divisorPart]
  by_cases y : rough N u.M (firstQ u) n
  · simp only [ite_eq_left y,divisorSum,sum_filter,Complex.ofReal_mul,Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    unfold weightAt mob entryAt
    split <;> push_cast <;>ring
  simp [y]

set_option maxHeartbeats 1050000 in
theorem regular_actual (hg : Center.PrimitiveGRH) {u : Input} (h : u ∈ models) :
    Regular (actual u) := by
  obtain ⟨a,b⟩ := row_member h
  apply (((regular_first hg u a b).conv (regular_plain hg a b)).scale log_slow).congr
  exact Eventually.of_forall fun N n p _ => core_eq u N n p

set_option maxHeartbeats 1050000 in
theorem actual_rough {u : Input} (h : u ∈ models) (N : ℕ) :
    Rough N ((N:ℝ)^((firstQ u:ℝ)/u.M)) (actual u N) := by
  intro n hn y d p a
  have q : rough N u.M (firstQ u) n := by
    by_contra m
    exact y (by simp [actual,Arcs.divisorPart,m])
  exact (powered (row_member h).1).mp ((all_factors (mem_Ioc.mp hn).1).mp q d p a)

set_option maxHeartbeats 1050000 in
theorem complete (hg : Center.PrimitiveGRH) {u : Input} (h : u ∈ models)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Complete N (Minor.cost N ε)
      ((N:ℝ)^((firstQ u:ℝ)/u.M)) (actual u N) := by
  filter_upwards [(regular_actual hg h).has e] with N y
  exact ⟨y.1,actual_rough h _,y.2⟩

set_option maxHeartbeats 1050000 in
theorem measure_twists (hg : Center.PrimitiveGRH) {u : Input} (h : u ∈ models)
    {ε : ℝ} (e : 0 < ε) (y : ε ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : ℝ) (s : Set ℝ), 0 < P → MeasurableSet s →
    (∀ x ∈ s, ¬arc N P x) → ∀ j : ℕ, 0 < j → j ≤ N → ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    Fejer.window s (part 0 N (actual u N)) j v ≤ Minor.cost N ε^12*
      (j+N*v+(N:ℝ)/P+(N:ℝ)/((N:ℝ)^((firstQ u:ℝ)/u.M))) := by
  filter_upwards [complete hg h e, Minor.restriction e y,eventually_gt_atTop 0] with N c r m
  intro P s p f g
  exact r _ _ P s c (by positivity) p f g

end
end R124.Paper.Wedge
end

-- R124Port.StopDirichlet
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open TypeOne

set_option maxHeartbeats 1250000 in
def free (N d : ℕ) (x : ℝ) := Major.dirichlet (N/d) (d*x)

variable {N d D : ℕ} {z : ℚ} {x : ℝ}

set_option maxHeartbeats 1250000 in
theorem trivial_free (N d : ℕ) (x : ℝ) : ‖free N d x‖ ≤ (N:ℝ)/d := by
  rw [free,Major.dirichlet_eq]
  refine (norm_sum_le _ _).trans (le_trans ?_ Nat.cast_div_le)
  simp [card_box]

set_option maxHeartbeats 1250000 in
theorem small_free (ap : Close z x D) (u : d ≤ D) (nz : rem z x d ≠ 0) (N : ℕ) :
    ‖free N d x‖ ≤ (z.den:ℝ) * (↑(rem z x d).natAbs : ℝ)⁻¹ := by
  have r : (1:ℝ) ≤ ↑(rem z x d).natAbs := by
    exact_mod_cast (show 1 ≤ (rem z x d).natAbs from Int.natAbs_pos.mpr nz)
  have b : (↑(rem z x d).natAbs:ℝ) ≤ 2*z.den*|d*x-round (d*x)| :=
    by linarith only [r,remainder_bound ap u]
  rw [← div_eq_mul_inv,le_div_iff₀ (by linarith),free]
  linarith only [mul_le_mul_of_nonneg_left b (norm_nonneg (Major.dirichlet (N/d) (d*x))),
    mul_le_mul_of_nonneg_left (Major.dirichlet_bound (N/d) (d*x)) (Nat.cast_nonneg (α:=ℝ) z.den)]

set_option maxHeartbeats 1250000 in
theorem exact_free (hi : D ≤ N) (z : ℚ) (x : ℝ) :
    ∑ u ∈ box D with rem z x u = 0, ‖free N u x‖ ≤
      ((N:ℝ)/z.den)*(1+Real.log N) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic N) (by positivity : (0:ℝ) ≤ N/z.den))
  rw [mul_sum]
  have k (u : ℕ) (h : u ∈ (box D).filter (fun u => rem z x u = 0)) :
      0 < u ∧ u ≤ N ∧ z.den ∣ u := by
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp m).1,(mem_Icc.mp m).2.trans hi,rem_zero z _ e⟩
  refine sum_push (fun u => u/z.den) ?_ ?_ ?_ (fun _ _ => by positivity)
  · intro u hu
    obtain ⟨l,t,j⟩ := k u hu
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l j) z.pos,(Nat.div_le_self _ _).trans t⟩
  · intro u hu v hv e
    exact rem_inj _ _ ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) e
  · intro u hu
    obtain ⟨_,_,j⟩ := k u hu
    rw [← div_eq_mul_inv, div_div, ← Nat.cast_mul,Nat.mul_div_cancel' j]
    exact trivial_free _ _ _

set_option maxHeartbeats 1250000 in
theorem residual_free (ap : Close z x D) (hi : z.den ≤ N) :
    ∑ u ∈ box D with rem z x u ≠ 0, ‖free N u x‖ ≤
      2*((D:ℝ)+z.den)*(1+Real.log N) := by
  let s := (univ : Finset Bool) ×ˢ (range (D/z.den+1) ×ˢ box N)
  let f := fun r : Bool × ℕ × ℕ => (z.den:ℝ)*(r.2.2:ℝ)⁻¹
  apply le_trans (b:=∑ r ∈ s, f r)
  · refine sum_push (addr z x) ?_ (fun _ _ _ _ e => addr_inj _ _ e) ?_ (fun _ _ => by unfold f; positivity)
    · intro u hu
      obtain ⟨m,e⟩ := mem_filter.mp hu
      have t := (mem_Icc.mp m).2
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_iff.mpr (Nat.div_le_div_right t)),mem_Icc.mpr ⟨Int.natAbs_pos.mpr e,
          (rem_upper ap t).trans hi⟩⟩⟩
    intro u hu
    exact small_free ap (mem_Icc.mp (mem_filter.mp hu).1).2 (mem_filter.mp hu).2 _
  simp only [s,f,sum_product,← mul_sum,sum_const,nsmul_eq_mul,card_range,card_univ,
    Fintype.card_bool,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  have k : ((↑(D/z.den:ℕ):ℝ)+1)*z.den ≤ (D:ℝ)+z.den := by
    rw [add_mul,one_mul]
    exact add_le_add_left (by exact_mod_cast Nat.div_mul_le_self D z.den) _
  have b : 0 ≤ 1+Real.log N := by
    have m : (1:ℝ) ≤ N := by exact_mod_cast z.pos.trans_le hi
    linarith [Real.log_nonneg m]
  have v := mul_le_mul_of_nonneg_left (harmonic N)
    (by positivity : (0:ℝ) ≤ 2*((↑(D/z.den:ℕ):ℝ)+1)*z.den)
  linarith only [v,mul_le_mul_of_nonneg_right k (show 0 ≤ 2*(1+Real.log N) by positivity)]

set_option maxHeartbeats 1250000 in
theorem large_den (n : 1 ≤ N) (capD : cap N ≤ D) (a : ¬arc N ((N:ℝ)^(0.48:ℝ)) x) :
    ∃ z : ℚ, Close z x D ∧ (z.den:ℝ) ≤ 2*D ∧ N/(z.den:ℝ) ≤ D := by
  have y := (cap_bounds n).1
  have c : 1 ≤ (D:ℝ) := y.trans capD
  obtain ⟨z,t,w⟩ := TypeOne.approx x (show (1:ℝ) ≤ 2*D by linarith)
  refine ⟨z,by unfold Close;linarith only [w],t,?_⟩
  have m : (0:ℝ) < N := by exact_mod_cast n
  have e : (N:ℝ)^(0.48:ℝ)*cap N=N := by
    rw [cap,← Real.rpow_add m,show (0.48:ℝ)+0.52=1 by norm_num,Real.rpow_one]
  have g : (N:ℝ)^(0.48:ℝ) < z.den := by
    by_contra! d
    apply a
    refine ⟨z.den,z.pos,d,z.num,?_⟩
    conv_lhs => rw [← e, mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    linarith only [w,mul_le_mul_of_nonneg_right capD (abs_nonneg (z.den*x-z.num))]
  rw [div_le_iff₀ (by exact_mod_cast z.pos : (0:ℝ)<z.den),mul_comm]
  exact e.symm.le.trans (mul_le_mul g.le capD (zero_le_one.trans y) (by positivity))

set_option maxHeartbeats 1250000 in
theorem one (n : 1 ≤ N) (capD : cap N ≤ D) (hi : 2*D ≤ N)
    (a : ¬arc N ((N:ℝ)^(0.48:ℝ)) x) :
    ∑ u ∈ box D, ‖free N u x‖ ≤ 7*D*(1+Real.log N) := by
  obtain ⟨z,ap,h,l⟩ := large_den n capD a
  rw [←sum_filter_add_sum_filter_not _ (fun u => rem z x u = 0)]
  apply (add_le_add (exact_free (show D ≤ N by omega) _ _)
    (residual_free ap ((show z.den ≤ 2*D by exact_mod_cast h).trans hi))).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [h,l])
    (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast n)))

end
end R124.Paper.Bridge
end

-- R124Port.StopPair
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {d n s m i : ℕ} {B R : ℝ}

set_option maxHeartbeats 1250000 in
def smooth (B : ℝ) (d : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → (p:ℝ) ≤ B
set_option maxHeartbeats 1250000 in
def good (B : ℝ) (d : ℕ) := Squarefree d ∧ smooth B d
set_option maxHeartbeats 1250000 in
def clean (B : ℝ) (n : ℕ) := n=1 ∨ B < n.minFac
set_option maxHeartbeats 1250000 in
def live (B : ℝ) (d n : ℕ) :=
  n ≠ 1 ∧ (n.minFac:ℝ) ≤ B ∧ (d=1 ∨ n.minFac < d.minFac)
set_option maxHeartbeats 1250000 in
def done (s m : ℕ) := m=1 ∨ s.minFac ≤ m.minFac
set_option maxHeartbeats 1250000 in
def next (n d : ℕ) := d*(n/d).minFac
set_option maxHeartbeats 1250000 in
def prev (s : ℕ) := s/s.minFac

set_option maxHeartbeats 1250000 in
theorem good_one (B : ℝ) : good B 1 :=
  ⟨squarefree_one,fun _ p h => (p.not_dvd_one h).elim⟩

set_option maxHeartbeats 1250000 in
theorem good_div (h : good B s) (a : d ∣ s) : good B d :=
  ⟨h.1.squarefree_of_dvd a,fun _ p v => h.2 _ p (dvd_trans v a)⟩

set_option maxHeartbeats 1250000 in
theorem least {p : ℕ} (a : p.Prime) (v : p ∣ n)
    (u : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) : n.minFac=p := by
  have b : n ≠ 1 := fun w => a.not_dvd_one (w ▸ v)
  exact le_antisymm (Nat.minFac_le_of_dvd a.two_le v)
    (u _ (Nat.minFac_prime b) (Nat.minFac_dvd _))

set_option maxHeartbeats 1250000 in
theorem live_step (l : live B d i) (g : good B d) :
    good B (d*i.minFac) ∧ (d*i.minFac).minFac=i.minFac ∧
    d.Coprime i.minFac := by
  let p := i.minFac
  have a : p.Prime := Nat.minFac_prime l.1
  have r (q : ℕ) (u : q.Prime) (v : q ∣ d) : p < q := by
    rcases l.2.2 with w|w
    · exact (u.not_dvd_one (w ▸ v)).elim
    exact w.trans_le (Nat.minFac_le_of_dvd u.two_le v)
  have cop : d.Coprime p := (a.coprime_iff_not_dvd.mpr (fun v => lt_irrefl _ (r _ a v))).symm
  refine ⟨⟨Nat.squarefree_mul_iff.mpr ⟨cop,g.1,a.squarefree⟩,?_⟩,
    least a (dvd_mul_left p d) ?_,cop⟩
  · intro q u v
    rcases u.dvd_mul.mp v with w|w
    · exact g.2 q u w
    rw [← (a.dvd_iff_eq u.ne_one).mp w];exact l.2.1
  intro q u v
  rcases u.dvd_mul.mp v with w|w
  · exact (r _ u w).le
  exact ((a.dvd_iff_eq u.ne_one).mp w).le

set_option maxHeartbeats 1250000 in
def children (B R : ℝ) (n : ℕ) :=
  n.divisors.filter (fun s => good B s ∧ s ≠ 1 ∧ (prev s:ℝ)<R ∧ done s (n/s))
set_option maxHeartbeats 1250000 in
def parents (B R : ℝ) (n : ℕ) :=
  n.divisors.filter (fun d => good B d ∧ (d:ℝ)<R ∧ live B d (n/d))

set_option maxHeartbeats 1250000 in
theorem up (w : d ∈ parents B R n) :
    next n d ∈ children B R n ∧ prev (next n d)=d ∧
      Wedge.mob (next n d) = - Wedge.mob d := by
  obtain ⟨a,g,r,l⟩ := mem_filter.mp w
  have f := Nat.dvd_of_mem_divisors a
  have u := Nat.minFac_prime l.1
  obtain ⟨h,k,c⟩ := live_step l g
  have j : next n d ∣ n := (Nat.dvd_div_iff_mul_dvd f).mp (Nat.minFac_dvd _)
  have e : prev (next n d)=d := by rw [prev,next,k,Nat.mul_div_cancel _ u.pos]
  refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨j,(Nat.mem_divisors.mp a).2⟩,h,
    fun y => u.not_dvd_one (y ▸ (show (n/d).minFac ∣ next n d from dvd_mul_left _ _)), by rw [e];exact r,?_⟩,
    e,?_⟩
  · rw [done,next,k,← Nat.div_div_eq_div_mul]
    by_cases b : n/d/(n/d).minFac=1
    · exact Or.inl b
    have m := Nat.minFac_prime b
    exact Or.inr (Nat.minFac_le_of_dvd m.two_le
      (dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd _))))
  unfold Wedge.mob next
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime c,
    ArithmeticFunction.moebius_apply_prime u]
  push_cast;ring

set_option maxHeartbeats 1250000 in
theorem prev_times (s : ℕ) : prev s * s.minFac=s := Nat.div_mul_cancel (Nat.minFac_dvd s)
set_option maxHeartbeats 1250000 in
theorem prev_dvd (s : ℕ) : prev s ∣ s := Nat.div_dvd_of_dvd (Nat.minFac_dvd s)
set_option maxHeartbeats 1250000 in
theorem prev_le (s : ℕ) : prev s ≤ s := Nat.div_le_self _ _

set_option maxHeartbeats 1250000 in
theorem down (w : s ∈ children B R n) :
    prev s ∈ parents B R n ∧ next n (prev s)=s := by
  obtain ⟨a,g,e,r,u⟩ := mem_filter.mp w
  have j := Nat.pos_of_mem_divisors a
  have w' := Nat.dvd_of_mem_divisors a
  have p := Nat.minFac_prime e
  have k := prev_dvd s
  have y : prev s ∈ n.divisors := Nat.mem_divisors.mpr
    ⟨dvd_trans k w',(Nat.mem_divisors.mp a).2⟩
  have eq : n/prev s = s.minFac*(n/s) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors y)
    rw [Nat.mul_div_cancel' (dvd_trans k w'),← mul_assoc,prev_times,Nat.mul_div_cancel' w']
  have v : s.minFac ∣ n/prev s := by rw [eq];apply dvd_mul_right
  have f : (n/prev s).minFac=s.minFac := by
    refine least p v fun l hl d => ?_
    rw [eq] at d
    rcases hl.dvd_mul.mp d with t|t
    · exact ((p.dvd_iff_eq hl.ne_one).mp t).le
    rcases u with t'|t'
    · exact (hl.not_dvd_one (t' ▸ t)).elim
    exact t'.trans (Nat.minFac_le_of_dvd hl.two_le t)
  refine ⟨mem_filter.mpr ⟨y,good_div g k,r,fun h => p.not_dvd_one (h ▸ v),?_,?_⟩,
    by rw [next,f,prev_times]⟩
  · rw [f];exact g.2 _ p (Nat.minFac_dvd _)
  rw [f]
  by_cases b : prev s=1
  · exact Or.inl b
  right
  have c : (prev s).Coprime s.minFac :=
    (Nat.squarefree_mul_iff.mp ((prev_times s).symm ▸ g.1 : Squarefree (prev s*s.minFac))).1
  have t := Nat.minFac_le_of_dvd (Nat.minFac_prime b).two_le (dvd_trans (Nat.minFac_dvd _) k)
  exact lt_of_le_of_ne t (fun m => (p.coprime_iff_not_dvd.mp c.symm)
    (by rw [m]; exact Nat.minFac_dvd _))

set_option maxHeartbeats 1250000 in
theorem cancel (B R : ℝ) (n : ℕ) :
    (∑ s ∈ children B R n, Wedge.mob s) + ∑ d ∈ parents B R n, Wedge.mob d = 0 := by
  apply eq_neg_iff_add_eq_zero.mp
  rw [← sum_neg_distrib]
  exact sum_bij' (fun s _ => prev s) (fun d _ => next n d)
    (fun _ h => (down h).1) (fun _ h => (up h).1)
    (fun _ h => (down h).2) (fun _ h => (up h).2.1)
    (fun _ h => by have z := (up (down h).1).2.2; rwa [(down h).2] at z)

end
end R124.Paper.Bridge
end

-- R124Port.StopCut
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {B R : ℝ} {n d : ℕ}
set_option maxHeartbeats 1250000 in
def inner (B R : ℝ) (d : ℕ) : ℂ := if good B d ∧ (d:ℝ)<R then Wedge.mob d else 0
set_option maxHeartbeats 1250000 in
def rim (B R : ℝ) (s : ℕ) : ℂ :=
  if good B s ∧ s ≠ 1 ∧ (prev s:ℝ)<R ∧ R ≤ (s:ℝ) then Wedge.mob s else 0
set_option maxHeartbeats 1250000 in
def guarded (B R : ℝ) (s m : ℕ) : ℂ := if done s m then rim B R s else 0

set_option maxHeartbeats 1250000 in
theorem live_iff (d₁ : d ≠ 1) (g : good B d) :
    live B d n ↔ ¬done d n := by
  have t := g.2 _ (Nat.minFac_prime d₁) (Nat.minFac_dvd _)
  simp only [live,done,d₁,false_or,not_or,not_le]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(Nat.cast_le.mpr h.2.le).trans t,h.2⟩⟩

set_option maxHeartbeats 1250000 in
theorem split_weight (j : 1 < R) (B : ℝ) (n d : ℕ) :
    inner B R d + guarded B R d (n/d) =
      (if d=1 then (if clean B n then (1:ℂ) else 0) else 0) +
      (if good B d ∧ d ≠ 1 ∧ (prev d:ℝ)<R ∧ done d (n/d) then Wedge.mob d else 0) +
      (if good B d ∧ (d:ℝ)<R ∧ live B d (n/d) then Wedge.mob d else 0) := by
  by_cases a : d=1
  · have c : live B 1 n ↔ ¬clean B n := by simp [live,clean]
    simp [inner,guarded,rim,a,c,good_one,j,Wedge.mob]
    split <;>simp_all
  by_cases g : good B d
  · by_cases r : (d:ℝ)<R
    · have y := lt_of_le_of_lt (Nat.cast_le.mpr (prev_le d)) r
      by_cases t : done d (n/d) <;>
        simp [inner,guarded,rim,a,g,r,y,live_iff a g,t,r.not_ge]
    by_cases t : done d (n/d) <;>
      simp [inner,guarded,rim,a,g,r,t,le_of_not_gt r]
  simp [inner,guarded,rim,a,g]

set_option maxHeartbeats 1250000 in
theorem stop (p : 0 < n) (j : 1 < R) (B : ℝ) :
    (if clean B n then (1:ℂ) else 0) =
      (∑ d ∈ n.divisors, inner B R d) + ∑ s ∈ n.divisors, guarded B R s (n/s) := by
  rw [←sum_add_distrib]
  simp_rw [split_weight j, sum_add_distrib]
  rw [sum_ite_eq', ite_eq_left (Nat.mem_divisors.mpr ⟨one_dvd n,p.ne'⟩),add_assoc,
    ← sum_filter,← sum_filter]
  exact (congrArg (fun b : ℂ => (if clean B n then (1:ℂ) else 0) + b) (cancel B R n)).trans
    (add_zero _) |>.symm

set_option maxHeartbeats 1250000 in
theorem plain_iff {N M q : ℕ} (p : 0 < n) (m : 0 < M) :
    clean ((N:ℝ)^((q:ℝ)/M)) n ↔ Model.rough N M q n := by
  rw [clean,← Wedge.powered m,Model.rough]
  constructor
  · rintro (a|b)
    · exact Or.inl a
    exact Or.inr ⟨p,b⟩
  exact fun h => h.imp_right And.right

set_option maxHeartbeats 1250000 in
theorem peel {N M q : ℕ} (p : 0 < n) (m : 0 < M) (j : 1 < R) :
    Wedge.plain M q N n =
      (∑ d ∈ n.divisors, inner ((N:ℝ)^((q:ℝ)/M)) R d) +
        ∑ s ∈ n.divisors, guarded ((N:ℝ)^((q:ℝ)/M)) R s (n/s) := by
  rw [←stop p j]
  simp only [Wedge.plain,Wedge.filtered,plain_iff p m]

set_option maxHeartbeats 1250000 in
theorem mob_bound (n : ℕ) : ‖Wedge.mob n‖ ≤ 1 := by
  rw [Wedge.mob,Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

set_option maxHeartbeats 1250000 in
theorem inner_bound (B R : ℝ) (d : ℕ) : ‖inner B R d‖ ≤ 1 := by
  unfold inner
  split
  · exact mob_bound d
  simp

set_option maxHeartbeats 1250000 in
theorem rim_bound (B R : ℝ) (d : ℕ) : ‖rim B R d‖ ≤ 1 := by
  unfold rim
  split
  · exact mob_bound d
  simp

set_option maxHeartbeats 1250000 in
theorem inner_limit (h : inner B R d ≠ 0) : (d:ℝ)<R := (of_not_not fun a => h (ite_eq_right (fun e => a e.2)))
set_option maxHeartbeats 1250000 in
theorem rim_limit (h : rim B R d ≠ 0) : R ≤ (d:ℝ) ∧ (d:ℝ) < R*B := by
  have t : good B d ∧ d ≠ 1 ∧ (prev d:ℝ)<R ∧ R ≤ (d:ℝ) := by
    by_contra e; exact h (ite_eq_right e)
  obtain ⟨g,v,e,r⟩ := t
  have p := Nat.minFac_prime v
  have a := g.2 _ p (Nat.minFac_dvd _)
  have c : (0:ℝ)< d.minFac := by exact_mod_cast p.pos
  refine ⟨r,?_⟩
  calc
    _ = (prev d:ℝ)*d.minFac := by exact_mod_cast (prev_times d).symm
    _ < R*d.minFac := mul_lt_mul_of_pos_right e c
    _ ≤ R*B := mul_le_mul_of_nonneg_left a ((Nat.cast_nonneg _).trans e.le)

end
end R124.Paper.Bridge
end

-- R124Port.StopCompare
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Dispersion
set_option maxHeartbeats 1250000 in
def width (N : ℕ) := 2*(N+2)
set_option maxHeartbeats 1250000 in
def modes (N : ℕ) := range (width N)
set_option maxHeartbeats 1250000 in
def left (N i a : ℕ) := wave (width N) a i
set_option maxHeartbeats 1250000 in
def right (N i b : ℕ) := conj (wave (width N) b i)
set_option maxHeartbeats 1250000 in
def kernel (N i : ℕ) := (∑ j ∈ range (N+2), wave (width N) j i)/(width N:ℂ)
set_option maxHeartbeats 1250000 in
def leWeight (a b : ℕ) : ℂ := if a ≤ b then 1 else 0

set_option maxHeartbeats 1250000 in
theorem width_pos (N : ℕ) : 0 < width N := by unfold width;omega
set_option maxHeartbeats 1250000 in
@[simp] theorem left_norm (N i a : ℕ) : ‖left N i a‖=1 := norm_wave _ _ _
set_option maxHeartbeats 1250000 in
@[simp] theorem right_norm (N i a : ℕ) : ‖right N i a‖=1 := by simp [right,norm_wave]

variable {N a b i : ℕ}
set_option maxHeartbeats 1250000 in
theorem compare_exact (h : a ≤ N+1) (g : b ≤ N+1) :
    (∑ i ∈ modes N, kernel N i * left N i a * right N i b) = leWeight a b := by
  have j (k : ℕ) (hk : k ∈ range (N+2)) :
      (∑ i ∈ modes N, wave (width N) k i / (width N:ℂ) * left N i a * right N i b) =
        if k+a=b then 1 else 0 := by
    have e (i : ℕ) : wave (width N) k i / (width N:ℂ) * left N i a * right N i b =
        (wave (width N) (k+a) i * conj (wave (width N) b i))/(width N:ℂ) := by
      have l : wave (width N) (k+a) i = wave (width N) k i * wave (width N) a i := by
        rw [wave,wave,wave,← Complex.exp_add];push_cast;congr 1;ring
      rw [l,left,right];ring
    have q := width_pos N
    have d : (width N:ℂ) ≠ 0 := by exact_mod_cast q.ne'
    have y := mem_range.mp hk
    simp_rw [e]
    rw [← sum_div,modes,ortho_wave q,Nat.mod_eq_of_lt (show k+a<width N by unfold width;omega),
      Nat.mod_eq_of_lt (show b<width N by unfold width;omega)]
    split <;>simp [d]
  simp only [kernel,sum_div,sum_mul]
  rw [sum_comm]
  refine (sum_congr rfl j).trans ?_
  by_cases w : a ≤ b
  · rw [leWeight,ite_eq_left w,sum_eq_single_of_mem (b-a) (mem_range.mpr (by omega))]
    · simp [Nat.sub_add_cancel w]
    intro y _ z
    exact ite_eq_right (by omega)
  rw [leWeight,ite_eq_right w]
  exact sum_eq_zero fun _ _ => ite_eq_right (by omega)

set_option maxHeartbeats 1250000 in
def sizeAt (N i : ℕ) := min i (width N-i)
set_option maxHeartbeats 1250000 in
def code (N i : ℕ) := (decide (2*i ≤ width N),sizeAt N i)
set_option maxHeartbeats 1250000 in
theorem code_inj {j : ℕ} (hi : i ∈ modes N) (hj : j ∈ modes N)
    (h : code N i=code N j) : i=j := by
  have u := mem_range.mp hi
  have v := mem_range.mp hj
  simp only [code,sizeAt,Prod.mk.injEq,decide_eq_decide] at h;omega

set_option maxHeartbeats 1250000 in
theorem kernel_ray (N i : ℕ) :
    kernel N i = Wedge.ray (N+2) ((i:ℝ)/width N) / (width N:ℂ) := by
  rw [kernel,Wedge.ray];congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sym_wave,wave,osc];push_cast;congr 1;ring

set_option maxHeartbeats 1250000 in
theorem kernel_bound (hi : i ∈ modes N) :
    ‖kernel N i‖ ≤ 2*((sizeAt N i:ℝ)+1)⁻¹ := by
  have p := width_pos N
  have r := mem_range.mp hi
  have q : (0:ℝ) < width N := by positivity
  have a : (sizeAt N i:ℝ) ≤ i := by exact_mod_cast (min_le_left i (width N-i))
  have b : (sizeAt N i:ℝ)+i ≤ width N := by
    exact_mod_cast (show sizeAt N i + i ≤ width N by unfold sizeAt; omega)
  let x : ℝ := (i:ℝ)/width N
  have w : (sizeAt N i:ℝ)/width N ≤ Fejer.gap x := by
    apply Wedge.away
    · rw [abs_of_nonneg (show 0 ≤ x by unfold x;positivity)]
      exact div_le_div_of_nonneg_right a q.le
    rw [abs_of_nonneg (show 0 ≤ x by unfold x;positivity),le_sub_iff_add_le]
    unfold x
    rw [← add_div]
    exact div_le_one_of_le₀ (by linarith) q.le
  have t := Wedge.ray_bound (N+2) x
  have l := norm_nonneg (Wedge.ray (N+2) x)
  have u := mul_le_mul_of_nonneg_right w l
  have d : ‖Wedge.ray (N+2) x‖ ≤ (width N:ℝ) :=
    (Wedge.ray_size _ _).trans (by exact_mod_cast (show N+2 ≤ width N by unfold width;omega))
  have e : 2*((sizeAt N i:ℝ)/width N)*‖Wedge.ray (N+2) x‖ ≤ 1 := by linarith only [t,u]
  rw [kernel_ray,norm_div,Complex.norm_natCast]
  change ‖Wedge.ray (N+2) x‖/(width N:ℝ) ≤ _
  field_simp at e ⊢
  linarith only [e,d,q]

set_option maxHeartbeats 1250000 in
theorem kernel_total (N : ℕ) :
    ∑ i ∈ modes N, ‖kernel N i‖ ≤ 4*(1+Real.log (width N)) := by
  let s := (univ : Finset Bool) ×ˢ box (width N)
  let f (a : Bool × ℕ) := 2*(a.2:ℝ)⁻¹
  refine le_trans (b:=∑ a ∈ s, f a) ?_ ?_
  · refine sum_push (fun i => ((code N i).1,sizeAt N i+1)) ?_ ?_ ?_ (fun _ _ => by unfold f;positivity)
    · intro i hi
      have e := mem_range.mp hi
      simp only [s,mem_product,mem_univ,true_and,box,mem_Icc,sizeAt];omega
    · intro i hi j hj y
      apply code_inj hi hj
      simp only [code,Prod.mk.injEq,add_left_inj] at y ⊢
      exact y
    intro i hi
    simpa only [f,Nat.cast_add,Nat.cast_one] using kernel_bound hi
  simp only [s,f,sum_product,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat]
  linarith only [TypeOne.harmonic (width N)]

end
end R124.Paper.Bridge
end

-- R124Port.StopConvert
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {n N d s : ℕ}

set_option maxHeartbeats 1250000 in
theorem interchange (n : ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ d ∈ n.divisors, ∑ s ∈ (n/d).divisors, F d s (n/d/s)) =
    ∑ k ∈ n.divisors, ∑ d ∈ k.divisors, F d (n/k) (k/d) := by
  let W (s k : ℕ) := ∑ d ∈ k.divisors, F d s (k/d)
  have e : ∑ s ∈ n.divisors, W s (n/s) = ∑ k ∈ n.divisors, W (n/k) k :=
    (Nat.sum_divisorsAntidiagonal W).symm.trans (Nat.sum_divisorsAntidiagonal' W)
  refine Eq.trans ?_ e
  unfold W
  rw [sum_sigma',sum_sigma']
  have x (v : Σ _ : ℕ, ℕ) (h : v ∈ n.divisors.sigma (fun i => (n/i).divisors)) :
      (⟨v.2,v.1⟩ : Σ _ : ℕ, ℕ) ∈ n.divisors.sigma (fun i => (n/i).divisors) := by
    obtain ⟨j,m⟩ := mem_sigma.mp h
    have p := Nat.dvd_of_mem_divisors j
    have z := (Nat.mem_divisors.mp j).2
    have y := Nat.dvd_of_mem_divisors m
    have c := dvd_trans y (Nat.div_dvd_of_dvd p)
    have u := Nat.pos_of_mem_divisors m
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨c,z⟩,Nat.mem_divisors.mpr
      ⟨(Nat.dvd_div_iff_mul_dvd c).mpr (by rw [mul_comm];exact (Nat.dvd_div_iff_mul_dvd p).mp y),
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero z) c) u).ne'⟩⟩
  refine sum_bij' (fun v _ => ⟨v.2,v.1⟩) (fun v _ => ⟨v.2,v.1⟩) x x (fun _ _ => rfl)
    (fun _ _ => rfl) (fun ⟨u,v⟩ _ => ?_)
  dsimp;rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm u]

set_option maxHeartbeats 1250000 in
def lead (u : Model.Input) (N d : ℕ) := (Real.log N:ℂ) * Wedge.first u N d
set_option maxHeartbeats 1250000 in
def shortCoeff (a : ℕ → ℂ) (B R : ℝ) (k : ℕ) := Wedge.conv a (inner B R) k
set_option maxHeartbeats 1250000 in
def longCoeff (a : ℕ → ℂ) (B R : ℝ) (k s : ℕ) :=
  ∑ d ∈ k.divisors, a d * guarded B R s (k/d)

set_option maxHeartbeats 1250000 in
theorem reduce_n {u : Model.Input} (p : 0 < n) (m : 0 < u.M) {B R : ℝ}
    (b : B = (N:ℝ)^((Model.firstQ u:ℝ)/u.M)) (j : 1 < R) :
    Wedge.actual u N n =
      (∑ k ∈ n.divisors, shortCoeff (lead u N) B R k) +
      ∑ k ∈ n.divisors, longCoeff (lead u N) B R k (n/k) := by
  rw [← Wedge.core_eq u N n p,Wedge.core,Wedge.conv,mul_sum]
  have y (d : ℕ) (hd : d ∈ n.divisors) :
      (Real.log N:ℂ)*(Wedge.first u N d*Wedge.plain u.M (Model.firstQ u) N (n/d)) =
      (∑ s ∈ (n/d).divisors, lead u N d*inner B R (n/d/s)) +
        ∑ s ∈ (n/d).divisors, lead u N d*guarded B R s (n/d/s) := by
    have r := Nat.div_pos (Nat.le_of_dvd p (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)
    rw [←mul_assoc,←mul_sum,←mul_sum,Nat.sum_div_divisors,
      ← mul_add,b,peel (N:=N) r m j]
    rfl
  rw [sum_congr rfl y,sum_add_distrib,
    interchange n (fun d _ i => lead u N d*inner B R i),
    interchange n (fun d s i => lead u N d*guarded B R s i)]
  rfl

set_option maxHeartbeats 1250000 in
theorem open_sum (N : ℕ) (F : ℕ → ℕ → ℂ) (x : ℝ) :
    (∑ n ∈ box N, (∑ k ∈ n.divisors, F k (n/k)) * osc n x) =
    ∑ k ∈ box N, ∑ s ∈ box (N/k), F k s * osc (↑(k*s:ℕ)) x := by
  simp only [sum_mul]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun v _ => ⟨v.2,v.1/v.2⟩) (fun v _ => ⟨v.1*v.2,v.1⟩)
    (fun ⟨n,k⟩ h => ?_) (fun ⟨k,s⟩ h => ?_) (fun ⟨n,k⟩ h => ?_) (fun ⟨k,s⟩ h => ?_)
    (fun ⟨n,k⟩ h => ?_)
  · obtain ⟨hn,hk⟩ := mem_sigma.mp h
    obtain ⟨a,b⟩ := Wedge.child_mem hn hk
    exact mem_sigma.mpr ⟨a,mem_Icc.mpr ⟨(mem_Icc.mp b).1,Nat.div_le_div_right (mem_Icc.mp hn).2⟩⟩
  · obtain ⟨hk,hs⟩ := mem_sigma.mp h
    have a := (mem_Icc.mp hk).1
    have y := Nat.mul_pos a (mem_Icc.mp hs).1
    have z := (Nat.le_div_iff_mul_le a).mp (mem_Icc.mp hs).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨y,(Nat.mul_comm k s).le.trans z⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,y.ne'⟩⟩
  · dsimp
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)]
  · dsimp
    rw [Nat.mul_div_cancel_left _ (mem_Icc.mp (mem_sigma.mp h).1).1]
  dsimp only
  have w : k ∣ n := Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
  rw [Nat.mul_div_cancel' w]

set_option maxHeartbeats 1250000 in
def low (N : ℕ) (a : ℕ → ℂ) (B R : ℝ) (x : ℝ) :=
  ∑ k ∈ box N, shortCoeff a B R k * free N k x
set_option maxHeartbeats 1250000 in
def high (N : ℕ) (a : ℕ → ℂ) (B R : ℝ) (x : ℝ) :=
  ∑ k ∈ box N, ∑ s ∈ box (N/k), longCoeff a B R k s * osc (↑(k*s:ℕ)) x

set_option maxHeartbeats 1250000 in
theorem separate {u : Model.Input} (m : 0 < u.M) {B R : ℝ}
    (b : B = (N:ℝ)^((Model.firstQ u:ℝ)/u.M)) (j : 1 < R) (x : ℝ) :
    part 0 N (Wedge.actual u N) x = low N (lead u N) B R x + high N (lead u N) B R x := by
  rw [part,←box_ioc]
  have h := sum_congr (s₁:=box N) rfl (fun n hn =>
    congrArg (fun v : ℂ => v * osc n x) (reduce_n (mem_Icc.mp hn).1 m b j))
  rw [h]
  simp only [add_mul,sum_add_distrib]
  rw [open_sum N (fun k _ => shortCoeff (lead u N) B R k) x,
    open_sum N (longCoeff (lead u N) B R) x]
  simp only [low,high,free,dilation,mul_sum]

end
end R124.Paper.Bridge
end

-- R124Port.StopDyad
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {N k Z s j : ℕ} {a : ℕ → ℂ} {B R : ℝ}

set_option maxHeartbeats 1250000 in
theorem vanish (a : ℕ → ℂ) (k : ℕ) (B R : ℝ) {s : ℕ} (h : rim B R s=0) :
    longCoeff a B R k s = 0 := by simp [longCoeff,guarded,h]

set_option maxHeartbeats 1250000 in
theorem decompose (N k : ℕ) (F : ℕ → ℂ) (f : F 1=0) :
    ∑ s ∈ box (N/k), F s =
    ∑ j ∈ range (Wedge.last N), ∑ s ∈ Fejer.dyad (2^j), leWeight s (N/k)*F s := by
  let K := Wedge.last N
  let A (m : ℕ) := ∑ s ∈ box m, leWeight s (N/k)*F s
  have e : A (2^K) = ∑ s ∈ box (N/k), F s := by
    have q : N/k ≤ 2^K := (Nat.div_le_self _ _).trans (Nat.lt_pow_succ_log_self (by decide) N).le
    have r : (box (2^K)).filter (fun s => s ≤ N/k) = box (N/k) := by
      ext; simp only [mem_filter,box,mem_Icc];omega
    simp only [A,leWeight,ite_mul,one_mul,zero_mul,← sum_filter,r]
  have b (i : ℕ) : ∑ s ∈ Fejer.dyad (2^i), leWeight s (N/k)*F s =
       A (2^(i+1)) - A (2^i) := by
    rw [pow_succ,mul_comm (2^i),Fejer.dyad]
    apply eq_sub_of_add_eq'
    unfold A;rw [box_ioc,box_ioc]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) (by omega)
  simp_rw [b]
  rw [sum_range_sub (fun j => A (2^j)) K]
  change _ = A (2^K) - A (2^0)
  rw [e]
  simp [A,f,box]

set_option maxHeartbeats 1250000 in
def strip (N Z : ℕ) (a : ℕ → ℂ) (B R : ℝ) (x : ℝ) :=
  ∑ k ∈ box (N/Z), ∑ s ∈ Fejer.dyad Z,
    leWeight s (N/k) * (longCoeff a B R k s * osc (↑(k*s:ℕ)) x)

set_option maxHeartbeats 1250000 in
theorem reduce_box (N : ℕ) (z : 0 < Z) (F : ℕ → ℕ → ℂ) :
    (∑ k ∈ box N, ∑ s ∈ Fejer.dyad Z, leWeight s (N/k)*F k s) =
    ∑ k ∈ box (N/Z), ∑ s ∈ Fejer.dyad Z, leWeight s (N/k)*F k s := by
  symm
  apply sum_subset (fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1,
    (mem_Icc.mp hk).2.trans (Nat.div_le_self _ _)⟩)
  intro k hk hu
  have p := (mem_Icc.mp hk).1
  refine sum_eq_zero fun s hs => ?_
  have u : ¬s ≤ N/k := by
    intro h
    have j : Z ≤ N/k := (mem_Ioc.mp hs).1.le.trans h
    apply hu
    exact mem_Icc.mpr ⟨p,(Nat.le_div_iff_mul_le z).mpr ((Nat.mul_comm _ _).le.trans
      ((Nat.le_div_iff_mul_le p).mp j))⟩
  simp [leWeight,u]

set_option maxHeartbeats 1250000 in
theorem dyads (N : ℕ) (a : ℕ → ℂ) (B R x : ℝ) :
    high N a B R x = ∑ j ∈ range (Wedge.last N), strip N (2^j) a B R x := by
  have y (k : ℕ) : longCoeff a B R k 1 * osc (↑(k*1:ℕ)) x = 0 :=
    mul_eq_zero_of_left (vanish _ _ _ _ (by simp [rim])) _
  unfold high
  simp_rw [fun k => decompose N k (fun s => longCoeff a B R k s*osc (↑(k*s:ℕ)) x) (y k)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => reduce_box N (by positivity)
    (fun k s => longCoeff a B R k s*osc (↑(k*s:ℕ)) x)

set_option maxHeartbeats 1250000 in
theorem dyad_le (n : 0 < N) (e : j ∈ range (Wedge.last N)) : 2^j ≤ N :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp e))).trans
    (Nat.pow_log_le_self _ n.ne')

set_option maxHeartbeats 1250000 in
theorem strip_zero (N Z : ℕ) (a : ℕ → ℂ) (B R x : ℝ)
    (h : ¬∃ s ∈ Fejer.dyad Z, rim B R s ≠ 0) : strip N Z a B R x=0 := by
  refine sum_eq_zero fun k _ => sum_eq_zero fun s hs => ?_
  have w : rim B R s = 0 := by by_contra e;exact h ⟨s,hs,e⟩
  rw [vanish _ _ _ _ w,zero_mul,mul_zero]

set_option maxHeartbeats 1250000 in
theorem strip_range (s : ∃ i ∈ Fejer.dyad Z, rim B R i ≠ 0) :
    R ≤ 2*(Z:ℝ) ∧ (Z:ℝ) < R*B := by
  obtain ⟨i,e,h⟩ := s
  obtain ⟨x,y⟩ := mem_Ioc.mp e
  obtain ⟨z,t⟩ := rim_limit h
  exact ⟨z.trans (by exact_mod_cast y),lt_trans (by exact_mod_cast x : (Z:ℝ) < i) t⟩

end
end R124.Paper.Bridge
end

-- R124Port.StopExpand
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

set_option maxHeartbeats 1250000 in
abbrev Idx := ℕ × ℕ
set_option maxHeartbeats 1250000 in
def double (N : ℕ) := modes (2*N) ×ˢ modes (2*N)
set_option maxHeartbeats 1250000 in
def price (N : ℕ) (i : Idx) := kernel (2*N) i.1 * kernel (2*N) i.2
set_option maxHeartbeats 1250000 in
def liftFac (N m : ℕ) := if m=1 then 2*N+1 else m.minFac

set_option maxHeartbeats 1250000 in
def rowA (N : ℕ) (B R : ℝ) (i : Idx) (s : ℕ) :=
  rim B R s * left (2*N) i.1 s * left (2*N) i.2 s.minFac

set_option maxHeartbeats 1250000 in
def atomB (N : ℕ) (a : ℕ → ℂ) (i : Idx) (k d : ℕ) :=
  a d * right (2*N) i.1 (N/k) * right (2*N) i.2 (liftFac N (k/d))
set_option maxHeartbeats 1250000 in
def rowB (N : ℕ) (a : ℕ → ℂ) (i : Idx) (k : ℕ) :=
  ∑ d ∈ k.divisors, atomB N a i k d

variable {N Z k d s : ℕ} {B R : ℝ}
set_option maxHeartbeats 1250000 in
theorem two_cost (N : ℕ) :
    ∑ i ∈ double N, ‖price N i‖ ≤ (4*(1+Real.log (width (2*N))))^2 := by
  simp only [double,price,sum_product,norm_mul,←mul_sum,←sum_mul]
  rw [←sq];gcongr;exact kernel_total _

set_option maxHeartbeats 1250000 in
theorem hard (a : ℕ → ℂ) (B R : ℝ)
    (p : 0 < s) (u : s ≤ 2*N) (k₀ : k ∈ box N) (h : d ∈ k.divisors) :
    ∑ i ∈ double N, price N i * (rowA N B R i s * atomB N a i k d) =
      leWeight s (N/k) * (a d * guarded B R s (k/d)) := by
  have w := mem_Icc.mp (Wedge.child_mem k₀ h).2
  have g : s.minFac ≤ 2*N+1 := (Nat.le_of_dvd p (Nat.minFac_dvd _)).trans (by omega)
  have r : liftFac N (k/d) ≤ 2*N+1 := by
    unfold liftFac;split
    · rfl
    exact (Nat.le_of_dvd w.1 (Nat.minFac_dvd _)).trans (by omega)
  have t : leWeight s.minFac (liftFac N (k/d)) * rim B R s = guarded B R s (k/d) := by
    by_cases v : k/d=1
    · simp [v,guarded,done,liftFac,leWeight,g]
    simp [guarded,liftFac,done,v,leWeight,ite_mul]
  rw [← t,←compare_exact (N:=2*N) g r,←compare_exact (N:=2*N) (a:=s)
    (b:=N/k) (by omega) ((Nat.div_le_self _ _).trans (by omega))]
  simp only [double,sum_product,price,rowA,atomB,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1250000 in
theorem doubleSum (a : ℕ → ℂ) (B R : ℝ)
    (p : 0 < s) (u : s ≤ 2*N) (k₀ : k ∈ box N) :
    ∑ i ∈ double N, price N i * (rowA N B R i s * rowB N a i k) =
      leWeight s (N/k) * longCoeff a B R k s := by
  simp only [longCoeff,rowB,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ h => hard a B R p u k₀ h)

set_option maxHeartbeats 1250000 in
def band (N Z : ℕ) (a : ℕ → ℂ) (B R : ℝ) (i : Idx) :=
  Fejer.bilinear (Fejer.dyad Z) (box (N/Z)) (rowA N B R i) (rowB N a i)

set_option maxHeartbeats 1250000 in
theorem expand (a : ℕ → ℂ) (B R x : ℝ) (h : Z ≤ N) :
    strip N Z a B R x = ∑ i ∈ double N, price N i * band N Z a B R i x := by
  simp only [strip,band,Fejer.bilinear,mul_sum]
  rw [sum_comm (s:=double N)]
  refine sum_congr rfl fun k hk => ?_
  have w := mem_Icc.mp hk
  have p : k ∈ box N := mem_Icc.mpr ⟨w.1,w.2.trans (Nat.div_le_self _ _)⟩
  rw [sum_comm (s:=double N)]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨v,d⟩ := mem_Ioc.mp hs
  rw [←mul_assoc,←doubleSum a B R (by omega : 0 < s) (by omega) p,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul];ring

set_option maxHeartbeats 1250000 in
@[simp] theorem A_bound (N : ℕ) (B R : ℝ) (i : Idx) (s : ℕ) : ‖rowA N B R i s‖ ≤ 1 := by
  simpa only [rowA,norm_mul,left_norm,mul_one] using rim_bound B R s

set_option maxHeartbeats 1250000 in
theorem B_bound {U : ℝ} {a : ℕ → ℂ} (_u : 0 ≤ U) (b : Bounded N U a)
    (m : k ∈ box N) (i : Idx) : ‖rowB N a i k‖ ≤ (#k.divisors:ℝ)*U := by
  refine (norm_sum_le _ _).trans ?_
  rw [←nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun d hd => ?_
  have q := (Wedge.child_mem m hd).1
  rw [box_ioc] at q
  simp only [atomB,norm_mul,right_norm,mul_one]
  exact b _ q

end
end R124.Paper.Bridge
end

-- R124Port.StopReady
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {N : ℕ} {u : Model.Input}

set_option maxHeartbeats 1250000 in
def HasArcs (N : ℕ) (p : Rate) (s : Set ℝ) : Prop :=
  MeasurableSet s ∧
    (∀ x ∈ s, ¬arc N ((N:ℝ)^(0.48:ℝ)) x) ∧
    circle.real s ≤ Fejer.loss N * (N:ℝ)^(-J p) ∧
    (∀ Z : ℕ, (N:ℝ)^(r/2) ≤ Z → (Z:ℝ) ≤ (N:ℝ)^(t p+2*r) →
      ∃ R : ℝ → ℝ, Cover N (N/Z) Z s R)

set_option maxHeartbeats 1250000 in
def expo (p : Rate) := max (h p+r) (0.52:ℝ)
set_option maxHeartbeats 1250000 in
def spanAt (N : ℕ) (p : Rate) := ⌈(N:ℝ)^(expo p)⌉₊

set_option maxHeartbeats 1250000 in
theorem eta_pos : 0 < Fejer.η := by unfold Fejer.η; norm_num
set_option maxHeartbeats 1250000 in
theorem r_pos : 0 < r := by unfold r; norm_num

set_option maxHeartbeats 1250000 in
theorem checked_height : rates.all (fun p => decide (4*hn p ≤ 3*hd p)) = true := by
  decide +kernel

set_option maxHeartbeats 1250000 in
theorem expo_bound {p : Rate} (hp : p ∈ rates) : expo p < 0.8 ∧
    2*expo p-J p < 1-7*Fejer.η := by
  obtain ⟨_,_,_,_,_,_,_,_,_,x,y,_⟩ := Margins.uniform p hp
  have a := of_decide_eq_true (List.all_eq_true.mp checked_height p hp)
  have b : 0 < hd p := by
    have v := List.all_eq_true.mp exactRows.2 p hp
    exact (of_decide_eq_true v).2.1
  have w : h p ≤ 3/4 := by
    rw [h,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<4)]
    exact_mod_cast (show hn p * 4 ≤ 3 * hd p by omega)
  unfold expo
  unfold Fejer.η
  unfold Margins.r at *
  rcases max_choice (Margins.h p + 1/1000000000) (0.52:ℝ) with v|v <;>
    rw [v] <;>constructor <;>linarith only [w,x,y]

set_option maxHeartbeats 1250000 in
theorem sizes : ∀ᶠ N : ℕ in atTop, ∀ p ∈ rates,
    TypeOne.cap N ≤ spanAt N p ∧ 2*spanAt N p ≤ N ∧
    (spanAt N p:ℝ) ≤ 2*(N:ℝ)^expo p ∧
    (N:ℝ)^(expo p) ≤ spanAt N p := by
  filter_upwards [eventually_ge_atTop 1,Major.power_lt 4 (by norm_num : (0.8:ℝ)<1)] with N n y
  intro p hp
  have u : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have z := Real.rpow_le_rpow_of_exponent_le u (show 0.52 ≤ expo p from le_max_right _ _)
  have a := Real.rpow_le_rpow_of_exponent_le u (expo_bound hp).1.le
  have v := (TypeOne.cap_bounds n).1
  unfold TypeOne.cap at v
  have b : (N:ℝ)^expo p ≤ spanAt N p := Nat.le_ceil _
  have k : (spanAt N p:ℝ) < (N:ℝ)^expo p + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [Real.rpow_one] at y
  refine ⟨z.trans b,?_,by linarith only [z,v,k],b⟩
  exact_mod_cast (by linarith only [z,a,v,k,y] : 2*(spanAt N p:ℝ) ≤ N)

set_option maxHeartbeats 1250000 in
def A (N : ℕ) := cost N small
set_option maxHeartbeats 1250000 in
def gate (N : ℕ) := (N:ℝ)^r

set_option maxHeartbeats 1250000 in
structure Ready (N : ℕ) (u : Model.Input) : Prop where
  n : 2 ≤ N
  base : 160000 ≤ A N
  levels : (Wedge.last N:ℝ) ≤ A N
  logs : 1+Real.log N ≤ A N
  div : ∀ k : ℕ, 0 < k → k ≤ N → (#k.divisors:ℝ) ≤ A N
  coeff : Bounded N (A N) (lead u N)
  fit : 2 ≤ (N:ℝ)^(r/2)

set_option maxHeartbeats 1250000 in
theorem ready (hg : Center.PrimitiveGRH) (q : u ∈ Model.models) :
    ∀ᶠ N : ℕ in atTop, Ready N u := by
  obtain ⟨m,v⟩ := Wedge.row_member q
  have z := ((Wedge.regular_first hg u m v).scale Wedge.log_slow) _ small_pos 0
  filter_upwards [z,Wedge.ready small_pos,Major.power_lt 2 (by linarith [r_pos] : 0 < r/2)]
    with N h p g
  rw [Real.rpow_zero,mul_one] at g
  exact ⟨(by linarith [p.1]),p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2,h.1,g.le⟩

set_option maxHeartbeats 1250000 in
theorem charge : (A N)^12 = Fejer.loss N := hand N

namespace Ready
variable {u : Model.Input}
set_option maxHeartbeats 1250000 in
theorem real (y : Ready N u) : 1 < (N:ℝ) := by
  exact_mod_cast (show 1 < N from y.n)
set_option maxHeartbeats 1250000 in
theorem nn (y : Ready N u) : 0 < (N:ℝ) := zero_lt_one.trans y.real
set_option maxHeartbeats 1250000 in
theorem large (y : Ready N u) : 1 ≤ A N := le_trans (by norm_num) y.base
set_option maxHeartbeats 1250000 in
theorem pos (y : Ready N u) : 0 < A N := zero_lt_one.trans_le y.large
set_option maxHeartbeats 1250000 in
theorem pay (y : Ready N u) {j : ℕ} (a : j ≤ 12) : A N^j ≤ Fejer.loss N :=
  (pow_le_pow_right₀ y.large a).trans_eq charge
set_option maxHeartbeats 1250000 in
theorem pay1 (y : Ready N u) : A N ≤ Fejer.loss N := by simpa using y.pay (by decide : 1 ≤ 12)
set_option maxHeartbeats 1250000 in
theorem large_loss (y : Ready N u) : 1 ≤ Fejer.loss N := y.large.trans y.pay1
set_option maxHeartbeats 1250000 in
theorem gate_one (y : Ready N u) : 1 < gate N := Real.one_lt_rpow y.real r_pos
set_option maxHeartbeats 1250000 in
theorem kernel (y : Ready N u) : 4*(1+Real.log (width (2*N))) ≤ A N^2 := by
  have h : (width (2*N):ℝ) ≤ (N:ℝ)^4 := by
    have a : (2:ℝ) ≤ N := by exact_mod_cast y.n
    have b := pow_le_pow_left₀ (by norm_num) a 3
    unfold width;push_cast
    nlinarith only [a,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) N)]
  have i := Real.log_le_log (by exact_mod_cast (width_pos (2*N)) : (0:ℝ)<width (2*N)) h
  rw [Real.log_pow] at i;push_cast at i
  nlinarith only [i,y.base,y.logs]
set_option maxHeartbeats 1250000 in
theorem charges (y : Ready N u) : (∑ i ∈ double N, ‖price N i‖) ≤ Fejer.loss N := by
  have g : (1:ℝ) ≤ width (2*N) := by exact_mod_cast width_pos (2*N)
  have a := Real.log_nonneg g
  apply (two_cost N).trans
  exact (pow_le_pow_left₀ (by positivity) y.kernel 2).trans ((pow_mul _ 2 2).symm.le.trans
    (y.pay (by decide)))
end Ready

end
end R124.Paper.Bridge
end

-- R124Port.StopLow
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {N k d D : ℕ} {u : Model.Input} {p : Rate} {x B R : ℝ}

set_option maxHeartbeats 1250000 in
theorem lead_limit (a : lead u N d ≠ 0) (m : 0 < u.M) :
    (d:ℝ) < (N:ℝ)^((u.H:ℝ)/u.M) := by
  have h : d^u.M < N^u.H := by
    by_contra e
    apply a;simp [lead,Wedge.first,e]
  have y : 0 < (u.M:ℝ) := by exact_mod_cast m
  rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) y,← Real.rpow_mul
    (Nat.cast_nonneg _), div_mul_cancel₀ _ y.ne',Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast h

set_option maxHeartbeats 1250000 in
theorem short_limit (a : shortCoeff (lead u N) B (gate N) k ≠ 0)
    (m : 0 < u.M) (e : h p = (u.H:ℝ)/u.M)
    (t : (N:ℝ)^expo p ≤ D) (n : 1 ≤ (N:ℝ)) : k ≤ D := by
  unfold shortCoeff Wedge.conv at a
  obtain ⟨d,hd,q⟩ := exists_ne_zero_of_sum_ne_zero a
  have j := lead_limit (left_ne_zero_of_mul q) m
  have l := inner_limit (right_ne_zero_of_mul q)
  rw [←e] at j
  have g : (k:ℝ) < (N:ℝ)^(h p+r) := by
    rw [Real.rpow_add (zero_lt_one.trans_le n)]
    have v : (d:ℝ)*(↑(k/d:ℕ):ℝ)=k := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [←v]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos j.le l (by positivity) (by positivity)
  exact_mod_cast g.le.trans ((Real.rpow_le_rpow_of_exponent_le n (le_max_left _ _)).trans t)

set_option maxHeartbeats 1250000 in
theorem short_size (y : Ready N u) (v : k ∈ box N) :
    ‖shortCoeff (lead u N) B R k‖ ≤ A N^2 := by
  have c := y.div _ (mem_Icc.mp v).1 (mem_Icc.mp v).2
  have f (d : ℕ) (h : d ∈ k.divisors) : ‖lead u N d * inner B R (k/d)‖ ≤ A N := by
    have j := (Wedge.child_mem v h).1
    rw [box_ioc] at j
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (inner_bound _ _ _)).trans (y.coeff _ j)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ f).trans ?_)
  rw [nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right c y.pos.le

set_option maxHeartbeats 1250000 in
theorem free_bound : ∀ᶠ N : ℕ in atTop, ∀ p ∈ rates,
    ∀ u : Model.Input, 0 < u.M → h p = (u.H:ℝ)/u.M → Ready N u → ∀ B : ℝ,
    ∀ x : ℝ, ¬arc N ((N:ℝ)^(0.48:ℝ)) x →
      ‖low N (lead u N) B (gate N) x‖ ≤ (N:ℝ)^expo p * Fejer.loss N := by
  filter_upwards [sizes] with N s
  intro p hp u m e y B x g
  obtain ⟨l,r,t,d⟩ := s _ hp
  let D := spanAt N p
  have f : D ≤ N := by unfold D;omega
  have j : box D ⊆ box N := fun k v => mem_Icc.mpr ⟨(mem_Icc.mp v).1,(mem_Icc.mp v).2.trans f⟩
  have h : low N (lead u N) B (gate N) x =
      ∑ k ∈ box D, shortCoeff (lead u N) B (gate N) k * free N k x := by
    symm
    refine sum_subset j fun k hk v => ?_
    by_cases b : shortCoeff (lead u N) B (gate N) k=0
    · rw [b,zero_mul]
    exact (v (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,short_limit b m e d y.real.le⟩)).elim
  have a := y.pos
  have b' := Real.log_nonneg y.real.le
  have n := y.nn
  rw [h]
  calc
    _ ≤ A N^2*∑ k ∈ box D, ‖free N k x‖ := by
      apply (norm_sum_le _ _).trans
      rw [mul_sum]
      exact sum_le_sum fun k hk => (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (short_size y (j hk)) (norm_nonneg _))
    _ ≤ A N^2*(7*(D:ℝ)*(1+Real.log N)) := by
      exact mul_le_mul_of_nonneg_left (one (by linarith [y.n]) l r g) (sq_nonneg _)
    _ ≤ A N^2*(7*(2*(N:ℝ)^expo p)*A N) := by gcongr;exact y.logs
    _ = (N:ℝ)^expo p*(14*A N^3) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have w : 14 ≤ A N := by linarith [y.base]
      exact (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ A N^3)).trans
        ((pow_succ' (A N) 3).symm.le.trans (y.pay (by decide)))

set_option maxHeartbeats 1250000 in
theorem low_cont (N : ℕ) (a : ℕ → ℂ) (B R : ℝ) : Continuous (low N a B R) := by
  unfold low free Major.dirichlet
  have r124Fact0 := @Major.continuous_part; fun_prop

set_option maxHeartbeats 1250000 in
theorem high_cont (N : ℕ) (a : ℕ → ℂ) (B R : ℝ) : Continuous (high N a B R) := by
  unfold high;have r124Fact0 := @osc_cont; fun_prop

set_option maxHeartbeats 1250000 in
theorem strip_cont (N Z : ℕ) (a : ℕ → ℂ) (B R : ℝ) : Continuous (strip N Z a B R) := by
  unfold strip;have r124Fact0 := @osc_cont; fun_prop

end
end R124.Paper.Bridge
end

-- R124Port.StopTest
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {N Z : ℕ} {u : Model.Input} {p : Rate} {s : Set ℝ}

set_option maxHeartbeats 1250000 in
def pairing (s : Set ℝ) (F G : ℝ → ℂ) := ∫ x in s, ‖F x‖*‖G x‖ ∂circle

set_option maxHeartbeats 1250000 in
theorem combine {ι : Type*} (I : Finset ι) (s : Set ℝ) (F G : ℝ → ℂ) (f : ι → ℝ → ℂ)
    (c : ι → ℂ) (a : Continuous F) (b : Continuous G) (d : ∀ i, Continuous (f i))
    (h : ∀ x, G x = ∑ i ∈ I, c i * f i x)
    {U : ℝ} (m : ∀ i ∈ I, pairing s F (f i) ≤ U) :
    pairing s F G ≤ (∑ i ∈ I, ‖c i‖)*U := by
  let g := fun i x => ‖c i‖*(‖F x‖*‖f i x‖)
  have t (i : ι) (_ : i ∈ I) : Integrable (g i) (circle.restrict s) := by
    exact (on_circle (continuous_const.mul (a.norm.mul (d i).norm))).restrict
  have e : pairing s F G ≤ ∫ x in s, ∑ i ∈ I, g i x ∂circle := by
    refine integral_mono (on_circle (a.norm.mul b.norm)).restrict (integrable_finsetSum _ t)
      (fun x => ?_)
    dsimp only
    rw [h]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans_eq
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp only [g];rw [norm_mul];ring
  rw [integral_finsetSum I t] at e
  apply e.trans
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [show g i = (fun x => ‖c i‖*(‖F x‖*‖f i x‖)) from rfl,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (m _ hi) (norm_nonneg _)

set_option maxHeartbeats 1250000 in
def rangeOK (N : ℕ) (p : Rate) (Z : ℕ) :=
  (N:ℝ)^(r/2) ≤ Z ∧ (Z:ℝ) ≤ (N:ℝ)^(t p+2*r)
set_option maxHeartbeats 1250000 in
def root (N : ℕ) (p : Rate) := (N:ℝ)^t p
set_option maxHeartbeats 1250000 in
def truePart (N : ℕ) (u : Model.Input) := part 0 N (Wedge.actual u N)
set_option maxHeartbeats 1250000 in
theorem true_cont (N : ℕ) (u : Model.Input) : Continuous (truePart N u) :=
  continuous_part _ _ _

set_option maxHeartbeats 1250000 in
theorem usable (y : Ready N u) (p : Rate)
    (m : ∃ i ∈ Fejer.dyad Z, rim (root N p) (gate N) i ≠ 0) : rangeOK N p Z := by
  obtain ⟨v,w⟩ := strip_range m
  have n := y.nn
  have b : (N:ℝ)^(r/2) * (N:ℝ)^(r/2) = gate N := by
    rw [←Real.rpow_add n,add_halves,gate]
  have a := (mul_le_mul_of_nonneg_left y.fit (by positivity :
    (0:ℝ)≤(N:ℝ)^(r/2))).trans (b.le.trans v)
  refine ⟨by linarith only [a],w.le.trans ?_⟩
  unfold gate root
  rw [←Real.rpow_add n]
  exact Real.rpow_le_rpow_of_exponent_le y.real.le (by linarith [r_pos])

set_option maxHeartbeats 1250000 in
theorem band_test (hg : Center.PrimitiveGRH) (q : u ∈ Model.models) (p : Rate)
    (hp : p ∈ rates) (e : t p=(Model.firstQ u:ℝ)/u.M) :
    ∀ᶠ N : ℕ in atTop, Ready N u → ∀ s : Set ℝ, HasArcs N p s →
      ∀ Z : ℕ, 0 < Z → Z ≤ N → rangeOK N p Z →
      ∀ i : Idx, pairing s (truePart N u) (band N Z (lead u N) (root N p) (gate N) i)
          ≤ (N:ℝ)^(1-5*Fejer.η) := by
  filter_upwards [Minor.bilinear,Wedge.complete hg q small_pos] with N f g
  intro y s b Z z l t₀ i
  obtain ⟨R,w⟩ := b.2.2.2 Z t₀.1 t₀.2
  rw [← e] at g
  have c : (Z:ℝ)*(↑(N/Z:ℕ):ℝ) ≤ N*Fejer.loss N := by
    have h : Z*(N/Z) ≤ N := Nat.mul_div_le _ _
    exact le_trans (by exact_mod_cast h : (Z:ℝ)*(↑(N/Z:ℕ):ℝ) ≤ N)
      (le_mul_of_one_le_right y.nn.le y.large_loss)
  apply f _ hp _ _ z (Nat.div_pos l z) c t₀.1 t₀.2 _ _ _ b.1 b.2.1 g w _ (Subset.refl _) _ _
  · exact fun n _ => (A_bound _ _ _ _ _).trans y.large_loss
  intro k hk
  have v : k ∈ box N := mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans (Nat.div_le_self _ _)⟩
  refine (B_bound y.pos.le y.coeff v i).trans ?_
  have j := y.div _ (mem_Icc.mp v).1 (mem_Icc.mp v).2
  exact (mul_le_mul_of_nonneg_right j y.pos.le).trans (by rw [←sq]; exact y.pay (by decide))

set_option maxHeartbeats 1250000 in
theorem strip_test (hg : Center.PrimitiveGRH) (q : u ∈ Model.models) (p : Rate)
    (hp : p ∈ rates) (e : t p=(Model.firstQ u:ℝ)/u.M) :
    ∀ᶠ N : ℕ in atTop, Ready N u → ∀ s : Set ℝ, HasArcs N p s →
      ∀ Z : ℕ, 0 < Z → Z ≤ N →
      pairing s (truePart N u) (strip N Z (lead u N) (root N p) (gate N))
          ≤ Fejer.loss N*(N:ℝ)^(1-5*Fejer.η) := by
  filter_upwards [band_test hg q _ hp e] with N h
  intro y s b Z z l
  by_cases v : ∃ i ∈ Fejer.dyad Z, rim (root N p) (gate N) i ≠ 0
  · apply (combine (double N) s _ _ _ (price N) (true_cont _ _) (strip_cont _ _ _ _ _)
      (fun i => Fejer.bil_cont _ _ _ _) (fun x => expand _ _ _ x l) (fun i _ => h y _ b _ z l
        (usable y p v) i)).trans
    exact mul_le_mul_of_nonneg_right y.charges (by positivity)
  simp only [pairing,strip_zero N Z _ _ _ _ v,norm_zero,mul_zero,integral_zero]
  exact mul_nonneg (zero_le_one.trans y.large_loss) (by positivity)

end
end R124.Paper.Bridge
end

-- R124Port.StopMass
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

variable {N : ℕ} {u : Model.Input} {p : Rate} {s : Set ℝ}
set_option maxHeartbeats 1250000 in
def target (N : ℕ) := (N:ℝ)^(1-3*Fejer.η)
set_option maxHeartbeats 1250000 in
def measureSq (s : Set ℝ) (F : ℝ → ℂ) := ∫ x in s, ‖F x‖^2 ∂circle

set_option maxHeartbeats 1250000 in
theorem high_test (hg : Center.PrimitiveGRH) (q : u ∈ Model.models) (p : Rate)
    (hp : p ∈ rates) (e : t p=(Model.firstQ u:ℝ)/u.M) :
    ∀ᶠ N : ℕ in atTop, Ready N u → ∀ s : Set ℝ, HasArcs N p s →
      pairing s (truePart N u) (high N (lead u N) (root N p) (gate N)) ≤ target N := by
  filter_upwards [strip_test hg q _ hp e] with N h
  intro y s b
  let g := fun j : ℕ => strip N (2^j) (lead u N) (root N p) (gate N)
  have n := y.nn
  have j : 0 < N := Nat.cast_pos.mp n
  have a := combine (range (Wedge.last N)) s (truePart N u)
    (high N (lead u N) (root N p) (gate N)) g (fun _ => 1) (true_cont _ _)
    (high_cont _ _ _ _) (fun _ => strip_cont _ _ _ _ _)
    (fun x => by simpa only [one_mul] using dyads N (lead u N) (root N p) (gate N) x)
    (fun i hi => h y _ b _ (by positivity) (dyad_le j hi))
  simp only [norm_one,sum_const,card_range,nsmul_eq_mul,mul_one] at a
  have z := zero_le_one.trans y.large_loss
  refine a.trans ((mul_le_mul_of_nonneg_right (y.levels.trans y.pay1)
    (by positivity : 0 ≤ Fejer.loss N*(N:ℝ)^(1-5*Fejer.η))).trans_eq ?_)
  rw [Fejer.loss,target,←Real.rpow_add n,←Real.rpow_add n]
  congr 1;ring

set_option maxHeartbeats 1250000 in
theorem low_test (hp : p ∈ rates) (m : 0 < u.M) (e : h p=(u.H:ℝ)/u.M) :
    ∀ᶠ N : ℕ in atTop, Ready N u → ∀ s : Set ℝ, HasArcs N p s →
      measureSq s (low N (lead u N) (root N p) (gate N)) ≤ target N := by
  filter_upwards [free_bound] with N h
  intro y s b
  have n := y.nn
  have i : IntegrableOn (fun _ : ℝ => ((N:ℝ)^expo p*Fejer.loss N)^2) s circle :=
    (on_circle continuous_const).integrableOn
  refine (setIntegral_mono_on (on_circle ((low_cont N (lead u N) (root N p) (gate N)).norm.pow 2)).integrableOn i b.1
    (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (h _ hp _ m e y _ x (b.2.1 x hx)) 2)).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right b.2.2.1 (sq_nonneg _)).trans
  rw [Fejer.loss,target,←Real.rpow_add n,←Real.rpow_add n,←Real.rpow_mul_natCast n.le,
    ←Real.rpow_add n]
  apply Real.rpow_le_rpow_of_exponent_le y.real.le
  push_cast;linarith only [(expo_bound hp).2,eta_pos]

set_option maxHeartbeats 1250000 in
theorem absorb (s : Set ℝ) {F U V : ℝ → ℂ} (f : Continuous F) (a : Continuous U)
    (b : Continuous V) (e : ∀ x, F x=U x+V x) :
    measureSq s F ≤ measureSq s U + 2*pairing s F V := by
  have c : Integrable (fun x => ‖U x‖^2) (circle.restrict s) :=
    (on_circle (by fun_prop)).restrict
  have d : Integrable (fun x => ‖F x‖*‖V x‖) (circle.restrict s) :=
    (on_circle (f.norm.mul b.norm)).restrict
  unfold measureSq pairing
  rw [←integral_const_mul,←integral_add c (d.const_mul _)]
  refine integral_mono (on_circle (by fun_prop)).restrict (c.add (d.const_mul _)) (fun x => ?_)
  dsimp only
  have u : ‖F x‖ ≤ ‖U x‖ + ‖V x‖ := by rw [e];exact norm_add_le _ _
  nlinarith only [sq_nonneg (‖F x‖-‖U x‖),mul_le_mul_of_nonneg_left u (norm_nonneg (F x))]

set_option maxHeartbeats 1250000 in
theorem energy (hg : Center.PrimitiveGRH) (q : u ∈ Model.models) (p : Rate)
    (hp : p ∈ rates) (e : t p=(Model.firstQ u:ℝ)/u.M) (v : h p=(u.H:ℝ)/u.M) :
    ∀ᶠ N : ℕ in atTop, ∀ s : Set ℝ, HasArcs N p s →
      measureSq s (truePart N u) ≤ 3*target N := by
  have m := (Wedge.row_member q).1
  filter_upwards [ready hg q,high_test hg q _ hp e,low_test hp m v] with N y hb lb
  intro s b
  have z := separate (N:=N) m (B:=root N p) (by rw [root,e]) y.gate_one
  refine (absorb s (true_cont N u) (low_cont _ _ _ _) (high_cont _ _ _ _) z).trans ?_
  linarith only [hb y s b,lb y s b]

end
end R124.Paper.Bridge
end

-- R124Port.StopTranslate
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Arcs Local Orbit

variable {N L Z : ℕ} {d y : ℝ}

set_option maxHeartbeats 1250000 in
theorem shift_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (w : Function.Periodic f 1) (d : ℝ) :
    (∫ x, f (x+d) ∂circle) = ∫ x, f x ∂circle := by
  unfold circle
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right,zero_add,add_comm 1]
  simpa using w.intervalIntegral_add_eq d 0

set_option maxHeartbeats 1250000 in
theorem level_period (L : ℕ) (x y : ℝ) :
    x+1 ∈ level L y ↔ x ∈ level L y := by
  simp [level,Q,z,Orbit.osc_period]

set_option maxHeartbeats 1250000 in
theorem major_period (N : ℕ) (x : ℝ) : x+1 ∈ majors N ↔ x ∈ majors N := by
  constructor
  · rintro ⟨q,p,h,a,k⟩
    refine ⟨q,p,h,a-q,?_⟩
    push_cast
    rwa [show (q:ℝ)*x-(a-q:ℝ)=q*(x+1)-a by ring]
  rintro ⟨q,p,h,a,k⟩
  refine ⟨q,p,h,a+q,?_⟩
  push_cast
  rwa [show (q:ℝ)*(x+1)-(a+q:ℝ)=q*x-a by ring]

set_option maxHeartbeats 1250000 in
theorem exceptional_period (N : ℕ) (x y : ℝ) :
    x+1 ∈ exceptional N y ↔ x ∈ exceptional N y := by
  change (x+1 ∈ level (cutoff N) y ∧ x+1 ∉ majors N) ↔
    (x ∈ level (cutoff N) y ∧ x ∉ majors N)
  rw [major_period,level_period]

set_option maxHeartbeats 1250000 in
def moved (d : ℝ) (s : Set ℝ) := (fun x => x-d) ⁻¹' s

set_option maxHeartbeats 1250000 in
theorem meas_moved {s : Set ℝ} (m : MeasurableSet s) (d : ℝ) :
    MeasurableSet (moved d s) := m.preimage (by fun_prop : Measurable (fun x : ℝ => x-d))

set_option maxHeartbeats 1250000 in
theorem shift_set {f : ℝ → ℝ} (p : Function.Periodic f 1)
    {s : Set ℝ} (m : MeasurableSet s) (u : ∀ x : ℝ, x+1 ∈ s ↔ x ∈ s) (d : ℝ) :
    (∫ x in s, f (x+d) ∂circle) = ∫ x in moved d s, f x ∂circle := by
  have v : Function.Periodic ((moved d s).indicator f) 1 := by
    intro x
    have r : x+1 ∈ moved d s ↔ x ∈ moved d s := by
      change x+1-d ∈ s ↔ x-d ∈ s
      rw [show x+1-d = (x-d)+1 by ring,u]
    by_cases h : x ∈ moved d s
    · rw [Set.indicator_of_mem (r.mpr h),Set.indicator_of_mem h,p x]
    rw [Set.indicator_of_notMem (mt r.mp h),Set.indicator_of_notMem h]
  rw [←integral_indicator (meas_moved m d),← shift_integral v d,← integral_indicator m]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have k : x+d ∈ moved d s ↔ x ∈ s := by change x+d-d∈s ↔ _;rw [add_sub_cancel_right]
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (k.mpr h)]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt k.mp h)]

set_option maxHeartbeats 1250000 in
theorem shift_real {s : Set ℝ} (m : MeasurableSet s)
    (u : ∀ x : ℝ, x+1 ∈ s ↔ x ∈ s) (d : ℝ) :
    circle.real (moved d s) = circle.real s := by
  have h := shift_set (f:=fun _ => 1) (by intro x;rfl) m u d
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h.symm

set_option maxHeartbeats 1250000 in
theorem osc_pair (v : ℤ) (x y : ℝ) : osc v (x+y) = osc v x * osc v y := by
  rw [osc,osc,osc,← Complex.exp_add];push_cast;ring_nf

set_option maxHeartbeats 1250000 in
theorem translate_coeff {f : ℝ → ℝ} (p : Function.Periodic f 1) (d : ℝ) (v : ℤ) :
    Fejer.coeff (fun x => f (x-d)) v = Fejer.coeff f v := by
  let g := fun x => (f (x-d):ℂ) * osc v x
  have y : Function.Periodic g 1 := by
    intro x
    rw [show g (x+1) = (f (x+1-d):ℂ)*osc v (x+1) from rfl,
      show x+1-d=x-d+1 by ring,p _,Orbit.osc_period]
  change ‖∫ x, g x ∂circle‖ = _
  rw [← shift_integral y d]
  simp only [g,add_sub_cancel_right,osc_pair,← mul_assoc,integral_mul_const,
    norm_mul,osc_norm,mul_one,Fejer.coeff,Fejer.moment,Fejer.lift]

set_option maxHeartbeats 1250000 in
theorem move_cover {s : Set ℝ} {R : ℝ → ℝ} (p : Function.Periodic R 1)
    (c : Continuous R) (h : Cover N L Z s R) (d : ℝ) :
    Cover N L Z (moved d s) (fun x => R (x-d)) := by
  refine ⟨on_circle (by fun_prop),fun x => h.nn _,fun x hx => h.major (x-d) hx,?_,?_⟩
  · rw [translate_coeff p];exact h.x0
  simp only [Fejer.spectrum,translate_coeff p]
  exact h.x1

end
end R124.Paper.Bridge
end
