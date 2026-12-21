import Conjectures.Goldbach.LinnikThreeUnconditional.Waves02
import Conjectures.Goldbach.LinnikThreeUnconditional.Cut01
import Conjectures.Goldbach.LinnikThreeUnconditional.Arcs02
import Conjectures.Goldbach.LinnikThreeUnconditional.Mertens

-- R124Port.StopArc
section
namespace R124.Paper.Bridge
open Minor Major Margins Finset Filter MeasureTheory
open scoped Topology Interval ComplexConjugate Classical
noncomputable section

open Arcs Local Orbit
variable {N : ℕ} {u : Model.Input} {p : Rate} {y : ℝ}

set_option maxHeartbeats 1250000 in
theorem finite : IsFiniteMeasure circle :=
  ⟨by rw [circle, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

set_option maxHeartbeats 1250000 in
structure Profile (N : ℕ) (p : Rate) (y : ℝ) : Prop where
  level_size : circle.real (level (cutoff N) y) ≤ Fejer.loss N * (N:ℝ)^(-J p)
  witness : ∀ Z : ℕ, rangeOK N p Z →
    ∃ R : ℝ → ℝ, Function.Periodic R 1 ∧ Continuous R ∧
      Cover N (N/Z) Z (level (cutoff N) y) R

set_option maxHeartbeats 1250000 in
def OrbitBounds (u : Model.Input) := ∃ p ∈ rates, t p=(Model.firstQ u:ℝ)/u.M ∧
    h p=(u.H:ℝ)/u.M ∧ ∀ᶠ N : ℕ in atTop, Profile N p (u.pos/20000)

set_option maxHeartbeats 1250000 in
theorem Profile.has (g : Profile N p y) (i : ℕ) :
    HasArcs N p (moved ((i:ℝ)/W) (exceptional N y)) := by
  have : IsFiniteMeasure circle := finite
  have m := meas_exceptional N y
  refine ⟨meas_moved m _,?_,?_,?_⟩
  · intro x hx
    change x-i/(W:ℝ) ∈ exceptional N y at hx
    have h := minor_shift hx.2 (↑i:ℤ)
    rw [Int.cast_natCast,sub_add_cancel] at h
    simpa only [show (12:ℝ)/25=0.48 by norm_num] using h
  · rw [shift_real m (fun x => exceptional_period _ x _)]
    exact (measureReal_mono (fun _ hx => hx.1 : exceptional N y ⊆ level (cutoff N) y)).trans
      g.level_size
  intro Z b a
  obtain ⟨R,z,c,d⟩ := g.witness Z ⟨b,a⟩
  have w := move_cover z c d ((i:ℝ)/W)
  exact ⟨_,w.intR,w.nn,fun x hx => w.major x (show x-i/(W:ℝ) ∈ level (cutoff N) y from
    (show x-i/(W:ℝ) ∈ exceptional N y from hx).1),w.x0,w.x1⟩

set_option maxHeartbeats 1250000 in
theorem true_period (N : ℕ) (u : Model.Input) :
    Function.Periodic (fun x => ‖truePart N u x‖^2) 1 := by
  intro x
  simp only [truePart,part,Orbit.osc_period]

set_option maxHeartbeats 1250000 in
theorem weight_bridge (N : ℕ) (u : Model.Input) (y : ℝ)
    (a : ∀ i : ℕ, measureSq (moved ((i:ℝ)/W) (exceptional N y)) (truePart N u) ≤ 3*target N) :
    massOn N (exceptional N y) (divisorPart u N) ≤ 700^2*((W:ℝ)*(3*target N))/(2*N) := by
  let s := exceptional N y
  have m := meas_exceptional N y
  have j (i : ℕ) : Continuous (fun x : ℝ => ‖truePart N u (x+(i:ℝ)/W)‖^2) := by have r124Fact0 := @true_cont; fun_prop
  have c := integrable_finsetSum (range W) (fun i _ => (on_circle (j i)).restrict (s:=s))
  rw [massOn,integral_indicator m]
  refine (integral_mono (on_circle (density_cont _ _ _ _)).restrict
    ((c.const_mul (700^2:ℝ)).div_const (2*N:ℝ)) (fun x => ?_)).trans ?_
  · exact div_le_div_of_nonneg_right (Major.weighted _ _ _ _) (by positivity)
  rw [integral_div,integral_const_mul,integral_finsetSum (range W)
    (fun i _ => (on_circle (j i)).restrict (s:=s))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have b (i : ℕ) (_ : i ∈ range W) :
      (∫ x in s, ‖truePart N u (x+i/(W:ℝ))‖^2 ∂circle) ≤ 3*target N :=
    (shift_set (true_period N u) m (fun x => exceptional_period _ x _) ((i:ℝ)/W)).le.trans (a i)
  exact (sum_le_card_nsmul _ _ _ b).trans_eq (by rw [nsmul_eq_mul,card_range])

set_option maxHeartbeats 1250000 in
theorem small_arc (hg : Center.PrimitiveGRH) (q : u ∈ Model.models)
    (h : OrbitBounds u) : minorSmall u := by
  obtain ⟨p,hp,t1,h1,w⟩ := h
  intro ε e
  apply Eventually.filter_mono (show EvenLarge ≤ atTop from inf_le_left)
  filter_upwards [eventually_ge_atTop 1,w,energy hg q p hp t1 h1,
    Major.power_lt ((700^2*(W:ℝ)*3)/(2*ε)) (show 1-3*Fejer.η < 1 by linarith [eta_pos])]
    with N n y r z
  have pn : 0 < (N:ℝ) := by exact_mod_cast n
  rw [Real.rpow_one,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at z
  rw [zero_add]
  apply (weight_bridge _ _ _ (fun i => r _ (y.has i))).trans
  rw [div_le_iff₀ (by positivity),target]
  linarith only [z]

end
end R124.Paper.Bridge
end

-- R124Port.EulerSieve
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

open Local Filter Topology PrimeTransfer Marked

set_option maxHeartbeats 940000 in
theorem zero_left (N : ℕ) (ij : Pair) {b : ℕ} (h : ¬ b.Coprime W) :
    classMain N ij b = 0 := by
  simp only [classMain,main,localBase,unitDensity,ite_eq_right h,
    mul_zero,zero_mul,zero_div]

set_option maxHeartbeats 940000 in
theorem zero_right (N : ℕ) (ij : Pair) {b : ℕ} (h : ¬ (b+shift ij).Coprime W) :
    classMain N ij b = 0 := by
  simp only [classMain,main,localBase,unitDensity,ite_eq_right h,
    mul_zero,zero_mul,zero_div]

set_option maxHeartbeats 940000 in
theorem zero_layers {N b : ℕ} {ij : Pair} {ε : ℝ}
    (he : 0 < ε) (A L V B G : ℝ)
    {H : Finset ℕ} (ok : validMarks N H)
    (cost : ∑ a ∈ candidates N ij b, startWeight N H a ≤ ε) :
    LayerBounds N ij b 0 ε A L V B G := by
  refine ⟨le_rfl,H,∅,ok,by simp [validMarks],?_⟩
  simp only [before,filter_empty,Finset.sum_empty,Marked.base,empty_subset,ite_true,mul_zero,
    zero_add,mul_one,zero_sub]
  exact ⟨cost,neg_nonpos.mpr he.le,he.le,neg_nonpos.mpr he.le⟩

set_option maxHeartbeats 940000 in
theorem singleton_cand {N b : ℕ} (ij : Pair) (h : ¬b.Coprime W) :
    #(candidates N ij b) ≤ 1 := by
  obtain ⟨p,hp,e⟩ := Nat.exists_prime_and_dvd (Nat.coprime_iff_gcd_eq_one.not.mp h)
  obtain ⟨pb,pw⟩ := Nat.dvd_gcd_iff.mp e
  have a (v : Pair) (hv : v ∈ candidates N ij b) :
      v.1 = p ∧ meets ij v := by
    obtain ⟨m,pr,c⟩ := mem_filter.mp hv
    have q : v.1 ≡ b [MOD W] := by
      unfold Nat.ModEq
      rw [← c,Nat.mod_mod]
    have d : p ∣ v.1 := (q.dvd_iff pw).mpr pb
    exact ⟨((Nat.prime_dvd_prime_iff_eq hp pr).mp d).symm,(mem_filter.mp m).2⟩
  apply card_le_one.mpr
  intro v hv t ht
  obtain ⟨x,e1⟩ := a _ hv
  obtain ⟨y,e2⟩ := a _ ht
  unfold meets at *
  exact Prod.ext (x.trans y.symm) (by omega)

set_option maxHeartbeats 940000 in
theorem left_layers {N b : ℕ} (ij : Pair) (h : ¬b.Coprime W) {ε : ℝ} (he : 0 < ε)
    (c : Real.log N^2 / (2*N) ≤ ε) (A L V B G : ℝ) :
    LayerBounds N ij b (classMain N ij b) ε A L V B G := by
  rw [zero_left N ij h]
  refine zero_layers he _ _ _ _ _ (H:=∅) (by simp [validMarks]) ?_
  have m := singleton_cand (N:=N) ij h
  have y : (#(candidates N ij b):ℝ) ≤ 1 := by exact_mod_cast m
  simp only [startWeight,notMem_empty,false_implies,implies_true,ite_true,sum_const,nsmul_eq_mul]
  exact (mul_le_of_le_one_left (by positivity) y).trans c

set_option maxHeartbeats 940000 in
theorem right_layers {N b : ℕ} (ij : Pair) (h : ¬(b+shift ij).Coprime W)
    (ho : (2:ℕ)^ij.2 ≤ 2^ij.1) (wn : W*W ≤ N) {ε : ℝ} (he : 0 < ε)
    (A L V B G : ℝ) :
    LayerBounds N ij b (classMain N ij b) ε A L V B G := by
  rw [zero_right N ij h]
  obtain ⟨p,hp,e⟩ := Nat.exists_prime_and_dvd (Nat.coprime_iff_gcd_eq_one.not.mp h)
  obtain ⟨pb,pw⟩ := Nat.dvd_gcd_iff.mp e
  have z := Nat.le_of_dvd W_pos pw
  have vok : validMarks N {p} := by
    intro q hq
    rw [mem_singleton] at hq
    subst q
    exact ⟨hp,(Nat.mul_le_mul z z).trans wn⟩
  refine zero_layers he _ _ _ _ _ vok ?_
  refine le_trans (le_of_eq (sum_eq_zero ?_)) he.le
  intro a ha
  obtain ⟨gg,_,eq⟩ := mem_filter.mp ha
  have x := (mem_filter.mp gg).2
  unfold meets at x
  have t : a.2 = a.1 + shift ij := by unfold shift; omega
  have d : a.1 ≡ b [MOD W] := by
    unfold Nat.ModEq
    rw [← eq,Nat.mod_mod]
  have dv : p ∣ a.2 := by
    rw [t]
    exact ((d.add_right (shift ij)).dvd_iff pw).mpr pb
  rw [startWeight,ite_eq_right (fun y => y p (mem_singleton_self p) dv)]

set_option maxHeartbeats 940000 in
def ReducedLayers (A L V B G : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in EvenLarge, ∀ ij ∈ off (cutoff N),
    (2:ℕ)^ij.2 ≤ 2^ij.1 → ∀ b ∈ range W, b.Coprime W → (b+shift ij).Coprime W →
    LayerBounds N ij b (classMain N ij b) ε A L V B G

set_option maxHeartbeats 940000 in
theorem to_ordered {A L V B G : ℝ} (h : ReducedLayers A L V B G) :
    OrderedLayers A L V B G := by
  intro ε he
  have lo : EvenLarge ≤ atTop := inf_le_left
  have t := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.11)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have c : Tendsto (fun n : ℕ => Real.log n ^ 2 / (2*(n:ℝ))) atTop (𝓝 0) := by
    have g := (Real.isLittleO_pow_log_id_atTop (n:=2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    convert g.div_const 2 using 1
    · ext n
      simp only [Function.comp_apply,id_eq]
      ring
    · norm_num
  filter_upwards [h ε he,gap_estimate.filter_mono lo,(eventually_ge_atTop (W*W)).filter_mono lo,
    (t.eventually (ge_mem_nhds he)).filter_mono lo,(c.eventually (ge_mem_nhds he)).filter_mono lo]
    with N ln ge wn en cost
  intro ij hi ho b hb
  have z := (le_abs_self _).trans ((ge ij hi ho b).trans en)
  refine ⟨classMain N ij b,?_,by linarith only [z]⟩
  by_cases first : b.Coprime W
  · by_cases last : (b+shift ij).Coprime W
    · exact ln _ hi ho _ hb first last
    exact right_layers _ last ho wn he _ _ _ _ _
  exact left_layers _ first he cost _ _ _ _ _

set_option maxHeartbeats 940000 in
theorem prime_upper {A L V B G : ℝ} (h : ReducedLayers A L V B G)
    (stop : A-(L-V+B) ≤ 34420270280489756 / 10^16)
    (gain : 301167956520701 / 10^16 ≤ G) :
    Upper (fun n => cross n (cutoff n) weight mang - 3.414 * mainOff n) 0 :=
  of_ordered (to_ordered h) stop gain

end
end R124.Paper.Euler
end

-- R124Port.Dec20Reduction
section
namespace R124.Paper.Day20
open Local Arcs Center Model
noncomputable section

structure Pending (select : ℕ → Bool) : Prop where
  localFactors : FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  layers : ∃ A L V B G : ℝ, Euler.ReducedLayers A L V B G ∧
    A - (L - V + B) ≤ 34420270280489756 / 10^16 ∧
    301167956520701 / 10^16 ≤ G
  rows : ∀ r ∈ models, select r.pos = true → ∃ v, ArithmeticRow r v

theorem remaining (g : PrimitiveGRH) {s : ℕ → Bool} (h : Pending s) : Remaining s := by
  obtain ⟨_,_,_,_,_,layers,stop,gain⟩ := h.layers
  exact ⟨h.localFactors,h.diagonal,h.differences,Euler.prime_upper layers stop gain,
    Major.arcs g,h.rows⟩

theorem existence (g : PrimitiveGRH) (h : Pending Subtable.small) : Existence :=
  existence_of_remaining g (remaining g h)

end
end R124.Paper.Day20
end

-- R124Port.SiftRows
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1200000 in
def raw (N : ℕ) (ij : Pair) (b d : ℕ) :=
  #{a ∈ candidates N ij b | d ∣ a.2}

set_option maxHeartbeats 1200000 in
def endpoint (N : ℕ) (ij : Pair) := N - Euler.shift ij
set_option maxHeartbeats 1200000 in
def ref (N : ℕ) (ij : Pair) :=
  (∑ x ∈ Ioc 1 (endpoint N ij), Dispersion.invLog x) / (W.totient:ℝ)
set_option maxHeartbeats 1200000 in
def unit (N : ℕ) := Real.log N ^ 2 / (2*N)
set_option maxHeartbeats 1200000 in
def normCount (N : ℕ) (ij : Pair) (b d : ℕ) : ℝ :=
  raw N ij b d * unit N

set_option maxHeartbeats 1200000 in
theorem long {N : ℕ} {ij : Pair} (n : 2 ≤ N) (h : ij ∈ off (cutoff N)) :
    N ≤ 2 * endpoint N ij := by
  have t := mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).1
  have a := Euler.small_power_le n t.1 t.2
  have y : Euler.shift ij ≤ (2:ℕ)^ij.1 := Nat.sub_le _ _
  unfold endpoint
  omega

set_option maxHeartbeats 1200000 in
theorem raw_eq {N : ℕ} {ij : Pair} (ho : (2:ℕ)^ij.2 ≤ 2^ij.1) (b d : ℕ) :
    raw N ij b d =
      #{x ∈ Ioc 1 (endpoint N ij) | x.Prime ∧ x % W=b ∧ d ∣ x+Euler.shift ij} := by
  have e (a : Pair) :
      a ∈ (candidates N ij b).filter (fun a => d ∣ a.2) ↔
      a.1 ∈ Ioc 1 (endpoint N ij) ∧ a.1.Prime ∧ a.1 % W=b ∧ a.2=a.1+Euler.shift ij ∧
        d ∣ a.2 := by
    simp only [candidates,coincident,meets,square,mem_filter,mem_product,box,mem_Icc,mem_Ioc,
      endpoint,Euler.shift]
    constructor
    · rintro ⟨⟨⟨⟨⟨p,u⟩,⟨r,t⟩⟩,w⟩,g,l⟩,dv⟩
      exact ⟨⟨g.one_lt,by omega⟩,g,l,by omega,dv⟩
    · rintro ⟨⟨p,u⟩,g,l,w,dv⟩
      exact ⟨⟨⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,by omega⟩,g,l⟩,dv⟩
  apply card_bij (fun a _ => a.1)
  · intro a ha
    obtain ⟨h,g,l,w,dv⟩ := (e a).mp ha
    exact mem_filter.mpr ⟨h,g,l,w ▸ dv⟩
  · intro a ha c hc h
    exact Prod.ext h (by rw [((e a).mp ha).2.2.2.1,((e c).mp hc).2.2.2.1,h])
  · intro x hx
    obtain ⟨m,g,l,dv⟩ := mem_filter.mp hx
    exact ⟨(x,x+Euler.shift ij),(e _).mpr ⟨m,g,l,rfl,dv⟩,rfl⟩

set_option maxHeartbeats 1200000 in
theorem congruence {b d a : ℕ} (hb : b ∈ units W) (pd : 0 < d) (co : W.Coprime d)
    (ad : a.Coprime d) :
    ∃ c ∈ units (W*d), ∀ x : ℕ, 1 < x → (x % (W*d)=c ↔ x % W=b ∧ d ∣ x+a) := by
  let t := opposite a d
  have hn : t.Coprime d :=
    (Nat.coprime_self_sub_left (Nat.mod_lt a pd).le).mpr
      ((coprime_transfer (Nat.mod_modEq a d)).mpr ad)
  let c := (Nat.chineseRemainder co b t).val
  have pc : c < W*d := Nat.chineseRemainder_lt_mul co b t W_pos.ne' pd.ne'
  have f : c ≡ b [MOD W] := (Nat.chineseRemainder co b t).property.1
  have g : c ≡ t [MOD d] := (Nat.chineseRemainder co b t).property.2
  have uc : c.Coprime (W*d) := Nat.coprime_mul_iff_right.mpr
    ⟨(coprime_transfer f).mpr (unit_mem.mp hb).2,(coprime_transfer g).mpr hn⟩
  refine ⟨c,unit_mem.mpr ⟨pc,uc⟩,?_⟩
  intro x hx
  have e := tracks_plus 1 x a x (mem_Ioc.mpr ⟨hx,le_rfl⟩) d pd
  have m := Nat.modEq_and_modEq_iff_modEq_mul (a:=x) (b:=c) co
  rw [e]
  have h1 : c % W=b := Eq.trans f (Nat.mod_eq_of_lt (unit_mem.mp hb).1)
  unfold Nat.ModEq at m
  rwa [h1, show c % d = opposite a d % d from g,Nat.mod_eq_of_lt pc,iff_comm] at m

end
end R124.Paper.Sift
end

-- R124Port.SiftEstimate
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open Dispersion

set_option maxHeartbeats 1200000 in
theorem evaluate {N : ℕ} {ij : Pair} {b d c : ℕ} (ho : (2:ℕ)^ij.2 ≤ 2^ij.1)
    (hc : ∀ x : ℕ, 1 < x → (x % (W*d)=c ↔ x % W=b ∧ d ∣ x+Euler.shift ij)) :
    row (Ico 0 (0+(N+1))) (primeCut 1 (endpoint N ij)) (W*d) c =
      (raw N ij b d:ℂ) := by
  rw [cut_eq (by omega) (by unfold endpoint;omega),raw_eq ho]
  let t := fun x => x.Prime ∧ x % W=b ∧ d ∣ x+Euler.shift ij
  have e (x) (hx : x ∈ Ioc 1 (endpoint N ij)) :
      (if x % (W*d)=c then (if x.Prime then (1:ℝ) else 0) else 0) =
      (if t x then 1 else 0) := by
    simp only [hc x (mem_Ioc.mp hx).1,t]
    split_ifs <;> tauto
  rw [sum_congr rfl e,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Complex.ofReal_natCast]

set_option maxHeartbeats 1200000 in
theorem grh_raw (g : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N),
      (2:ℕ)^ij.2 ≤ 2^ij.1 → ∀ b ∈ units W, ∀ d ∈ box N,
      W.Coprime d → (Euler.shift ij).Coprime d →
      |(raw N ij b d:ℝ) - ref N ij / d.totient| ≤ primeErr C N := by
  obtain ⟨C,hc,h⟩ := primeSmall g
  refine ⟨C,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 2,eventually_ge_atTop (2*W)] with N u n w
  intro ij hi ho b hb d hd co ad
  have t := long n hi
  have e : endpoint N ij ≤ N := Nat.sub_le _ _
  obtain ⟨dp,dn⟩ := mem_Icc.mp hd
  obtain ⟨c,cm,f⟩ := congruence hb dp co ad
  have pp : 0 < W*d := Nat.mul_pos W_pos dp
  have m : 2*(W*d) ≤ N^2 := by
    rw [← mul_assoc,sq];exact Nat.mul_le_mul w dn
  have s := u (M:=0) (L:=N+1) (s:=1) (t:=endpoint N ij) (B:=W*d)
    le_rfl (by omega) e (by omega) (by omega) m
  have v := s.bound (W*d) pp le_rfl c (unit_mem.mp cm).1
  have z : primeMass 1 (endpoint N ij) (W*d) = ↑(ref N ij / d.totient) := by
    rw [primeMass,ref,Nat.totient_mul co,Nat.cast_mul,div_div, mul_one_div]
  rw [evaluate ho f,ite_eq_left (unit_mem.mp cm).2,z,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at v
  exact v

set_option maxHeartbeats 1200000 in
theorem prime_error_size {N : ℕ} {C : ℝ} (l : 1 ≤ Real.log N) :
    primeErr C N ≤ (4*C+3)*Real.sqrt N*Real.log N^2 := by
  have s : (Nat.sqrt N:ℝ) ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    rw [sq];exact_mod_cast Nat.sqrt_le N
  have m : (Nat.log 2 N:ℝ) ≤ 3*Real.log N^2 := by
    have p := Major.logLength l
    push_cast at p
    nlinarith
  have t := mul_le_mul s m (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  unfold primeErr;linarith only [t]

end
end R124.Paper.Sift
end

-- R124Port.SiftLow
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open Dispersion

set_option maxHeartbeats 1200000 in
def bias (N : ℕ) (ij : Pair) (b d : ℕ) : ℝ :=
  normCount N ij b d - ref N ij * unit N / d.totient

set_option maxHeartbeats 1200000 in
theorem point (g : PrimitiveGRH) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N),
      (2:ℕ)^ij.2 ≤ 2^ij.1 → ∀ b ∈ units W, ∀ d ∈ box N,
      W.Coprime d → (Euler.shift ij).Coprime d →
      |bias N ij b d| ≤ (N:ℝ)^((δ:ℝ)-1/2) := by
  obtain ⟨C,hc,h⟩ := grh_raw g
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,logSaving 4 pos (show 0 < 4*C+3 by positivity),
    l.eventually_ge_atTop 1,eventually_ge_atTop 1] with N hn e hl n
  intro ij hi ho b hb d hd co ad
  change 1 ≤ Real.log ↑N at hl
  have np : 0 < (N:ℝ) := by exact_mod_cast n
  have a := (hn ij hi ho b hb d hd co ad).trans (prime_error_size hl)
  have y : 0 ≤ unit N := by unfold unit; positivity
  have z : bias N ij b d = ((raw N ij b d:ℝ) - ref N ij/d.totient) * unit N := by
    unfold bias normCount; ring
  rw [z, abs_mul, abs_of_nonneg y]
  refine (mul_le_mul_of_nonneg_right a y).trans ?_
  rw [unit, ← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ = ((4*C+3)*Real.log N^4)*Real.sqrt N := by ring
    _ ≤ (N:ℝ)^δ*Real.sqrt N := mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg _)
    _ ≤ (N:ℝ)^δ * Real.sqrt N * 2 := by
      have : 0 ≤ (N:ℝ)^δ * Real.sqrt N := by positivity
      linarith
    _ = _ := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add np,
        show δ+1/2=δ-1/2+1 by ring, Real.rpow_add np,Real.rpow_one]
      ring

set_option maxHeartbeats 1200000 in
theorem level_card {D : Finset ℕ} {x : ℝ}
    (h : ∀ d ∈ D, 1 ≤ d ∧ (d:ℝ) ≤ x) (p : 0 ≤ x) : (#D:ℝ) ≤ x := by
  have s : D ⊆ Icc 1 ⌊x⌋₊ := fun d hd =>
    mem_Icc.mpr ⟨(h d hd).1,Nat.le_floor (h d hd).2⟩
  have t : #D ≤ ⌊x⌋₊ := by simpa [Nat.card_Icc] using card_le_card s
  exact (Nat.cast_le.mpr t).trans (Nat.floor_le p)

set_option maxHeartbeats 1200000 in
theorem small (g : PrimitiveGRH) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N),
      (2:ℕ)^ij.2 ≤ 2^ij.1 → ∀ b ∈ units W,
      ∀ (D : Finset ℕ) (w : ℕ → ℝ), (∀ d ∈ D, d ∈ box N ∧ W.Coprime d ∧
        (Euler.shift ij).Coprime d ∧ (d:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-δ) ∧
        |w d| ≤ (N:ℝ)^(δ/4)) →
      ∑ d ∈ D, |w d * bias N ij b d| ≤ (N:ℝ)^(-δ/2) := by
  filter_upwards [point g (show 0 < δ/4 by positivity),eventually_ge_atTop 1] with N h n
  intro ij hi ho b hb D w s
  have np : 0 < (N:ℝ) := by exact_mod_cast n
  have c : (#D:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-δ) := by
    apply level_card _ (by positivity)
    exact fun d hd => ⟨(mem_Icc.mp (s d hd).1).1,(s d hd).2.2.2.1⟩
  calc
    _ ≤ ∑ _d ∈ D, (N:ℝ)^(δ/4)*(N:ℝ)^(δ/4-1/2) := by
      refine sum_le_sum ?_
      intro d hd
      obtain ⟨a,u,v,_,z⟩ := s d hd
      rw [abs_mul]
      exact mul_le_mul z (h ij hi ho b hb d a u v) (abs_nonneg _) (by positivity)
    _ ≤ (N:ℝ)^((1:ℝ)/2-δ) * ((N:ℝ)^(δ/4)*(N:ℝ)^(δ/4-1/2)) := by
      rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right c (by positivity)
    _ = _ := by rw [← Real.rpow_add np,← Real.rpow_add np];congr 1;ring

end
end R124.Paper.Sift
end

-- R124Port.SiftCube
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

namespace Cube

set_option maxHeartbeats 1200000 in
abbrev Point := Finset ℕ

set_option maxHeartbeats 1200000 in
def eval (P : Point) (a b : ℕ → ℝ) (f : Point → ℝ) : ℝ :=
  ∑ D ∈ P.powerset, ((∏ p ∈ D, a p) * ∏ p ∈ P \ D, b p) * f D

set_option maxHeartbeats 1200000 in
def mean (P : Point) (g : ℕ → ℝ) (f : Point → ℝ) : ℝ :=
  eval P g (fun p => 1 - g p) f

set_option maxHeartbeats 1200000 in
def density (P : Point) (g : ℕ → ℝ) : ℝ := ∏ p ∈ P, (1 - g p)

set_option maxHeartbeats 1200000 in
def amp (P : Point) (g : ℕ → ℝ) (f : Point → ℝ) (s : Point) : ℝ :=
  eval P (fun p => g p - if p ∈ s then 1 else 0) (fun p => 1 - g p) f

set_option maxHeartbeats 1200000 in
def Prob (P : Point) (g : ℕ → ℝ) := ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1

variable {P Q : Point} {p : ℕ} {g : ℕ → ℝ} {f h : Point → ℝ}

set_option maxHeartbeats 1200000 in
theorem Prob.sub (pg : Prob P g) (sub : Q ⊆ P) : Prob Q g :=
  fun p hp => pg p (sub hp)

set_option maxHeartbeats 1200000 in
theorem Prob.density_nn (pg : Prob P g) : 0 ≤ density P g :=
  prod_nonneg fun p hp => sub_nonneg.mpr (pg p hp).2

set_option maxHeartbeats 1200000 in
theorem eval_next (hp : p ∉ P) (a b : ℕ → ℝ) (f : Point → ℝ) :
    eval (insert p P) a b f =
      b p * eval P a b f + a p * eval P a b (fun D => f (insert p D)) := by
  unfold eval
  rw [sum_powerset_insert hp,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun D hD => ?_
    have np : p ∉ D := fun m => hp (mem_powerset.mp hD m)
    have nq : p ∉ P \ D := fun m => hp (mem_sdiff.mp m).1
    rw [insert_sdiff_of_notMem _ np,prod_insert nq];ring
  · refine sum_congr rfl fun D hD => ?_
    have np : p ∉ D := fun m => hp (mem_powerset.mp hD m)
    rw [prod_insert np,insert_sdiff_insert,sdiff_insert_of_notMem hp];ring

set_option maxHeartbeats 1200000 in
theorem mean_next (hp : p ∉ P) (g : ℕ → ℝ) (f : Point → ℝ) :
    mean (insert p P) g f =
      (1-g p) * mean P g f + g p * mean P g (fun D => f (insert p D)) :=
  eval_next hp _ _ _

set_option maxHeartbeats 1200000 in
theorem amp_next (hp : p ∉ P) (g : ℕ → ℝ) (f : Point → ℝ) (s : Point) :
    amp (insert p P) g f s = (1-g p) * amp P g f s +
    (g p - if p ∈ s then 1 else 0) * amp P g (fun D => f (insert p D)) s :=
  eval_next hp _ _ _

set_option maxHeartbeats 1200000 in
@[simp] theorem mean_empty (g : ℕ → ℝ) (f : Point → ℝ) :
    mean ∅ g f = f ∅ := by simp [mean,eval]

set_option maxHeartbeats 1200000 in
@[simp] theorem amp_empty (g : ℕ → ℝ) (f : Point → ℝ) (s : Point) :
    amp ∅ g f s = f ∅ := by simp [amp,eval]

set_option maxHeartbeats 1200000 in
@[simp] theorem amp_zero (P : Point) (g : ℕ → ℝ) (f : Point → ℝ) :
    amp P g f ∅ = mean P g f := by simp [amp,mean]

set_option maxHeartbeats 1200000 in
theorem amp_skip (hp : p ∉ P) (g : ℕ → ℝ) (f : Point → ℝ) (s : Point) :
    amp P g f (insert p s) = amp P g f s := by
  unfold amp eval
  refine sum_congr rfl fun D hD => ?_
  congr 2
  refine prod_congr rfl fun i hi => ?_
  have ne : i ≠ p := fun e => hp (e ▸ mem_powerset.mp hD hi)
  simp [ne]

set_option maxHeartbeats 1200000 in
theorem mean_mono (pg : Prob P g) (t : ∀ D ⊆ P, f D ≤ h D) :
    mean P g f ≤ mean P g h := by
  refine sum_le_sum fun D hD => mul_le_mul_of_nonneg_left (t D (mem_powerset.mp hD)) ?_
  exact mul_nonneg (prod_nonneg fun i hi => (pg i (mem_powerset.mp hD hi)).1)
    (prod_nonneg fun i hi => sub_nonneg.mpr (pg i (mem_sdiff.mp hi).1).2)

set_option maxHeartbeats 1200000 in
@[simp] theorem mean_const (P : Point) (g : ℕ → ℝ) (x : ℝ) :
    mean P g (fun _ => x) = x := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih => rw [mean_next h];simp only [ih];ring

set_option maxHeartbeats 1200000 in
theorem mean_congr (P : Point) (g : ℕ → ℝ) (e : ∀ D ⊆ P, f D = h D) :
    mean P g f = mean P g h :=
  sum_congr rfl fun D hD => congrArg (_ * ·) (e D (mem_powerset.mp hD))

set_option maxHeartbeats 1200000 in
theorem mean_add (P : Point) (g : ℕ → ℝ) (f h : Point → ℝ) :
    mean P g (fun D => f D + h D) = mean P g f + mean P g h := by
  simp only [mean,eval,mul_add,sum_add_distrib]

set_option maxHeartbeats 1200000 in
theorem mean_sub (P : Point) (g : ℕ → ℝ) (f h : Point → ℝ) :
    mean P g (fun D => f D - h D) = mean P g f - mean P g h := by
  simp only [mean,eval,mul_sub,sum_sub_distrib]

set_option maxHeartbeats 1200000 in
theorem mean_mul (P : Point) (g : ℕ → ℝ) (c : ℝ) (f : Point → ℝ) :
    mean P g (fun D => c * f D) = c * mean P g f := by
  unfold mean eval
  rw [mul_sum];exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

set_option maxHeartbeats 1200000 in
theorem mean_sum {ι : Type*} (P : Point) (g : ℕ → ℝ) (I : Finset ι)
    (f : ι → Point → ℝ) :
    mean P g (fun D => ∑ i ∈ I, f i D) = ∑ i ∈ I, mean P g (f i) := by
  unfold mean eval
  simp_rw [mul_sum]
  rw [sum_comm]

end Cube
end
end R124.Paper.Sift
end

-- R124Port.SiftOrtho
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

namespace Cube

variable {P Q : Point} {p : ℕ} {g : ℕ → ℝ} {f h : Point → ℝ}

set_option maxHeartbeats 1200000 in
theorem amp_sub (P : Point) (g : ℕ → ℝ) (f h : Point → ℝ) (s : Point) :
    amp P g (fun D => f D - h D) s = amp P g f s - amp P g h s := by
  simp only [amp,eval,mul_sub,sum_sub_distrib]

set_option maxHeartbeats 1200000 in
theorem amp_hit (hp : p ∉ P) (g : ℕ → ℝ) (f : Point → ℝ) (s : Point) :
    amp (insert p P) g f (insert p s) =
      (1-g p) * amp P g (fun D => f D - f (insert p D)) s := by
  rw [amp_next hp, amp_skip hp, amp_skip hp, amp_sub, ite_eq_left (mem_insert_self _ _)]
  ring

set_option maxHeartbeats 1200000 in
theorem energy (P : Point) (g : ℕ → ℝ) (f : Point → ℝ) :
    mean P g (fun s => amp P g f s ^ 2) = density P g * mean P g (fun D => f D ^ 2) := by
  induction P using Finset.induction_on generalizing f with
  | empty => simp [density]
  | @insert p P hp ih =>
    let f₁ (D : Point) := f (insert p D)
    have mix :
        mean (insert p P) g (fun s => amp (insert p P) g f s ^ 2) =
          (1-g p)^2 * mean P g (fun s => amp P g f s ^ 2) +
          (1-g p)*g p * mean P g (fun s => amp P g f₁ s ^ 2) := by
      rw [mean_next hp, ←mean_mul, ←mean_mul, ←mean_add,←mean_mul,←mean_mul,←mean_add]
      apply mean_congr
      intro s hs
      have ps : p ∉ s := fun h => hp (hs h)
      rw [amp_hit hp,amp_sub,amp_next hp,ite_eq_right ps]
      dsimp [f₁]
      ring
    rw [mix,ih,ih,mean_next hp]
    simp only [density,prod_insert hp,f₁]
    ring

set_option maxHeartbeats 1200000 in
theorem seen_energy (hp : p ∉ P) (g : ℕ → ℝ) (f : Point → ℝ) :
    mean (insert p P) g (fun s => if p ∈ s then amp (insert p P) g f s ^ 2 else 0) =
      density (insert p P) g * g p * (1-g p) *
        mean P g (fun D => (f D - f (insert p D)) ^ 2) := by
  have z : mean P g (fun s => if p ∈ s then amp (insert p P) g f s ^ 2 else 0) = 0 := by
    refine (mean_congr P g (h:=fun _ => 0) ?_).trans (mean_const _ _ _)
    intro s hs
    exact ite_eq_right fun h => hp (hs h)
  rw [mean_next hp,z]
  simp only [mem_insert_self,ite_true,amp_hit hp,mul_pow]
  rw [mean_mul,energy]
  simp only [density,prod_insert hp]
  ring

set_option maxHeartbeats 1200000 in
theorem lower_energy (P : Point) (g : ℕ → ℝ) (f : Point → ℝ) :
    mean P g (fun s => (1 - (#s:ℝ)) * amp P g f s ^ 2) =
    density P g * (mean P g (fun D => f D ^ 2) -
      ∑ p ∈ P, g p * (1-g p) *
        mean (P.erase p) g (fun D => (f D - f (insert p D)) ^ 2)) := by
  have e (s : Point) (hs : s ⊆ P) :
      (1-(#s:ℝ))*amp P g f s ^ 2 =
      amp P g f s ^ 2 - ∑ p ∈ P, (if p ∈ s then amp P g f s ^ 2 else 0) := by
    rw [← sum_filter,show P.filter (· ∈ s) = s by
      ext i; simp only [mem_filter,and_iff_right_iff_imp];exact fun h => hs h]
    rw [sum_const,nsmul_eq_mul];ring
  rw [mean_congr _ _ e,mean_sub,energy,mean_sum P g P (fun p s =>
    if p ∈ s then amp P g f s ^ 2 else 0),mul_sub,mul_sum]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have t := seen_energy (notMem_erase p P) g f
  rw [insert_erase hp] at t
  rw [t];ring

end Cube
end
end R124.Paper.Sift
end

-- R124Port.SiftExpand
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

namespace Cube

variable {P A B : Point} {p : ℕ} {g : ℕ → ℝ} {f : Point → ℝ}

set_option maxHeartbeats 1200000 in
def hit (A s : Point) : ℝ := if A ⊆ s then 1 else 0

set_option maxHeartbeats 1200000 in
def coeff (P : Point) (g : ℕ → ℝ) (f : Point → ℝ) (A : Point) : ℝ :=
  (-1 : ℝ)^#A * mean (P \ A) g (fun t => f (A ∪ t))

set_option maxHeartbeats 1200000 in
@[simp] theorem hit_empty (s : Point) : hit ∅ s = 1 := by simp [hit]

set_option maxHeartbeats 1200000 in
theorem hit_union (A B s : Point) : hit (A ∪ B) s = hit A s * hit B s := by
  simp only [hit,union_subset_iff]
  split_ifs <;> simp_all

set_option maxHeartbeats 1200000 in
theorem hit_insert (p : ℕ) (A s : Point) :
    hit (insert p A) s = (if p ∈ s then 1 else 0) * hit A s := by
  rw [← singleton_union,hit_union]
  simp [hit]

set_option maxHeartbeats 1200000 in
theorem hit_skip (h : p ∉ A) (s : Point) : hit A (insert p s) = hit A s := by
  have e : A ⊆ insert p s ↔ A ⊆ s := by
    refine ⟨fun h' a ha => (mem_insert.mp (h' ha)).resolve_left ?_,fun t =>
      t.trans (subset_insert _ _)⟩
    exact fun e => h (e ▸ ha)
  simp only [hit,e]

set_option maxHeartbeats 1200000 in
theorem mean_hit (g : ℕ → ℝ) (h : A ⊆ P) :
    mean P g (hit A) = ∏ p ∈ A, g p := by
  induction P using Finset.induction_on generalizing A with
  | empty => obtain rfl := subset_empty.mp h;simp
  | @insert p P hp ih =>
    by_cases ha : p ∈ A
    · have s : A.erase p ⊆ P := by
        intro i hi
        exact (mem_insert.mp (h (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      have z : mean P g (hit A) = 0 := by
        refine (mean_congr P g (h:=fun _ => 0) ?_).trans (mean_const _ _ _)
        intro D sub
        exact ite_eq_right fun e => hp (sub (e ha))
      have u : ∀ D, hit A (insert p D) = hit (A.erase p) D := by
        intro D
        conv_lhs => rw [← insert_erase ha,hit_insert,hit_skip (notMem_erase _ _)]
        simp
      rw [mean_next hp,z];simp only [u,ih s,mul_zero,zero_add,mul_prod_erase _ _ ha]
    · have s : A ⊆ P := fun i hi =>
        (mem_insert.mp (h hi)).resolve_left fun e => ha (e ▸ hi)
      rw [mean_next hp]
      simp only [hit_skip ha,ih s]
      ring

set_option maxHeartbeats 1200000 in
theorem coeff_in (hp : p ∉ P) (ha : p ∉ A) (g : ℕ → ℝ) (f : Point → ℝ) :
    coeff (insert p P) g f (insert p A) =
      -coeff P g (fun D => f (insert p D)) A := by
  simp only [coeff,insert_sdiff_insert,sdiff_insert_of_notMem hp,card_insert_of_notMem ha,
    insert_union,pow_succ]; ring

set_option maxHeartbeats 1200000 in
theorem coeff_out (hp : p ∉ P) (ha : p ∉ A) (g : ℕ → ℝ) (f : Point → ℝ) :
    coeff (insert p P) g f A =
      (1-g p) * coeff P g f A + g p * coeff P g (fun D => f (insert p D)) A := by
  have np : p ∉ P \ A := fun h => hp (mem_sdiff.mp h).1
  simp only [coeff,insert_sdiff_of_notMem _ ha,mean_next np,union_insert]
  ring

set_option maxHeartbeats 1200000 in
theorem expand (P : Point) (g : ℕ → ℝ) (f : Point → ℝ) (s : Point) :
    amp P g f s = ∑ A ∈ P.powerset, coeff P g f A * hit A s := by
  induction P using Finset.induction_on generalizing f with
  | empty => simp [coeff]
  | @insert p P hp ih =>
    rw [amp_next hp,ih,ih,sum_powerset_insert hp,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have ha : p ∉ A := fun m => hp (mem_powerset.mp hA m)
    rw [coeff_in hp ha,coeff_out hp ha,hit_insert];ring

set_option maxHeartbeats 1200000 in
theorem coeff_abs (pg : Prob P g) (hf : ∀ D ⊆ P, f D ∈ Set.Icc (0:ℝ) 1)
    (ha : A ⊆ P) : |coeff P g f A| ≤ 1 := by
  have sub (t : Point) (ht : t ⊆ P \ A) := hf (A ∪ t)
    (union_subset ha (ht.trans sdiff_subset))
  have y := pg.sub (show P \ A ⊆ P from sdiff_subset)
  have a := mean_mono (f:=fun _ => 0) (h:=fun t => f (A ∪ t)) y (fun t ht => (sub t ht).1)
  have b := mean_mono (h:=fun _ => 1) (f:=fun t => f (A ∪ t)) y (fun t ht => (sub t ht).2)
  rw [mean_const] at a b
  rwa [coeff,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg a]

end Cube
end
end R124.Paper.Sift
end

-- R124Port.SiftTail
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

namespace Cube

variable {P Q : Point} {p : ℕ} {g w : ℕ → ℝ} {c : ℝ}

set_option maxHeartbeats 1200000 in
def loadSum (w : ℕ → ℝ) (A : Point) := ∑ i ∈ A, w i
set_option maxHeartbeats 1200000 in
def tail (c : ℝ) := Real.exp (12-1/4/c)
set_option maxHeartbeats 1200000 in
def envelope (w : ℕ → ℝ) (c : ℝ) (A : Point) := Real.exp ((loadSum w A - 1/4)/c)

set_option maxHeartbeats 1200000 in
structure Thin (P : Point) (g w : ℕ → ℝ) (c : ℝ) : Prop where
  prob : Prob P g
  pos : 0 < c
  small : c ≤ 1/4
  size : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ c
  budget : ∑ i ∈ P, g i * w i ≤ 4*c

set_option maxHeartbeats 1200000 in
theorem Thin.sub (t : Thin P g w c) (s : Q ⊆ P) : Thin Q g w c where
  prob := t.prob.sub s
  pos := t.pos
  small := t.small
  size i hi := t.size i (s hi)
  budget := (sum_le_sum_of_subset_of_nonneg s
    fun i hi _ => mul_nonneg (t.prob i hi).1 (t.size i hi).1).trans t.budget

set_option maxHeartbeats 1200000 in
theorem mgf (P : Point) (g w : ℕ → ℝ) (c : ℝ) :
    mean P g (fun D => Real.exp (loadSum w D/c)) =
    ∏ i ∈ P, (1-g i + g i * Real.exp (w i/c)) := by
  induction P using Finset.induction_on with
  | empty => simp [loadSum]
  | @insert p P hp ih =>
    have e (D : Point) (hd : D ⊆ P) :
        Real.exp (loadSum w (insert p D)/c) =
        Real.exp (w p/c) * Real.exp (loadSum w D/c) := by
      have h : p ∉ D := fun m => hp (hd m)
      rw [loadSum,sum_insert h,add_div,Real.exp_add];rfl
    rw [mean_next hp,mean_congr _ _ e,mean_mul,ih,prod_insert hp]
    ring

set_option maxHeartbeats 1200000 in
theorem exp_linear {x : ℝ} (l : 0 ≤ x) (u : x ≤ 1) : Real.exp x ≤ 1+3*x := by
  have a := Real.add_one_le_exp (-x)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at a
  have b : Real.exp x ≤ 3 := (Real.exp_le_exp_of_le u).trans (by linarith [Real.exp_one_lt_d9])
  nlinarith

set_option maxHeartbeats 1200000 in
theorem Thin.moment (t : Thin P g w c) : mean P g (envelope w c) ≤ tail c := by
  have hc := t.pos
  have v :
      mean P g (fun D => Real.exp (loadSum w D/c)) ≤ Real.exp 12 := by
    rw [mgf]
    calc
      _ ≤ ∏ i ∈ P, Real.exp (3 * (g i*w i) / c) := by
        refine Finset.prod_le_prod₀ (fun i hi => add_nonneg (sub_nonneg.mpr (t.prob i hi).2)
          (mul_nonneg (t.prob i hi).1 (Real.exp_pos _).le)) ?_
        intro i hi
        obtain ⟨e,d⟩ := t.size i hi
        have z := exp_linear (div_nonneg e hc.le) ((div_le_one hc).mpr d)
        refine le_trans ?_ (Real.add_one_le_exp _)
        convert (add_le_add_right (mul_le_mul_of_nonneg_left z (t.prob i hi).1)
          (1-g i)) using 1; ring
      _ ≤ _ := by
        rw [← Real.exp_sum,Real.exp_le_exp,← sum_div,← mul_sum,div_le_iff₀ hc]
        linarith [t.budget]
  have e (D : Point) : envelope w c D =
      Real.exp (-(1/4/c)) * Real.exp (loadSum w D/c) := by
    rw [envelope,← Real.exp_add];congr 1; ring
  rw [mean_congr P g (fun D _ => e D),mean_mul]
  refine (mul_le_mul_of_nonneg_left v (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,tail];congr 1;ring

end Cube
end
end R124.Paper.Sift
end

-- R124Port.SiftTaper
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

namespace Cube

variable {P Q : Point} {p : ℕ} {g w : ℕ → ℝ} {c : ℝ}

set_option maxHeartbeats 1200000 in
def cut (x : ℝ) := max 0 (min 1 (2-2*x))
set_option maxHeartbeats 1200000 in
def tap (w : ℕ → ℝ) (s : Point) := cut (loadSum w s)

set_option maxHeartbeats 1200000 in
theorem cut_range (x : ℝ) : cut x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

set_option maxHeartbeats 1200000 in
theorem cut_one {x : ℝ} (h : x ≤ 1/2) : cut x = 1 := by
  rw [cut,min_eq_left (by linarith),max_eq_right zero_le_one]

set_option maxHeartbeats 1200000 in
theorem cut_zero {x : ℝ} (h : 1 ≤ x) : cut x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

set_option maxHeartbeats 1200000 in
theorem cut_steps {x y : ℝ} (h : 0 ≤ y) :
    0 ≤ cut x - cut (x+y) ∧ cut x - cut (x+y) ≤ 2*y := by
  unfold cut
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

set_option maxHeartbeats 1200000 in
theorem tap_range (w : ℕ → ℝ) (D : Point) : tap w D ∈ Set.Icc (0:ℝ) 1 :=
  cut_range _

set_option maxHeartbeats 1200000 in
theorem tap_margin (w : ℕ → ℝ) (D : Point) (hc : 0 < c) :
    1 - envelope w c D ≤ tap w D ^ 2 := by
  by_cases h : loadSum w D ≤ 1/2
  · rw [tap,cut_one h,one_pow];exact sub_le_self _ (Real.exp_pos _).le
  have b : (0:ℝ) ≤ (loadSum w D - 1/4)/c := div_nonneg (by linarith) hc.le
  have a : 1 ≤ envelope w c D := Real.one_le_exp_iff.mpr b
  exact (sub_nonpos.mpr a).trans (sq_nonneg _)

set_option maxHeartbeats 1200000 in
theorem tap_diff {D : Point} (hp : p ∉ D) (hc : 0 < c) (h : 0 ≤ w p)
    (t : w p ≤ 1/4) :
    (tap w D - tap w (insert p D)) ^ 2 ≤ (2 * w p) * envelope w c D := by
  have e : tap w (insert p D) = cut (loadSum w D+w p) := by
    simp [tap,loadSum,hp,add_comm]
  by_cases u : loadSum w D ≤ 1/4
  · rw [e,cut_one (by linarith),tap,cut_one (by linarith),sub_self,zero_pow (by decide)]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have b : (0:ℝ) ≤ (loadSum w D - 1/4)/c := div_nonneg (by linarith) hc.le
  have a : 1 ≤ envelope w c D := Real.one_le_exp_iff.mpr b
  obtain ⟨l,r⟩ := cut_steps (x:=loadSum w D) h
  rw [e,tap,sq]
  exact mul_le_mul r (by linarith) l (by positivity)

set_option maxHeartbeats 1200000 in
theorem Thin.mass (t : Thin P g w c) :
    1-tail c ≤ mean P g (fun D => tap w D ^ 2) ∧
    mean P g (fun D => tap w D ^ 2) ≤ mean P g (tap w) ∧
    mean P g (tap w) ≤ 1 := by
  have y := mean_mono (f:=fun D => 1 - envelope w c D) (h:=fun D => tap w D ^ 2)
    t.prob (fun D _ => tap_margin _ _ t.pos)
  rw [mean_sub,mean_const] at y
  refine ⟨(sub_le_sub_left t.moment _).trans y, mean_mono t.prob ?_, ?_⟩
  · intro D _
    obtain ⟨a,b⟩ := tap_range w D
    nlinarith
  · exact (mean_mono (h:=fun _ => 1) t.prob (fun D _ => (tap_range w D).2)).trans_eq
      (mean_const _ _ _)

set_option maxHeartbeats 1200000 in
theorem Thin.penalty (t : Thin P g w c) :
    ∑ p ∈ P, g p * (1-g p) *
      mean (P.erase p) g (fun D => (tap w D - tap w (insert p D)) ^ 2) ≤ 2*tail c := by
  have tt : 0 ≤ tail c := (Real.exp_pos _).le
  calc
    _ ≤ ∑ p ∈ P, g p * w p * (2*tail c) := by
      apply sum_le_sum
      intro p hp
      have tp := t.sub (erase_subset p P)
      obtain ⟨a,b⟩ := t.size p hp
      obtain ⟨v,x⟩ := t.prob p hp
      have y := mean_mono (f:=fun D => (tap w D - tap w (insert p D)) ^ 2)
        (h:=fun D => 2*w p*envelope w c D) tp.prob (fun D hs =>
          tap_diff (fun e => notMem_erase p P (hs e)) t.pos a (b.trans t.small))
      rw [mean_mul] at y
      have z := mul_le_mul_of_nonneg_left tp.moment (show 0 ≤ 2*w p by positivity)
      have y' := mul_le_mul_of_nonneg_left (y.trans z)
        (mul_nonneg v (sub_nonneg.mpr x))
      refine y'.trans ?_
      have r : 0 ≤ g p ^ 2 * w p * tail c := by positivity
      linarith
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) (t.budget.trans (by linarith [t.small]))

end Cube
end
end R124.Paper.Sift
end

-- R124Port.SiftSandwich
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

namespace Cube

variable {P Q : Point} {p : ℕ} {g w : ℕ → ℝ} {c : ℝ}

set_option maxHeartbeats 1200000 in
def squareAmp (P : Point) (g w : ℕ → ℝ) (s : Point) :=
  amp P g (tap w) s ^ 2
set_option maxHeartbeats 1200000 in
def negative (P : Point) (g w : ℕ → ℝ) (s : Point) :=
  (1 - (#s:ℝ)) * squareAmp P g w s
set_option maxHeartbeats 1200000 in
def clear (s : Point) : ℝ := if s = ∅ then 1 else 0

set_option maxHeartbeats 1200000 in
theorem Thin.sandwich (t : Thin P g w c) (s : Point) :
    negative P g w s ≤ clear s ∧
    (1-2*tail c)*clear s ≤ squareAmp P g w s := by
  by_cases z : s = ∅
  · subst s
    have m := t.mass
    have n := (mean_mono (f:=fun _ => 0) (h:=tap w)
      t.prob fun D _ => (tap_range w D).1)
    rw [mean_const] at n
    have e := m.1.trans m.2.1
    simp only [negative,clear,squareAmp,amp_zero,card_empty,Nat.cast_zero,sub_zero,one_mul,
      ite_true,mul_one]
    constructor
    · nlinarith [m.2.2]
    · nlinarith [sq_nonneg (mean P g (tap w)-1)]
  · have h : 1 ≤ (#s:ℝ) := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr z)
    simp only [negative,clear,squareAmp,ite_eq_right z,mul_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _),sq_nonneg _⟩

set_option maxHeartbeats 1200000 in
theorem Thin.upper_mean (t : Thin P g w c) :
    mean P g (squareAmp P g w) ≤ density P g := by
  have h := t.mass
  unfold squareAmp
  rw [energy]
  exact mul_le_of_le_one_right t.prob.density_nn (h.2.1.trans h.2.2)

set_option maxHeartbeats 1200000 in
theorem Thin.lower_mean (t : Thin P g w c) :
    density P g * (1-3*tail c) ≤ mean P g (negative P g w) := by
  unfold negative squareAmp
  rw [lower_energy]
  apply mul_le_mul_of_nonneg_left _ t.prob.density_nn
  linarith only [t.mass.1,t.penalty]

set_option maxHeartbeats 1200000 in
def support (P : Point) (w : ℕ → ℝ) :=
  P.powerset.filter (fun A => loadSum w A < 1)

set_option maxHeartbeats 1200000 in
theorem Thin.expansion (t : Thin P g w c) (s : Point) :
    amp P g (tap w) s = ∑ A ∈ support P w, coeff P g (tap w) A * hit A s := by
  rw [expand]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro A hA n
  have q : 1 ≤ loadSum w A := le_of_not_gt fun h => n (mem_filter.mpr ⟨hA,h⟩)
  have a : mean (P \ A) g (fun D => tap w (A ∪ D)) = 0 := by
    refine (mean_congr _ _ (h:=fun _ => 0) ?_).trans (mean_const _ _ _)
    intro D hs
    apply cut_zero
    have pa : A ⊆ P := mem_powerset.mp hA
    have pd : A ∪ D ⊆ P := union_subset pa (hs.trans sdiff_subset)
    exact q.trans (sum_le_sum_of_subset_of_nonneg subset_union_left
      (fun i hi _ => (t.size i (pd hi)).1))
  rw [coeff,a,mul_zero,zero_mul]

set_option maxHeartbeats 1200000 in
theorem Thin.expand_quad (t : Thin P g w c) (Q s : Point) :
    hit Q s * squareAmp P g w s =
      ∑ A ∈ support P w, ∑ B ∈ support P w,
        (coeff P g (tap w) A * coeff P g (tap w) B) * hit (Q ∪ (A ∪ B)) s := by
  rw [squareAmp,t.expansion,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro A _
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [hit_union,hit_union];ring

end Cube
end
end R124.Paper.Sift
end

-- R124Port.SiftFunctional
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

namespace Cube

set_option maxHeartbeats 1200000 in
abbrev Law := (Point → ℝ) →ₗ[ℝ] ℝ
set_option maxHeartbeats 1200000 in
def ideal (P : Point) (g : ℕ → ℝ) : Law where
  toFun := mean P g
  map_add' := mean_add P g
  map_smul' c f := mean_mul P g c f

set_option maxHeartbeats 1200000 in
def rows {ι : Type*} (R : Finset ι) (u : ι → ℝ) (D : ι → Point) : Law where
  toFun f := ∑ i ∈ R, u i * f (D i)
  map_add' f h := by simp [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c f := by simp [Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]

set_option maxHeartbeats 1200000 in
def Ordered (P : Point) (L : Law) :=
  ∀ f h : Point → ℝ, (∀ s ⊆ P, f s ≤ h s) → L f ≤ L h

set_option maxHeartbeats 1200000 in
theorem rows_order {ι : Type*} {P : Point} {R : Finset ι} {u : ι → ℝ} {D : ι → Point}
    (n : ∀ i ∈ R, 0 ≤ u i) (d : ∀ i ∈ R, D i ⊆ P) : Ordered P (rows R u D) :=
  fun _ _ h => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _ (d i hi)) (n i hi)

set_option maxHeartbeats 1200000 in
def bilError (P : Point) (w : ℕ → ℝ) (L : Law) (Q : Point) :=
  ∑ A ∈ support P w, ∑ B ∈ support P w, |L (hit (Q ∪ (A ∪ B)))|

set_option maxHeartbeats 1200000 in
def remainder (P : Point) (w : ℕ → ℝ) (L : Law) :=
  bilError P w L ∅ + ∑ p ∈ P, bilError P w L {p}

variable {P Q : Point} {p : ℕ} {g w : ℕ → ℝ} {c : ℝ}

set_option maxHeartbeats 1200000 in
theorem bil_nn (P : Point) (w : ℕ → ℝ) (L : Law) (Q : Point) :
    0 ≤ bilError P w L Q := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

set_option maxHeartbeats 1200000 in
theorem Thin.quadratic (t : Thin P g w c) (L : Law) (Q : Point) :
    |L (fun s => hit Q s * squareAmp P g w s)| ≤ bilError P w L Q := by
  let a := coeff P g (tap w)
  have e : (fun s => hit Q s * squareAmp P g w s) =
      ∑ A ∈ support P w, ∑ B ∈ support P w,
        (a A * a B) • hit (Q ∪ (A ∪ B)) := by
    ext s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,a]
    exact t.expand_quad _ _
  have b : ∀ A ∈ support P w, |a A| ≤ 1 := fun _ h =>
    coeff_abs t.prob (fun D _ => tap_range _ D) (mem_powerset.mp (mem_filter.mp h).1)
  rw [e,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A ha => ?_)
  rw [map_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B hb => ?_)
  rw [map_smul,smul_eq_mul,abs_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right (abs_nonneg _) (b B hb)).trans (b A ha))

set_option maxHeartbeats 1200000 in
theorem Thin.square_error (t : Thin P g w c) (L : Law) :
    |L (squareAmp P g w)| ≤ remainder P w L := by
  have h := t.quadratic L ∅
  simp only [hit_empty,one_mul] at h
  exact h.trans (le_add_of_nonneg_right (sum_nonneg fun p _ => bil_nn _ _ _ _))

set_option maxHeartbeats 1200000 in
def lowerPoly (P : Point) (g w : ℕ → ℝ) :=
  squareAmp P g w - ∑ p ∈ P, (fun s => hit {p} s * squareAmp P g w s)

set_option maxHeartbeats 1200000 in
theorem lowerPoly_agree (P : Point) (g w : ℕ → ℝ) {s : Point} (hs : s ⊆ P) :
    lowerPoly P g w s = negative P g w s := by
  have e : P.filter (· ∈ s) = s := by
    ext i;simp only [mem_filter,and_iff_right_iff_imp];exact fun h => hs h
  simp only [lowerPoly,Pi.sub_apply,Finset.sum_apply,hit,singleton_subset_iff,ite_mul,one_mul,
    zero_mul,← sum_filter,e,sum_const,nsmul_eq_mul,negative]
  ring

set_option maxHeartbeats 1200000 in
theorem Thin.lower_error (t : Thin P g w c) (L : Law) :
    |L (lowerPoly P g w)| ≤ remainder P w L := by
  have h := t.quadratic L ∅
  simp only [hit_empty,one_mul] at h
  rw [lowerPoly,map_sub,map_sum]
  refine (abs_sub _ _).trans (add_le_add h ((abs_sum_le_sum_abs _ _).trans ?_))
  exact sum_le_sum fun p _ => t.quadratic L {p}

end Cube
end
end R124.Paper.Sift
end

-- R124Port.SiftLemma
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

namespace Cube

variable {P Q : Point} {p : ℕ} {g w : ℕ → ℝ} {c : ℝ}

set_option maxHeartbeats 1200000 in
theorem deviation {s v e r : ℝ} (n : 0 ≤ v) (p : 0 ≤ e) (q : e ≤ 1/4) (a : 0 ≤ r)
    (l : v*(1-3*e) - r ≤ s) (u : (1-2*e)*s ≤ v + r) :
    |s-v| ≤ 4*e*v + 2*r := by
  rw [abs_le]
  constructor
  · linarith only [l,a,mul_nonneg n p]
  · have b : (1-2*e)*s ≤ (1-2*e)*(v+(4*e*v+2*r)) := by
      have b1 : 0 ≤ (1-4*e)*(2*e*v+r) := mul_nonneg (by linarith) (by positivity)
      linarith only [b1,u]
    have y := le_of_mul_le_mul_left b (show 0 < 1-2*e by linarith)
    linarith

set_option maxHeartbeats 1200000 in
theorem fundamental {L : Law} {X : ℝ} (t : Thin P g w c) (o : Ordered P L)
    (x : 0 ≤ X) (q : tail c ≤ 1/4) :
    |L clear - X * density P g| ≤
      4*tail c*(X*density P g) + 2*remainder P w (L - X • ideal P g) := by
  let U := squareAmp P g w
  let V := lowerPoly P g w
  let E := remainder P w (L - X • ideal P g)
  have a : 0 ≤ E := add_nonneg (bil_nn _ _ _ _) (sum_nonneg fun _ _ => bil_nn _ _ _ _)
  refine deviation (mul_nonneg x t.prob.density_nn) (Real.exp_pos _).le q a ?_ ?_
  · have m : L V ≤ L clear := by
      apply o
      intro s hs
      dsimp [V]
      rw [lowerPoly_agree _ _ _ hs]
      exact (t.sandwich s).1
    have z : density P g * (1-3*tail c) ≤ mean P g V := by
      refine t.lower_mean.trans_eq (mean_congr P g ?_)
      exact fun s hs => (lowerPoly_agree _ _ _ hs).symm
    have b : |L V - X*mean P g V| ≤ E := t.lower_error _
    linarith only [m,mul_le_mul_of_nonneg_left z x,(abs_le.mp b).1]
  · have m : (1-2*tail c)*L clear ≤ L U := by
      rw [← smul_eq_mul,← map_smul]
      exact o _ _ fun s _ => (t.sandwich s).2
    have z : mean P g U ≤ density P g := t.upper_mean
    have b : |L U - X*mean P g U| ≤ E := t.square_error _
    linarith only [m,mul_le_mul_of_nonneg_left z x,(abs_le.mp b).2]

set_option maxHeartbeats 1200000 in
theorem remainder_bound {L : Law} {B : ℝ}
    (e : ∀ Q ⊆ P, #Q ≤ 1 → ∀ A ∈ support P w, ∀ D ∈ support P w,
      |L (hit (Q ∪ (A ∪ D)))| ≤ B) :
    remainder P w L ≤ (1+(#P:ℝ)) * (#(support P w):ℝ)^2 * B := by
  have h (Q : Point) (hq : Q ⊆ P) (k : #Q ≤ 1) :
      bilError P w L Q ≤ (#(support P w):ℝ)^2 * B := by
    calc
      _ ≤ ∑ _ ∈ support P w, ∑ _ ∈ support P w, B :=
        sum_le_sum fun A ha => sum_le_sum fun D hd => e _ hq k _ ha _ hd
      _ = _ := by rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul];ring
  have u := add_le_add (h ∅ (empty_subset _) (by simp))
    (sum_le_sum (s:=P) fun p hp => h {p} (singleton_subset_iff.mpr hp) (by simp))
  rw [sum_const,nsmul_eq_mul] at u
  exact u.trans_eq (by ring)

end Cube
end
end R124.Paper.Sift
end

-- R124Port.SiftBudget
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open Euler
variable {P Q : Finset ℕ} {p m n : ℕ}

set_option maxHeartbeats 1200000 in
def g (p : ℕ) : ℝ := 1 / (p.totient:ℝ)

set_option maxHeartbeats 1200000 in
theorem range_g (hp : p.Prime) : 0 ≤ g p ∧ g p ≤ 1 := by
  have pp : 1 ≤ (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  exact ⟨by unfold g;positivity,one_div_le_one_div_of_le zero_lt_one pp |>.trans_eq one_div_one⟩

set_option maxHeartbeats 1200000 in
theorem g_formula (hp : p.Prime) : g p = 1 / ((p:ℝ)-1) := by
  rw [g,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]

set_option maxHeartbeats 1200000 in
theorem g_bound (hp : p.Prime) : g p ≤ 2 / (p:ℝ) := by
  rw [g_formula hp,div_le_div_iff₀ (ppositive hp) (Nat.cast_pos.mpr hp.pos)]
  linarith only [show (2:ℝ) ≤ p by exact_mod_cast hp.two_le]

set_option maxHeartbeats 1200000 in
theorem pack_dvd_iff (s : sound P) : Euler.pack P ∣ n ↔ ∀ p ∈ P, p ∣ n := by
  constructor
  · exact fun d p hp => (dvd_prod_of_mem (fun i => i) hp).trans d
  intro h
  by_cases z : n = 0
  · simp [z]
  have e : P ⊆ n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨s _ hp,h _ hp,z⟩
  exact (prod_dvd_prod_of_subset _ _ (fun i => i) e).trans (Nat.prod_primeFactors_dvd n)

set_option maxHeartbeats 1200000 in
theorem log_pack (s : sound P) :
    Real.log (Euler.pack P:ℝ) = ∑ i ∈ P, Real.log i := by
  rw [Euler.pack,Nat.cast_prod,Real.log_prod (fun p hp => (Nat.cast_pos.mpr (s p hp).pos).ne')]

set_option maxHeartbeats 1200000 in
theorem divisors_log (s : sound P) (n : ℕ) :
    ∑ i ∈ P, (if i ∣ n+1 then Real.log i else 0) ≤ Real.log (↑(n+1:ℕ)) := by
  rw [← sum_filter]
  have e := s.sub (filter_subset (fun i => i ∣ n+1) P)
  rw [← log_pack e]
  have a : Euler.pack {i ∈ P | i ∣ n+1} ∣ n+1 := (pack_dvd_iff e).mpr fun i hi => (mem_filter.mp hi).2
  exact Real.log_le_log (Nat.cast_pos.mpr e.pos) (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) a))

set_option maxHeartbeats 1200000 in
theorem log_cost (s : sound P) (n : ℕ) :
    ∑ i ∈ P, (↑(n/i:ℕ):ℝ) * Real.log i ≤ (n:ℝ) * Real.log n := by
  have h (i : ℕ) : (↑(n/i:ℕ):ℝ) * Real.log i =
      ∑ j ∈ range n, if i ∣ j+1 then Real.log i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
  simp_rw [h]
  rw [sum_comm]
  refine le_trans (b:=∑ _ ∈ range n,Real.log n) (sum_le_sum fun j hj => ?_) ?_
  · exact (divisors_log s j).trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_range.mp hj)))
  · rw [sum_const,nsmul_eq_mul,card_range]

set_option maxHeartbeats 1200000 in
theorem prime_budget (s : sound P) {y : ℝ} (hy : 1 ≤ y) (h : ∀ i ∈ P, (i:ℝ) ≤ y) :
    ∑ i ∈ P, g i * Real.log i ≤ 4 * Real.log y := by
  let n := ⌊y⌋₊
  have u : ∀ i ∈ P, i ≤ n := fun i hi => Nat.le_floor (h i hi)
  have v : 1 ≤ n := Nat.le_floor (by simpa using hy)
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr v
  refine le_of_mul_le_mul_left ?_ pn
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ P, 4 * ((↑(n/i:ℕ):ℝ)*Real.log i) := by
      apply sum_le_sum
      intro i hi
      have pi := s i hi
      have l : 0 ≤ Real.log i := Real.log_nonneg (by exact_mod_cast pi.one_le)
      have r : 1 ≤ n / i := Nat.div_pos (u i hi) pi.pos
      have a : (n:ℝ) < (↑(n/i:ℕ):ℝ)*i+i := by exact_mod_cast Nat.lt_div_mul_add pi.pos
      have b : (i:ℝ) ≤ (↑(n/i:ℕ):ℝ)*i := le_mul_of_one_le_left (by positivity) (by exact_mod_cast r)
      rw [← mul_assoc,←mul_assoc]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (g_bound pi) pn.le).trans ?_) l
      rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr pi.pos)]
      linarith
    _ ≤ 4 * (n * Real.log n) := by
      rw [← mul_sum];exact mul_le_mul_of_nonneg_left (log_cost s n) (by norm_num)
    _ ≤ _ := by
      have r := Real.log_le_log pn (Nat.floor_le (show 0 ≤ y by linarith))
      nlinarith

end
end R124.Paper.Sift
end

-- R124Port.SiftSmallPrimes
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open R124.Paper.Sift.Cube
variable {P A B Q : Point} {D c : ℝ}

set_option maxHeartbeats 1200000 in
def cost (D : ℝ) (p : ℕ) := Real.log (p:ℝ) / Real.log D

set_option maxHeartbeats 1200000 in
structure Tiny (P : Point) (D c : ℝ) : Prop where
  primes : Euler.sound P
  level : 1 < D
  pos : 0 < c
  small : c ≤ 1/4
  size : ∀ i ∈ P, (i:ℝ) ≤ D^c

set_option maxHeartbeats 1200000 in
theorem Tiny.thin (t : Tiny P D c) : Thin P g (cost D) c where
  prob p hp := range_g (t.primes _ hp)
  pos := t.pos
  small := t.small
  size i hi := by
    have ps := t.primes _ hi
    have m := Real.log_le_log (Nat.cast_pos.mpr ps.pos) (t.size _ hi)
    have a := Real.log_pos t.level
    rw [Real.log_rpow (zero_lt_one.trans t.level)] at m
    exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast ps.one_le)) a.le,(div_le_iff₀ a).mpr m⟩
  budget := by
    have b := prime_budget t.primes (Real.one_le_rpow t.level.le t.pos.le) t.size
    rw [Real.log_rpow (zero_lt_one.trans t.level)] at b
    simp only [cost,← mul_div_assoc,←sum_div]
    rw [div_le_iff₀ (Real.log_pos t.level)]
    linarith

set_option maxHeartbeats 1200000 in
theorem Tiny.limited (t : Tiny P D c) (p : ℕ) (hp : p ∈ P) : (p:ℝ) ≤ D := by
  refine (t.size p hp).trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le t.level.le (show c ≤ 1 by linarith [t.small])

set_option maxHeartbeats 1200000 in
theorem Tiny.cap (t : Tiny P D c) (h : Q ⊆ P) (q : #Q ≤ 1) :
    (Euler.pack Q:ℝ) ≤ D := by
  rcases (card_le_one_iff_subsingleton.mp q) with z
  rcases Q.eq_empty_or_nonempty with u | ⟨p,hp⟩
  · simpa [u,Euler.pack] using t.level.le
  have e : Q = {p} := by
    exact eq_singleton_iff_unique_mem.mpr ⟨hp,fun i hi => z hi hp⟩
  simpa [e,Euler.pack] using t.limited p (h hp)

set_option maxHeartbeats 1200000 in
theorem Tiny.bound (t : Tiny P D c) (h : A ∈ support P (cost D)) :
    (Euler.pack A:ℝ) < D := by
  obtain ⟨a,s⟩ := mem_filter.mp h
  have x := t.primes.sub (mem_powerset.mp a)
  have r := Real.log_pos t.level
  apply (Real.log_lt_log_iff (Nat.cast_pos.mpr x.pos) (zero_lt_one.trans t.level)).mp
  rw [log_pack x]
  simp only [loadSum,cost,←sum_div] at s
  exact (div_lt_one r).mp s

set_option maxHeartbeats 1200000 in
theorem Tiny.card (t : Tiny P D c) :
    (#P:ℝ) ≤ D ∧ (#(support P (cost D)):ℝ) ≤ D := by
  have z := zero_le_one.trans t.level.le
  refine ⟨level_card (fun p hp => ⟨(t.primes p hp).one_le,t.limited _ hp⟩) z,?_⟩
  have s : ∀ A ∈ support P (cost D), Euler.sound A :=
    fun _ h => t.primes.sub (mem_powerset.mp (mem_filter.mp h).1)
  have inj : Set.InjOn Euler.pack (support P (cost D) : Set Point) := by
    intro A ha B hb e
    exact (s A ha).factors.symm.trans ((congrArg Nat.primeFactors e).trans (s B hb).factors)
  rw [← card_image_of_injOn inj]
  apply level_card _ z
  intro d hd
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
  exact ⟨(s A ha).pos,(t.bound ha).le⟩

set_option maxHeartbeats 1200000 in
theorem pack_union_bound (s : Euler.sound A) (r : Euler.sound B) :
    (Euler.pack (A ∪ B):ℝ) ≤ (Euler.pack A:ℝ) * Euler.pack B := by
  have d : Euler.pack (A ∪ B) ∣ Euler.pack A * Euler.pack B := by
    rw [pack_dvd_iff (s.union r)]
    intro p hp
    exact (mem_union.mp hp).elim
      (fun a => dvd_mul_of_dvd_left ((pack_dvd_iff s).mp dvd_rfl p a) _)
      (fun b => dvd_mul_of_dvd_right ((pack_dvd_iff r).mp dvd_rfl p b) _)
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos s.pos r.pos) d

set_option maxHeartbeats 1200000 in
theorem Tiny.triple (t : Tiny P D c) (h : Q ⊆ P) (q : #Q ≤ 1)
    (a : A ∈ support P (cost D)) (b : B ∈ support P (cost D)) :
    Q ∪ (A ∪ B) ⊆ P ∧ (Euler.pack (Q ∪ (A ∪ B)):ℝ) ≤ D^3 := by
  have ha := mem_powerset.mp (mem_filter.mp a).1
  have hb := mem_powerset.mp (mem_filter.mp b).1
  refine ⟨union_subset h (union_subset ha hb),?_⟩
  have d := zero_le_one.trans t.level.le
  rw [show D^3 = D*(D*D) by ring]
  apply (pack_union_bound (t.primes.sub h) (t.primes.sub (union_subset ha hb))).trans
  refine mul_le_mul (t.cap h q) ?_ (Nat.cast_nonneg _) d
  apply (pack_union_bound (t.primes.sub ha) (t.primes.sub hb)).trans
  exact mul_le_mul (t.bound a).le (t.bound b).le (Nat.cast_nonneg _) d

end
end R124.Paper.Sift
end

-- R124Port.SiftSample
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open R124.Paper.Sift.Cube
variable {P A : Point} {D c : ℝ} {m : ℕ}

set_option maxHeartbeats 1200000 in
def law (N : ℕ) (ij : Pair) (b : ℕ) (P : Point) (m : ℕ) : Law :=
  rows (candidates N ij b) (fun a => if m ∣ a.2 then unit N else 0) (marks P)

set_option maxHeartbeats 1200000 in
def sifted (N : ℕ) (ij : Pair) (b : ℕ) (P : Point) (m : ℕ) :=
  ∑ a ∈ candidates N ij b, if m ∣ a.2 then startWeight N P a else 0

set_option maxHeartbeats 1200000 in
def volume (N : ℕ) (ij : Pair) (m : ℕ) :=
  ref N ij * unit N / m.totient

set_option maxHeartbeats 1200000 in
def delta (N : ℕ) (ij : Pair) (b : ℕ) (P : Point) (m : ℕ) :=
  law N ij b P m - volume N ij m • ideal P g

set_option maxHeartbeats 1200000 in
theorem unit_nn (N : ℕ) : 0 ≤ unit N := by unfold unit;positivity

set_option maxHeartbeats 1200000 in
theorem ref_nn (N : ℕ) (ij : Pair) : 0 ≤ ref N ij := by
  unfold ref
  exact div_nonneg (sum_nonneg fun x hx => (Dispersion.inv_bounds (mem_Ioc.mp hx).1).1.le)
    (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
theorem vol_nn (N : ℕ) (ij : Pair) (m : ℕ) : 0 ≤ volume N ij m :=
  div_nonneg (mul_nonneg (ref_nn _ _) (unit_nn _)) (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
theorem law_order (N : ℕ) (ij : Pair) (b : ℕ) (P : Point) (m : ℕ) :
    Ordered P (law N ij b P m) := by
  apply rows_order
  · intro i _
    split
    · exact unit_nn _
    · exact le_rfl
  · exact fun i _ => filter_subset _ _

set_option maxHeartbeats 1200000 in
theorem law_clear (N : ℕ) (ij : Pair) (b : ℕ) (P : Point) (m : ℕ) :
    law N ij b P m clear = sifted N ij b P m := by
  refine sum_congr rfl fun a _ => ?_
  have e : marks P a = ∅ ↔ ∀ p ∈ P, ¬ p ∣ a.2 := filter_eq_empty_iff
  simp only [clear,e,startWeight,unit]
  split_ifs <;> simp

set_option maxHeartbeats 1200000 in
theorem marks_iff (s : Euler.sound A) (sub : A ⊆ P) (a : Pair) :
    A ⊆ marks P a ↔ Euler.pack A ∣ a.2 := by
  rw [pack_dvd_iff s]
  exact ⟨fun h _ hp => (mem_filter.mp (h hp)).2, fun h p hp => mem_filter.mpr ⟨sub hp,h p hp⟩⟩

set_option maxHeartbeats 1200000 in
theorem law_hit (N : ℕ) (ij : Pair) (b : ℕ) (s : Euler.sound A)
    (sub : A ⊆ P) (co : m.Coprime (Euler.pack A)) :
    law N ij b P m (hit A) = normCount N ij b (m*Euler.pack A) := by
  unfold normCount raw
  rw [← nsmul_eq_mul,← sum_const, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have e : m * Euler.pack A ∣ a.2 ↔ m ∣ a.2 ∧ Euler.pack A ∣ a.2 :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => co.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [hit,marks_iff s sub,e]
  split_ifs <;> simp_all

set_option maxHeartbeats 1200000 in
theorem prod_g (s : Euler.sound A) :
    ∏ p ∈ A, g p = 1 / ((Euler.pack A).totient:ℝ) := by
  induction A using Finset.induction_on with
  | empty => simp [Euler.pack]
  | @insert p A h ih =>
    have r := s.sub (subset_insert p A)
    have e := r.coprime (s _ (mem_insert_self _ _)) h
    rw [prod_insert h,ih r,Euler.pack_insert h,Nat.totient_mul e,Nat.cast_mul,g]
    ring

set_option maxHeartbeats 1200000 in
theorem delta_hit (N : ℕ) (ij : Pair) (b : ℕ) (s : Euler.sound A)
    (sub : A ⊆ P) (co : m.Coprime (Euler.pack A)) :
    delta N ij b P m (hit A) = bias N ij b (m*Euler.pack A) := by
  change law N ij b P m (hit A) - volume N ij m * mean P g (hit A) = _
  rw [law_hit _ _ _ s sub co,mean_hit g sub,prod_g s,bias,volume,Nat.totient_mul co,
    Nat.cast_mul]
  ring

end
end R124.Paper.Sift
end

-- R124Port.SiftFundamental
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open R124.Paper.Sift.Cube
variable {P : Point} {D c : ℝ} {m : ℕ}

set_option maxHeartbeats 1200000 in
theorem cop_sub {x : ℕ} {A : Point} (h : x.Coprime (Euler.pack P)) (s : A ⊆ P) :
    x.Coprime (Euler.pack A) :=
  h.of_dvd_right (prod_dvd_prod_of_subset _ _ (fun i => i) s)

set_option maxHeartbeats 1200000 in
theorem Tiny.sift {N b : ℕ} {ij : Pair} (t : Tiny P D c) (q : tail c ≤ 1/4)
    (co : m.Coprime (Euler.pack P))
    {E : ℝ} (e : 0 ≤ E)
    (h : ∀ A ⊆ P, (Euler.pack A:ℝ) ≤ D^3 → |bias N ij b (m*Euler.pack A)| ≤ E) :
    |sifted N ij b P m - volume N ij m * Cube.density P g| ≤
      4*tail c*(volume N ij m*Cube.density P g) + 4*D^3 * E := by
  have a := fundamental t.thin (law_order N ij b P m) (vol_nn N ij m) q
  rw [law_clear] at a
  refine a.trans (add_le_add le_rfl ?_)
  have r : remainder P (cost D) (delta N ij b P m) ≤
      (1+(#P:ℝ)) * (#(support P (cost D)):ℝ)^2 * E := by
    refine remainder_bound ?_
    intro Q sub l A ha B hb
    obtain ⟨s,z⟩ := t.triple sub l ha hb
    rw [delta_hit _ _ _ (t.primes.sub s) s (cop_sub co s)]
    exact h _ s z
  refine (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have u : 1+(#P:ℝ) ≤ 2*D := by linarith only [t.level,t.card.1]
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) t.card.2 2
  have dp := zero_lt_one.trans t.level
  have y := mul_le_mul u v (sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right y e]

set_option maxHeartbeats 1200000 in
def proper (ij : Pair) (d : ℕ) := W.Coprime d ∧ (Euler.shift ij).Coprime d

set_option maxHeartbeats 1200000 in
theorem proper.mul {ij : Pair} {a b : ℕ} (x : proper ij a) (y : proper ij b) :
    proper ij (a*b) := ⟨x.1.mul_right y.1,x.2.mul_right y.2⟩

set_option maxHeartbeats 1200000 in
theorem proper.sub {ij : Pair} {A : Point} (x : proper ij (Euler.pack P)) (s : A ⊆ P) :
    proper ij (Euler.pack A) := ⟨cop_sub x.1 s,cop_sub x.2 s⟩

set_option maxHeartbeats 1200000 in
theorem mark_level {N : ℕ} {α : ℝ} (n : 1 ≤ N) (a : 0 < α)
    {d m : ℕ} (hm : (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α))
    (hd : (d:ℝ) ≤ ((N:ℝ)^α)^3) : m*d ≤ N := by
  have pn : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have p := zero_lt_one.trans_le pn
  have y := mul_le_mul hm hd (Nat.cast_nonneg _) (by positivity)
  rw [← Real.rpow_mul_natCast p.le,←Real.rpow_add p] at y
  have e : (N:ℝ)^(1/2-6*α+α*(↑(3:ℕ):ℝ)) ≤ (N:ℝ)^((1:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le pn (by push_cast;linarith)
  rw [Real.rpow_one] at e
  exact_mod_cast y.trans e

set_option maxHeartbeats 1200000 in
theorem grh_sift (hg : PrimitiveGRH) {α : ℝ} (a : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N), (2:ℕ)^ij.2 ≤ 2^ij.1 →
      ∀ b ∈ units W, ∀ (c : ℝ) (P : Point), Tiny P ((N:ℝ)^α) c → tail c ≤ 1/4 →
      proper ij (Euler.pack P) → ∀ m : ℕ, 0 < m → proper ij m → m.Coprime (Euler.pack P) →
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α) →
      |sifted N ij b P m - volume N ij m * Cube.density P g| ≤
        4*tail c*(volume N ij m*Cube.density P g) + 4*(N:ℝ)^(4*α-1/2) := by
  filter_upwards [point hg a,eventually_ge_atTop 1] with N h n
  intro ij hi ho b hb c P t q pu m pm mu co hm
  have pn : 0 < (N:ℝ) := by exact_mod_cast n
  have e : 4*(N:ℝ)^(4*α-1/2) = 4*((N:ℝ)^α)^3 * (N:ℝ)^(α-1/2) := by
    rw [mul_assoc,← Real.rpow_mul_natCast pn.le,← Real.rpow_add pn]
    congr 2;push_cast;ring
  rw [e]
  refine t.sift q co (by positivity) ?_
  intro A hs z
  have v := mu.mul (pu.sub hs)
  exact h ij hi ho b hb _ (mem_Icc.mpr ⟨Nat.mul_pos pm (t.primes.sub hs).pos,
    mark_level n a hm z⟩) v.1 v.2

end
end R124.Paper.Sift
end

-- R124Port.SiftAggregate
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open R124.Paper.Sift.Cube

set_option maxHeartbeats 1200000 in
theorem grh_sift_sum (hg : PrimitiveGRH) {α : ℝ} (a : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N), (2:ℕ)^ij.2 ≤ 2^ij.1 →
      ∀ b ∈ units W, ∀ (c : ℝ) (P : Point), Tiny P ((N:ℝ)^α) c → tail c ≤ 1/4 →
      proper ij (Euler.pack P) → ∀ (M : Finset ℕ) (u : ℕ → ℝ),
      (∀ m ∈ M, 0 < m ∧ proper ij m ∧ m.Coprime (Euler.pack P) ∧
        (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α) ∧ |u m| ≤ (N:ℝ)^α) →
      ∑ m ∈ M, |u m * (sifted N ij b P m - volume N ij m * Cube.density P g)| ≤
        4*tail c*(∑ m ∈ M, |u m| * (volume N ij m * Cube.density P g)) + 4*(N:ℝ)^(-α) := by
  filter_upwards [grh_sift hg a,eventually_ge_atTop 1] with N h n
  intro ij hi ho b hb c P t q pu M u hm
  have pn : 0 < (N:ℝ) := by exact_mod_cast n
  have z : (#M:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α) :=
    level_card (fun m h => ⟨(hm m h).1,(hm m h).2.2.2.1⟩) (by positivity)
  calc
    _ ≤ ∑ m ∈ M, (4*tail c*(|u m| *(volume N ij m*Cube.density P g)) +
          4*((N:ℝ)^α * (N:ℝ)^(4*α-1/2))) := by
      apply sum_le_sum
      intro m hx
      obtain ⟨pm,mu,co,x,w⟩ := hm m hx
      rw [abs_mul]
      have y := mul_le_mul_of_nonneg_left (h ij hi ho b hb c P t q pu m pm mu co x) (abs_nonneg (u m))
      have v := mul_le_mul_of_nonneg_right w (show 0 ≤ (N:ℝ)^(4*α-1/2) by positivity)
      linarith only [y,v]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right z (by positivity)).trans_eq ?_)
      rw [mul_left_comm _ 4,← Real.rpow_add pn,←Real.rpow_add pn]
      congr 2;ring

end
end R124.Paper.Sift
end

-- R124Port.SiftWheel
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open Euler

set_option maxHeartbeats 1200000 in
def primeSet (y : ℝ) := (Ioc 0 ⌊y⌋₊).filter Nat.Prime
set_option maxHeartbeats 1200000 in
def eligible (y : ℝ) (d : ℕ) := (Euler.primes W ⌊y⌋₊).filter (fun p => ¬p ∣ d)
set_option maxHeartbeats 1200000 in
def ordinary (y : ℝ) := ∏ p ∈ primeSet y, (1-1/(p:ℝ))
set_option maxHeartbeats 1200000 in
def eulerAt (y : ℝ) (d : ℕ) := ∏ p ∈ Euler.primes W ⌊y⌋₊, (1+sing p d)

set_option maxHeartbeats 1200000 in
theorem wheel (w : ℕ) (hw : 0 < w) :
    (∏ p ∈ w.primeFactors, (1-1/(p:ℝ))) = (w.totient:ℝ)/w := by
  have a := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors w)
  push_cast at a
  rw [eq_div_iff (Nat.cast_pos.mpr hw).ne',mul_comm, a]
  simp [one_div]

set_option maxHeartbeats 1200000 in
theorem eligible_proper (y : ℝ) (ij : Pair) : proper ij (Euler.pack (eligible y (Euler.shift ij))) := by
  have e (p : ℕ) (hp : p ∈ eligible y (Euler.shift ij)) :
      W.Coprime p ∧ (Euler.shift ij).Coprime p := by
    obtain ⟨m,h⟩ := mem_filter.mp hp
    obtain ⟨_,pp,t⟩ := mem_filter.mp m
    exact ⟨(pp.coprime_iff_not_dvd.mpr fun u => t (Nat.mem_primeFactors.mpr ⟨pp,u,W_pos.ne'⟩)).symm,
      (pp.coprime_iff_not_dvd.mpr h).symm⟩
  exact ⟨Nat.Coprime.prod_right fun p hp => (e p hp).1,
    Nat.Coprime.prod_right fun p hp => (e p hp).2⟩

set_option maxHeartbeats 1200000 in
theorem mem_primes {p : ℕ} {y : ℝ} :
    p ∈ Euler.primes W ⌊y⌋₊ ↔ p ∈ primeSet y ∧ p ∉ W.primeFactors := by
  simp only [primes,primeSet,mem_filter,mem_Icc,mem_Ioc]
  tauto

set_option maxHeartbeats 1200000 in
theorem eligible_mem {p d : ℕ} {y : ℝ} :
    p ∈ eligible y d ↔ p ∈ primeSet y ∧ p ∉ W.primeFactors ∧ ¬ p ∣ d := by
  rw [eligible,mem_filter,mem_primes,and_assoc]

set_option maxHeartbeats 1200000 in
theorem eligible_tiny {D c : ℝ} (h : 1 < D) (a : 0 < c) (b : c ≤ 1/4) (d : ℕ) :
    Tiny (eligible (D^c) d) D c where
  primes _ hp := (mem_filter.mp (eligible_mem.mp hp).1).2
  level := h
  pos := a
  small := b
  size _ hp := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp (eligible_mem.mp hp).1).1).2).trans
    (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans h.le) _))

set_option maxHeartbeats 1200000 in
theorem ordinary_adjust {y : ℝ} (h : (W:ℝ) ≤ y) :
    ∏ p ∈ Euler.primes W ⌊y⌋₊, (1-1/(p:ℝ)) = ordinary y * W / W.totient := by
  have u : Euler.primes W ⌊y⌋₊ ∪ W.primeFactors = primeSet y := by
    ext p
    rw [mem_union,mem_primes]
    have v : p ∈ W.primeFactors → p ∈ primeSet y := by
      intro hp
      obtain ⟨pp,pw,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,(Nat.le_of_dvd W_pos pw).trans (Nat.le_floor h)⟩,pp⟩
    tauto
  have d : Disjoint (Euler.primes W ⌊y⌋₊) W.primeFactors :=
    disjoint_left.mpr fun _ hp => (mem_primes.mp hp).2
  have t := Nat.cast_pos (α:=ℝ) |>.mpr W_pos
  have v := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr W_pos)
  rw [ordinary,← u,prod_union d,wheel _ W_pos]
  field_simp

set_option maxHeartbeats 1200000 in
theorem adjust (y : ℝ) (d : ℕ) (h : (W:ℝ) ≤ y) :
    Cube.density (eligible y d) g = (ordinary y * W / W.totient) * eulerAt y d := by
  rw [← ordinary_adjust h,eulerAt,← prod_mul_distrib,Cube.density,eligible,prod_filter]
  refine prod_congr rfl fun p hp => ?_
  have pp := (mem_filter.mp hp).2.1
  have a := Nat.cast_pos (α:=ℝ) |>.mpr pp.pos
  have b := ppositive pp
  rw [g_formula pp,sing]
  by_cases t : p ∣ d
  · rw [ite_eq_right (not_not.mpr t),mark_true t]
    field_simp;ring
  rw [ite_eq_left t,mark_false t]
  field_simp;ring

end
end R124.Paper.Sift
end

-- R124Port.SiftTailProduct
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open Euler

set_option maxHeartbeats 1200000 in
theorem product_remainder {d : ℕ} (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) :
    |singular W d - eulerAt y d| * y^((1:ℝ)/4) ≤
      (#d.divisors:ℝ)^2 * universal := by
  apply le_of_tendsto (((term_limit W hd).sub_const (eulerAt y d)).abs.mul_const _)
  filter_upwards [eventually_ge_atTop ⌊y⌋₊] with n hn
  let A := Euler.primes W n
  let B := Euler.primes W ⌊y⌋₊
  have h : B ⊆ A := by
    intro p hp
    obtain ⟨a,c⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a).1,(mem_Icc.mp a).2.trans hn⟩,c⟩
  have sa : Euler.sound A := fun _ hp => (mem_filter.mp hp).2.1
  change |∏ p ∈ A, (1+sing p d) - ∏ p ∈ B, (1+sing p d)| * _ ≤ _
  rw [prod_one_add,prod_one_add,← sum_sdiff_eq_sub (powerset_mono.mpr h)]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
    (Real.rpow_nonneg hy _)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (mass_bound hd sa)
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun _ _ _ => by positivity))
  intro s hs
  obtain ⟨a,b⟩ := mem_sdiff.mp hs
  obtain ⟨p,hp,np⟩ := Finset.not_subset.mp (mt mem_powerset.mpr b)
  obtain ⟨u,v⟩ := mem_filter.mp (mem_powerset.mp a hp)
  have z : y < (p:ℝ) := lt_of_not_ge fun e => np
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp u).1,Nat.le_floor e⟩,v⟩)
  have ss := sa.sub (mem_powerset.mp a)
  have e := Nat.le_of_dvd ss.pos ((pack_dvd_iff ss).mp dvd_rfl p hp)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hy (z.le.trans (Nat.cast_le.mpr e)) (by norm_num)) (abs_nonneg _)

set_option maxHeartbeats 1200000 in
theorem euler_uniform {ξ : ℝ} (h : 0 < ξ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      |singular W d - eulerAt ((N:ℝ)^ξ) d| ≤ universal * (N:ℝ)^(-(ξ/8)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Det.ceiling_small 1 2 (show 0 < ξ/8 by positivity)),eventually_ge_atTop 1] with N hn n
  intro d hd dn
  have np : 0 < (N:ℝ) := by exact_mod_cast n
  have v : #d.divisors ≤ Det.ceiling N :=
    le_sup (f:=fun i : ℕ => #i.divisors) (mem_Icc.mpr ⟨hd,dn⟩)
  have a := (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr v) 2).trans
    (hn N (by rw [pow_one]))
  have r := product_remainder hd (show 0 ≤ (N:ℝ)^ξ by positivity)
  have t := r.trans (mul_le_mul_of_nonneg_right a universal_pos.le)
  apply le_of_mul_le_mul_right _ (show 0 < ((N:ℝ)^ξ)^((1:ℝ)/4) by positivity)
  refine t.trans_eq ?_
  rw [← Real.rpow_mul np.le,mul_assoc,←Real.rpow_add np,mul_comm _ universal]
  rw [show -(ξ/8)+ξ*(1/4)=ξ/8 by ring]

end
end R124.Paper.Sift
end

-- R124Port.SiftMertens
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1200000 in
def constant := Real.exp (-Real.eulerMascheroniConstant)
set_option maxHeartbeats 1200000 in
def mTerm (N : ℕ) (t : ℝ) := ordinary ((N:ℝ)^t) * Real.log N
set_option maxHeartbeats 1200000 in
def pSum (N : ℕ) (t : ℝ) := ∑ p ∈ primeSet ((N:ℝ)^t), 1/(p:ℝ)

set_option maxHeartbeats 1200000 in
theorem constant_pos : 0 < constant := Real.exp_pos _

set_option maxHeartbeats 1200000 in
theorem pow_top {t : ℝ} (h : 0 < t) :
    Tendsto (fun N : ℕ => (N:ℝ)^t) atTop atTop :=
  (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop

set_option maxHeartbeats 1200000 in
theorem ordinary_limit :
    Tendsto (fun x => ordinary x * Real.log x) atTop (𝓝 constant) := by
  have z : ∀ᶠ x : ℝ in atTop, constant / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x h
    exact (div_pos constant_pos (Real.log_pos h)).ne'
  have r := (Asymptotics.isEquivalent_iff_tendsto_one z).mp Mertens.E₃.bound''
  have l := r.mul_const constant
  rw [one_mul] at l
  refine l.congr (fun x => ?_)
  change ordinary x / (constant / Real.log x) * constant = _
  rw [div_div_eq_mul_div,div_mul_cancel₀ _ constant_pos.ne']

set_option maxHeartbeats 1200000 in
theorem mertens_limit {t : ℝ} (h : 0 < t) :
    Tendsto (fun N : ℕ => mTerm N t) atTop (𝓝 (constant/t)) := by
  have a := (ordinary_limit.comp (pow_top h)).div_const t
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N n
  have np : 0 < (N:ℝ) := by exact_mod_cast n
  change ordinary ((N:ℝ)^t) * Real.log ((N:ℝ)^t) / t = mTerm N t
  rw [Real.log_rpow np,mTerm]
  field_simp

set_option maxHeartbeats 1200000 in
theorem harmonic_limit {u v : ℝ} (a : 0 < u) (b : 0 < v) :
    Tendsto (fun N : ℕ => pSum N v - pSum N u) atTop (𝓝 (Real.log v - Real.log u)) := by
  have e := (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have t := ((e.comp (pow_top b)).sub (e.comp (pow_top a))).const_add (Real.log v - Real.log u)
  rw [sub_zero,add_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N n
  have np : 1 < (N:ℝ) := by exact_mod_cast n
  have nl := Real.log_pos np
  simp only [Function.comp_apply,pSum,primeSet,Mertens.sum_prime_div_eq,Real.log_rpow (zero_lt_one.trans np),
    Real.log_mul a.ne' nl.ne',Real.log_mul b.ne' nl.ne']
  ring

end
end R124.Paper.Sift
end

-- R124Port.SiftInterval
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open Dispersion

set_option maxHeartbeats 390000 in
def ratio (N t : ℕ) :=
  (∑ i ∈ Ioc 1 t, invLog i) * Real.log N / t

set_option maxHeartbeats 390000 in
theorem ratio_lower {N t : ℕ} (h : 1 ≤ t) (n : t ≤ N) :
    (t:ℝ)-1 ≤ (∑ i ∈ Ioc 1 t, invLog i) * Real.log N := by
  rw [sum_mul]
  calc
    _ = ∑ _ ∈ Ioc 1 t, (1:ℝ) := by simp [Nat.card_Ioc,Nat.cast_sub h]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨a,b⟩ := mem_Ioc.mp hi
      have r := Real.log_pos (show (1:ℝ) < i by exact_mod_cast a)
      rw [invLog,inv_mul_eq_div,le_div_iff₀ r,one_mul]
      exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (b.trans n))

set_option maxHeartbeats 390000 in
theorem ratio_upper {N t : ℕ} (n : 1 < N) {δ : ℝ} (d : 0 < δ) (u : δ ≤ 1/2) :
    (∑ i ∈ Ioc 1 t, invLog i) * Real.log N ≤
      t*(1+2*δ) + (N:ℝ)^(1-δ)*(2*Real.log N) := by
  have np : 1 < (N:ℝ) := by exact_mod_cast n
  have l := Real.log_pos np
  let y := (N:ℝ)^(1-δ)
  have py : 0 < y := Real.rpow_pos_of_pos (zero_lt_one.trans np) _
  have e (i : ℕ) (hi : i ∈ Ioc 1 t) :
      invLog i * Real.log N ≤ 1+2*δ + if (i:ℝ) ≤ y then 2*Real.log N else 0 := by
    have a := (mem_Ioc.mp hi).1
    split
    next => linarith only [mul_le_mul_of_nonneg_right (inv_bounds a).2 l.le,d]
    next h =>
      have r := Real.log_pos (show (1:ℝ) < i by exact_mod_cast a)
      have b := Real.log_le_log py (not_le.mp h).le
      rw [show y=(N:ℝ)^(1-δ) from rfl,Real.log_rpow (zero_lt_one.trans np)] at b
      rw [invLog,inv_mul_eq_div,div_le_iff₀ r]
      have c : 1 ≤ (1+2*δ)*(1-δ) := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right c l.le,
        mul_le_mul_of_nonneg_left b (show 0 ≤ 1+2*δ by positivity)]
  rw [sum_mul]
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  have h : (#(Ioc 1 t):ℝ) ≤ t := Nat.cast_le.mpr (by rw [Nat.card_Ioc];omega)
  have k : (#((Ioc 1 t).filter (fun i : ℕ => (i:ℝ) ≤ y)):ℝ) ≤ y := by
    apply level_card _ py.le
    intro i hi
    exact ⟨(mem_Ioc.mp (mem_filter.mp hi).1).1.le,(mem_filter.mp hi).2⟩
  exact add_le_add (mul_le_mul_of_nonneg_right h (by positivity))
    (mul_le_mul_of_nonneg_right k (by positivity))

set_option maxHeartbeats 390000 in
theorem ratio_uniform {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, N ≤ 2*t → t ≤ N → |ratio N t - 1| ≤ ε := by
  let δ := min (ε/3) (1/2)
  have d : 0 < δ := by unfold δ;positivity
  have v : δ ≤ 1/2 := min_le_right _ _
  have a : 3*δ ≤ ε := by linarith only [show δ ≤ ε/3 from min_le_left _ _]
  filter_upwards [logSaving 1 d (show 0 < 4/δ by positivity),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/ε),
    eventually_gt_atTop 1] with N h m n
  intro t x r
  have e : (N:ℝ) ≤ 2*t := by exact_mod_cast x
  have b : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have g : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have l := ratio_lower (show 1 ≤ t by omega) r
  have u := ratio_upper (t:=t) n d v
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ d] at h
  have y := mul_le_mul_of_nonneg_right h (show 0 ≤ (N:ℝ)^(1-δ) by positivity)
  rw [mul_right_comm _ δ,← Real.rpow_add g,add_sub_cancel,Real.rpow_one] at y
  change 2/ε ≤ (N:ℝ) at m
  rw [div_le_iff₀ p] at m
  rw [abs_le,ratio]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ b]
    linarith only [l,m,mul_le_mul_of_nonneg_right e p.le]
  · rw [sub_le_iff_le_add,div_le_iff₀ b]
    linarith only [u,y,mul_le_mul_of_nonneg_right e d.le,mul_le_mul_of_nonneg_right a b.le]

end
end R124.Paper.Sift
end

-- R124Port.SiftBase
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open Euler
set_option maxHeartbeats 1200000 in
def baseConst (N : ℕ) (ij : Pair) :=
  (endpoint N ij:ℝ) / (2*N) * (W / (W.totient:ℝ)^2)

set_option maxHeartbeats 1200000 in
theorem base_range (N : ℕ) (ij : Pair) :
    baseConst N ij ∈ Set.Icc (0:ℝ) (W:ℝ) := by
  have h := W_pos
  have t : 1 ≤ (W.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr h
  unfold baseConst
  refine ⟨by positivity,?_⟩
  have n : (endpoint N ij:ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  have a : (endpoint N ij:ℝ) / (2*N) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by positivity)
  exact (mul_le_of_le_one_left (by positivity) a).trans
    (div_le_self (by positivity) (one_le_pow₀ t))

set_option maxHeartbeats 1200000 in
theorem base_repr {N b : ℕ} {ij : Pair} (hb : b.Coprime W)
    (hh : (b+Euler.shift ij).Coprime W) :
    classMain N ij b = baseConst N ij * singular W (Euler.shift ij) := by
  simp only [classMain,main,localBase,unitDensity,ite_eq_left hb,ite_eq_left hh,
    baseConst,endpoint]
  have hw := Nat.cast_pos (α:=ℝ) |>.mpr W_pos
  rw [show (W:ℝ)*(1/(W.totient:ℝ))*(W*(1/(W.totient:ℝ)))/W =
    (W:ℝ)/(W.totient:ℝ)^2 by
      have p := (Nat.cast_pos (α:=ℝ)).mpr (Nat.totient_pos.mpr W_pos)
      field_simp]
  ring

set_option maxHeartbeats 1200000 in
theorem vol_repr {N : ℕ} {ij : Pair} {ξ : ℝ} (h : (W:ℝ) ≤ (N:ℝ)^ξ)
    (t : 0 < endpoint N ij) :
    volume N ij 1 * Cube.density (eligible ((N:ℝ)^ξ) (Euler.shift ij)) g =
      (ratio N (endpoint N ij) * mTerm N ξ) *
        (baseConst N ij * eulerAt ((N:ℝ)^ξ) (Euler.shift ij)) := by
  rw [adjust _ _ h, volume,ref,unit,Nat.totient_one,Nat.cast_one,div_one,ratio,mTerm,baseConst]
  have a : (endpoint N ij:ℝ) ≠ 0 := (Nat.cast_pos.mpr t).ne'
  generalize (endpoint N ij:ℝ) = x at a ⊢
  generalize (W.totient:ℝ) = p
  generalize (W:ℝ) = u
  generalize ordinary ((N:ℝ)^ξ) = s
  generalize Real.log N = l
  generalize eulerAt ((N:ℝ)^ξ) (Euler.shift ij) = r
  generalize (∑ i ∈ Ioc 1 (endpoint N ij), Dispersion.invLog i) = v
  generalize (N:ℝ) = z
  rw [div_eq_mul_inv _ x]
  conv_lhs => rw [← mul_one (_ * _),← inv_mul_cancel₀ a]
  ring

end
end R124.Paper.Sift
end

-- R124Port.SiftDensity
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1200000 in
theorem closeness {r a m δ : ℝ} (n : 0 ≤ r) (d : δ ≤ 1)
    (x : |a-1| ≤ δ) (y : |m-r| ≤ δ) :
    |a*m - r| ≤ δ*(r+2) := by
  have u : |m| ≤ r+1 := by rw [abs_le] at *;constructor <;> linarith
  rw [show a*m-r = (a-1)*m + (m-r) by ring]
  have h := mul_le_mul x u (abs_nonneg _) ((abs_nonneg _).trans x)
  rw [←abs_mul] at h
  exact (abs_add_le _ _).trans ((add_le_add h y).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
theorem close_product {r x K z ε : ℝ} (n : 0 ≤ r) (k : 0 ≤ K)
    (h : |x-r| ≤ ε) (m : |x-r| ≤ 1) (v : |z-K| ≤ ε/(r+1)) :
    |x*z - r*K| ≤ ε*(K+1) := by
  have u : |x| ≤ r+1 := by rw [abs_le] at *;constructor <;> linarith
  have b := mul_le_mul u v (abs_nonneg _) (show 0 ≤ r+1 by positivity)
  rw [←abs_mul,mul_div_cancel₀ _ (show r+1 ≠ 0 by positivity)] at b
  have c : |(x-r)*K| ≤ ε*K := by rw [abs_mul,abs_of_nonneg k];gcongr
  rw [show x*z-r*K = x*(z-K)+(x-r)*K by ring]
  exact (abs_add_le _ _).trans ((add_le_add b c).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
theorem center_nn {N b : ℕ} {ij : Pair} (hp : 0 < Euler.shift ij) :
    0 ≤ Euler.classMain N ij b := by
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Euler.main_nonneg _ _ _ hp)) (by positivity)

set_option maxHeartbeats 1200000 in
theorem density_uniform {ξ ε : ℝ} (h : 0 < ξ) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N), (2:ℕ)^ij.2 ≤ 2^ij.1 →
      ∀ b : ℕ, b.Coprime W → (b+Euler.shift ij).Coprime W →
      |volume N ij 1 * Cube.density (eligible ((N:ℝ)^ξ) (Euler.shift ij)) g -
        (constant/ξ)*Euler.classMain N ij b| ≤ ε*(Euler.classMain N ij b+1) := by
  let r := constant/ξ
  have rp : 0 < r := div_pos constant_pos h
  let δ := min 1 (min 1 ε/(r+2))
  have dp : 0 < δ := by unfold δ;positivity
  have tl := (tendsto_rpow_neg_atTop (show 0 < ξ/8 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have v := tl.const_mul ((W:ℝ)*Euler.universal)
  rw [mul_zero] at v
  filter_upwards [ratio_uniform dp, euler_uniform h,
    (mertens_limit h).eventually (Metric.ball_mem_nhds _ dp),
    v.eventually (ge_mem_nhds (show 0 < ε/(r+1) by positivity)),
    (pow_top h).eventually_ge_atTop W,eventually_ge_atTop 2] with N s a m y w n
  intro ij hi ho b hb hh
  obtain ⟨hd,dn⟩ := Euler.positive_shift n hi ho
  have u := long n hi
  have e := s (endpoint N ij) u (Nat.sub_le _ _)
  have l : |mTerm N ξ - r| ≤ δ := by
    rw [Real.dist_eq] at m
    exact m.le
  have f := (closeness rp.le (min_le_left _ _) e l).trans
    ((le_div_iff₀ (show 0 < r+2 by positivity)).mp (min_le_right _ (min 1 ε/(r+2))))
  rw [vol_repr w (by omega)]
  apply close_product rp.le (center_nn hd) (f.trans (min_le_right _ _)) (f.trans (min_le_left _ _))
  rw [base_repr hb hh,←mul_sub,abs_mul,abs_of_nonneg (base_range _ _).1,abs_sub_comm]
  have q := a _ hd dn
  refine (mul_le_mul (base_range N ij).2 q (abs_nonneg _) (Nat.cast_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact y

end
end R124.Paper.Sift
end

-- R124Port.SiftMarked
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

open R124.Paper.Sift.Cube
set_option maxHeartbeats 1200000 in
def initial (N : ℕ) (ij : Pair) (ξ : ℝ) :=
  eligible ((N:ℝ)^ξ) (Euler.shift ij)

set_option maxHeartbeats 1200000 in
def smallError (α ξ : ℝ) := 4*tail (ξ / α) * (constant/ξ)

set_option maxHeartbeats 1200000 in
theorem base_error {s y k E t l a : ℝ} (p : 0 ≤ l) (t₀ : 0 ≤ t)
    (t₁ : t ≤ 1) (u : |s-y| ≤ t*y + E) (v : |y-l*k| ≤ a/2*(k+1)) :
    |s-l*k| ≤ (a+t*l)*(k+1) + E := by
  have r := (le_abs_self _).trans v
  have b := (abs_nonneg _).trans v
  calc
    _ ≤ _ := abs_sub_le _ y _
    _ ≤ t*y + E + a/2*(k+1) := add_le_add u v
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left r t₀,
        mul_le_mul_of_nonneg_right t₁ b,mul_nonneg t₀ p]

set_option maxHeartbeats 1200000 in
theorem marked_base (hg : PrimitiveGRH) {α ξ ε : ℝ}
    (a : 0 < α) (h : 0 < ξ) (s : ξ/α ≤ 1/4) (q : tail (ξ/α) ≤ 1/4) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N), (2:ℕ)^ij.2 ≤ 2^ij.1 →
      ∀ b ∈ range W, b.Coprime W → (b+Euler.shift ij).Coprime W →
      ∀ m : ℕ, 0 < m → proper ij m → m.Coprime (Euler.pack (initial N ij ξ)) →
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α) →
      |sifted N ij b (initial N ij ξ) m - constant/ξ*Euler.classMain N ij b / m.totient| ≤
        (ε+smallError α ξ)*(Euler.classMain N ij b + 1)/m.totient + 4*(N:ℝ)^(4*α-1/2) := by
  filter_upwards [grh_sift hg a,density_uniform h (half_pos p),eventually_ge_atTop 2] with N z r n
  intro ij hi ho b hb b1 b2 m pm mu co hm
  have np : 1 < (N:ℝ) := by exact_mod_cast n
  let P := initial N ij ξ
  have d : Tiny P ((N:ℝ)^α) (ξ/α) := by
    have l := Real.one_lt_rpow np a
    have v := eligible_tiny l (div_pos h a) s (Euler.shift ij)
    rw [← Real.rpow_mul (zero_le_one.trans np.le),mul_div_cancel₀ _ a.ne'] at v
    exact v
  have hc : b ∈ units W := unit_mem.mpr ⟨mem_range.mp hb,b1⟩
  have j := z _ hi ho _ hc _ P d q (eligible_proper _ _) m pm mu co hm
  have v := r _ hi ho b b1 b2
  have y : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr pm)
  have g1 : volume N ij m * Cube.density P g * m.totient =
      volume N ij 1 * Cube.density P g := by
    rw [volume,volume,Nat.totient_one,Nat.cast_one,div_one,mul_right_comm,div_mul_cancel₀ _ y.ne']
  have w := mul_le_mul_of_nonneg_right j y.le
  rw [←abs_of_pos y,←abs_mul] at w
  rw [abs_of_pos y,sub_mul,add_mul,mul_assoc (4*tail _),g1] at w
  have f := base_error (div_pos constant_pos h).le
    (show 0 ≤ 4 * tail (ξ/α) from mul_nonneg (by norm_num) (Real.exp_pos _).le)
    (by linarith only [q]) w v
  apply le_of_mul_le_mul_right _ y
  rw [←abs_of_pos y,←abs_mul,abs_of_pos y,sub_mul,div_mul_cancel₀ _ y.ne',add_mul,div_mul_cancel₀ _ y.ne']
  exact f

end
end R124.Paper.Sift
end

-- R124Port.SiftUniform
section
namespace R124.Paper.Sift
open Finset Filter Center Local Moment PrimeTransfer
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 1200000 in
theorem low_nodes (hg : PrimitiveGRH) {α ξ ε : ℝ}
    (a : 0 < α) (h : 0 < ξ) (s : ξ/α ≤ 1/4) (q : Cube.tail (ξ/α) ≤ 1/4) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N), (2:ℕ)^ij.2 ≤ 2^ij.1 →
      ∀ b ∈ range W, b.Coprime W → (b+Euler.shift ij).Coprime W →
      ∀ m : ℕ, 0 < m → proper ij m → m.Coprime (Euler.pack (initial N ij ξ)) →
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/2-6*α) →
      |sifted N ij b (initial N ij ξ) m * m.totient - constant/ξ*Euler.classMain N ij b| ≤
        (ε+smallError α ξ)*(Euler.classMain N ij b + 1) := by
  have y := ((tendsto_rpow_neg_atTop (show 0 < 2*α by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 4
  rw [mul_zero] at y
  filter_upwards [marked_base hg a h s q (half_pos p),
    y.eventually (ge_mem_nhds (half_pos p)),eventually_ge_atTop 2] with N z e n
  intro ij hi ho b hb b1 b2 m pm mu co hm
  have k := center_nn (b:=b) (N:=N) (Euler.positive_shift n hi ho).1
  have t := z _ hi ho _ hb b1 b2 _ pm mu co hm
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have v : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr pm)
  have r := mul_le_mul_of_nonneg_right t v.le
  rw [←abs_of_pos v,←abs_mul,abs_of_pos v,sub_mul,div_mul_cancel₀ _ v.ne',add_mul,
    div_mul_cancel₀ _ v.ne'] at r
  have tm := (Nat.cast_le.mpr (Nat.totient_le m)).trans hm
  have l := mul_le_mul_of_nonneg_left tm (show 0 ≤ 4*(N:ℝ)^(4*α-1/2) by positivity)
  rw [mul_assoc 4 _ ((N:ℝ)^(1/2-6*α)),←Real.rpow_add np,
    show 4*α-1/2+(1/2-6*α) = -(2*α) by ring] at l
  have f : 4*(N:ℝ)^(4*α-1/2)*m.totient ≤ ε/2 := l.trans e
  linarith only [r,f,mul_nonneg k p.le]

end
end R124.Paper.Sift
end

-- R124Port.MarkBand
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 800000 in
def loc (N p : ℕ) := Real.log p / Real.log N
set_option maxHeartbeats 800000 in
def unc (N : ℕ) (u v : ℝ) := primeSet ((N:ℝ)^v) \ primeSet ((N:ℝ)^u)
set_option maxHeartbeats 800000 in
def band (N d : ℕ) (u v : ℝ) := (unc N u v).filter (fun p => ¬ p ∣ Local.W*d)
set_option maxHeartbeats 800000 in
def mass (N p : ℕ) := g p * loc N p
set_option maxHeartbeats 800000 in
def model (N p : ℕ) := loc N p / p

variable {N p d : ℕ} {u v : ℝ}

set_option maxHeartbeats 800000 in
theorem mem_primeSet {y : ℝ} (h : 0 ≤ y) :
    p ∈ primeSet y ↔ p.Prime ∧ (p:ℝ) ≤ y := by
  rw [primeSet,mem_filter,mem_Ioc,Nat.le_floor_iff h]
  exact ⟨fun g => ⟨g.2,g.1.2⟩,fun g => ⟨⟨g.1.pos,g.2⟩,g.1⟩⟩

set_option maxHeartbeats 800000 in
theorem loc_le (n : 1 < N) (h : p.Prime) (v : ℝ) :
    loc N p ≤ v ↔ (p:ℝ) ≤ (N:ℝ)^v := by
  have x : 1 < (N:ℝ) := by exact_mod_cast n
  have l := Real.log_pos x
  have a := Nat.cast_pos (α:=ℝ) |>.mpr h.pos
  rw [loc,div_le_iff₀ l,←Real.log_le_log_iff a (by positivity),Real.log_rpow (zero_lt_one.trans x)]

set_option maxHeartbeats 800000 in
theorem mem_unc (n : 1 < N) :
    p ∈ unc N u v ↔ p.Prime ∧ u < loc N p ∧ loc N p ≤ v := by
  rw [unc,Finset.mem_sdiff,mem_primeSet (by positivity),mem_primeSet (by positivity)]
  by_cases a : p.Prime
  · simp only [a,true_and,←loc_le n a,not_le,and_comm]
  simp [a]

set_option maxHeartbeats 800000 in
theorem mem_band (n : 1 < N) :
    p ∈ band N d u v ↔ p.Prime ∧ ¬p ∣ Local.W*d ∧ u < loc N p ∧ loc N p ≤ v := by
  rw [band,mem_filter,mem_unc n];tauto

set_option maxHeartbeats 800000 in
theorem eligible_iff (n : 1 < N) (p d : ℕ) (v : ℝ) :
    p ∈ eligible ((N:ℝ)^v) d ↔ p.Prime ∧ ¬p ∣ Local.W*d ∧ loc N p ≤ v := by
  rw [eligible_mem,mem_primeSet (by positivity)]
  by_cases a : p.Prime
  · have c : p ∈ Local.W.primeFactors ↔ p ∣ Local.W := by
      rw [Nat.mem_primeFactors];simp [a,Local.W_pos.ne']
    rw [a.dvd_mul,c,←loc_le n a,not_or]
    exact ⟨fun e => ⟨a,⟨e.2.1,e.2.2⟩,e.1.2⟩,fun e => ⟨⟨a,e.2.2⟩,e.2.1⟩⟩
  simp [a]

set_option maxHeartbeats 800000 in
theorem mass_nn (n : 1 < N) (h : p.Prime) : 0 ≤ mass N p :=
  mul_nonneg (range_g h).1 (div_nonneg
    (Real.log_nonneg (by exact_mod_cast h.one_le : 1 ≤ (p:ℝ)))
    (Real.log_nonneg (by exact_mod_cast n.le : 1 ≤ (N:ℝ))))

set_option maxHeartbeats 800000 in
theorem exact_model (n : 1 < N) (h : u ≤ v) :
    ∑ i ∈ unc N u v, model N i =
      v-u + (Mertens.E₁p ((N:ℝ)^v) - Mertens.E₁p ((N:ℝ)^u))/Real.log N := by
  have x : 1 < (N:ℝ) := by exact_mod_cast n
  have t : primeSet ((N:ℝ)^u) ⊆ primeSet ((N:ℝ)^v) := by
    intro p hp
    obtain ⟨a,b⟩ := (mem_primeSet (by positivity)).mp hp
    exact (mem_primeSet (by positivity)).mpr ⟨a,b.trans (Real.rpow_le_rpow_of_exponent_le x.le h)⟩
  have l := Real.log_pos x
  have e (i : ℕ) : model N i = (Real.log i/i)/Real.log N := by
    rw [model,loc];ring
  simp_rw [e]
  rw [unc,←sum_div,sum_sdiff_eq_sub t,primeSet,primeSet,Mertens.sum_log_prime_div_eq,
    Mertens.sum_log_prime_div_eq,Real.log_rpow (zero_lt_one.trans x),Real.log_rpow (zero_lt_one.trans x)]
  field_simp;ring

end
end R124.Paper.Marks
end

-- R124Port.MarkCost
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

variable {N p d : ℕ} {u v η : ℝ}

set_option maxHeartbeats 800000 in
theorem size (n : 1 < N) (h : v ≤ 1) (r : p ∈ unc N u v) : (p:ℝ) ≤ N := by
  obtain ⟨a,_,b⟩ := (mem_unc n).mp r
  simpa using (loc_le n a 1).mp (b.trans h)

set_option maxHeartbeats 800000 in
theorem raw_mass (n : 1 < N) (h : v ≤ 1) :
    ∑ p ∈ unc N u v, mass N p ≤ 4 := by
  have r : 1 < (N:ℝ) := by exact_mod_cast n
  have l := Real.log_pos r
  have a := prime_budget (P:=unc N u v) (fun p hp => ((mem_unc n).mp hp).1)
    r.le (fun p hp => size n h hp)
  simp only [mass,loc,←mul_div_assoc,←sum_div]
  exact (div_le_iff₀ l).mpr a

set_option maxHeartbeats 800000 in
theorem raw_cost (n : 1 < N) (x : η ≤ u) (h : v ≤ 1) :
    |∑ p ∈ unc N u v, mass N p - ∑ p ∈ unc N u v, model N p| ≤ 4/(N:ℝ)^η := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ p ∈ unc N u v, mass N p / (N:ℝ)^η) (sum_le_sum ?_) ?_
  · intro p hp
    obtain ⟨a,b,_⟩ := (mem_unc n).mp hp
    have y := (not_le.mp (mt (loc_le n a η).mpr (not_le.mpr (x.trans_lt b)))).le
    have e : mass N p - model N p = mass N p / p := by
      have z := Euler.ppositive a
      have t := Nat.cast_pos (α:=ℝ) |>.mpr a.pos
      rw [mass,model,g_formula a];field_simp;ring
    rw [e,abs_of_nonneg (div_nonneg (mass_nn n a) (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_left (mass_nn n a) (by positivity) y
  · rw [← sum_div]
    exact div_le_div_of_nonneg_right (raw_mass n h) (by positivity)

set_option maxHeartbeats 800000 in
theorem omitted (n : 1 < N) (wn : Local.W ≤ N) (hd : 0 < d) (dn : d ≤ N) (x : η ≤ u) :
    |∑ p ∈ unc N u v, mass N p - ∑ p ∈ band N d u v, mass N p| ≤ 4/(N:ℝ)^η := by
  let T := unc N u v \ band N d u v
  have e : T ⊆ unc N u v := sdiff_subset
  have a : Euler.sound T := fun p hp => ((mem_unc n).mp (e hp)).1
  have np : 1 < (N:ℝ) := by exact_mod_cast n
  have ln := Real.log_pos np
  have t : Euler.pack T ∣ Local.W*d := by
    rw [pack_dvd_iff a]
    intro p hp
    exact by_contra fun f => (Finset.mem_sdiff.mp hp).2 (mem_filter.mpr ⟨e hp,f⟩)
  have z : ∑ p ∈ T, loc N p ≤ 2 := by
    have l := Nat.le_of_dvd (Nat.mul_pos Local.W_pos hd) t
    have u' : (Euler.pack T:ℝ) ≤ (N:ℝ)*N := by exact_mod_cast l.trans (Nat.mul_le_mul wn dn)
    have b := Real.log_le_log (Nat.cast_pos.mpr a.pos) u'
    rw [Real.log_mul (by positivity) (by positivity)] at b
    simp only [loc,←sum_div,←log_pack a]
    exact (div_le_iff₀ ln).mpr (by linarith only [b])
  have bb : band N d u v ⊆ unc N u v := filter_subset _ _
  rw [←sum_sdiff_eq_sub bb,abs_of_nonneg (sum_nonneg fun p hp => mass_nn n (a p hp))]
  calc
    _ ≤ ∑ p ∈ T, 2/(N:ℝ)^η * loc N p := by
      apply sum_le_sum
      intro p hp
      have pp := a p hp
      have y := ((mem_unc n).mp (e hp)).2.1
      have l := (not_le.mp (mt (loc_le n pp η).mpr (not_le.mpr (x.trans_lt y)))).le
      refine mul_le_mul_of_nonneg_right ((g_bound pp).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) l)) ?_
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast pp.one_le)) ln.le
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2/(N:ℝ)^η)).trans_eq (by ring)

end
end R124.Paper.Marks
end

-- R124Port.MarkUniform
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 800000 in
theorem band_uniform {η ε : ℝ} (p : 0 < η) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ u v : ℝ, η ≤ u → u ≤ v → v ≤ 1 →
      |∑ p ∈ band N d u v, mass N p - (v-u)| ≤ ε := by
  obtain ⟨C,c,t⟩ := Mertens.E₁p.bounded
  have b := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop Local.W,
    b.eventually_ge_atTop (4*C/ε),(pow_top p).eventually_ge_atTop (16/ε)] with N n w l y
  intro d hd dn u v a k h
  have np : 1 < (N:ℝ) := by exact_mod_cast n
  have x := (Real.log_pos np)
  have s := Real.one_le_rpow np.le (p.le.trans a)
  have z := Real.one_le_rpow np.le ((p.le.trans a).trans k)
  have r : |∑ p ∈ unc N u v, model N p - (v-u)| ≤ ε/2 := by
    have o := (abs_sub _ _).trans (add_le_add (t _ z) (t _ s))
    rw [exact_model n k,add_sub_cancel_left,abs_div,abs_of_pos x,div_le_iff₀ x]
    change 4*C/ε ≤ Real.log N at l
    rw [div_le_iff₀ e] at l
    linarith only [o,l]
  have j := raw_cost n a h
  have f := omitted (v:=v) n w hd dn a
  rw [abs_sub_comm] at f
  have g : 4/(N:ℝ)^η ≤ ε/4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ e] at y
    linarith
  exact (abs_sub_le _ (∑ p ∈ unc N u v, mass N p) _).trans
    ((add_le_add f ((abs_sub_le _ (∑ p ∈ unc N u v, model N p) _).trans
      (add_le_add j r))).trans (by linarith))

set_option maxHeartbeats 800000 in
theorem band_split {N : ℕ} (n : 1 < N) (d : ℕ) {u v t : ℝ} (a : u ≤ t) (b : t ≤ v)
    (f : ℕ → ℝ) :
    ∑ p ∈ band N d u t, f p + ∑ p ∈ band N d t v, f p =
      ∑ p ∈ band N d u v, f p := by
  have e : Disjoint (band N d u t) (band N d t v) := by
    refine disjoint_left.mpr fun p h l => ?_
    exact not_lt_of_ge ((mem_band n).mp h).2.2.2 ((mem_band n).mp l).2.2.1
  have s : band N d u t ∪ band N d t v = band N d u v := by
    ext p
    simp only [mem_union,mem_band n]
    constructor
    · rintro (⟨g,y,h,x⟩|⟨g,y,h,x⟩)
      · exact ⟨g,y,h,x.trans b⟩
      · exact ⟨g,y,a.trans_lt h,x⟩
    rintro ⟨g,y,h,x⟩
    exact (le_or_gt (loc N p) t).imp (fun k => ⟨g,y,h,k⟩) (fun k => ⟨g,y,k,x⟩)
  rw [←sum_union e,s]

end
end R124.Paper.Marks
end

-- R124Port.MarkAffine
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 800000 in
def cells (N d : ℕ) (A B u v : ℝ) := band N d (A+B*u) (A+B*v)
set_option maxHeartbeats 800000 in
def node (N p : ℕ) (A B : ℝ) := (loc N p-A)/B
set_option maxHeartbeats 800000 in
def wt (N p : ℕ) (B : ℝ) := mass N p/B

set_option maxHeartbeats 800000 in
def weights (N d : ℕ) (A B u v : ℝ) := ∑ p ∈ cells N d A B u v, wt N p B
set_option maxHeartbeats 800000 in
def quad (N d : ℕ) (A B u v : ℝ) (f : ℝ → ℝ) :=
  ∑ p ∈ cells N d A B u v, wt N p B * f (node N p A B)

set_option maxHeartbeats 800000 in
structure Frame (A B η u v : ℝ) : Prop where
  floor : η ≤ B
  low : η ≤ A+B*u
  high : A+B*v ≤ 1

variable {N d p : ℕ} {A B η u v a b : ℝ}

set_option maxHeartbeats 800000 in
theorem Frame.sub (z : 0 < η) (t : Frame A B η a b)
    (l : a ≤ u) (h : v ≤ b) : Frame A B η u v :=
  ⟨t.floor,t.low.trans (by have := z.trans_le t.floor;gcongr),
    le_trans (by have := z.trans_le t.floor;gcongr) t.high⟩

set_option maxHeartbeats 800000 in
theorem node_mem (n : 1 < N) (m : 0 < B) (x : p ∈ cells N d A B u v) :
    node N p A B ∈ Set.Ioc u v := by
  obtain ⟨_,_,l,r⟩ := (mem_band n).mp x
  rw [node,Set.mem_Ioc,lt_div_iff₀ m,div_le_iff₀ m]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem wt_nn (n : 1 < N) (m : 0 < B) (x : p ∈ cells N d A B u v) :
    0 ≤ wt N p B :=
  div_nonneg (mass_nn n ((mem_band n).mp x).1) m.le

set_option maxHeartbeats 800000 in
theorem split_quad (n : 1 < N) (m : 0 < B) (d : ℕ) (A : ℝ)
    {s : ℝ} (l : u ≤ s) (r : s ≤ v) (f : ℝ → ℝ) :
    quad N d A B u s f + quad N d A B s v f = quad N d A B u v f :=
  band_split n d (add_le_add_right (mul_le_mul_of_nonneg_left l m.le) A)
    (add_le_add_right (mul_le_mul_of_nonneg_left r m.le) A) _

set_option maxHeartbeats 800000 in
theorem split_wt (n : 1 < N) (m : 0 < B) (d : ℕ) (A : ℝ)
    {s : ℝ} (l : u ≤ s) (r : s ≤ v) :
    weights N d A B u s + weights N d A B s v = weights N d A B u v :=
  band_split n d (add_le_add_right (mul_le_mul_of_nonneg_left l m.le) A)
    (add_le_add_right (mul_le_mul_of_nonneg_left r m.le) A) _

set_option maxHeartbeats 800000 in
def Accurate (N d : ℕ) (η τ : ℝ) :=
  ∀ A B u v, Frame A B η u v → u ≤ v → |weights N d A B u v - (v-u)| ≤ τ

set_option maxHeartbeats 800000 in
theorem accurate {τ : ℝ} (p : 0 < η) (e : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N → Accurate N d η τ := by
  filter_upwards [band_uniform p (mul_pos e p)] with N h
  intro d hd dn A B u v t l
  have x := p.trans_le t.floor
  have z := h _ hd dn _ _ t.low (by gcongr) t.high
  rw [weights,cells]
  simp only [wt,←sum_div]
  rw [div_sub' x.ne',abs_div,abs_of_pos x,div_le_iff₀ x,
    show B*(v-u) = A+B*v-(A+B*u) by ring]
  exact z.trans (mul_le_mul_of_nonneg_left t.floor e.le)

end
end R124.Paper.Marks
end

-- R124Port.MarkQuadrature
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

open MeasureTheory

variable {N d : ℕ} {A B η τ u v a b e C δ : ℝ}

set_option maxHeartbeats 800000 in
theorem stable (n : 1 < N) (m : 0 < B) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc u v, |f x - g x| ≤ e) :
    |quad N d A B u v f - quad N d A B u v g| ≤ weights N d A B u v * e := by
  rw [quad,quad,←sum_sub_distrib,weights,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  have w := wt_nn n m hp
  rw [←mul_sub,abs_mul,abs_of_nonneg w]
  exact mul_le_mul_of_nonneg_left (h _ (Set.Ioc_subset_Icc_self (node_mem n m hp))) w

set_option maxHeartbeats 800000 in
theorem quad_const (N d : ℕ) (A B u v c : ℝ) :
    quad N d A B u v (fun _ => c) = weights N d A B u v * c :=
  (sum_mul _ _ _).symm

set_option maxHeartbeats 800000 in
theorem quadrature (n : 1 < N) (p : 0 < η) (t : Accurate N d η τ)
    (f : ℝ → ℝ) (c : Continuous f) (_hc : 0 < C)
    (bounded : ∀ x ∈ Set.Icc a b, |f x| ≤ C)
    (osc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x-y| < δ → |f x - f y| ≤ e)
    (r : Frame A B η a b) (k : ℕ)
    (h₁ : a ≤ u) (h₂ : u ≤ v) (h₃ : v ≤ b)
    (h : (v-u)*(1/2:ℝ)^k < δ) :
    |quad N d A B u v f - ∫ x in u..v, f x| ≤
      (weights N d A B u v + (v-u)) * e + 2^k * (τ*C) := by
  have m := p.trans_le r.floor
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero,mul_one,one_mul] at h ⊢
    have hu : u ∈ Set.Icc a b := ⟨h₁,h₂.trans h₃⟩
    have near : ∀ x ∈ Set.Icc u v, |f x - f u| ≤ e := by
      intro x hx
      refine osc _ ⟨h₁.trans hx.1,hx.2.trans h₃⟩ _ hu ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact lt_of_le_of_lt (by linarith [hx.2]) h
    have s := stable (d:=d) (A:=A) n m (g:=fun _ => f u) near
    rw [quad_const] at s
    have w := mul_le_mul (t _ _ _ _ (r.sub p h₁ h₃) h₂) (bounded _ hu)
      (abs_nonneg _) ((abs_nonneg _).trans (t _ _ _ _ (r.sub p h₁ h₃) h₂))
    rw [←abs_mul,sub_mul] at w
    have bnd := (intervalIntegral.abs_integral_le_integral_abs
      (μ:=volume) (f:=fun x => f x - f u) h₂).trans
      (intervalIntegral.integral_mono_on h₂ ((c.sub continuous_const).abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) near)
    rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,abs_sub_comm] at bnd
    refine (le_trans (le_of_eq ?_) ((abs_add_three _ _ _).trans
        ((add_le_add (add_le_add s w) bnd).trans (le_of_eq ?_))))
    · congr 1
      ring
    · ring
  | succ k ih =>
    let j := (u+v)/2
    have l : u ≤ j := by unfold j; linarith
    have h' : j ≤ v := by unfold j; linarith
    rw [pow_succ] at h
    have lq := ih h₁ l (h'.trans h₃) (by unfold j;linarith)
    have rq := ih (h₁.trans l) h' h₃ (by unfold j;linarith)
    rw [←split_quad n m d A l h', ←intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable u j) (c.intervalIntegrable j v),add_sub_add_comm,←split_wt n m d A l h']
    refine (abs_add_le _ _).trans ((add_le_add lq rq).trans (le_of_eq ?_))
    ring

end
end R124.Paper.Marks
end

-- R124Port.MarkContinuous
section
namespace R124.Paper.Marks
open Finset Filter Sift
open scoped Topology Classical
noncomputable section

variable {X : Type} [PseudoMetricSpace X] {K : Set X} {a b η ε : ℝ}

set_option maxHeartbeats 800000 in
theorem flexible (k : IsCompact K) (f : X → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hab : a ≤ b)
    (m : 0 < η) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ A B, Frame A B η a b → ∀ x ∈ K,
      ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |quad N d A B u v (f x) - ∫ t in u..v, f x t| ≤ ε := by
  have c := k.prod (isCompact_Icc (a:=a) (b:=b))
  obtain ⟨y,hy⟩ := c.exists_bound_of_continuousOn hf.continuousOn
  let C := max 1 y
  have yC : y ≤ C := le_max_right _ _
  have Cp : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let e := ε/(4*(b-a)+2)
  have g : 0 < 4*(b-a)+2 := by linarith
  have ep : 0 < e := div_pos p g
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    (c.uniformContinuousOn_of_continuous hf.continuousOn) e ep
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).const_mul (b-a)
  rw [mul_zero] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  let τ := min 1 (ε/(2*2^j*C))
  have tp : 0 < τ := by unfold τ;positivity
  have t₀ : τ ≤ 1 := min_le_left _ _
  have te : 2^j * (τ*C) ≤ ε/2 := by
    have v := (le_div_iff₀ (by positivity : (0:ℝ) < 2*2^j*C)).mp (min_le_right 1 (ε/(2*2^j*C)))
    change τ * _ ≤ ε at v
    linarith
  filter_upwards [accurate m tp, eventually_gt_atTop 1] with N ac n
  intro d hd hn A B t x hx u₀ v₀ l₀ l₁ l₂
  have lens := (abs_le.mp (ac d hd hn A B u₀ v₀ (t.sub m l₀ l₂) l₁)).2
  refine (quadrature n m (ac d hd hn) (f x) (hf.uncurry_left x) Cp
    (a:=a) (b:=b) (e:=e) (δ:=δ) ?_ ?_ t j l₀ l₁ l₂
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : v₀-u₀ ≤ b-a) (by positivity)) hj)).trans ?_
  · intro w hw
    simpa only [Function.uncurry,Real.norm_eq_abs] using (hy (x,w) ⟨hx,hw⟩).trans yC
  · intro s hs t ht hst
    have z : dist (x,s) (x,t) < δ := by simp [Prod.dist_eq,Real.dist_eq,hst]
    have w := u (x,s) ⟨hx,hs⟩ (x,t) ⟨hx,ht⟩ z
    simpa only [Real.dist_eq,Function.uncurry] using w.le
  · have h' : (weights N d A B u₀ v₀ + (v₀-u₀))*e ≤ ε/2 := by
      unfold e
      rw [← mul_div_assoc,div_le_iff₀ g]
      linarith only [mul_le_mul_of_nonneg_right (lens.trans t₀) p.le,
        mul_le_mul_of_nonneg_right (by linarith : v₀-u₀ ≤ b-a) p.le]
    exact (add_le_add h' te).trans (by linarith)

set_option maxHeartbeats 800000 in
theorem continuous_quadrature (k : IsCompact K) (f : X → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hab : a ≤ b)
    (m : 0 < η) (p : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ A B, Frame A B η a b → ∀ x ∈ K,
      |quad N d A B a b (f x) - ∫ u in a..b, f x u| ≤ ε := by
  filter_upwards [flexible k f hf hab m p] with N h
  exact fun d hd hn A B t x hx => h d hd hn _ _ t x hx _ _ le_rfl hab le_rfl

end
end R124.Paper.Marks
end
