import Conjectures.Goldbach.LinnikThreeUnconditional.Distribution03
import Conjectures.Goldbach.LinnikThreeUnconditional.Distribution04
import Conjectures.Goldbach.LinnikThreeUnconditional.Value0101
import Conjectures.Goldbach.LinnikThreeUnconditional.Value0201
import Conjectures.Goldbach.LinnikThreeUnconditional.Value0301
import Conjectures.Goldbach.LinnikThreeUnconditional.Value0401
import Conjectures.Goldbach.LinnikThreeUnconditional.Value0501
import Conjectures.Goldbach.LinnikThreeUnconditional.Value0601
import Conjectures.Goldbach.LinnikThreeUnconditional.Value0701
import Conjectures.Goldbach.LinnikThreeUnconditional.Value0801
import Conjectures.Goldbach.LinnikThreeUnconditional.Value0901
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1001
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1101
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1201
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1301
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1401
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1501
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1601
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1701
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1801
import Conjectures.Goldbach.LinnikThreeUnconditional.Value1901
import Conjectures.Goldbach.LinnikThreeUnconditional.Value2001
import Conjectures.Goldbach.LinnikThreeUnconditional.Value2101
import Conjectures.Goldbach.LinnikThreeUnconditional.Value2201
import Conjectures.Goldbach.LinnikThreeUnconditional.Value2301
import Conjectures.Goldbach.LinnikThreeUnconditional.Value2401
import Conjectures.Goldbach.LinnikThreeUnconditional.Cut01
import Conjectures.Goldbach.LinnikThreeUnconditional.Integration02

-- R124Port.LaneGate
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

open Tower

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def gate (q k i : ℕ) := air (((i+1:ℕ):ZMod q)-2^k)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem signal_av (k) :
    Wave.signal k = av W (fun i => gate W k i * weight (i+1)^2) := by
  let f := fun i : ℕ => air ((i:ZMod W)-2^k) * weight i ^ 2
  have h (x : ZMod W) : col 0 x * col k (turn none x) = f x.val * air (x-1) := by
    simp only [f,ZMod.natCast_zmod_val,col,turn,pow_zero]
    ring
  have e (x : (ZMod W)ˣ) :
      f ((x:ZMod W)+2^0).val = f ((x:ZMod W).val+1) := by
    have v : ((x:ZMod W)+2^0).val ≡ (x:ZMod W).val+1 [MOD W] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_zero]
    simp only [f,weight_period v,(ZMod.natCast_eq_natCast_iff _ _ _).mpr v]
  have r := sum_units (fun x : ZMod W => f (x.val+1)) 0
  simp only [Nat.zero_mod,Nat.sub_zero,Nat.coprime_add_self_left,Nat.cast_zero,add_zero] at r
  rw [Wave.signal,entry,sum_congr rfl (fun x _ => h x),Wave.tip f,unitAverage]
  simp_rw [e]
  rw [←r,sum_val (q:=W) (fun x => if x.Coprime W then f (x+1) else 0),←sum_filter]
  rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem gate_crt (hp : 0 < p) (hq : 0 < q) (t : p.Coprime q) (k i : ℕ) :
    gate (p*q) k i = gate p k (i % p) * gate q k (i % q) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let _ : NeZero q := ⟨hq.ne'⟩
  unfold gate
  rw [air_crt _ t]
  have r : ZMod.chineseRemainder t 2 = (2,2) := by
    change ZMod.chineseRemainder t 2 = (2:ZMod p × ZMod q)
    exact map_ofNat _ 2
  simp [r,ZMod.natCast_mod]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem core_gate (k i : ℕ) :
    gate 23205 k i = if k % 24 ∈ indices (i+1) then cap 23205 else 0 := by
  have t := shift_unit ((↑(i+1:ℕ)):ZMod 23205) (2^(k % 24))
  have z : (2:ZMod 23205)^(k % 24) = 2^k := by
    have p : (2:ZMod 23205)^24 = 1 := by decide +kernel
    calc
      _ = (2:ZMod 23205)^(k % 24)*((2:ZMod 23205)^24)^(k/24) := by rw [p,one_pow,mul_one]
      _ = _ := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [Nat.cast_pow,Nat.cast_ofNat,z,ZMod.val_natCast] at t
  simp only [gate,air,indices,mem_filter,mem_range,Nat.mod_lt k (by decide : 0 < 24),
    true_and,allowed,beq_iff_eq,←Nat.coprime_iff_gcd_eq_one,t]
  split <;> simp_all

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Complete.order (v : Complete a) (h : Good a) : Wave.ord a.p = a.period := by
  have p := Wave.ord_pos h.prime v.gt
  have m := (Wave.mersenne _).mpr v.returns
  have b := Nat.le_of_dvd (show 0 < a.period from Nat.mul_pos h.dpos h.gpos) m
  by_contra g
  have y := v.prior (Wave.ord a.p-1) (by omega)
  rw [Nat.sub_add_cancel p,←Wave.mersenne] at y
  exact y dvd_rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def pole (p k : ℕ) := (2^k-1) % p

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem pole_mod (p k : ℕ) :
    pole p k + 1 ≡ 2^k [MOD p] := by
  have z := (Nat.mod_modEq (2^k-1) p).add_right 1
  rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide : 0 < (2:ℕ)))] at z

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem gate_equiv (hp : p.Prime) (hi : i < p) (k : ℕ) :
    gate p k i = if i=pole p k then 0 else cap p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have eq : (↑(i+1:ℕ):ZMod p) = 2^k ↔ i = pole p k := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pole_mod p k)
    rw [Nat.cast_pow,Nat.cast_ofNat] at h
    rw [← h,Nat.cast_add,Nat.cast_add,add_left_inj,ZMod.natCast_eq_natCast_iff]
    exact ⟨fun z => z.eq_of_lt_of_lt hi (Nat.mod_lt _ hp.pos),fun z => z ▸ Nat.ModEq.refl _⟩
  simp only [gate,air,isUnit_iff_ne_zero,ne_eq,sub_eq_zero,eq,ite_not]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def domain (p k : ℕ) := (units p).erase (pole p k)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def countLeft (a : Axis) (k : ℕ) :=
  if a.period ∣ k then a.p-1 else a.p-2

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem domain_sum (hp : p.Prime) (k : ℕ) (f : ℕ → ℝ) :
    av p (fun i => gate p k i * f i) =
    (cap p / p.totient) * ∑ i ∈ domain p k, f i := by
  rw [av,div_mul_eq_mul_div, mul_sum,domain,←filter_ne']
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun i h => ?_
  rw [gate_equiv hp (unit_mem.mp h).1]
  split <;> simp_all

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Complete.domain_eq (v : Complete a) (h : Good a) (k : ℕ) :
    pole a.p k ∈ units a.p ↔ ¬a.period ∣ k := by
  rw [unit_mem,Nat.coprime_comm,h.prime.coprime_iff_not_dvd,← v.order h,Wave.mersenne]
  have t : pole a.p k < a.p := Nat.mod_lt _ h.prime.pos
  rw [and_iff_right t,pole,(Nat.mod_modEq _ _).dvd_iff dvd_rfl]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Complete.left (v : Complete a) (h : Good a) (k : ℕ) :
    #(domain a.p k) = countLeft a k := by
  rw [domain,countLeft]
  split
  next u =>
    rw [erase_eq_of_notMem (fun g => (v.domain_eq h k).mp g u),unit_card,Nat.totient_prime h.prime]
  next u =>
    rw [card_erase_of_mem ((v.domain_eq h k).mpr u),unit_card,Nat.totient_prime h.prime]
    omega

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Complete.loss (v : Complete a) (h : Good a) (s : smallJ J) (k : ℕ) :
    let t := countAt J a.g 0
    let b := countAt J a.g (k % 24)
    let x := ∑ i ∈ domain a.p k, hits J a (i+1)
    let y := ∑ i ∈ domain a.p k, hits J a (i+1)^2
    if a.period ∣ k then
      x = #J*a.d-t ∧ y = a.d*energyJ J a.g - t^2
    else x = #J*a.d-(t+b) ∧ y = a.d*energyJ J a.g - (t^2+b^2) := by
  dsimp only
  have z := h.shifts s
  unfold domain
  split
  next u =>
    rw [erase_eq_of_notMem (fun g => (v.domain_eq h k).mp g u)]
    omega
  next u =>
    have b := (hits_mod (J:=J) (a:=a) (pole_mod a.p k)).trans (h.hits_power s k)
    have q := (v.domain_eq h k).mpr u
    have x := sum_erase_add _ (fun i => hits J a (i+1)) q
    have y := sum_erase_add _ (fun i => hits J a (i+1)^2) q
    rw [b] at x y
    omega

end
end R124.Paper.Moment
end

-- R124Port.LaneMean
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

open Tower
variable {f g l : ℕ → ℝ} {u v : Values}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
structure Layer (n k : ℕ) (F : ℕ → ℝ) (z : ℝ) (v : Values) : Prop where
  mass : av n (gate n k) = z
  first : av n (fun i => gate n k i * F i) = z * v.1
  second : av n (fun i => gate n k i * (F i)^2) = z * v.2

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def fraction (a : Axis) (k : ℕ) := cap a.p / a.p.totient * (countLeft a k)
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def axisTerm (J : Finset ℕ) (a : Axis) (c i : ℕ) :=
  (supplement:ℝ) * unitTerm J a c i

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Complete.clear (v : Complete a) (h : Good a) (s : smallJ J) (u : J.Nonempty)
    (k : ℕ) : #J*a.d*countLeft a k ∣ dilation := by
  have p := h.clear _ (card_pos.mpr u) s.size
  rw [dilation,countLeft]
  split
  · exact dvd_mul_of_dvd_right p _
  rw [mul_comm supplement]
  exact Nat.mul_dvd_mul ((dvd_mul_right _ _).trans p) v.clears

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Complete.linear (v : Complete a) (h : Good a) (s : smallJ J) (u : J.Nonempty)
    (c i k : ℕ) : axisTerm J a c i =
      ((c*(dilation/(#J*a.d*countLeft a k)):ℕ):ℝ) * countLeft a k * hits J a (i+1) := by
  have z := congrArg (Nat.cast (R:=ℝ)) (Nat.div_mul_cancel (v.clear h s u k))
  rw [Nat.cast_mul,Nat.cast_mul,dilation,Nat.cast_mul supplement] at z
  have m : 0 < ((#J*a.d:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (card_pos.mpr u) h.dpos)
  rw [axisTerm,unitTerm,prob_count,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,div_eq_iff m.ne',
    Nat.cast_mul c,dilation]
  linear_combination -(c:ℝ) * (hits J a (i+1):ℝ) * z

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Complete.mass (v : Complete a) (h : Good a) (k : ℕ) :
    av a.p (gate a.p k) = fraction a k := by
  have w := domain_sum h.prime k (fun _ => 1)
  simpa only [mul_one,sum_const,nsmul_eq_mul,v.left h,fraction] using w

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Complete.pair (v : Complete a) (h : Good a) (s : smallJ J) (u : J.Nonempty)
    (c k : ℕ) :
    Layer a.p k (axisTerm J a c) (fraction a k) ((mixFor (k % 24) J a c).choose a k) := by
  let t := c*(dilation/(#J*a.d*countLeft a k))
  let g := fun i => hits J a (i+1)
  have z : (mixFor (k % 24) J a c).choose a k =
      (t * ∑ i ∈ domain a.p k, g i,t^2*countLeft a k * ∑ i ∈ domain a.p k, (g i)^2) := by
    have b := v.loss h s k
    dsimp only at b
    simp only [t,g,mixFor,mixed,Parts.choose,countLeft]
    by_cases e : a.period ∣ k
    · rw [ite_eq_left e] at b
      simp only [ite_eq_left e,b.1,b.2]
    rw [ite_eq_right e] at b
    simp only [ite_eq_right e,b.1,b.2]
  have w (i) : axisTerm J a c i = (t:ℝ)*countLeft a k*g i := v.linear h s u _ _ _
  rw [z]
  refine ⟨v.mass h k,?_,?_⟩
  · rw [domain_sum h.prime]
    simp only [w,←mul_sum,fraction,Nat.cast_mul,Nat.cast_sum]
    ring
  rw [domain_sum h.prime]
  simp only [w,mul_pow,←mul_sum,fraction,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow]
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Layer.const (h : av n (gate n k) = A) (x : ℕ) :
    Layer n k (fun _ => (x:ℝ)) A (atomValue x) := by
  have e (v : ℝ) : av n (fun i => gate n k i*v) = A*v := by
    simp_rw [mul_comm _ v,av_mul,h]
  refine ⟨h,e _,?_⟩
  rw [e]; simp only [atomValue,Nat.cast_mul,pow_two]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Layer.union (hm : 0 < m) (hn : 0 < n) (e : m.Coprime n)
    (a : Layer m k f A u) (b : Layer n k g B v)
    (t : ∀ i, l i = f (i % m)+g (i % n)) :
    Layer (m*n) k l (A*B) (fuse u v) := by
  have prod (F G : ℕ → ℝ) :
      av (m*n) (fun i => F (i % m)*G (i % n)) = av m F * av n G := by
    rw [av_crt hm hn e _ (fun i j => F i*G j) (fun _ => rfl)]
    simp only [av_mul,mul_comm _ (av n G)]
  constructor
  · exact (av_eq (fun i _ => gate_crt hm hn e k i)).trans
      ((prod _ _).trans (by rw [a.mass,b.mass]))
  · have h (i : ℕ) :
        gate (m*n) k i * l i =
        gate m k (i % m)*f (i % m)*gate n k (i % n) + gate m k (i % m)*(gate n k (i % n)*g (i % n)) := by
      rw [gate_crt hm hn e,t];ring
    simp only [h,av_add]
    rw [prod (fun i => gate m k i*f i) (gate n k),
        prod (gate m k) (fun i => gate n k i*g i),a.first,a.mass,b.first,b.mass]
    simp only [fuse,Nat.cast_add];ring
  have h (i : ℕ) :
      gate (m*n) k i * l i ^ 2 =
      (gate m k (i % m)*f (i % m)^2)*gate n k (i % n) + gate m k (i % m)*(gate n k (i % n)*g (i % n)^2) +
        2*((gate m k (i % m)*f (i % m))*(gate n k (i % n)*g (i % n))) := by
    rw [gate_crt hm hn e,t];ring
  simp only [h,av_add,av_mul]
  rw [prod (fun i => gate m k i*f i^2) (gate n k),prod (gate m k) (fun i => gate n k i*g i^2),
    prod (fun i => gate m k i*f i) (fun i => gate n k i*g i),a.second,b.second,
    a.first,a.mass,b.first,b.mass]
  simp only [fuse,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end R124.Paper.Moment
end

-- R124Port.LaneCombine
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

open Tower

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def density (rs : List Axis) (k : ℕ) := (rs.map (fun a => fraction a k)).prod

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem gate_mass (h : valid as₀ = true) (b : ∀ a ∈ as₀, Complete a) (k : ℕ) :
    av (modulus as₀) (gate (modulus as₀) k) = density as₀ k := by
  induction as₀ with
  | nil =>
    have w : gate 1 k = fun _ => 1 := by
      funext i
      have eq : ((↑(i+1:ℕ):ZMod 1)-2^k) = 1 := Subsingleton.elim _ _
      rw [gate,eq,air,ite_eq_left isUnit_one,cap,Nat.totient_one,Nat.cast_one,div_one]
    simp only [modulus,List.map_nil,List.prod_nil,w,density,av_const (by decide : 0 < 1)]
  | cons a rs ih =>
    obtain ⟨g,cop,r⟩ := valid_cons h
    have q := (modulus_info r).1
    have t := b a (by simp)
    have x := ih r (fun a v => b a (by simp [v]))
    rw [modulus_cons,av_crt g.prime.pos q cop _
      (fun i j => gate a.p k i * gate (modulus rs) k j) (gate_crt g.prime.pos q cop k)]
    simp only [av_mul,x,mul_comm _ (density rs k),t.mass g]
    simp only [density,List.map_cons,List.prod_cons,mul_comm]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem layer_all (h : valid as₀ = true) (v : ∀ a ∈ as₀, Complete a)
    (s : smallJ J) (u : J.Nonempty) (b cs k) :
    Layer (modulus as₀) k (fun i => (supplement:ℝ)*scaledTerm J b as₀ cs i)
      (density as₀ k) (momentLine (mixFor (k % 24) J) b as₀ cs k) := by
  induction as₀ generalizing cs with
  | nil =>
    have c := Layer.const (gate_mass h v k) (dilation*b)
    simpa only [scaledTerm,List.map_nil,contribution,add_zero,momentLine,dilation,Nat.cast_mul,
      mul_assoc] using c
  | cons a rs ih =>
    cases cs with
    | nil =>
      have c := Layer.const (gate_mass h v k) (dilation*b)
      simpa only [scaledTerm,List.map_cons,contribution,add_zero,momentLine,dilation,Nat.cast_mul,
        mul_assoc] using c
    | cons c cs =>
      obtain ⟨g,cop,t⟩ := valid_cons h
      have z := (v a (by simp)).pair g s u c k
      have p := ih t (fun a w => v a (by simp [w])) cs
      rw [modulus_cons,momentLine,
        show density (a::rs) k = fraction a k*density rs k by simp [density]]
      apply Layer.union g.prime.pos (modulus_info t).1 cop z p
      intro i
      rw [scaled_step,mul_add,axisTerm]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem times_gate {f g : ℕ → ℝ} {z b α : ℝ} {v : ℕ} (P : Prop) [Decidable P]
    (e : b = if P then α else 0)
    (u : av n (fun j => g j * f j ^ 2) = z * v) :
    av n (fun j => b * g j * f j ^ 2) = α * z * ((if P then v else 0 : ℕ):ℝ) := by
  simp only [mul_assoc,av_mul,u,e]
  split <;> simp

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem combined (i k) :
    av (modulus axes) (fun j => gate 23205 k i * gate (modulus axes) k j *
      ((supplement:ℝ) * params (i+1) j)^2) =
      cap 23205 * density axes k * (rowValue k i:ℝ) := by
  have g := (layer_all axes_checked (fun _ z => complete z) (indices_small (i+1))
    (selector (i+1)).1 (chosen (i+1)).base (chosen (i+1)).coef k).second
  exact times_gate (f:=fun j => (supplement:ℝ)*params (i+1) j)
    (g:=gate (modulus axes) k) _ (core_gate k i) g

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem norm_raw_aux (a b c d : ℝ) (h : 0.068612 ≤ c) :
    a*b*c*(d/c) = a*(b*d) := by
  have p : 0 < c := by linarith
  field_simp

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem norm_raw (i : ℕ) :
    (supplement:ℝ)*factor*normalizer * weight (i+1) = (supplement:ℝ)*rawScale i := by
  exact norm_raw_aux (supplement:ℝ) factor normalizer (w₀ (i+1)) normalizer_range.1

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem signal_row (k) :
    ((supplement:ℝ)*factor*normalizer)^2 * Wave.signal k =
      cap 23205 * density axes k * (rowSum k:ℝ) / (23205:ℕ).totient := by
  have y := modulus_info axes_checked
  rw [signal_av,←av_mul,modW]
  rw [av_crt (by decide) y.1 y.2 _
    (fun i j => gate 23205 k i * gate (modulus axes) k j *
      ((supplement:ℝ)*params (i+1) j)^2)]
  · simp only [combined]
    rw [av,←mul_sum,←Nat.cast_sum,rowSum]
  intro i
  rw [gate_crt (by decide) y.1 y.2,←rawScale_eq,←norm_raw]
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem signal_scaled (k) :
    ((supplement:ℝ)*sumFirst)^2 * Wave.signal k =
      23205 * density axes k * (rowSum k:ℝ) := by
  have h := signal_row k
  rw [mul_assoc,first_ident,first_exact,cap,core_totient] at h
  norm_num only [Nat.cast_ofNat] at h
  linear_combination 9216^2*h

end
end R124.Paper.Moment
end

-- R124Port.LaneCharge
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

open Tower Wave Capsule
variable {S : Finset ℕ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def admitted (k p : ℕ) :=
  p.Prime ∧ 2 < p ∧ p ≤ 2097152 ∧ ¬p ∣ 46410 ∧ ord p ∣ k

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def supply (k : ℕ) (rs : List Axis) (S : Finset ℕ) :=
  ∀ p ∈ S, admitted k p ∧ ¬p ∣ modulus rs

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def acquire (k : ℕ) (a : Axis) (S : Finset ℕ) :=
  if a.period ∣ k then insert a.p S else S

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem advance (v : Complete a) (h : Good a) (cop : a.p.Coprime (modulus as₀))
    (e : supply k (a::as₀) S) : supply k as₀ (acquire k a S) := by
  have w : supply k as₀ S := fun p u => ⟨(e p u).1,fun g => (e p u).2
    (by rw [modulus_cons];exact dvd_mul_of_dvd_right g _)⟩
  intro p u
  rw [acquire] at u
  split at u
  next g =>
    rcases mem_insert.mp u with rfl|z
    · exact ⟨⟨h.prime,v.gt,v.lim,v.outside,by rw [v.order h];exact g⟩,
        h.prime.coprime_iff_not_dvd.mp cop⟩
    exact w _ z
  exact w _ u

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem price_eq (v : Complete a) (h : Good a)
    (e : supply k (a::as₀) S) :
    (axisLow a:ℝ) * fraction a k * charge S = (axisTop a:ℝ) * charge (acquire k a S) := by
  have g : a.p ∉ S := fun w => (e a.p w).2 (by rw [modulus_cons];exact dvd_mul_right _ _)
  have l := v.gt
  have z : (2:ℝ) < a.p := by exact_mod_cast l
  have x : (0:ℝ) < a.p-1 := by linarith
  have y : (0:ℝ) < a.p-2 := by linarith
  rw [axisLow,axisTop,fraction,cap,Nat.totient_prime h.prime,countLeft,acquire]
  split
  · simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ a.p),Nat.cast_sub l.le,
      Nat.cast_one,Nat.cast_ofNat,charge,prod_insert g,fee]
    field_simp
    ring
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ a.p),Nat.cast_sub l.le,
    Nat.cast_one,Nat.cast_ofNat]
  field_simp

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem cross_bound (h : valid as₀ = true) (v : ∀ a ∈ as₀, Complete a)
    (e : supply k as₀ S) (c : free k n) :
    ((as₀.map axisLow).prod:ℝ) * volume k * density as₀ k * charge S ≤
    ((as₀.map axisTop).prod:ℝ) * n := by
  induction as₀ generalizing S with
  | nil =>
    simpa only [density,List.map_nil,List.prod_nil,Nat.cast_one,one_mul,mul_one]
      using c S (fun p w => (e p w).1)
  | cons a rs ih =>
    obtain ⟨g,cop,r⟩ := valid_cons h
    have t := v a (by simp)
    have w := ih r (fun a u => v a (by simp [u])) (advance t g cop e)
    have z := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) (axisTop a))
    rw [List.map_cons,List.prod_cons,Nat.cast_mul,List.map_cons,List.prod_cons,Nat.cast_mul,
        show density (a::rs) k = fraction a k*density rs k by simp [density]]
    calc
      _ = ((rs.map axisLow).prod:ℝ) * volume k * density rs k *
          ((axisLow a:ℝ)*fraction a k*charge S) := by ring
      _ ≤ _ := by rw [price_eq t g e]; convert z using 1 <;> ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem initial (k) : supply k axes (sampleSet.filter (fun p => ord p ∣ k)) := by
  intro p t
  obtain ⟨x,y⟩ := mem_filter.mp t
  obtain ⟨h,u,v,w⟩ := addons_mem.mp x
  rw [modW] at v
  have z : ¬p ∣ 46410 := by
    intro g
    rcases h.dvd_mul.mp (show p ∣ 2*23205 from g) with d|d
    · exact (not_le.mpr u) (Nat.le_of_dvd (by decide) d)
    exact v (dvd_mul_of_dvd_left d _)
  exact ⟨⟨h,u,Nat.cast_le.mp w,z,y⟩,fun d => v (dvd_mul_of_dvd_right d _)⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def den := baseLow * (supplement*sumFirst)^2
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def num := 23205 * baseTop

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem point_price (c : free k n) :
    (den:ℝ) * volume k * Wave.signal k * Wave.sampleProduct k ≤
      (num:ℝ) * ((n*rowSum k:ℕ):ℝ) := by
  have w : (baseLow:ℝ) * volume k * density axes k * Wave.sampleProduct k ≤
      (baseTop:ℝ) * n := cross_bound axes_checked (fun _ u => complete u) (initial k) c
  have z := mul_le_mul_of_nonneg_right w (show (0:ℝ) ≤ 23205*rowSum k by positivity)
  rw [den,num,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul n]
  calc
    _ = (baseLow:ℝ) * volume k * Wave.sampleProduct k *
      (((supplement:ℝ)*sumFirst)^2 * Wave.signal k) := by ring
    _ ≤ _ := by rw [signal_scaled];convert z using 1 <;> ring

end
end R124.Paper.Moment
end

-- R124Port.LaneTotal
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

open Wave Capsule
variable {vs : List ℕ} {G : ℕ → ℝ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem bill_range (f : ℕ → ℕ) (s : ℕ) (vs : List ℕ) :
    bill f s vs = ∑ j ∈ range vs.length, vs.getD j 0 * f (s+24*j) := by
  induction vs generalizing s with
  | nil => simp [bill]
  | cons v vs ih =>
    rw [bill,ih,List.length_cons,sum_range_succ',add_comm]
    simp only [List.getD_cons_succ,mul_zero,add_zero,List.getD_cons_zero]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show s+24+24*i = s+24*(i+1) by omega]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def volumeSum (k : ℕ) := (den:ℝ) * volume k * signal k * sampleProduct k

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def ReadyLane (s t : ℕ) :=
  ∃ vs : List ℕ, Certified s 2816 vs ∧ lanePrice s (receipts s vs) items = t

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem lane_estimate (e : ReadyLane s t) :
    ∑ j ∈ range 2816, volumeSum (s+24*j) ≤ (num:ℝ)*t := by
  obtain ⟨vs,h,z⟩ := e
  have d := (lane_bound_all s vs).trans_eq z
  rw [bill_range,h.1] at d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d) (Nat.cast_nonneg num))
  rw [Nat.cast_sum,mul_sum]
  exact sum_le_sum fun j v => point_price (h.2 j (mem_range.mp v))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem partition (h : ∀ i, window < i → G i = 0) :
    (∑ i ∈ box window, G i) = ∑ s ∈ box 24, ∑ j ∈ range 2816, G (s+24*j) := by
  have u : box window ⊆ box (24*2816) := by
    intro i v
    exact mem_Icc.mpr ⟨(mem_Icc.mp v).1,(mem_Icc.mp v).2.trans (by decide)⟩
  have e := sum_subset (f:=G) u (fun i v z => h i (not_le.mp (fun a =>
    z (mem_Icc.mpr ⟨(mem_Icc.mp v).1,a⟩))))
  rw [e,← sum_product']
  symm
  refine sum_bij (fun (a : ℕ × ℕ) _ => a.1 + 24*a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ w
    simp only [mem_product,box,mem_Icc,mem_range] at w ⊢
    omega
  · rintro ⟨a,b⟩ w ⟨c,d⟩ y g
    simp only [mem_product,box,mem_Icc,mem_range,Prod.mk.injEq] at w y g ⊢
    omega
  intro i v
  have b := mem_Icc.mp v
  refine ⟨(1+(i-1) % 24,(i-1)/24),?_,?_⟩
  · simp only [mem_product,box,mem_Icc,mem_range]
    omega
  dsimp;omega

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem packed_total {z : ℕ → ℕ} (e : ∀ s ∈ box 24, ReadyLane s (z s)) :
    ∑ k ∈ box window, volumeSum k ≤ (num:ℝ)*((∑ s ∈ box 24, z s:ℕ):ℝ) := by
  have u (i) (hi : window < i) : volumeSum i = 0 := by
    rw [volumeSum,volume,Nat.sub_eq_zero_of_le (show 65536 ≤ i from hi.le),zero_mul,
      Nat.cast_zero,mul_zero,zero_mul,zero_mul]
  rw [partition u,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun s w => lane_estimate (e _ w)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem total_weighted :
    ∑ k ∈ box window, volumeSum k =
    (den:ℝ) * 43974500 * Wave.weighted window (fun k => signal k*(sampleProduct k * Wave.correction k)) := by
  rw [Wave.weighted,mul_sum]
  refine sum_congr rfl fun k h => ?_
  rw [volumeSum,volume,Nat.cast_mul,Nat.cast_sub (show k ≤ 65536 from (mem_Icc.mp h).2),
    Nat.cast_add,Wave.correction,window]
  push_cast
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem total_test {z : ℕ → ℕ} (e : ∀ s ∈ box 24, ReadyLane s (z s))
    (p : 0 < den)
    (g : 200000*num*(∑ s ∈ box 24, z s) ≤ 100839*den*43974500*65536^2) :
    SampleTest := by
  have h := packed_total e
  rw [total_weighted,window] at h
  have w : 200000*(num:ℝ)*((∑ s ∈ box 24, z s:ℕ):ℝ) ≤ 100839*den*43974500*65536^2 := by
    exact_mod_cast g
  rw [SampleTest,sampleTotal,taper,window,Nat.cast_ofNat,div_le_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr p)
  linarith only [w,h]

end
end R124.Paper.Moment
end

-- R124Port.LaneLedger
section
namespace R124.Paper.Moment
open Finset Local
noncomputable section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def slot : ℕ → ℕ
  | 1 => 551900868191834805587497510078138486447663221055171179936007834082511445087082077147550733012428432917249357620746232220513943075747049320330893890912446258890606074073133504223691164505469490701865516292771731625459809154098346331467623167555982518149382196033261492730300527236542000342139722545429427607219004645020104182275500296082773997331162532877619643710728378309048491936667124929951611048974981911760316691732209207281484282007280803526649859585966770722067716270888212946451284624281855083565179902579391819733307175450702347269919431728275205453628100326367107678467728048272963201679717556528103417194786874488247365102975104772392614656000000000000
  | 2 => 1912293625050438601349480366057522573934561365601081992387033503795399580639238725894475847716534685493623234745467974647117636704498891075767795441482176560033973103857969824889692384773141005742455500380396363446030964088711899716038109221342309669066451998695938191985791878896209269572889176525572636028987295208419658211500200357218000558855762834824769484045293989758312295884067986627306286056986984479031508785585418034503778259470648883254042079502868791967322829851807660871935025394927768698423830555087731969606819356055835970674226154679642116742073839491355598103579021800546176386593183097420339615683852500252595590233227596230902501225472000000000
  | 3 => 752369795749030560861099461391639085899966370038634154266668557246992610285924271214847807294857077762254818005355606768902123760469375667942888582682413089633488962812464678987835146845908042814044649614598120107304312246498660434926953571351653592353255959931433179104871063943894227831713561974198311125466902234551547275370353911817121564108688517081555508924294554340294781891091724844781893086119484253698202267081894212586795802936607215123957132895670920110198438000093330545534139894261733732705744659260679800428360585452288933423002284963582361219220432153299816246018500220459190524012922240798508397731815531283468867335965787105768635727872000000000
  | 4 => 3542307002957741701588815346180879828617250505301608049108200924014232274515951214163724088336789535247902847785057203073855580725130949313513892365262728407661385065268427310325203991091609572537186472432411597089352684728376791408258833734818393610664755376031345371781388827490216945151543823681928295575513094518278160684656372008123677760106586908728077089672256125479406409949047959518815668667175017561283573670387028977750090484564442325161547059107457134259409561578732527095737452800896819074817466486012706657887314000626370587742498647529415355122073460187348581461038119790902208985476835934692068459510607042703653083103660345150755027251200000000000
  | 5 => 551848463542069328914004537862657905382716089856538818965161878178080960977211897419480204842329659848038480267444461815071236203527870365905094090757670032004964971068920202741888572964144452575501373505380824175964307060099435267341833175273539351660446168460070270066871279428849787354522455079105009478324864171885303388863596571402973250942005106838644906362576292067688696370858023002586175580052594707442692091243431697171548242909438597564530589694093027440907782013588761042215009186779225036203605603362285447212260077807235201105274650514254550259688118930390965462355816806282382820812409297944783458101513677815469383472654493335984850176000000000000
  | 6 => 2660891026508934452676682816344184086886211077037990333294372425583419653724217344841620844825666610273219260859031785994106886017433119441920442209745273819871275346104137212636073969657959944764674777502419451483495010836962763090661323307345413170968409512814127761894212424940950005867225337282760500120140893198968053137081545423732383370236728188627618609689434981005244343240649475771931084062039251272879464715980979936000915134359892387172965343249737274405550531124763702008226780957138491543326126148687878647889981251090234971051088436841334861786458292099942331741103369754764771664605115919190169353835178693313644988141109539498005563389378560000000
  | 7 => 551813876539929823086802353192359941588274228164450773506140967245604489929626107771259614782989336934121447588459892653250163761849172205610265709176933321960109718544972690096980196368878210045562416561247761121182729168461210039491610548978484330432049370614794812816961441811193370896217147538960871949915188735869211322898964298631988821236214399232224041159442909169294906230472315506155525474636993728115391719188022892327949731488109194861492027063469105546665031550860401812975754787841557284445037535958263194904967552740010088812168137706023826419768697365211937157914033649769873211245472162592558159398824412353694525997997154506866441344000000000000
  | 8 => 4085128459085561980952160398828814484857794935863661454214283708039630902018843807801473788496205083017765283973918860113619068693866956669443509975061093392938468476366889363560854374087496631953357005468170872065069652009432275558352526196242677077456435915684573915731096077823156965143670857720036119654276967076534355437578690101450964382272809252568859251228316099089218355271156560035434076800603208505139803135720091671219217615087431903068420006295159865745540069657300744537665069229332852473373755818811488836385766574171831270925908866857254710049222094277545873075878354318260863476693064640692438269779422371927168811185411471066036424346424000000000
  | 9 => 752245363849895960039520580716291613581719231003234481987955149405562166751280634859404420961297687528410747500033835053437179519437203716579555918972508039767791907993017442903670228371539845429643955547603280637564659589054013918254938044779937882608978190726916607153234046215111181278579593565397526845766402948257589751244943352316612182847974450668959088188775103701017028883545887758281954326794028998782592104482945753912045947089319771789770287347576120566214459463076148603607108920360580612025323917758894974988780593337139949711368544002367252096295358470025555798585329200191364222201741722369099728614131944732086130016893728010678669885440000000000
  | 10 => 1912047562903174290677236031581463163563750818729273966193141409747971828920352130092975026211904915392275139602580283619559406212801290591598794256611991596054158578307260826761258072516442261674035105796221148780999580190882570706824496921475997365927974124481598059449369201039361622904875982093308957900632709894300617344498665713866129584986043414056863201012851316659244360645323661898360788986843310764455671105640928941787753211694275176863953386365071891796794355537878782764011965716013451650842354868559683170803697587833553360277772974342180279203560536205555205359118583233338576255187365360789979819139143867050852390903939322300433848671232000000000
  | 11 => 551764426789774865921016422264132221054673287441124159464968592840817216916511646347505006707780042940131451549451137162676620478574008486882299167945607976851396740337427154015330094676934124177569748524243160588788076218713353073938251681420507933095360453306253154159888376055043100035222040872621118754692296864100626464655712139044438848404327066347689979159246362487498503830301853784889306693663588350432076231663885239152667610781318440135481416659608683759726852427411629845729068748239403433750661284730943451228719493235484116954478781189725450009578466176098839179586388559971599592037107152905783927388347165062448924569572557809910495360000000000000
  | 12 => 5822879494793563477707036251306179580743923019975869814758738651677561709771795573758005161134985370365437288677931728082194981606850230388196823397766163722732474329406060810321153244258748278146400634552091057899462873660396639863523049698699979969923740410067254370630633460086805041803708143045985207845737931985926835120672754236341653015482049591752152050151848748932932380225353539913587379817132583238315285618162895329688178795128033574567200468408108754678382309124806693224622396407485181862324575023574268932015972787901720062420657322402436483326789632074899538090266544061989549878468120030055517509604162259466069236124360380514456085863813120000000
  | 13 => 551676239466533453192983977493271447331964831464267377264661837651234299349750215710764539511261061296481261766639580786476797561694142474748963217442507480113180647297103539477834825978383676278870310945173528976680001343598889996223743302950837110776526071511139266758819984195475411853145282340880981824221372739628768841104342962504013636487796555184635646551440296873235566845807482656615528646139181213106851209822728512252054163043073476399511967723741834181597143612162501346088304429127424807377529871571530673713695409110506358400873644665151324296242211745018731117675939632529274603409742702084622637522838625886457739653534265623819714944000000000000
  | 14 => 1911584522407625027778663828534138578037526941270751282537522821432481198916166287069396006320191337517394485420501802235538039590558777615323062933553143995035036823336446145221007209437873519901212604667154918107423928986397647435255282265252228270818949997194907948267106118336766016522228242391629482548663894548267107264175210840740121611069428933781689029507833025429615540331541929637829879703442983900415352332154846488393627970673586058433391497108176024282413425682142237625637219609728499958730259106320734798575243406151399992599813676779185828615121497019462614427902289249283966528183673870105687249200267734793690009189498112953610783394816000000000
  | 15 => 752102890278462444191353425652613056913750241234235520245816517263850740623583632039130124845689432954050272134810327538029797472603097842908309413179419160881896563980674615626397419552498278697850791053450257175455731588978471318133516550544050564688552855308956753124339179528478024999405789274533001257322141926274546968874260172970407172122220304729636330183017875406382646117724453243271384016152972223121053997247676726266067812237812406107624407209063412612813103702194363638182350438712432179385715918801212760530304340765058760637621111923333609128337661500918712222263476900081331013070022318574513335737979873698474548271336308612619400386560000000000
  | 16 => 4084510905250777199563931172117492362047749485625092297134131632156341464332787541481013326242931770602368957365290410778316089812442321039018998502235736795063075494274447627432910065918876481172637065706378229506588420140371916883033980416433994266119937398403850773201303136954963162927536954403016697575345836295742183518185414236336550170043327647518385935121800718773796786867376113703501679878354540261009636611306537542721642515872404902786308503044914910397077863724847400692322318165448795284850411963393289080282814383143325439724086869471513978662553855584015176034534517066016385047439906424990826767580845828485087597385149973121007137541808000000000
  | 17 => 551623817714571104798227993833514848404961107147707237939754049483803589788576508089886778519748895428687156705226972707542728379342005542767397960052382640823521544784184190439681279818405529384417974727858181131194931703922845894574154454857625289972722825858595243432066702970266707510637097403134248377568591502325493802782167835044826116706363874286808286349443862194005678905536937331421215594122361583604541469022838962531296732275150693883218954073944137577826708576843038977183491020961015093209546546255992122705556474374692073335642688909843444682300122428447859130216552204356914687624339404557574233103103414476389735671433793070096492288000000000000
  | 18 => 2660021636207553279697499593596334408503129965541070457618381053134071296453570145377233532083431252618009093263220051754168958638975057317166956308209996938631378757771235080591954384392659153167837420786528119054611687704537248944227472875910865039201435542423816107214068277942207188464284103996217450560037983677216453659223201072346284410614116758526077864222408786172169488966399410877190510638510853203349732148142514912262063708530782749924322256847528819371663655830083032367498397888926103573368745116392802216847061265143781631911784695458428078014192852720089169550591888027808957000124661827669587199243479634442654537910842853276180665136250880000000
  | 19 => 551589252350814996413917246807330516535941080718361685123110015442119321494608349150972437013941849172877691042385774361540384140455221454553969312079382848461183926188839108429804838293175653041324828926520649268018137778051750626171001487561261586306473778836384712578417356545627208170600516794813070581622484980499811484485951532637488398870236692450690984842618018941473695182930354175286041136638028505872810104614473233928330616463897971001649767241841448470827241851165433572363565752619992708616478689325264017011100459594589646187637805051012457948763271967245036716490598616914592416768800264962013183889749423676961462468430999262194013568000000000000
  | 20 => 3541253475196986864365175427525569252583967608751583664484616465014978888620355539839425646710246409490997726019874254411909599007467748292759719005412146987579312950264329295096373593148603565518844471065016878721064166047629283429443055912143945693615742709390261514379289695791608900368485459195464230525347312311899452617857443523610080643011233924660181082064800217397120731883054760880462207534333636318645503851683043546538352044864275006007510916050795139832903545869179217441566137433953640100965724208796973054597817546203111629548586691334625275452756850821347013973430993437058950705841364197894649270392135799429742914221306157247998294323200000000000
  | 21 => 751978505659399929067612393627509662250272968982820904117981513002608944052900967395882959808434878636216957275897983811495878044419877707985713135662691457041927716199798382557897828488317484912231576216992998488729031288757466367916729071864370773482485454173022523684116049156124479929261440875914106416536785225427209965576208220035206790955681663463416915051118507494849108778272579059573752602093801774290001654877571739441993888827335313088418815763813259100797390875937248331310382042765804044423003935730500943745999304479517869785895500692058823408779234278329104700206775643392063933931996561388515796080791427042101161242026970544060431849472000000000
  | 22 => 1911337732110670393317082520365115729778672426383504087203188314697047362400813869105999750093875453230190843710649392256656704691457694476077529304118993724795797461102567088121656945606335735090069403848419896934659835562456209591613379322854961232503615462657802549481485057297693697732290348965120563962693741304858258117263667112087734612325033142690380505505678537493225187507368183203506538684643835077363560005954014830278945785809930767558760173021824585973051684420563440994953613700977481456033918907686609379464441498797371644984852249108317968008756194313990895086391808858301711381401296774602606489355445484421187751936137185140237319089152000000000
  | 23 => 551539839766913326524823522062319693584637084161607777185713536042677200191308751681893467226430872354357758073382219404507989603160999196729098174967558093491701924353621075999355449676812145508358155042282793831402691000626537273237464651363495847097353068516751667714102471115956147149267928579010761351985873197963313691015177655094434545325967883450333835717052831489743915640348855608522251283377220630517265523647957531563275660179397373443615077625915800670237224374989154830991407278687039751155177505331026581320703113964294736352773591595665968384814590945069589690569597621174700359811185985758865788634194916948606014333578493277634323712000000000000
  | 24 => 6808534287911506396715038929642385330871400553420859316969432920730593530224586159046519512869948951499638343024869093769108553191618563667281338948438137272296294965931737975491755697183188321970592285143011990270761205906965855664879692998679496566950921442992700182424261505279674606934882427784394597325935965157333093354950124327209004183658321729007385135762425299914360208305076056630121409636706049189170650244310363529782913042148932610494544877683168198650886396650946196637586737542985408776983054478952715877180171542467764972622645977210591488115527201038131946718122666893443694421500831029684514349774869385869341740614820227559097385315252780000000
  | _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def ledger : ℕ := 48275243070283764264987662107061857859402478444770500785906984277909592675987043397300440625569900602521699903978226865019596346894381623871013311221729103612614402049625665145950260977613401405206544044306343810487264428003982082833789022579702008713841956284115756429763994140082175070744333433929433175193955534349547755606790467900644869628000081373354654404184702838579179109689973230599384149955537491651803537289654299449342989058443377602218886869569515912120875321772261861754394981972452558220903228052942868409060855779897821616460578734956220696406502572120107198722308893595112062318120876478253326416497487889620094509085862819990747119445343340000000
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem subtotal : (∑ s ∈ box 24, slot s) = ledger := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem den_positive : 0 < den := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ledger_valid : 200000*num*ledger ≤ 100839*den*43974500*65536^2 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ledger_sharp :
    10083059769198*den*43974500*65536^2 < 20000000000000*num*ledger ∧
    20000000000000*num*ledger < 10083059769200*den*43974500*65536^2 := by decide +kernel

end
end R124.Paper.Moment
end

-- R124Port.LaneGroup0
section
namespace R124.Paper.Moment
open Finset Local
noncomputable section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged1 : lanePrice 1 paid1 items = score1 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal1x0,
    subtotal1x1,
    subtotal1x2,
    subtotal1x3,
    subtotal1x4,
    subtotal1x5,
    subtotal1x6,
    subtotal1x7,
    subtotal1x8,
    subtotal1x9,
    subtotal1x10,
    subtotal1x11,
    subtotal1x12,
    subtotal1x13,
    subtotal1x14,
    subtotal1x15,
    subtotal1x16,
    subtotal1x17,
    subtotal1x18,
    subtotal1x19,
    subtotal1x20,
    subtotal1x21,
    subtotal1x22,
    subtotal1x23,
    subtotal1x24,
    subtotal1x25,
    subtotal1x26,
    subtotal1x27,
    subtotal1x28,
    subtotal1x29,
    subtotal1x30,
    subtotal1x31,
    subtotal1x32,
    subtotal1x33,
    subtotal1x34,
    subtotal1x35,
    subtotal1x36,
    subtotal1x37,
    subtotal1x38,
    subtotal1x39,
    subtotal1x40,
    subtotal1x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged2 : lanePrice 2 paid2 items = score2 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal2x0,
    subtotal2x1,
    subtotal2x2,
    subtotal2x3,
    subtotal2x4,
    subtotal2x5,
    subtotal2x6,
    subtotal2x7,
    subtotal2x8,
    subtotal2x9,
    subtotal2x10,
    subtotal2x11,
    subtotal2x12,
    subtotal2x13,
    subtotal2x14,
    subtotal2x15,
    subtotal2x16,
    subtotal2x17,
    subtotal2x18,
    subtotal2x19,
    subtotal2x20,
    subtotal2x21,
    subtotal2x22,
    subtotal2x23,
    subtotal2x24,
    subtotal2x25,
    subtotal2x26,
    subtotal2x27,
    subtotal2x28,
    subtotal2x29,
    subtotal2x30,
    subtotal2x31,
    subtotal2x32,
    subtotal2x33,
    subtotal2x34,
    subtotal2x35,
    subtotal2x36,
    subtotal2x37,
    subtotal2x38,
    subtotal2x39,
    subtotal2x40,
    subtotal2x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged3 : lanePrice 3 paid3 items = score3 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal3x0,
    subtotal3x1,
    subtotal3x2,
    subtotal3x3,
    subtotal3x4,
    subtotal3x5,
    subtotal3x6,
    subtotal3x7,
    subtotal3x8,
    subtotal3x9,
    subtotal3x10,
    subtotal3x11,
    subtotal3x12,
    subtotal3x13,
    subtotal3x14,
    subtotal3x15,
    subtotal3x16,
    subtotal3x17,
    subtotal3x18,
    subtotal3x19,
    subtotal3x20,
    subtotal3x21,
    subtotal3x22,
    subtotal3x23,
    subtotal3x24,
    subtotal3x25,
    subtotal3x26,
    subtotal3x27,
    subtotal3x28,
    subtotal3x29,
    subtotal3x30,
    subtotal3x31,
    subtotal3x32,
    subtotal3x33,
    subtotal3x34,
    subtotal3x35,
    subtotal3x36,
    subtotal3x37,
    subtotal3x38,
    subtotal3x39,
    subtotal3x40,
    subtotal3x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged4 : lanePrice 4 paid4 items = score4 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal4x0,
    subtotal4x1,
    subtotal4x2,
    subtotal4x3,
    subtotal4x4,
    subtotal4x5,
    subtotal4x6,
    subtotal4x7,
    subtotal4x8,
    subtotal4x9,
    subtotal4x10,
    subtotal4x11,
    subtotal4x12,
    subtotal4x13,
    subtotal4x14,
    subtotal4x15,
    subtotal4x16,
    subtotal4x17,
    subtotal4x18,
    subtotal4x19,
    subtotal4x20,
    subtotal4x21,
    subtotal4x22,
    subtotal4x23,
    subtotal4x24,
    subtotal4x25,
    subtotal4x26,
    subtotal4x27,
    subtotal4x28,
    subtotal4x29,
    subtotal4x30,
    subtotal4x31,
    subtotal4x32,
    subtotal4x33,
    subtotal4x34,
    subtotal4x35,
    subtotal4x36,
    subtotal4x37,
    subtotal4x38,
    subtotal4x39,
    subtotal4x40,
    subtotal4x41]
  decide +kernel

end
end R124.Paper.Moment
end

-- R124Port.LaneGroup1
section
namespace R124.Paper.Moment
open Finset Local
noncomputable section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged5 : lanePrice 5 paid5 items = score5 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal5x0,
    subtotal5x1,
    subtotal5x2,
    subtotal5x3,
    subtotal5x4,
    subtotal5x5,
    subtotal5x6,
    subtotal5x7,
    subtotal5x8,
    subtotal5x9,
    subtotal5x10,
    subtotal5x11,
    subtotal5x12,
    subtotal5x13,
    subtotal5x14,
    subtotal5x15,
    subtotal5x16,
    subtotal5x17,
    subtotal5x18,
    subtotal5x19,
    subtotal5x20,
    subtotal5x21,
    subtotal5x22,
    subtotal5x23,
    subtotal5x24,
    subtotal5x25,
    subtotal5x26,
    subtotal5x27,
    subtotal5x28,
    subtotal5x29,
    subtotal5x30,
    subtotal5x31,
    subtotal5x32,
    subtotal5x33,
    subtotal5x34,
    subtotal5x35,
    subtotal5x36,
    subtotal5x37,
    subtotal5x38,
    subtotal5x39,
    subtotal5x40,
    subtotal5x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged6 : lanePrice 6 paid6 items = score6 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal6x0,
    subtotal6x1,
    subtotal6x2,
    subtotal6x3,
    subtotal6x4,
    subtotal6x5,
    subtotal6x6,
    subtotal6x7,
    subtotal6x8,
    subtotal6x9,
    subtotal6x10,
    subtotal6x11,
    subtotal6x12,
    subtotal6x13,
    subtotal6x14,
    subtotal6x15,
    subtotal6x16,
    subtotal6x17,
    subtotal6x18,
    subtotal6x19,
    subtotal6x20,
    subtotal6x21,
    subtotal6x22,
    subtotal6x23,
    subtotal6x24,
    subtotal6x25,
    subtotal6x26,
    subtotal6x27,
    subtotal6x28,
    subtotal6x29,
    subtotal6x30,
    subtotal6x31,
    subtotal6x32,
    subtotal6x33,
    subtotal6x34,
    subtotal6x35,
    subtotal6x36,
    subtotal6x37,
    subtotal6x38,
    subtotal6x39,
    subtotal6x40,
    subtotal6x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged7 : lanePrice 7 paid7 items = score7 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal7x0,
    subtotal7x1,
    subtotal7x2,
    subtotal7x3,
    subtotal7x4,
    subtotal7x5,
    subtotal7x6,
    subtotal7x7,
    subtotal7x8,
    subtotal7x9,
    subtotal7x10,
    subtotal7x11,
    subtotal7x12,
    subtotal7x13,
    subtotal7x14,
    subtotal7x15,
    subtotal7x16,
    subtotal7x17,
    subtotal7x18,
    subtotal7x19,
    subtotal7x20,
    subtotal7x21,
    subtotal7x22,
    subtotal7x23,
    subtotal7x24,
    subtotal7x25,
    subtotal7x26,
    subtotal7x27,
    subtotal7x28,
    subtotal7x29,
    subtotal7x30,
    subtotal7x31,
    subtotal7x32,
    subtotal7x33,
    subtotal7x34,
    subtotal7x35,
    subtotal7x36,
    subtotal7x37,
    subtotal7x38,
    subtotal7x39,
    subtotal7x40,
    subtotal7x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged8 : lanePrice 8 paid8 items = score8 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal8x0,
    subtotal8x1,
    subtotal8x2,
    subtotal8x3,
    subtotal8x4,
    subtotal8x5,
    subtotal8x6,
    subtotal8x7,
    subtotal8x8,
    subtotal8x9,
    subtotal8x10,
    subtotal8x11,
    subtotal8x12,
    subtotal8x13,
    subtotal8x14,
    subtotal8x15,
    subtotal8x16,
    subtotal8x17,
    subtotal8x18,
    subtotal8x19,
    subtotal8x20,
    subtotal8x21,
    subtotal8x22,
    subtotal8x23,
    subtotal8x24,
    subtotal8x25,
    subtotal8x26,
    subtotal8x27,
    subtotal8x28,
    subtotal8x29,
    subtotal8x30,
    subtotal8x31,
    subtotal8x32,
    subtotal8x33,
    subtotal8x34,
    subtotal8x35,
    subtotal8x36,
    subtotal8x37,
    subtotal8x38,
    subtotal8x39,
    subtotal8x40,
    subtotal8x41]
  decide +kernel

end
end R124.Paper.Moment
end

-- R124Port.LaneGroup2
section
namespace R124.Paper.Moment
open Finset Local
noncomputable section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged9 : lanePrice 9 paid9 items = score9 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal9x0,
    subtotal9x1,
    subtotal9x2,
    subtotal9x3,
    subtotal9x4,
    subtotal9x5,
    subtotal9x6,
    subtotal9x7,
    subtotal9x8,
    subtotal9x9,
    subtotal9x10,
    subtotal9x11,
    subtotal9x12,
    subtotal9x13,
    subtotal9x14,
    subtotal9x15,
    subtotal9x16,
    subtotal9x17,
    subtotal9x18,
    subtotal9x19,
    subtotal9x20,
    subtotal9x21,
    subtotal9x22,
    subtotal9x23,
    subtotal9x24,
    subtotal9x25,
    subtotal9x26,
    subtotal9x27,
    subtotal9x28,
    subtotal9x29,
    subtotal9x30,
    subtotal9x31,
    subtotal9x32,
    subtotal9x33,
    subtotal9x34,
    subtotal9x35,
    subtotal9x36,
    subtotal9x37,
    subtotal9x38,
    subtotal9x39,
    subtotal9x40,
    subtotal9x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged10 : lanePrice 10 paid10 items = score10 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal10x0,
    subtotal10x1,
    subtotal10x2,
    subtotal10x3,
    subtotal10x4,
    subtotal10x5,
    subtotal10x6,
    subtotal10x7,
    subtotal10x8,
    subtotal10x9,
    subtotal10x10,
    subtotal10x11,
    subtotal10x12,
    subtotal10x13,
    subtotal10x14,
    subtotal10x15,
    subtotal10x16,
    subtotal10x17,
    subtotal10x18,
    subtotal10x19,
    subtotal10x20,
    subtotal10x21,
    subtotal10x22,
    subtotal10x23,
    subtotal10x24,
    subtotal10x25,
    subtotal10x26,
    subtotal10x27,
    subtotal10x28,
    subtotal10x29,
    subtotal10x30,
    subtotal10x31,
    subtotal10x32,
    subtotal10x33,
    subtotal10x34,
    subtotal10x35,
    subtotal10x36,
    subtotal10x37,
    subtotal10x38,
    subtotal10x39,
    subtotal10x40,
    subtotal10x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged11 : lanePrice 11 paid11 items = score11 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal11x0,
    subtotal11x1,
    subtotal11x2,
    subtotal11x3,
    subtotal11x4,
    subtotal11x5,
    subtotal11x6,
    subtotal11x7,
    subtotal11x8,
    subtotal11x9,
    subtotal11x10,
    subtotal11x11,
    subtotal11x12,
    subtotal11x13,
    subtotal11x14,
    subtotal11x15,
    subtotal11x16,
    subtotal11x17,
    subtotal11x18,
    subtotal11x19,
    subtotal11x20,
    subtotal11x21,
    subtotal11x22,
    subtotal11x23,
    subtotal11x24,
    subtotal11x25,
    subtotal11x26,
    subtotal11x27,
    subtotal11x28,
    subtotal11x29,
    subtotal11x30,
    subtotal11x31,
    subtotal11x32,
    subtotal11x33,
    subtotal11x34,
    subtotal11x35,
    subtotal11x36,
    subtotal11x37,
    subtotal11x38,
    subtotal11x39,
    subtotal11x40,
    subtotal11x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged12 : lanePrice 12 paid12 items = score12 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal12x0,
    subtotal12x1,
    subtotal12x2,
    subtotal12x3,
    subtotal12x4,
    subtotal12x5,
    subtotal12x6,
    subtotal12x7,
    subtotal12x8,
    subtotal12x9,
    subtotal12x10,
    subtotal12x11,
    subtotal12x12,
    subtotal12x13,
    subtotal12x14,
    subtotal12x15,
    subtotal12x16,
    subtotal12x17,
    subtotal12x18,
    subtotal12x19,
    subtotal12x20,
    subtotal12x21,
    subtotal12x22,
    subtotal12x23,
    subtotal12x24,
    subtotal12x25,
    subtotal12x26,
    subtotal12x27,
    subtotal12x28,
    subtotal12x29,
    subtotal12x30,
    subtotal12x31,
    subtotal12x32,
    subtotal12x33,
    subtotal12x34,
    subtotal12x35,
    subtotal12x36,
    subtotal12x37,
    subtotal12x38,
    subtotal12x39,
    subtotal12x40,
    subtotal12x41]
  decide +kernel

end
end R124.Paper.Moment
end

-- R124Port.LaneGroup3
section
namespace R124.Paper.Moment
open Finset Local
noncomputable section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged13 : lanePrice 13 paid13 items = score13 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal13x0,
    subtotal13x1,
    subtotal13x2,
    subtotal13x3,
    subtotal13x4,
    subtotal13x5,
    subtotal13x6,
    subtotal13x7,
    subtotal13x8,
    subtotal13x9,
    subtotal13x10,
    subtotal13x11,
    subtotal13x12,
    subtotal13x13,
    subtotal13x14,
    subtotal13x15,
    subtotal13x16,
    subtotal13x17,
    subtotal13x18,
    subtotal13x19,
    subtotal13x20,
    subtotal13x21,
    subtotal13x22,
    subtotal13x23,
    subtotal13x24,
    subtotal13x25,
    subtotal13x26,
    subtotal13x27,
    subtotal13x28,
    subtotal13x29,
    subtotal13x30,
    subtotal13x31,
    subtotal13x32,
    subtotal13x33,
    subtotal13x34,
    subtotal13x35,
    subtotal13x36,
    subtotal13x37,
    subtotal13x38,
    subtotal13x39,
    subtotal13x40,
    subtotal13x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged14 : lanePrice 14 paid14 items = score14 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal14x0,
    subtotal14x1,
    subtotal14x2,
    subtotal14x3,
    subtotal14x4,
    subtotal14x5,
    subtotal14x6,
    subtotal14x7,
    subtotal14x8,
    subtotal14x9,
    subtotal14x10,
    subtotal14x11,
    subtotal14x12,
    subtotal14x13,
    subtotal14x14,
    subtotal14x15,
    subtotal14x16,
    subtotal14x17,
    subtotal14x18,
    subtotal14x19,
    subtotal14x20,
    subtotal14x21,
    subtotal14x22,
    subtotal14x23,
    subtotal14x24,
    subtotal14x25,
    subtotal14x26,
    subtotal14x27,
    subtotal14x28,
    subtotal14x29,
    subtotal14x30,
    subtotal14x31,
    subtotal14x32,
    subtotal14x33,
    subtotal14x34,
    subtotal14x35,
    subtotal14x36,
    subtotal14x37,
    subtotal14x38,
    subtotal14x39,
    subtotal14x40,
    subtotal14x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged15 : lanePrice 15 paid15 items = score15 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal15x0,
    subtotal15x1,
    subtotal15x2,
    subtotal15x3,
    subtotal15x4,
    subtotal15x5,
    subtotal15x6,
    subtotal15x7,
    subtotal15x8,
    subtotal15x9,
    subtotal15x10,
    subtotal15x11,
    subtotal15x12,
    subtotal15x13,
    subtotal15x14,
    subtotal15x15,
    subtotal15x16,
    subtotal15x17,
    subtotal15x18,
    subtotal15x19,
    subtotal15x20,
    subtotal15x21,
    subtotal15x22,
    subtotal15x23,
    subtotal15x24,
    subtotal15x25,
    subtotal15x26,
    subtotal15x27,
    subtotal15x28,
    subtotal15x29,
    subtotal15x30,
    subtotal15x31,
    subtotal15x32,
    subtotal15x33,
    subtotal15x34,
    subtotal15x35,
    subtotal15x36,
    subtotal15x37,
    subtotal15x38,
    subtotal15x39,
    subtotal15x40,
    subtotal15x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged16 : lanePrice 16 paid16 items = score16 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal16x0,
    subtotal16x1,
    subtotal16x2,
    subtotal16x3,
    subtotal16x4,
    subtotal16x5,
    subtotal16x6,
    subtotal16x7,
    subtotal16x8,
    subtotal16x9,
    subtotal16x10,
    subtotal16x11,
    subtotal16x12,
    subtotal16x13,
    subtotal16x14,
    subtotal16x15,
    subtotal16x16,
    subtotal16x17,
    subtotal16x18,
    subtotal16x19,
    subtotal16x20,
    subtotal16x21,
    subtotal16x22,
    subtotal16x23,
    subtotal16x24,
    subtotal16x25,
    subtotal16x26,
    subtotal16x27,
    subtotal16x28,
    subtotal16x29,
    subtotal16x30,
    subtotal16x31,
    subtotal16x32,
    subtotal16x33,
    subtotal16x34,
    subtotal16x35,
    subtotal16x36,
    subtotal16x37,
    subtotal16x38,
    subtotal16x39,
    subtotal16x40,
    subtotal16x41]
  decide +kernel

end
end R124.Paper.Moment
end

-- R124Port.LaneGroup4
section
namespace R124.Paper.Moment
open Finset Local
noncomputable section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged17 : lanePrice 17 paid17 items = score17 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal17x0,
    subtotal17x1,
    subtotal17x2,
    subtotal17x3,
    subtotal17x4,
    subtotal17x5,
    subtotal17x6,
    subtotal17x7,
    subtotal17x8,
    subtotal17x9,
    subtotal17x10,
    subtotal17x11,
    subtotal17x12,
    subtotal17x13,
    subtotal17x14,
    subtotal17x15,
    subtotal17x16,
    subtotal17x17,
    subtotal17x18,
    subtotal17x19,
    subtotal17x20,
    subtotal17x21,
    subtotal17x22,
    subtotal17x23,
    subtotal17x24,
    subtotal17x25,
    subtotal17x26,
    subtotal17x27,
    subtotal17x28,
    subtotal17x29,
    subtotal17x30,
    subtotal17x31,
    subtotal17x32,
    subtotal17x33,
    subtotal17x34,
    subtotal17x35,
    subtotal17x36,
    subtotal17x37,
    subtotal17x38,
    subtotal17x39,
    subtotal17x40,
    subtotal17x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged18 : lanePrice 18 paid18 items = score18 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal18x0,
    subtotal18x1,
    subtotal18x2,
    subtotal18x3,
    subtotal18x4,
    subtotal18x5,
    subtotal18x6,
    subtotal18x7,
    subtotal18x8,
    subtotal18x9,
    subtotal18x10,
    subtotal18x11,
    subtotal18x12,
    subtotal18x13,
    subtotal18x14,
    subtotal18x15,
    subtotal18x16,
    subtotal18x17,
    subtotal18x18,
    subtotal18x19,
    subtotal18x20,
    subtotal18x21,
    subtotal18x22,
    subtotal18x23,
    subtotal18x24,
    subtotal18x25,
    subtotal18x26,
    subtotal18x27,
    subtotal18x28,
    subtotal18x29,
    subtotal18x30,
    subtotal18x31,
    subtotal18x32,
    subtotal18x33,
    subtotal18x34,
    subtotal18x35,
    subtotal18x36,
    subtotal18x37,
    subtotal18x38,
    subtotal18x39,
    subtotal18x40,
    subtotal18x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged19 : lanePrice 19 paid19 items = score19 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal19x0,
    subtotal19x1,
    subtotal19x2,
    subtotal19x3,
    subtotal19x4,
    subtotal19x5,
    subtotal19x6,
    subtotal19x7,
    subtotal19x8,
    subtotal19x9,
    subtotal19x10,
    subtotal19x11,
    subtotal19x12,
    subtotal19x13,
    subtotal19x14,
    subtotal19x15,
    subtotal19x16,
    subtotal19x17,
    subtotal19x18,
    subtotal19x19,
    subtotal19x20,
    subtotal19x21,
    subtotal19x22,
    subtotal19x23,
    subtotal19x24,
    subtotal19x25,
    subtotal19x26,
    subtotal19x27,
    subtotal19x28,
    subtotal19x29,
    subtotal19x30,
    subtotal19x31,
    subtotal19x32,
    subtotal19x33,
    subtotal19x34,
    subtotal19x35,
    subtotal19x36,
    subtotal19x37,
    subtotal19x38,
    subtotal19x39,
    subtotal19x40,
    subtotal19x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged20 : lanePrice 20 paid20 items = score20 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal20x0,
    subtotal20x1,
    subtotal20x2,
    subtotal20x3,
    subtotal20x4,
    subtotal20x5,
    subtotal20x6,
    subtotal20x7,
    subtotal20x8,
    subtotal20x9,
    subtotal20x10,
    subtotal20x11,
    subtotal20x12,
    subtotal20x13,
    subtotal20x14,
    subtotal20x15,
    subtotal20x16,
    subtotal20x17,
    subtotal20x18,
    subtotal20x19,
    subtotal20x20,
    subtotal20x21,
    subtotal20x22,
    subtotal20x23,
    subtotal20x24,
    subtotal20x25,
    subtotal20x26,
    subtotal20x27,
    subtotal20x28,
    subtotal20x29,
    subtotal20x30,
    subtotal20x31,
    subtotal20x32,
    subtotal20x33,
    subtotal20x34,
    subtotal20x35,
    subtotal20x36,
    subtotal20x37,
    subtotal20x38,
    subtotal20x39,
    subtotal20x40,
    subtotal20x41]
  decide +kernel

end
end R124.Paper.Moment
end

-- R124Port.LaneGroup5
section
namespace R124.Paper.Moment
open Finset Local
noncomputable section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged21 : lanePrice 21 paid21 items = score21 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal21x0,
    subtotal21x1,
    subtotal21x2,
    subtotal21x3,
    subtotal21x4,
    subtotal21x5,
    subtotal21x6,
    subtotal21x7,
    subtotal21x8,
    subtotal21x9,
    subtotal21x10,
    subtotal21x11,
    subtotal21x12,
    subtotal21x13,
    subtotal21x14,
    subtotal21x15,
    subtotal21x16,
    subtotal21x17,
    subtotal21x18,
    subtotal21x19,
    subtotal21x20,
    subtotal21x21,
    subtotal21x22,
    subtotal21x23,
    subtotal21x24,
    subtotal21x25,
    subtotal21x26,
    subtotal21x27,
    subtotal21x28,
    subtotal21x29,
    subtotal21x30,
    subtotal21x31,
    subtotal21x32,
    subtotal21x33,
    subtotal21x34,
    subtotal21x35,
    subtotal21x36,
    subtotal21x37,
    subtotal21x38,
    subtotal21x39,
    subtotal21x40,
    subtotal21x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged22 : lanePrice 22 paid22 items = score22 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal22x0,
    subtotal22x1,
    subtotal22x2,
    subtotal22x3,
    subtotal22x4,
    subtotal22x5,
    subtotal22x6,
    subtotal22x7,
    subtotal22x8,
    subtotal22x9,
    subtotal22x10,
    subtotal22x11,
    subtotal22x12,
    subtotal22x13,
    subtotal22x14,
    subtotal22x15,
    subtotal22x16,
    subtotal22x17,
    subtotal22x18,
    subtotal22x19,
    subtotal22x20,
    subtotal22x21,
    subtotal22x22,
    subtotal22x23,
    subtotal22x24,
    subtotal22x25,
    subtotal22x26,
    subtotal22x27,
    subtotal22x28,
    subtotal22x29,
    subtotal22x30,
    subtotal22x31,
    subtotal22x32,
    subtotal22x33,
    subtotal22x34,
    subtotal22x35,
    subtotal22x36,
    subtotal22x37,
    subtotal22x38,
    subtotal22x39,
    subtotal22x40,
    subtotal22x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged23 : lanePrice 23 paid23 items = score23 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal23x0,
    subtotal23x1,
    subtotal23x2,
    subtotal23x3,
    subtotal23x4,
    subtotal23x5,
    subtotal23x6,
    subtotal23x7,
    subtotal23x8,
    subtotal23x9,
    subtotal23x10,
    subtotal23x11,
    subtotal23x12,
    subtotal23x13,
    subtotal23x14,
    subtotal23x15,
    subtotal23x16,
    subtotal23x17,
    subtotal23x18,
    subtotal23x19,
    subtotal23x20,
    subtotal23x21,
    subtotal23x22,
    subtotal23x23,
    subtotal23x24,
    subtotal23x25,
    subtotal23x26,
    subtotal23x27,
    subtotal23x28,
    subtotal23x29,
    subtotal23x30,
    subtotal23x31,
    subtotal23x32,
    subtotal23x33,
    subtotal23x34,
    subtotal23x35,
    subtotal23x36,
    subtotal23x37,
    subtotal23x38,
    subtotal23x39,
    subtotal23x40,
    subtotal23x41]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem charged24 : lanePrice 24 paid24 items = score24 := by
  rw [items,lane_flat,schedule]
  simp only [List.map_cons,List.map_nil,subtotal24x0,
    subtotal24x1,
    subtotal24x2,
    subtotal24x3,
    subtotal24x4,
    subtotal24x5,
    subtotal24x6,
    subtotal24x7,
    subtotal24x8,
    subtotal24x9,
    subtotal24x10,
    subtotal24x11,
    subtotal24x12,
    subtotal24x13,
    subtotal24x14,
    subtotal24x15,
    subtotal24x16,
    subtotal24x17,
    subtotal24x18,
    subtotal24x19,
    subtotal24x20,
    subtotal24x21,
    subtotal24x22,
    subtotal24x23,
    subtotal24x24,
    subtotal24x25,
    subtotal24x26,
    subtotal24x27,
    subtotal24x28,
    subtotal24x29,
    subtotal24x30,
    subtotal24x31,
    subtotal24x32,
    subtotal24x33,
    subtotal24x34,
    subtotal24x35,
    subtotal24x36,
    subtotal24x37,
    subtotal24x38,
    subtotal24x39,
    subtotal24x40,
    subtotal24x41]
  decide +kernel

end
end R124.Paper.Moment
end

-- R124Port.LaneResult
section
namespace R124.Paper.Moment
open Finset Local
noncomputable section

open Capsule

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready1 : ReadyLane 1 (slot 1) := by
  refine ⟨lane1,Wave.cert1,?_⟩
  rw [pay1,charged1]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready2 : ReadyLane 2 (slot 2) := by
  refine ⟨lane2,Wave.cert2,?_⟩
  rw [pay2,charged2]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready3 : ReadyLane 3 (slot 3) := by
  refine ⟨lane3,Wave.cert3,?_⟩
  rw [pay3,charged3]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready4 : ReadyLane 4 (slot 4) := by
  refine ⟨lane4,Wave.cert4,?_⟩
  rw [pay4,charged4]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready5 : ReadyLane 5 (slot 5) := by
  refine ⟨lane5,Wave.cert5,?_⟩
  rw [pay5,charged5]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready6 : ReadyLane 6 (slot 6) := by
  refine ⟨lane6,Wave.cert6,?_⟩
  rw [pay6,charged6]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready7 : ReadyLane 7 (slot 7) := by
  refine ⟨lane7,Wave.cert7,?_⟩
  rw [pay7,charged7]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready8 : ReadyLane 8 (slot 8) := by
  refine ⟨lane8,Wave.cert8,?_⟩
  rw [pay8,charged8]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready9 : ReadyLane 9 (slot 9) := by
  refine ⟨lane9,Wave.cert9,?_⟩
  rw [pay9,charged9]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready10 : ReadyLane 10 (slot 10) := by
  refine ⟨lane10,Wave.cert10,?_⟩
  rw [pay10,charged10]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready11 : ReadyLane 11 (slot 11) := by
  refine ⟨lane11,Wave.cert11,?_⟩
  rw [pay11,charged11]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready12 : ReadyLane 12 (slot 12) := by
  refine ⟨lane12,Wave.cert12,?_⟩
  rw [pay12,charged12]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready13 : ReadyLane 13 (slot 13) := by
  refine ⟨lane13,Wave.cert13,?_⟩
  rw [pay13,charged13]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready14 : ReadyLane 14 (slot 14) := by
  refine ⟨lane14,Wave.cert14,?_⟩
  rw [pay14,charged14]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready15 : ReadyLane 15 (slot 15) := by
  refine ⟨lane15,Wave.cert15,?_⟩
  rw [pay15,charged15]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready16 : ReadyLane 16 (slot 16) := by
  refine ⟨lane16,Wave.cert16,?_⟩
  rw [pay16,charged16]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready17 : ReadyLane 17 (slot 17) := by
  refine ⟨lane17,Wave.cert17,?_⟩
  rw [pay17,charged17]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready18 : ReadyLane 18 (slot 18) := by
  refine ⟨lane18,Wave.cert18,?_⟩
  rw [pay18,charged18]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready19 : ReadyLane 19 (slot 19) := by
  refine ⟨lane19,Wave.cert19,?_⟩
  rw [pay19,charged19]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready20 : ReadyLane 20 (slot 20) := by
  refine ⟨lane20,Wave.cert20,?_⟩
  rw [pay20,charged20]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready21 : ReadyLane 21 (slot 21) := by
  refine ⟨lane21,Wave.cert21,?_⟩
  rw [pay21,charged21]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready22 : ReadyLane 22 (slot 22) := by
  refine ⟨lane22,Wave.cert22,?_⟩
  rw [pay22,charged22]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready23 : ReadyLane 23 (slot 23) := by
  refine ⟨lane23,Wave.cert23,?_⟩
  rw [pay23,charged23]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready24 : ReadyLane 24 (slot 24) := by
  refine ⟨lane24,Wave.cert24,?_⟩
  rw [pay24,charged24]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ready_all : ∀ s ∈ box 24, ReadyLane s (slot s) := by
  intro s u
  have t := mem_Icc.mp u
  by_cases h : s = 1
  · subst s;exact ready1
  by_cases h : s = 2
  · subst s;exact ready2
  by_cases h : s = 3
  · subst s;exact ready3
  by_cases h : s = 4
  · subst s;exact ready4
  by_cases h : s = 5
  · subst s;exact ready5
  by_cases h : s = 6
  · subst s;exact ready6
  by_cases h : s = 7
  · subst s;exact ready7
  by_cases h : s = 8
  · subst s;exact ready8
  by_cases h : s = 9
  · subst s;exact ready9
  by_cases h : s = 10
  · subst s;exact ready10
  by_cases h : s = 11
  · subst s;exact ready11
  by_cases h : s = 12
  · subst s;exact ready12
  by_cases h : s = 13
  · subst s;exact ready13
  by_cases h : s = 14
  · subst s;exact ready14
  by_cases h : s = 15
  · subst s;exact ready15
  by_cases h : s = 16
  · subst s;exact ready16
  by_cases h : s = 17
  · subst s;exact ready17
  by_cases h : s = 18
  · subst s;exact ready18
  by_cases h : s = 19
  · subst s;exact ready19
  by_cases h : s = 20
  · subst s;exact ready20
  by_cases h : s = 21
  · subst s;exact ready21
  by_cases h : s = 22
  · subst s;exact ready22
  by_cases h : s = 23
  · subst s;exact ready23
  by_cases h : s = 24
  · subst s;exact ready24
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem sample_proved : Wave.SampleTest := by
  refine total_test ready_all den_positive ?_
  rw [subtotal]
  exact ledger_valid

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ceiling_proved : Tower.Ceiling := Wave.sample_works sample_proved

end
end R124.Paper.Moment
end

-- R124Port.LaneKnown
section
namespace R124.Paper
open Model Center

theorem one_left (test : ∀ u ∈ models, Subtable.small u.pos = true → Rough.RangeTest u) :
    Existence :=
  Wave.finish Center.primitive_zeros Moment.sample_proved test

end R124.Paper
end

-- R124Port.ThreePowers
section
namespace R124.Paper

theorem three_powers :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, N % 2 = 0 →
      ∃ p q i j k : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
        1 ≤ i ∧ i < j ∧ j < k ∧
        k ≤ ⌊Real.logb 2 ((N : ℝ) / (16 * Real.logb 2 N))⌋₊ ∧
        N = p + q + 2^i + 2^j + 2^k :=
  one_left Rough.Cube.full_table

theorem three_powers_ordered :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, Even N →
      ∃ p q i j k : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ Odd p ∧ Odd q ∧
        1 ≤ i ∧ i < j ∧ j < k ∧
        k ≤ ⌊Real.logb 2 ((N : ℝ) / (16 * Real.logb 2 N))⌋₊ ∧
        64 * ((2^i + 2^j + 2^k : ℕ) : ℝ) * Real.logb 2 N ≤ 7 * (N : ℝ) ∧
        N = p + q + 2^i + 2^j + 2^k :=
  sharpen three_powers

end R124.Paper
end
