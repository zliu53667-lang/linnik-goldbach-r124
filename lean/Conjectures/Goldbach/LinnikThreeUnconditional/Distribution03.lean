import Conjectures.Goldbach.LinnikThreeUnconditional.Distribution02
import Conjectures.Goldbach.LinnikThreeUnconditional.Distribution01
import Conjectures.Goldbach.LinnikThreeUnconditional.Sum01

-- R124Port.TowerSum
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
def tag (P : Prop) (v : ℝ) := if P then v else 0

set_option maxHeartbeats 1200000 in
def bill (S : Finset ℕ) := ∏ p ∈ S, (p:ℝ)/(p-1:ℝ)
set_option maxHeartbeats 1200000 in
def flatPart (p : ℕ) := ((p:ℝ)-2)*p/((p:ℝ)-1)^2
set_option maxHeartbeats 1200000 in
def hitPart (p : ℕ) := (p:ℝ)/((p:ℝ)-1)^2
set_option maxHeartbeats 1200000 in
def drift (L M : ℕ) (f : ℕ → ℝ) := (∑ i ∈ box L, f i)-L*avg M f

set_option maxHeartbeats 1200000 in
theorem drift_sum {ι : Type} (L M : ℕ) (T : Finset ι) (g : ι → ℕ → ℝ) :
    drift L M (fun i => ∑ t ∈ T, g t i) = ∑ t ∈ T, drift L M (g t) := by
  simp only [drift,avg,sum_sub_distrib,←mul_sum,←sum_div]
  rw [sum_comm (s:=box L),sum_comm (s:=box M)]

set_option maxHeartbeats 1200000 in
theorem drift_scale (L M : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    drift L M (fun i => x*f i) = x*drift L M f := by
  simp only [drift,avg,←mul_sum]
  ring

set_option maxHeartbeats 1200000 in
theorem drift_two (L M : ℕ) (x y : ℝ) (f g : ℕ → ℝ) :
    drift L M (fun i => x*f i+y*g i) = x*drift L M f + y*drift L M g := by
  simp only [drift,avg,sum_add_distrib,←mul_sum]
  ring

set_option maxHeartbeats 1200000 in
theorem parts (h : 2 < p) :
    0 ≤ flatPart p ∧ 0 ≤ hitPart p ∧ flatPart p + hitPart p = (p:ℝ)/(p-1:ℝ) := by
  have a : (2:ℝ) < p := by exact_mod_cast h
  have b : 0 < (p:ℝ)-1 := by linarith
  have c : 0 < (p:ℝ)-2 := by linarith
  unfold flatPart hitPart
  refine ⟨by positivity,by positivity,?_⟩
  field_simp;ring

set_option maxHeartbeats 1200000 in
theorem insert_pay (x : p ∉ S) (v i j) (P : Prop) :
    tag P (factors (insert p S) v i j) =
      flatPart p*tag P (factors S v i j)+
      hitPart p*tag (P ∧ hit v p i j) (factors S v i j) := by
  rw [factors,prod_insert x]
  unfold tag factors liftFactor Euler.mark flatPart hitPart
  by_cases a : P <;> by_cases b : hit v p i j <;> simp [a,b]; ring

set_option maxHeartbeats 1200000 in
theorem single_drift (u : 0 < q) (e : q ∣ M) (m : 0 < M) (h : Single P q) (L) :
    |drift L M (fun i => if P i then 1 else 0)| ≤ 1 := by
  have y := integer_error u (Nat.zero_le L) h
  rw [Nat.cast_zero,sub_zero] at y
  rw [drift,avg,box,box]
  have eq (n : ℕ) : Icc 1 n = Ioc 0 n := by ext;simp;omega
  rw [eq,eq,←sum_filter,←sum_filter]
  change |sumOn 0 L P (fun _ => 1)- L*(sumOn 0 M P (fun _ => 1)/M)| ≤ _
  rw [period_single u e h,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr m).ne']
  exact y

set_option maxHeartbeats 1200000 in
theorem two_modulus (b : p.Prime) (v : 2 < p) :
    0 < orderOf (2:ZMod p) ∧ orderOf (2:ZMod p) ∣ p.totient := by
  have f := two_period ((Nat.coprime_primes Nat.prime_two b).mpr v.ne)
  exact ⟨(isOfFinOrder_iff_pow_eq_one.mpr ⟨p.totient,Nat.totient_pos.mpr b.pos,
    f⟩).orderOf_pos,orderOf_dvd_of_pow_eq_one f⟩

set_option maxHeartbeats 1200000 in
theorem drift_factor (L v i) (e : extra S) (m : 0 < M)
    (z : ∀ p ∈ S, p.totient ∣ M) (u : 0 < q) (d : q ∣ M) (h : Single P q) :
    |drift L M (fun j => tag (P j) (factors S v i j))| ≤ bill S := by
  induction S using Finset.induction_on generalizing P q with
  | empty =>
    simpa only [bill,factors,prod_empty,tag] using single_drift u d m h L
  | @insert p S x ih =>
    obtain ⟨a,y,_⟩ := e p (mem_insert_self _ _)
    have f := e.sub (subset_insert p S)
    have w (p) (hp : p ∈ S) := z p (mem_insert_of_mem hp)
    obtain ⟨p₁,p₂⟩ := two_modulus a y
    have g := mod_single a.pos ((Nat.coprime_primes Nat.prime_two a).mpr y.ne) v i
    have q₁ := ih f w u d h
    have q₂ := ih f w (Nat.lcm_pos u p₁)
      (Nat.lcm_dvd d (p₂.trans (z p (mem_insert_self _ _)))) (h.inter g)
    simp_rw [insert_pay x,drift_two]
    have r := parts y
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg r.1,abs_of_nonneg r.2.1,bill,prod_insert x,←r.2.2,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left q₁ r.1) (mul_le_mul_of_nonneg_left q₂ r.2.1)

end
end R124.Paper.Tower
end

-- R124Port.TowerDiscrepancy
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

set_option maxHeartbeats 340000 in
theorem bill_nn (e : extra S) : 0 ≤ bill S :=
  prod_nonneg fun p h => div_nonneg (Nat.cast_nonneg _) (Euler.ppositive (e p h).1).le

set_option maxHeartbeats 340000 in
theorem factor_hi (e : extra S) (v i j) :
    0 ≤ factors S v i j ∧ factors S v i j ≤ bill S := by
  have r (p) (h : p ∈ S) : 0 ≤ liftFactor p (hit v p i j) ∧
      liftFactor p (hit v p i j) ≤ (p:ℝ)/(p-1:ℝ) := by
    have g := parts (e p h).2.1
    rw [← g.2.2]
    by_cases y : hit v p i j
    · have q : liftFactor p (hit v p i j) = flatPart p+hitPart p := by
        rw [liftFactor,Euler.mark_true y,flatPart,hitPart]; ring
      rw [q]
      exact ⟨add_nonneg g.1 g.2.1,le_rfl⟩
    rw [liftFactor,Euler.mark_false y,add_zero]
    exact ⟨g.1,le_add_of_nonneg_right g.2.1⟩
  exact ⟨prod_nonneg fun p h => (r p h).1,
    Finset.prod_le_prod₀ (fun p h => (r p h).1) (fun p h => (r p h).2)⟩

set_option maxHeartbeats 340000 in
theorem cell_cap (e : extra S) (v i j) : entry (stage S) v i j ≤ peak W * bill S := by
  rw [e.lift]
  exact mul_le_mul (entry_cap _ _ _) (factor_hi e v i j).2 (factor_hi e v i j).1 (sq_nonneg _)

set_option maxHeartbeats 340000 in
def partsAt (S : Finset ℕ) (v : Option ℕ) (i a j : ℕ) :=
  entry W v i a * tag (residue W.totient a j) (factors S v i j)

set_option maxHeartbeats 340000 in
theorem expand (e : extra S) (v i j) : entry (stage S) v i j =
    ∑ a ∈ range W.totient, partsAt S v i a j := by
  rw [e.lift,sum_eq_single_of_mem _ (mem_range.mpr (Nat.mod_lt j Wφ))]
  · have z : j ≡ j % W.totient [MOD W.totient] := (Nat.mod_mod j _).symm
    rw [partsAt,tag,ite_eq_left (show residue _ _ _ from z),base_period v i z]
  intro b hb hn
  have y : ¬residue W.totient b j := by
    change ¬j % _ = b % _
    rw [Nat.mod_eq_of_lt (mem_range.mp hb)]
    exact Ne.symm hn
  rw [partsAt,tag,ite_eq_right y,mul_zero]

set_option maxHeartbeats 340000 in
def errorUnit := (W.totient:ℝ)*peak W

set_option maxHeartbeats 340000 in
theorem part_bill (e : extra S) (v i L) :
    |drift L (stage S).totient (entry (stage S) v i)| ≤ errorUnit * bill S := by
  have y : entry (stage S) v i =
      fun j => ∑ a ∈ range W.totient, partsAt S v i a j := funext (expand e v i)
  rw [y,drift_sum L (stage S).totient _ (partsAt S v i)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range W.totient, peak W * bill S := by
      refine sum_le_sum fun a _ => ?_
      have h := drift_factor L v i e (Nat.totient_pos.mpr (NeZero.pos (stage S)))
        (fun _ u => Nat.totient_dvd_of_dvd (e.contains u)) Wφ
        (Nat.totient_dvd_of_dvd (core_dvd S)) (single_res W.totient a)
      unfold partsAt
      rw [drift_scale,abs_mul,abs_of_nonneg (entry_nn _ _ _)]
      exact mul_le_mul (entry_cap _ _ _) h (abs_nonneg _) (sq_nonneg _)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,errorUnit,mul_assoc]

set_option maxHeartbeats 340000 in
theorem avg_bill (e : extra S) (v i) (l : 0 < L) :
    |avg L (entry (stage S) v i)-avg (stage S).totient (entry (stage S) v i)| ≤
      errorUnit * bill S/L := by
  have r := part_bill e v i L
  have z := Nat.cast_pos (α:=ℝ) |>.mpr l
  have y := div_le_div_of_nonneg_right r z.le
  unfold drift at y
  refine le_trans (le_of_eq ?_) y
  rw [avg,div_sub' z.ne',abs_div,abs_of_pos z]

set_option maxHeartbeats 340000 in
theorem avg_swap [NeZero q] (v M L) :
    avg L (fun i => avg M (entry q v i)) = avg M (fun i => avg L (entry q v i)) := by
  unfold avg
  rw [←sum_div,←sum_div,sum_comm,div_right_comm]
  apply congrArg (fun x : ℝ => x/L/M)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => switch _ _ _

set_option maxHeartbeats 340000 in
theorem avg_sub {g : ℕ → ℝ} (l : 0 < L)
    (e : ∀ i ∈ box L, |f i-g i| ≤ C) : |avg L f-avg L g| ≤ C := by
  rw [avg,avg,←sub_div,abs_div,abs_of_pos (Nat.cast_pos (α:=ℝ) |>.mpr l),div_le_iff₀ (Nat.cast_pos.mpr l),
    ←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum e).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_box,mul_comm]))

set_option maxHeartbeats 340000 in
theorem complete (e : extra S) (v) (l : 0 < L) :
    |(∑ a ∈ square L, entry (stage S) v a.1 a.2)/(L:ℝ)^2 - total (stage S) v| ≤
      2*(errorUnit*bill S/L) := by
  have eq : (∑ a ∈ square L, entry (stage S) v a.1 a.2)/(L:ℝ)^2 =
      avg L (fun i => avg L (entry (stage S) v i)) := by
    rw [square,sum_product,sq,←div_div]
    simp only [avg,←sum_div]
  rw [eq,←total_mean,two_mul]
  apply abs_sub_le _ (avg L (fun i => avg (stage S).totient (entry (stage S) v i))) _ |>.trans
  refine add_le_add (avg_sub l (fun i _ => avg_bill e v i l)) ?_
  rw [avg_swap]
  exact avg_sub (Nat.totient_pos.mpr (NeZero.pos _)) (fun i _ => avg_bill e v i l)

end
end R124.Paper.Tower
end

-- R124Port.TowerProject
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

variable [NeZero q] [NeZero d]
set_option maxHeartbeats 1200000 in
def dot (v : Option ℕ) (g h : ZMod q → ℝ) := (∑ x, g x * h (turn v x))/q

set_option maxHeartbeats 1200000 in
theorem dot_symm (v) (g h : ZMod q → ℝ) : dot v g h = dot v h g := by
  have a := turn_sum v (fun x : ZMod q => g x * h (turn v x))
  simp only [turn_sq] at a
  rw [dot,dot,← a]
  simp_rw [mul_comm (g _)]

set_option maxHeartbeats 1200000 in
theorem dot_bound (v) (g : ZMod q → ℝ) : |dot v g g| ≤ dot none g g := by
  have h := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos q)
  have f := turn_sum v (fun x : ZMod q => g x * g x)
  rw [dot,dot,abs_div,abs_of_pos h]
  apply div_le_div_of_nonneg_right _ h.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e := sum_le_sum (s:=univ) (f:=fun x : ZMod q => 2*|g x * g (turn v x)|)
    (g:=fun x => g x * g x + g (turn v x) * g (turn v x)) (fun x _ => by
      rw [abs_mul];nlinarith only [sq_nonneg (|g x|-|g (turn v x)|),
        sq_abs (g x),sq_abs (g (turn v x))])
  rw [←mul_sum,sum_add_distrib,f] at e
  change (∑ x, |g x * g (turn v x)|) ≤ ∑ x, g x * g x
  linarith only [e]

set_option maxHeartbeats 1200000 in
theorem dot_sub (v) (g h : ZMod q → ℝ) :
    dot v (g-h) (g-h) = dot v g g - dot v g h - dot v h g + dot v h h := by
  simp only [dot,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib,sub_div]
  ring

set_option maxHeartbeats 1200000 in
def down (e : d ∣ q) := ZMod.castHom e (ZMod d)

omit [NeZero q] [NeZero d] in
set_option maxHeartbeats 1200000 in
theorem down_turn (e : d ∣ q) (v) (x : ZMod q) :
    down e (turn v x) = turn v (down e x) := by
  cases v <;> simp [turn]

set_option maxHeartbeats 1200000 in
theorem project_uniform (e : d ∣ q) (g : ZMod d → ℝ) :
    (∑ x, g (down e x))/q = (∑ x, g x)/d := by
  have inv (b : ZMod d) : (∑ x, g (down e x+b)) = ∑ x, g (down e x) := by
    obtain ⟨z,rfl⟩ := ZMod.castHom_surjective e b
    simp only [down,←map_add]
    exact Equiv.sum_comp (Equiv.addRight z) (fun x => g (down e x))
  have j (x : ZMod q) : (∑ b, g (down e x+b)) = ∑ b, g b :=
    Equiv.sum_comp (Equiv.addLeft (down e x)) g
  have u : (∑ x, ∑ b, g (down e x+b)) = ∑ b, ∑ x, g (down e x+b) := sum_comm
  simp only [inv,j,sum_const,nsmul_eq_mul,card_univ,ZMod.card] at u
  rw [div_eq_div_iff (Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos q)).ne'
    (Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos d)).ne']
  linarith only [u]

set_option maxHeartbeats 1200000 in
theorem project_profile (e : d ∣ q) (h : W ∣ d) (o : Nat.Coprime 2 d) (g : ZMod d → ℝ) :
    (∑ x, profile q x * g (down e x))/q = (∑ x, profile d x * g x)/d := by
  have a (x : ZMod q) : weight (down e x).val = weight x.val := by
    apply weight_period
    apply Nat.ModEq.of_dvd h
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, down,
       ZMod.natCast_val,ZMod.castHom_apply]
  have z := mass_project e o (fun x => weight x.val * g x)
  change (∑ x : ZMod q, weight (down e x).val * g (down e x) * localDensity q q.totient x.val)/q =
      (∑ x : ZMod d, weight x.val * g x * localDensity d d.totient x.val)/d at z
  simp only [a] at z
  unfold profile
  simp_rw [mul_right_comm (weight _) (localDensity _ _ _)]
  exact z

set_option maxHeartbeats 1200000 in
def pull (e : d ∣ q) (x : ZMod q) := profile d (down e x)

set_option maxHeartbeats 1200000 in
theorem project_dot (e : d ∣ q) (h : W ∣ d) (o : Nat.Coprime 2 d) (v) :
    dot v (profile q-pull e) (profile q-pull e) = total q v - total d v := by
  have f : dot v (pull e) (pull e) = total d v := by
    simp only [dot,pull,down_turn,total]
    exact project_uniform e (fun x => profile d x * profile d (turn v x))
  have g : dot v (profile q) (pull e) = total d v := by
    simp only [dot,pull,down_turn,total]
    exact project_profile e h o (fun x => profile d (turn v x))
  rw [dot_sub,dot_symm v (pull e) (profile q),f,g,sub_add_cancel]
  rfl

set_option maxHeartbeats 1200000 in
theorem project_bound (e : d ∣ q) (h : W ∣ d) (o : Nat.Coprime 2 d) (v) :
    |total q v - total d v| ≤ total q none - total d none := by
  rw [←project_dot e h o,←project_dot e h o]
  exact dot_bound _ _

end
end R124.Paper.Tower
end

-- R124Port.TowerExhaust
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
def Ceiling := ∀ S : Finset ℕ, extra S → total (stage S) none ≤ 1.00934

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
def sets : Set ℝ := {z | ∃ S : Finset ℕ, extra S ∧ total (stage S) none = z}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem near_sup (h : Ceiling) (e : 0 < ε) :
    ∃ S, extra S ∧ ∀ U, extra U → S ⊆ U → ∀ v,
      |total (stage U) v - total (stage S) v| ≤ ε := by
  have w : sets.Nonempty := ⟨_,∅,by simp [extra],rfl⟩
  have b : BddAbove sets := ⟨1.00934,fun z hz => by
    obtain ⟨u,t,rfl⟩ := hz
    exact h _ t⟩
  obtain ⟨z,⟨S,v,rfl⟩,p⟩ := exists_lt_of_lt_csSup w (show sSup sets-ε < sSup sets by linarith)
  refine ⟨S,v,fun U x u j => (project_bound (x.step u) (core_dvd S) v.odd j).trans ?_⟩
  have r := le_csSup b (show total (stage U) none ∈ sets from ⟨U,x,rfl⟩)
  have step {x y z : ℝ} (t : z-ε < y) (s : x ≤ z) : x-y ≤ ε := by linarith
  exact step p r

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
def addons (y : ℝ) := (Euler.primes W ⌊y⌋₊).erase 2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem addons_mem :
    p ∈ addons y ↔ p.Prime ∧ 2 < p ∧ ¬p ∣ W ∧ (p:ℝ) ≤ y := by
  rw [addons,mem_erase,Sift.mem_primes,Sift.primeSet,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨n,⟨⟨x,r⟩,a⟩,g⟩
    refine ⟨a,lt_of_le_of_ne a.two_le n.symm,
      fun h => g (Nat.mem_primeFactors.mpr ⟨a,h,W_pos.ne'⟩),?_⟩
    exact (Nat.le_floor_iff' a.ne_zero).mp r
  rintro ⟨a,b,g,d⟩
  exact ⟨b.ne',⟨⟨a.pos,Nat.le_floor d⟩,a⟩,fun v => g (Nat.mem_primeFactors.mp v).2.1⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem valid (y : ℝ) : extra (addons y) := by
  intro p h
  obtain ⟨a,b,c,_⟩ := addons_mem.mp h
  exact ⟨a,b,c⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem contains_all (e : extra S) {ξ : ℝ} (z : 0 < ξ) :
    ∀ᶠ N : ℕ in atTop, S ⊆ addons ((N:ℝ)^ξ) := by
  filter_upwards [(Sift.pow_top z).eventually_ge_atTop ((S.sup id:ℕ):ℝ)] with N h p x
  have r : p ≤ S.sup id := Finset.le_sup (f:=id) x
  exact addons_mem.mpr ⟨(e p x).1,(e p x).2.1,(e p x).2.2,(Nat.cast_le.mpr r).trans h⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem two_mem (b : 2 ≤ y) : 2 ∈ Euler.primes W ⌊y⌋₊ := by
  rw [Sift.mem_primes,Sift.primeSet,mem_filter,mem_Ioc]
  refine ⟨⟨⟨by decide,Nat.le_floor (by simpa using b)⟩,Nat.prime_two⟩,fun h => ?_⟩
  exact Nat.prime_two.coprime_iff_not_dvd.mp W_odd (Nat.mem_primeFactors.mp h).2.1

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem bill_exact (h : (W:ℝ) ≤ y) (b : 2 ≤ y) :
    bill (addons y) * Sift.ordinary y = (W.totient:ℝ)/(2*W) := by
  have q := Sift.ordinary_adjust h
  rw [← mul_prod_erase _ _ (two_mem b),Nat.cast_ofNat] at q
  have w : bill (addons y)*(∏ p ∈ addons y, (1-1/(p:ℝ))) = 1 := by
    rw [bill,←prod_mul_distrib]
    refine prod_eq_one fun p u => ?_
    have m := (valid y p u).1
    have r := Euler.ppositive m
    have a : 0 < (p:ℝ) := Nat.cast_pos.mpr m.pos
    field_simp
  have a := Nat.cast_pos (α:=ℝ) |>.mpr W_pos
  have c := Nat.cast_pos (α:=ℝ) |>.mpr Wφ
  apply (eq_div_iff (by positivity : (2:ℝ)*W ≠ 0)).mpr
  rw [eq_div_iff c.ne'] at q
  change (1-1/(2:ℝ)) * (∏ p ∈ addons y, (1-1/(p:ℝ))) * W.totient =
      Sift.ordinary y * W at q
  linear_combination -2 * bill (addons y) * q + (W.totient:ℝ)*w

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
def price : ℝ := (W.totient:ℝ)/W/Sift.constant

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem price_pos : 0 < price :=
  div_pos (div_pos (Nat.cast_pos.mpr Wφ) (Nat.cast_pos.mpr W_pos)) Sift.constant_pos

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem bill_low {ξ : ℝ} (z : 0 < ξ) :
    ∀ᶠ N : ℕ in atTop, bill (addons ((N:ℝ)^ξ)) ≤ price*ξ*Real.log N := by
  have a := Sift.constant_pos
  have r : Sift.constant/(2*ξ) < Sift.constant/ξ := by
    exact div_lt_div_of_pos_left a z (by linarith)
  filter_upwards [(Sift.mertens_limit z).eventually (lt_mem_nhds r),
    (Sift.pow_top z).eventually_ge_atTop W,(Sift.pow_top z).eventually_ge_atTop 2]
    with N m e w
  have b := mul_le_mul_of_nonneg_left m.le (bill_nn (valid ((N:ℝ)^ξ)))
  rw [Sift.mTerm,←mul_assoc,bill_exact e w] at b
  apply le_of_mul_le_mul_right _ (div_pos a (show 0 < 2*ξ by positivity))
  have step (x w c l t : ℝ) (cw : 0 < w) (cc : 0 < c) (ct : 0 < t) :
      x/(2*w)*l = x/w/c*t*l*(c/(2*t)) := by field_simp
  exact b.trans_eq (step _ _ _ _ _ (Nat.cast_pos.mpr W_pos) a z)

end
end R124.Paper.Tower
end

-- R124Port.TowerLine
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

open Euler (localBase main Fit singular sing)
variable {F r₀ r₁ : ℕ → ℕ}

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem col_at [NeZero q] (h : W ∣ q) (b i : ℕ) :
    col i ((b:ZMod q)+2^i) = weight (b+2^i) * localBase q b := by
  unfold col
  rw [add_sub_cancel_right]
  have a : weight ((b:ZMod q)+2^i).val = weight (b+2^i) := by
    apply weight_period
    apply Nat.ModEq.of_dvd h
    rw [←ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  simp only [a,air,cap,Euler.localBase,unitDensity,ZMod.isUnit_iff_coprime]
  split <;> ring

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
def liftCore (ij : Pair) (F : ℕ → ℕ) : ℝ :=
    ∑ b ∈ range W, pairFactor weight ij b (F b) * (localBase W b * localBase W (F b)/W)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
def Maps (v : Option ℕ) (ij : Pair) (F : ℕ → ℕ) :=
  ∀ b : ℕ, turn v ((b:ZMod W)+2^ij.1) = (F b:ZMod W) + 2^ij.2

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
def Matches (v : Option ℕ) (ij : Pair) (d : ℕ) :=
  ∀ p : ℕ, hit v p ij.1 ij.2 ↔ p ∣ d

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem lift_abstract [NeZero q] (h : W ∣ q)
    (m : ∀ b : ℕ, turn v ((b:ZMod q)+2^ij.1) = (F b:ZMod q) + 2^ij.2) :
    (∑ b ∈ range q, pairFactor weight ij b (F b) * (localBase q b * localBase q (F b)/q)) =
      entry q v ij.1 ij.2 := by
  let g := fun b => pairFactor weight ij b (F b) * (localBase q b * localBase q (F b)/q)
  have sum1 := sum_val (q:=q) g
  let f : ZMod q → ℝ := fun x => col ij.1 x*col ij.2 (turn v x)
  have sum2 : (∑ x : ZMod q, f (x+2^ij.1)) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (2^ij.1:ZMod q)) f
  have r (x : ZMod q) : g x.val = f (x+2^ij.1)/q := by
    have y := m x.val
    rw [ZMod.natCast_zmod_val] at y
    have c := col_at (q:=q) h x.val ij.1
    rw [ZMod.natCast_zmod_val] at c
    dsimp only [f]
    rw [y,c,col_at (q:=q) h (F x.val)]
    have w (a b c d t : ℝ) : a*b*(c*d/t) = a*c*(b*d)/t := by ring
    exact w _ _ _ _ _
  refine sum1.symm.trans ((sum_congr rfl fun x _ => r x).trans ?_)
  rw [←sum_div,sum2]
  rfl

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem lift_eq (m : Maps v ij F) : liftCore ij F = entry W v ij.1 ij.2 :=
  lift_abstract (F:=F) dvd_rfl m

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem factor_overlap (p d : ℕ) (hp : p.Prime) : liftFactor p (p ∣ d) = 1+sing p d := by
  have hn := Euler.ppositive hp
  unfold liftFactor sing
  field_simp;ring

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem match_eq (g : Matches v ij d) (z : 2 ∣ d) (u : 2 ≤ y) :
    Sift.eulerAt y d = 2*factors (addons y) v ij.1 ij.2 := by
  have h : 1+sing 2 d = 2 := by norm_num [sing,Euler.mark_true z]
  rw [Sift.eulerAt,←mul_prod_erase _ _ (two_mem u),h,factors,addons]
  refine congrArg (fun x : ℝ => 2*x) (prod_congr rfl (fun p a => ?_))
  rw [propext (g p),factor_overlap p d (mem_filter.mp (mem_erase.mp a).2).2.1]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem entry_approx (h : Maps v ij F) (g : Matches v ij d) (z : 2 ∣ d) (u : 2 ≤ y) :
    2*entry (stage (addons y)) v ij.1 ij.2 = liftCore ij F * Sift.eulerAt y d := by
  rw [(valid y).lift,lift_eq h,match_eq g z u];ring

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem nat_zero (p d : ℕ) : (d:ZMod p) = 0 ↔ p ∣ d := by
  rw [←Nat.modEq_zero_iff_dvd,←ZMod.natCast_eq_natCast_iff,Nat.cast_zero]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem difference_line (h : 2^ij.2 + d = (2:ℕ)^ij.1) :
    Maps none ij (fun b => b+d) ∧ Matches none ij d := by
  have eq (p) : (2:ZMod p)^ij.2 + d = 2^ij.1 := by
    simpa using congrArg (Nat.cast (R:=ZMod p)) h
  constructor
  · intro b
    rw [turn,Nat.cast_add,←eq W]
    ring
  intro p
  rw [hit,turn,←eq p,add_eq_left,nat_zero]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem opposite_at {q : ℕ} (t : 0 < q) (b : ℕ) : (opposite b q:ZMod q) = -(b:ZMod q) := by
  rw [←add_eq_zero_iff_eq_neg,←Nat.cast_add,nat_zero]
  exact (Euler.minus b t _).mp (Nat.ModEq.refl _)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4800 in
theorem sum_line (h : d + h2 ij = a) :
    Maps (some a) ij (fun b => d+opposite b W) ∧ Matches (some a) ij d := by
  have eq (p) : (d:ZMod p)+(2^ij.1+2^ij.2) = a := by
    simpa [h2] using congrArg (Nat.cast (R:=ZMod p)) h
  constructor
  · intro b
    rw [turn,Nat.cast_add,opposite_at W_pos,←eq W]
    ring
  intro p
  rw [hit,turn,←eq p,sub_eq_iff_eq_add,add_comm (2^ij.2),add_eq_right,nat_zero]

end
end R124.Paper.Tower
end

-- R124Port.TowerTerms
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

open Euler (localBase main singular)
variable {F r₀ r₁ : ℕ → ℕ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def Exact (N d : ℕ) (F r₀ r₁ : ℕ → ℕ) :=
  ∀ b : ℕ, |main W b (F b) d - finiteMain N W b (F b) r₀ r₁| ≤ (N:ℝ)^(-0.11:ℝ)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def terms (N : ℕ) (ij : Pair) (F r₀ r₁ : ℕ → ℕ) :=
  ∑ b ∈ range W, pairFactor weight ij b (F b)*finiteMain N W b (F b) r₀ r₁

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem term_error (x : Exact N d F r₀ r₁) (ij : Pair) :
    |liftCore ij F*singular W d - terms N ij F r₀ r₁| ≤ W*(490000*(N:ℝ)^(-0.11:ℝ)) := by
  rw [liftCore,terms,sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (490000*(N:ℝ)^(-0.11:ℝ)) ?_).trans_eq
    (by rw [nsmul_eq_mul,card_range])
  intro b _
  rw [mul_assoc,←mul_sub,abs_mul]
  have a : |pairFactor weight ij b (F b)| ≤ 490000 := by
    rw [pairFactor,abs_mul]
    exact (mul_le_mul (actual.bounded _) (actual.bounded _) (abs_nonneg _)
      (by norm_num : (0:ℝ) ≤ 700)).trans (by norm_num)
  exact mul_le_mul a (x b) (abs_nonneg _) (by norm_num)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem pred_eq (ij : Pair) (N t) (F r₀ r₁ : ℕ → ℕ) :
    predicted N W t weight ij F r₀ r₁ = (t:ℝ)/(2*N)*terms N ij F r₀ r₁ := by
  rw [predicted,terms,sum_div,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem piece_cost {g r z : ℝ} (s : 0 ≤ x) (u : x ≤ y) (w : 0 < y)
    (p : |z-2*g| ≤ r) : |x/(2*y)*z-x/y*g| ≤ r := by
  rw [show x/(2*y)*z-x/y*g=x/(2*y)*(z-2*g) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x/(2*y))]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))).trans p

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def tol (N : ℕ) (ξ : ℝ) :=
  W*(490000*(N:ℝ)^(-0.11:ℝ)) + peak W*(Euler.universal*(N:ℝ)^(-(ξ/8)))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem prediction (n : 0 < N) (s : t ≤ N) (x : Exact N d F r₀ r₁)
    (m : Maps v ij F) (a : Matches v ij d) (h : 2 ∣ d) {ξ : ℝ} (b : 2 ≤ (N:ℝ)^ξ)
    (c : |singular W d - Sift.eulerAt ((N:ℝ)^ξ) d| ≤ Euler.universal*(N:ℝ)^(-(ξ/8))) :
    |predicted N W t weight ij F r₀ r₁ -
      (t:ℝ)/N*entry (stage (addons ((N:ℝ)^ξ))) v ij.1 ij.2| ≤ tol N ξ := by
  rw [pred_eq]
  refine piece_cost (x:=(t:ℝ)) (y:=(N:ℝ)) (z:=terms N ij F r₀ r₁)
    (g:=entry (stage (addons ((N:ℝ)^ξ))) v ij.1 ij.2) (r:=tol N ξ) (Nat.cast_nonneg t) (Nat.cast_le.mpr s) (Nat.cast_pos.mpr n) ?_
  rw [entry_approx m a h b]
  unfold tol
  refine (abs_sub_le _ (liftCore ij F*singular W d) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm];exact term_error x ij
  rw [←mul_sub,abs_mul,lift_eq m,abs_of_nonneg (entry_nn _ _ _)]
  exact mul_le_mul (entry_cap _ _ _) c (abs_nonneg _) (sq_nonneg _)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem tol_zero {ξ : ℝ} (z : 0 < ξ) : Tendsto (fun N => tol N ξ) atTop (𝓝 0) := by
  have r := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.11)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t := (tendsto_rpow_neg_atTop (by positivity : 0 < ξ/8)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [mul_zero,zero_add,Function.comp_apply,tol] using
    ((r.const_mul (490000:ℝ)).const_mul (W:ℝ)).add ((t.const_mul Euler.universal).const_mul (peak W))

end
end R124.Paper.Tower
end

-- R124Port.TowerPowers
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
structure Step (N m : ℕ) : Prop where
  even : 2 ∣ m
  small : 16*m ≤ N
  fine : 16*(m:ℝ)*Real.log N ≤ N

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem step_zero (N) : Step N 0 := ⟨dvd_zero _,by simp,by simp⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem step_pow (b : 2 ≤ N) (h : i ∈ box (cutoff N)) : Step N (2^i) := by
  obtain ⟨z,y⟩ := mem_Icc.mp h
  refine ⟨dvd_pow_self _ (by omega),Euler.small_power_le b z y,?_⟩
  have a : 1 < (N:ℝ) := by exact_mod_cast b
  have u := Real.log_pos a
  have v : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w : Real.log N ≤ Real.logb 2 N :=
    (le_div_iff₀ v).mpr (mul_le_of_le_one_right u.le (by linarith only [Real.log_two_lt_d9]))
  have q := (le_div_iff₀ (by linarith : 0 < 16 * Real.logb 2 N)).mp (Euler.small_power b z y)
  exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 16*((2^i:ℕ):ℝ))).trans (by linarith)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem t_range (g : ij ∈ square (cutoff N)) (s : 2 ≤ N) (e : 2 ∣ N) (r₀ : Step N r) :
    let d := N-(h2 ij+r)
    0 < d ∧ d ≤ N ∧ 2 ∣ d ∧ d + h2 ij = N-r ∧
    ((N:ℝ)-((d-1:ℕ):ℝ))*Real.log N ≤ N := by
  have w := step_pow s (mem_product.mp g).1
  have y := step_pow s (mem_product.mp g).2
  have x := w.small
  have b := y.small
  have u := r₀.small
  have ht : h2 ij+r < N := by unfold h2;omega
  have d : 0 < N-(h2 ij+r) := Nat.sub_pos_of_lt ht
  refine ⟨d,Nat.sub_le _ _,Nat.dvd_sub e (dvd_add (dvd_add w.even y.even) r₀.even),
    by unfold h2 at *;omega,?_⟩
  rw [Nat.cast_sub d,Nat.cast_sub ht.le,h2,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have k := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ ((2^ij.1:ℕ):ℝ) by exact_mod_cast (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2)))
    (Real.log_natCast_nonneg N)
  linarith only [k,w.fine,y.fine,r₀.fine,Nat.cast_nonneg (α:=ℝ) N]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem d_range (g : ij ∈ off (cutoff N)) (s : 2 ≤ N) (e : (2:ℕ)^ij.2 ≤ 2^ij.1) :
    let d := Euler.shift ij
    0 < d ∧ d ≤ N ∧ 2 ∣ d ∧ 2^ij.2 + d = 2^ij.1 ∧
    ((N:ℝ)-((N-d:ℕ):ℝ))*Real.log N ≤ N := by
  have w := step_pow s (mem_product.mp (mem_filter.mp g).1).1
  have y := step_pow s (mem_product.mp (mem_filter.mp g).1).2
  obtain ⟨t,u⟩ := Euler.positive_shift s g e
  refine ⟨t,u,Nat.dvd_sub w.even y.even,Nat.add_sub_of_le e,?_⟩
  rw [Nat.cast_sub u,sub_sub_cancel,Euler.shift,Nat.cast_sub e]
  have r := Real.log_natCast_nonneg N
  linarith only [w.fine,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (2^ij.2)) r,
    Nat.cast_nonneg (α:=ℝ) N]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def toll := peak W * price
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def fare := 2 * (errorUnit*price)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem peak_nn (q : ℕ) : 0 ≤ peak q := sq_nonneg _
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem toll_nn : 0 ≤ toll := mul_nonneg (peak_nn _) price_pos.le
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem fare_nn : 0 ≤ fare := mul_nonneg (by norm_num) (mul_nonneg
  (mul_nonneg (Nat.cast_nonneg _) (peak_nn _)) price_pos.le)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem leverage {s x y ℓ z : ℝ} (b : 0 < ℓ) (a : 0 < y) (n : x ≤ y)
    (d : (y-x)*ℓ ≤ y) (u : 0 ≤ z) (v : z ≤ s*ℓ) :
    |x/y*z-z| ≤ s := by
  rw [show x/y*z-z= -((y-x)*z/y) by field_simp;ring,abs_neg,abs_of_nonneg
    (div_nonneg (mul_nonneg (sub_nonneg.mpr n) u) a.le),div_le_iff₀ a]
  have g : 0 ≤ s := nonneg_of_mul_nonneg_left (u.trans v) b
  refine (mul_le_mul_of_nonneg_left v (sub_nonneg.mpr n)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left d g]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem shorten {ξ : ℝ} (s : 1 < N) (t₀ : t ≤ N) (v i j)
    (d : ((N:ℝ)-t)*Real.log N ≤ N)
    (b : bill (addons ((N:ℝ)^ξ)) ≤ price*ξ*Real.log N) :
    let x := entry (stage (addons ((N:ℝ)^ξ))) v i j
    |(t:ℝ)/N*x-x| ≤ toll*ξ := by
  have p : 1 < (N:ℝ) := by exact_mod_cast s
  refine leverage (Real.log_pos p) (by linarith) (Nat.cast_le.mpr t₀) d (entry_nn _ _ _) ?_
  refine (cell_cap (valid _) _ _ _).trans ((mul_le_mul_of_nonneg_left b (peak_nn _)).trans_eq ?_)
  unfold toll
  ring

end
end R124.Paper.Tower
end

-- R124Port.TowerCompare
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def pool (N : ℕ) (ξ : ℝ) := addons ((N:ℝ)^ξ)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def sample (N : ℕ) (ξ : ℝ) (v : Option ℕ) (ij : Pair) :=
  entry (stage (pool N ξ)) v ij.1 ij.2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
structure Ready (N : ℕ) (ξ : ℝ) : Prop where
  hn : 2 ≤ N
  pn : 0 < cutoff N
  even : 2 ∣ N
  len : Real.log N ≤ cutoff N
  large : 2 ≤ (N:ℝ)^ξ
  bill_est : bill (pool N ξ) ≤ price*ξ*Real.log N
  tail : ∀ d : ℕ, 0 < d → d ≤ N →
    |Euler.singular W d - Sift.eulerAt ((N:ℝ)^ξ) d| ≤ Euler.universal*(N:ℝ)^(-(ξ/8))
  sums : ∀ d : ℕ, 0 < d → d ≤ N → Exact N d (fun b => d+opposite b W) (fun _ => d) (fun _ => d)
  gaps : ∀ d : ℕ, 0 < d → d ≤ N → Exact N d (fun b => b+d) (opposite d) (fun _ => d)

variable {ξ : ℝ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem ready (h : 0 < ξ) : ∀ᶠ N : ℕ in EvenLarge, Ready N ξ := by
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 2,Transfer.cut_scale,(Sift.pow_top h).eventually_ge_atTop 2,
    bill_low h,Sift.euler_uniform h,Euler.sum_estimate W_pos,Euler.uniform_product W_pos]
    with N s u g l t a w x
  have r : Real.log N ≤ cutoff N := by
    linarith only [u.2.2.1,Nat.cast_nonneg (α:=ℝ) (cutoff N)]
  refine ⟨s,u.2.1,Nat.dvd_of_mod_eq_zero x,r,g,l,t,a,?_⟩
  intro d m n b
  exact w d b _ _ _ m n (Euler.fit_plus W b d) (Euler.fit_minus W b d)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem Ready.cut (e : Ready N ξ) (h : 0 < d) (n : d ≤ N) (even : 2 ∣ d)
    (x : t ≤ N) (u : ((N:ℝ)-t)*Real.log N ≤ N)
    {F f g : ℕ → ℕ} (z : Exact N d F f g) (a : Maps v ij F ∧ Matches v ij d) :
    |predicted N W t weight ij F f g - sample N ξ v ij| ≤ tol N ξ + toll*ξ := by
  have y := prediction (by have := e.hn;omega) x z a.1 a.2 even e.large (e.tail d h n)
  exact (abs_sub_le _ _ _).trans (add_le_add y (shorten e.hn x v ij.1 ij.2 u e.bill_est))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem Ready.sum (e : Ready N ξ) (g : ij ∈ square (cutoff N)) (u : Step N r) :
    |reflectedValue N W weight ij r - sample N ξ (some (N-r)) ij| ≤ tol N ξ + toll*ξ := by
  obtain ⟨h,n,b,a,x⟩ := t_range g e.hn e.even u
  exact e.cut h n b ((Nat.sub_le _ _).trans n) x (e.sums _ h n) (sum_line a)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem Ready.direct (e : Ready N ξ) (g : ij ∈ off (cutoff N)) (p : (2:ℕ)^ij.2 ≤ 2^ij.1) :
    |directedValue N W weight ij - sample N ξ none ij| ≤ tol N ξ + toll*ξ := by
  obtain ⟨h,n,b,a,x⟩ := d_range g e.hn p
  exact e.cut h n b (Nat.sub_le _ _) x (e.gaps _ h n) (difference_line a)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem Ready.difference (e : Ready N ξ) (g : ij ∈ off (cutoff N)) :
    |gapValue N W weight ij - sample N ξ none ij| ≤ tol N ξ + toll*ξ := by
  rw [gapValue]
  split
  · exact e.direct g ‹_›
  rename_i x
  have y := mem_filter.mp g
  have w := mem_product.mp y.1
  have v : ij.swap ∈ off (cutoff N) := mem_filter.mpr
    ⟨mem_product.mpr ⟨w.2,w.1⟩,Ne.symm y.2⟩
  have z := e.direct v (le_of_not_ge x)
  rw [sample,Prod.fst_swap,Prod.snd_swap,switch] at z
  exact z

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def observations (N : ℕ) (ξ : ℝ) (v : Option ℕ) :=
  (∑ ij ∈ square (cutoff N), sample N ξ v ij) / (cutoff N:ℝ)^2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem Ready.period (e : Ready N ξ) (h : 0 < ξ) (v) :
    |observations N ξ v - total (stage (pool N ξ)) v| ≤ fare*ξ := by
  refine (complete (valid _) v e.pn).trans ?_
  have u := mul_le_mul_of_nonneg_left e.bill_est
    (show 0 ≤ errorUnit from mul_nonneg (Nat.cast_nonneg _) (peak_nn _))
  have z : 0 ≤ errorUnit * price * ξ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (peak_nn _)) price_pos.le) h.le
  rw [fare,mul_assoc 2]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (Nat.cast_pos.mpr e.pn)).mpr ?_) (by norm_num)
  exact u.trans ((by ring : errorUnit*(price*ξ*Real.log N) = errorUnit*price*ξ*Real.log N).trans_le
    (mul_le_mul_of_nonneg_left e.len z))

end
end R124.Paper.Tower
end

-- R124Port.TowerAverage
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def agg (N r : ℕ) :=
  (∑ ij ∈ square (cutoff N), reflectedValue N W weight ij r)/(cutoff N:ℝ)^2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem agg_three (N) :
    avg (cutoff N) (fun k => agg N (2^k)) = main₃ N := by
  let L := cutoff N
  have z : (∑ k ∈ box L, ∑ ij ∈ square L, reflectedValue N W weight ij (2^k)) =
      ∑ t ∈ cube L, reflectedValue N W weight (ijOf t) (2^t.2.2) := by
    simp only [cube,square,sum_product,ijOf]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_comm
  simp only [avg,agg,main₃,avg3,←sum_div]
  rw [div_div,← pow_succ,z]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem abs_average {ι : Type} {s : Finset ι} {f g : ι → ℝ} {x : ℝ}
    (m : 0 < x) (y : (#s:ℝ) ≤ x) (p : 0 ≤ C) (a : ∀ i ∈ s, |f i-g i| ≤ C) :
    |(∑ i ∈ s, f i)/x - (∑ i ∈ s, g i)/x| ≤ C := by
  rw [←sub_div,abs_div,abs_of_pos m,div_le_iff₀ m,←sum_sub_distrib,mul_comm C]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum a).trans (by
    rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right y p))

variable {ξ : ℝ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem tol_nn (N ξ) : 0 ≤ tol N ξ := by
  have x := peak_nn W
  have y := Euler.universal_pos
  unfold tol;positivity

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
def overall (N : ℕ) (ξ : ℝ) := tol N ξ+toll*ξ+fare*ξ

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem Ready.agg (e : Ready N ξ) (h : 0 < ξ) (u : Step N r) :
    |Tower.agg N r - total (stage (pool N ξ)) (some (N-r))| ≤ overall N ξ := by
  have q := Nat.cast_pos (α:=ℝ) |>.mpr e.pn
  refine (abs_sub_le _ (observations N ξ (some (N-r))) _).trans
    (add_le_add ?_ (e.period h _))
  exact abs_average (pow_pos q 2) (by simp)
    (add_nonneg (tol_nn N ξ) (mul_nonneg toll_nn h.le)) (fun _ g => e.sum g u)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem Ready.cross_bound (e : Ready N ξ) (h : 0 < ξ) :
    mainOff N ≤ total (stage (pool N ξ)) none + overall N ξ := by
  have q := Nat.cast_pos (α:=ℝ) |>.mpr e.pn
  have y : (#(off (cutoff N)):ℝ) ≤ (cutoff N:ℝ)^2 := by
    refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
    simp
  have r := abs_average (f:=gapValue N W weight) (g:=sample N ξ none)
    (pow_pos q 2) y (add_nonneg (tol_nn N ξ) (mul_nonneg toll_nn h.le))
    (fun _ g => e.difference g)
  have m : (∑ i ∈ off (cutoff N), sample N ξ none i)/(cutoff N:ℝ)^2 ≤
      observations N ξ none :=
    div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => entry_nn _ _ _) (sq_nonneg _)
  have t := (abs_le.mp (e.period h none)).2
  unfold overall mainOff
  linarith only [(abs_le.mp r).2,m,t]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem choose (t : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ N : ℕ in EvenLarge, Ready N ξ ∧ overall N ξ ≤ ε := by
  let C := toll+fare+1
  have c : 0 < C := add_pos_of_nonneg_of_pos (add_nonneg toll_nn fare_nn) zero_lt_one
  let ξ := (ε/2)/C
  have v : 0 < ξ := by unfold ξ;positivity
  have z : C*ξ=ε/2 := mul_div_cancel₀ _ c.ne'
  have a := (tol_zero v).eventually (ge_mem_nhds (show 0 < ε/2 by positivity))
  refine ⟨ξ,v,?_⟩
  filter_upwards [ready v, a.filter_mono (show EvenLarge ≤ atTop from inf_le_left)] with N r g
  refine ⟨r,?_⟩
  unfold overall
  unfold C at z
  linarith only [g,z,v]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem upper (h : Ceiling) : Upper mainOff 1.00934 := by
  intro ε e
  obtain ⟨ξ,q,t⟩ := choose e
  filter_upwards [t] with N g
  exact (g.1.cross_bound q).trans (add_le_add (h _ (valid _)) g.2)

end
end R124.Paper.Tower
end

-- R124Port.TowerResult
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem near_total (h : Ceiling) (e : 0 < ε) :
    ∃ S, extra S ∧ ∀ᶠ N in EvenLarge, ∀ r, Step N r →
      |agg N r - total (stage S) (some (N-r))| ≤ ε := by
  have u : 0 < ε/2 := by positivity
  obtain ⟨S,t,r⟩ := near_sup h u
  obtain ⟨ξ,z,f⟩ := choose u
  refine ⟨S,t,?_⟩
  filter_upwards [f,(contains_all t z).filter_mono (show EvenLarge ≤ atTop from inf_le_left)]
    with N g v k x
  have a := (g.1.agg z x).trans g.2
  have b := r (pool N ξ) (valid _) v (some (N-k))
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (add_halves ε))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem near_corr [NeZero q] (x : Step N r)
    (h : |agg N r - total q (some (N-r))| ≤ ε) :
    |agg N r - corr (profile q) ((N:ZMod q)-r)| ≤ ε := by
  have t : r ≤ N := le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)) x.small
  simpa only [total,turn,Nat.cast_sub t,corr] using h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem finite_local (h : Ceiling) : Center.FiniteLocal := by
  intro ε e
  obtain ⟨S,z,t⟩ := near_total h e
  refine ⟨stage S,inferInstance,core_dvd S,?_,?_⟩
  · have v := h S z
    have a : (∑ x, profile (stage S) x ^ 2)/(stage S:ℝ) ≤ 1.00934 := by
      simpa only [total,turn,sq] using v
    exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))).mp
      (a.trans (le_add_of_nonneg_right e.le))
  have m : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [t,(eventually_ge_atTop 2).filter_mono m,
    (cutoff_tendsto.eventually_gt_atTop 0).filter_mono m] with N y s v
  constructor
  · have r := (abs_le.mp (near_corr (step_zero _) (y _ (step_zero N)))).2
    rw [Nat.cast_zero,sub_zero] at r
    exact sub_le_iff_le_add'.mp r
  have a (k) (w : k ∈ box (cutoff N)) :
      |agg N (2^k)-corr (profile (stage S)) ((N : ZMod (stage S))-2^k)| ≤ ε := by
    have q := near_corr (step_pow s w) (y _ (step_pow s w))
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using q
  have b := (abs_le.mp (avg_sub (f:=fun k => agg N (2^k))
    (g:=fun k => corr (profile (stage S)) ((N : ZMod (stage S))-2^k)) v a)).1
  rw [agg_three] at b
  change -ε ≤ main₃ N - corr3 (profile (stage S)) N (cutoff N) at b
  linarith only [b]

open Model
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
structure Remaining : Prop where
  periodic : Ceiling
  diagonal : momentD W weight ≤ 1.32
  numbers : ∀ u ∈ models, Subtable.small u.pos = true → Rough.RangeTest u

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4800 in
theorem finish (hg : Center.PrimitiveGRH) (h : Remaining) : Existence :=
  Ray.Slab.Panel.finish hg ⟨finite_local h.periodic,h.diagonal,upper h.periodic,h.numbers⟩

end
end R124.Paper.Tower
end

-- R124Port.MeterResult
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem core_totient : (23205:ℕ).totient = 9216 := core_size.trans units_size

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem table_exact : (μNum,dNum) = (sumFirst,sumSecond) :=
  (table_eq items_ok code_ok (length_ok.trans units_size.symm)).trans together

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem first_exact : μNum = sumFirst := (Prod.mk.inj table_exact).1
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem second_exact : dNum = sumSecond := (Prod.mk.inj table_exact).2

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem first_pos : 0 < μNum := first_exact.symm ▸ (by decide +kernel : 0 < sumFirst)

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem diagonal : momentD W weight ≤ 1.32 := by
  apply d_from_integers first_pos
  rw [core_totient,first_exact,second_exact]
  decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem sharp_diagonal :
    1.3195779652 < momentD W weight ∧ momentD W weight < 1.3195779653 := by
  rw [positive_equation first_pos,core_totient,first_exact,second_exact]
  norm_num [sumFirst,sumSecond]

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem sharp_mean_aux {x : ℝ} (h : factor*x = (μNum:ℝ)/(23205:ℕ).totient) :
    0.926 < x ∧ x < 0.928 := by
  rw [first_exact,core_totient,factor] at h
  norm_num [sumFirst,scale] at h
  constructor <;> linarith only [h]

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem sharp_mean : 0.926 < normalizer ∧ normalizer < 0.928 := sharp_mean_aux first_ident

open Model

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
theorem finish (hg : PrimitiveGRH) (h : Tower.Ceiling)
    (test : ∀ u ∈ models, Subtable.small u.pos = true → Rough.RangeTest u) : Existence :=
  Tower.finish hg ⟨h,diagonal,test⟩

end
end R124.Paper.Moment
end

-- R124Port.LaneCore
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

variable {vs : List ℕ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def rowValue (k i : ℕ) :=
  if k % 24 ∈ indices (i+1) then
    (momentLine (mixFor (k % 24) (indices (i+1))) (chosen (i+1)).base axes
      (chosen (i+1)).coef k).2 else 0

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def rowPrice (s : ℕ) (w : Bundle) (i : ℕ) :=
  if s % 24 ∈ indices (i+1) then partPrice (s % 24) w (indices (i+1)) (chosen (i+1)) else 0

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def rowSum (k : ℕ) := ∑ i ∈ units 23205, rowValue k i

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem bill_row (i s vs) :
    bill (fun k => rowValue k i) s vs ≤ rowPrice s (receipts s vs) i := by
  rw [rowPrice]
  split
  next h =>
    refine le_trans ?_ (lane_bound _ _ _ (chosen (i+1)))
    apply bill_le
    intro k e
    simp only [rowValue,e,ite_eq_left h,le_refl]
  next h =>
    refine le_trans (b:=bill (fun _ => 0) s vs) ?_ (by simp [bill_const])
    apply bill_le
    intro k e
    simp only [rowValue,e,ite_eq_right h,le_refl]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem bill_over (s vs) (S : Finset ℕ) (G : ℕ → ℕ → ℕ) :
    bill (fun k => ∑ i ∈ S, G k i) s vs = ∑ i ∈ S, bill (fun k => G k i) s vs := by
  induction vs generalizing s with
  | nil => simp [bill]
  | cons v vs ih =>
    rw [bill,ih,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [bill]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem compute_correct (s w x R) :
    computeLine s w (active x) R = partPrice s w (indices x) R := by
  simp only [computeLine,partPrice,atG_eq,hit_eq,pairs_eq,active_length]
  rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem row_price_eq {t : GroupRow} (h : t.ok = true) (v : i ∈ t.coords) (s w) :
    rowPrice s w i = price s w t := by
  simp only [GroupRow.ok,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have g := h.2 i v
  have p : chosen (t.rep+1) = chosen (i+1) := chosen_ext (h.1.trans g.symm)
  have q : (active (i+1)).contains (s % 24) = true ↔ s % 24 ∈ indices (i+1) := by
    rw [← active_set]
    simp only [List.contains_iff_mem,List.mem_toFinset]
  simp only [rowPrice,price,GroupRow.coefficients,p,←g,q,compute_correct]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem lane_sum (s w rows) :
    lanePrice s w rows = (rows.map fun u => u.coords.length*price s w u).sum := by
  induction rows <;> simp [lanePrice, *]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem lane_bound_all (s vs) :
    bill rowSum s vs ≤ lanePrice s (receipts s vs) items := by
  unfold rowSum
  rw [bill_over]
  refine (sum_le_sum (fun i _ => bill_row i s vs)).trans_eq ?_
  have n := no_repeat code_ok (length_ok.trans units_size.symm)
  rw [←same_units code_ok,List.sum_toFinset _ n,lane_sum]
  exact grouped_sum items_ok (fun _ h _ v => row_price_eq h v _ _)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem lane_flat (s w) (rows : List (List GroupRow)) :
    lanePrice s w rows.flatten = (rows.map (lanePrice s w)).sum := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons,List.map_cons,List.sum_cons,←ih]
    simp only [lane_sum,List.map_append,List.sum_append]

end
end R124.Paper.Moment
end

-- R124Port.WaveTriangle
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem one_range (L) (f : ℕ → ℝ) : (∑ k ∈ box L, f k) =
    ∑ k ∈ range L, f (k+1) := by
  have a : box L = Ico 1 (L+1) := by ext;simp [box]
  rw [a,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [add_comm 1]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem box_step (L) (f : ℕ → ℝ) :
    (∑ i ∈ box (L+1), f i) = (∑ i ∈ box L, f i)+f (L+1) :=
  sum_Icc_succ_top (by omega) _

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem range_move (M) (f : ℕ → ℝ) :
    (∑ k ∈ range M, f (k+1))+f 0 =
      (∑ k ∈ range M, f k)+f M := by
  rw [←sum_range_succ,sum_range_succ' f M]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem box_move (M) {f : ℕ → ℝ} (h : ∀ i, f (i+M) = f i) :
    (∑ k ∈ box M, f (k+1)) = ∑ k ∈ box M, f k := by
  rw [one_range,one_range]
  have r := range_move M (fun k => f (k+1))
  rw [zero_add,add_comm M 1,h] at r
  exact add_right_cancel r

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
structure Stationary (G : ℕ → ℕ → ℝ) : Prop where
  swap : ∀ i j, G i j = G j i
  shift : ∀ i j, G (i+1) (j+1) = G i j

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem Stationary.move (h : Stationary G) (i j k) : G (i+k) (j+k) = G i j := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h.shift _ _).trans ih

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem Stationary.upper (h : Stationary G) (u : i ≤ j) : G i j = G 0 (j-i) := by
  simpa only [zero_add,Nat.sub_add_cancel u] using h.move 0 (j-i) i

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem Stationary.fixed (h : Stationary G) (x : ∀ i j, G i (j+M) = G i j)
    (i : ℕ) : avg M (G i) = avg M (G 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih,avg,avg,←box_move M (x (i+1))]
    simp only [h.shift]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem Stationary.last (h : Stationary G) (n : ℕ) :
    (∑ i ∈ box n, G i (n+1)) = ∑ i ∈ box n, G 0 i := by
  rw [one_range,one_range,←sum_range_reflect (fun k => G 0 (k+1)) n]
  refine sum_congr rfl fun i hi => ?_
  have q := mem_range.mp hi
  rw [h.upper (by omega), show n+1-(i+1) = n-1-i+1 by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def weighted (L) (f : ℕ → ℝ) := ∑ i ∈ box L, ((L:ℝ)-i)*f i
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def taper (L) (f : ℕ → ℝ) := 2*weighted L f/(L:ℝ)^2

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem weighted_succ (L) (f : ℕ → ℝ) : weighted (L+1) f =
    weighted L f + ∑ k ∈ box L, f k := by
  rw [weighted,box_step,sub_self,zero_mul,add_zero,weighted,←sum_add_distrib]
  exact sum_congr rfl fun k _ => by push_cast;ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem Stationary.triangle (h : Stationary G) (L) :
    (∑ i ∈ box L, ∑ j ∈ box L, G i j) = L*G 0 0 + 2*weighted L (G 0) := by
  induction L with
  | zero => simp [box,weighted]
  | succ L ih =>
    rw [box_step,box_step]
    have u : (∑ i ∈ box L, ∑ j ∈ box (L+1), G i j) =
        (∑ i ∈ box L, ∑ j ∈ box L, G i j)+∑ i ∈ box L, G 0 i := by
      simp_rw [box_step]
      rw [sum_add_distrib,h.last]
    have t : (∑ j ∈ box L, G (L+1) j) = ∑ j ∈ box L, G 0 j :=
      (sum_congr rfl (fun i _ => h.swap _ i)).trans (h.last L)
    rw [u,t,h.upper (le_refl (L+1)),Nat.sub_self,ih,weighted_succ,Nat.cast_add,Nat.cast_one]
    ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem Stationary.short (h : Stationary G) (p : 0 < L) :
    avg L (fun i => avg L (G i)) = G 0 0/L + taper L (G 0) := by
  simp only [avg, ←sum_div,h.triangle]
  have b := Nat.cast_pos (α:=ℝ) |>.mpr p
  unfold taper
  field_simp

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem taper_mono {g : ℕ → ℝ} (h : ∀ i ∈ box L, f i ≤ g i) :
    taper L f ≤ taper L g := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun i q => mul_le_mul_of_nonneg_left (h i q)
    (sub_nonneg.mpr (Nat.cast_le.mpr (mem_Icc.mp q).2))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem taper_nn (h : ∀ i, 0 ≤ f i) (L) : 0 ≤ taper L f := by
  simpa [taper,weighted] using taper_mono (L:=L) (f:=fun _ => 0) (g:=f) (fun i _ => h i)

end
end R124.Paper.Wave
end

-- R124Port.WaveProjection
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def pairAvg (m n : ℕ) (G : ℕ → ℕ → ℝ) := avg m (fun i => avg n (G i))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem fixed_avg (m : ℕ) (h : 0 < m) (x : ℝ) :
    avg m (fun _ => x) = x := by
  simp only [avg,sum_const,nsmul_eq_mul,card_box]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr h).ne'

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem Stationary.same (h : Stationary G) (x : ∀ i j, G i (j+M) = G i j)
    (p : 0 < L) : pairAvg L M G = avg M (G 0) := by
  simp only [pairAvg,h.fixed x,fixed_avg _ p]

variable {α : Type*}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def vec (D : Finset α) (F : ℕ → α → ℝ) (i j) := (∑ x ∈ D, F i x*F j x)/W
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def mid (F : ℕ → α → ℝ) (m : ℕ) (x : α) := avg m (fun i => F i x)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem pair_vec (D : Finset α) (F : ℕ → α → ℝ) (m n) :
    pairAvg m n (vec D F) = (∑ x ∈ D, mid F m x * mid F n x)/W := by
  unfold pairAvg vec mid avg
  simp_rw [←sum_div]
  conv_lhs =>
    arg 1;arg 1;arg 1;arg 2;ext i
    rw [sum_comm]
  rw [sum_comm]
  simp_rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [←sum_div,←mul_sum,←sum_mul]
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem cross (D : Finset α) (F : ℕ → α → ℝ) (L M) :
    2*pairAvg L M (vec D F) ≤ pairAvg L L (vec D F)+pairAvg M M (vec D F) := by
  rw [pair_vec,pair_vec,pair_vec,←add_div,←mul_div_assoc,mul_sum,←sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => by
    nlinarith only [sq_nonneg (mid F L x - mid F M x)]) (Nat.cast_nonneg _)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem Stationary.energy {D : Finset α} {F : ℕ → α → ℝ}
    (h : Stationary G) (x : ∀ i j, G i (j+M) = G i j)
    (p : 0 < L) (z : 0 < M) (e : G = vec D F) :
    pairAvg M M G ≤ pairAvg L L G := by
  have q : 2*pairAvg L M G ≤ pairAvg L L G + pairAvg M M G :=
    e.symm ▸ cross D F L M
  rw [h.same x p,h.same x z] at q
  rw [h.same x z];linarith only [q]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem prod_two : IsUnit (2:ZMod W) := by
  simpa using (ZMod.isUnit_iff_coprime _ _).mpr W_odd

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem col_shift (i : ℕ) (x : ZMod W) : col (i+1) (2*x) = col i x := by
  have y : weight (2*x).val = weight (2^1*x.val) := by
    apply weight_period
    rw [←ZMod.natCast_eq_natCast_iff]
    simp only [ZMod.natCast_zmod_val,Nat.cast_mul,Nat.cast_ofNat,pow_one]
  rw [col,y,col]
  rw [show weight (2^1*x.val) = weight x.val by rw [weight,weight,Moment.raw_mul]]
  rw [pow_succ',←mul_sub]
  simp only [air,IsUnit.mul_iff,prod_two,true_and]
  split <;> simp_all only

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem base_stat : Stationary (entry W none) := by
  refine ⟨switch none,fun i j => ?_⟩
  have e : ∀ x : ZMod W, (prod_two.unit.mulLeft x : ZMod W) = 2*x :=
    fun x => by simp
  simp only [entry,turn]
  rw [←Equiv.sum_comp prod_two.unit.mulLeft (fun x : ZMod W => col (i+1) x*col (j+1) x)]
  simp only [e,col_shift]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def congr (r i j : ℕ) : ℝ := if i ≡ j [MOD r] then entry W none i j else 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem balanced (r) : Stationary (congr r) := by
  constructor
  · intro i j
    by_cases g : i ≡ j [MOD r]
    · simp only [congr,g,g.symm,ite_true,base_stat.swap i j]
    have y : ¬j ≡ i [MOD r] := fun t => g t.symm
    simp only [congr,g,y,ite_false]
  intro i j
  simp only [congr,Nat.ModEq.add_iff_right (Nat.ModEq.refl (n:=r) 1),base_stat.shift]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem repeats (d : W.totient ∣ M) (b : r ∣ M) (i j) :
    congr r i (j+M) = congr r i j := by
  have t (m : ℕ) (w : m ∣ M) : j+M ≡ j [MOD m] := by
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr w).add_left j
  have h := t r b
  have u : (i ≡ j+M [MOD r]) ↔ (i ≡ j [MOD r]) := ⟨fun q => q.trans h,fun q => q.trans h.symm⟩
  simp only [congr,base_period none i (t _ d),u]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def stripe (r i : ℕ) (v : ZMod W × ℕ) :=
  if i % r = v.2 then col i v.1 else 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem vec_eq (hr : 0 < r) :
    congr r = vec (univ ×ˢ range r) (stripe r) := by
  funext i j
  rw [vec,sum_product]
  have t (x : ZMod W) :
      (∑ k ∈ range r, stripe r i (x,k)*stripe r j (x,k)) =
        if i ≡ j [MOD r] then col i x*col j x else 0 := by
    rw [sum_eq_single_of_mem _ (mem_range.mpr (Nat.mod_lt i hr))]
    · simp only [stripe,ite_true,mul_ite,mul_zero,Nat.ModEq,eq_comm (a:=j % r) (b:=i % r)]
      split <;> simp_all only [ite_true,ite_false]
    intro k _ e
    simp [stripe,Ne.symm e]
  simp only [t]
  by_cases h : i ≡ j [MOD r]
  · simp only [h,ite_true,congr,entry,turn]
  simp [congr,h]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem unit_energy (p : 0 < L) (z : 0 < M) (d : W.totient ∣ M) (b : r ∣ M) :
    pairAvg M M (congr r) ≤ pairAvg L L (congr r) :=
  (balanced r).energy (repeats d b) p z (vec_eq (Nat.pos_of_dvd_of_pos b z))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem base_square (i j) : entry W none i j ≤ entry W none 0 0 := by
  have w (k) : entry W none k k = entry W none 0 0 := by
    rw [base_stat.upper (le_refl k),Nat.sub_self]
  have t : 2*entry W none i j ≤ entry W none i i+entry W none j j := by
    simp only [entry,turn,←mul_div_assoc,←add_div,mul_sum,←sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => by
      nlinarith only [sq_nonneg (col i x - col j x)]) (Nat.cast_nonneg _)
  linarith only [t,w i,w j]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem peak_avg (z : 0 < M) (d : W.totient ∣ M) (b : r ∣ M) :
    pairAvg M M (congr r) ≤ entry W none 0 0/r := by
  rw [(balanced r).same (repeats d b) z,avg,one_range]
  have e (k : ℕ) : congr r 0 (k+1) ≤ if r ∣ k+1 then entry W none 0 0 else 0 := by
    have w : (0 ≡ k+1 [MOD r]) ↔ r ∣ k+1 :=
      ⟨fun h => Nat.modEq_zero_iff_dvd.mp h.symm,fun h => (Nat.modEq_zero_iff_dvd.mpr h).symm⟩
    simp only [congr,w]
    split
    · exact base_square _ _
    exact le_rfl
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=range M) (fun i _ => e i))
    (Nat.cast_nonneg M)).trans_eq ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples,Nat.cast_div_charZero b]
  have a := Nat.cast_pos (α:=ℝ) |>.mpr z
  have y := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.pos_of_dvd_of_pos b z)
  field_simp

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem residue_mean (p : 0 < L) (z : 0 < M) (d : W.totient ∣ M) (b : r ∣ M) :
    pairAvg M M (congr r) ≤ entry W none 0 0/(max L r:ℕ)+taper L (congr r 0) := by
  rcases le_total r L with t|t
  · rw [max_eq_left t]
    have g := (balanced r).short p
    have a : congr r 0 0 = entry W none 0 0 := by rw [congr,ite_eq_left (Nat.ModEq.refl 0)]
    rw [a] at g
    exact (unit_energy p z d b).trans_eq g
  rw [max_eq_right t]
  refine (peak_avg z d b).trans (le_add_of_nonneg_right (taper_nn (fun i => ?_) _))
  rw [congr];split;exact entry_nn _ _ _;exact le_rfl

end
end R124.Paper.Wave
end

-- R124Port.WaveOrders
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def ord (p : ℕ) := orderOf (2:ZMod p)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def span (S : Finset ℕ) := S.lcm ord
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def fee (p : ℕ) := 1/((p:ℝ)-2)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def cost (U : Finset ℕ) := ∏ p ∈ U, fee p
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def charge (S : Finset ℕ) := ∏ p ∈ S, (1+fee p)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def marked (S : Finset ℕ) (k : ℕ) := charge (S.filter (fun p => ord p ∣ k))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ord_period (h : p.Prime) (u : 2 < p) : ord p ∣ p.totient :=
  orderOf_dvd_of_pow_eq_one (two_period ((Nat.coprime_primes Nat.prime_two h).mpr u.ne))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ord_pos (h : p.Prime) (u : 2 < p) : 0 < ord p :=
  Nat.pos_of_dvd_of_pos (ord_period h u) (Nat.totient_pos.mpr h.pos)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ord_equal (h : p.Prime) (u : 2 < p) (i j) :
    hit none p i j ↔ i ≡ j [MOD ord p] := by
  have e : IsOfFinOrder (2:ZMod p) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p.totient,Nat.totient_pos.mpr h.pos,two_period ((Nat.coprime_primes Nat.prime_two h).mpr u.ne)⟩
  exact e.pow_eq_pow_iff_modEq

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem mersenne (k : ℕ) : ord p ∣ k ↔ p ∣ 2^k-1 := by
  have u : 1 ≤ (2:ℕ)^k := Nat.one_le_pow k _ (by decide)
  rw [ord,orderOf_dvd_iff_pow_eq_one,←Nat.modEq_iff_dvd' u,←ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,eq_comm (a:=(1:ZMod p))]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem span_iff (S : Finset ℕ) (i j) :
    i ≡ j [MOD span S] ↔ ∀ p ∈ S, i ≡ j [MOD ord p] := by
  rcases le_total i j with h|h
  · simp only [Nat.modEq_iff_dvd' h,span,Finset.lcm_dvd_iff]
  have t (r : ℕ) : i ≡ j [MOD r] ↔ r ∣ i-j :=
    ⟨fun w => (Nat.modEq_iff_dvd' h).mp w.symm,fun w => ((Nat.modEq_iff_dvd' h).mpr w).symm⟩
  simp only [t,span,Finset.lcm_dvd_iff]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem span_phase (e : extra S) (u : U ⊆ S) : span U ∣ (stage S).totient :=
  lcm_dvd (fun p h => (ord_period (e p (u h)).1 (e p (u h)).2.1).trans
    (Nat.totient_dvd_of_dvd (e.contains (u h))))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem span_pos (e : extra U) : 0 < span U :=
  Nat.pos_of_dvd_of_pos (span_phase e (Subset.refl U)) (Nat.totient_pos.mpr (NeZero.pos _))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem fee_nn (h : 2 < p) : 0 ≤ fee p :=
  one_div_nonneg.mpr (sub_nonneg.mpr (Nat.ofNat_le_cast.mpr h.le))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem cost_nn (e : extra S) : 0 ≤ cost S :=
  prod_nonneg fun p h => fee_nn (e p h).2.1

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem charge_pos (e : extra S) : 0 < charge S :=
  prod_pos fun p h => add_pos_of_pos_of_nonneg one_pos (fee_nn (e p h).2.1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem charged (e : extra S) (u : U ⊆ S) : charge U ≤ charge S :=
  prod_le_prod_of_subset_of_one_le₀ u (fun p h => add_nonneg zero_le_one
    (fee_nn (e p (u h)).2.1)) (fun p h _ => le_add_of_nonneg_right (fee_nn (e p h).2.1))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def bonus (p i j : ℕ) := if i ≡ j [MOD ord p] then fee p else 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem factor_cover (h : p.Prime) (u : 2 < p) (i j) :
    0 ≤ liftFactor p (hit none p i j) ∧
    liftFactor p (hit none p i j) ≤ 1+bonus p i j := by
  have a : (2:ℝ) < p := by exact_mod_cast u
  have x : 0 < (p:ℝ)-1 := by linarith
  have y : 0 < (p:ℝ)-2 := by linarith
  rw [liftFactor,bonus]
  by_cases t : hit none p i j
  · rw [Euler.mark_true t,ite_eq_left ((ord_equal h u i j).mp t)]
    unfold fee
    constructor
    · positivity
    field_simp
    nlinarith
  rw [Euler.mark_false t,ite_eq_right (mt (ord_equal h u i j).mpr t),add_zero,add_zero]
  constructor
  · positivity
  rw [div_le_iff₀ (sq_pos_of_pos x)]
  nlinarith

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def amp (S : Finset ℕ) (i j) := entry W none i j * ∏ p ∈ S, (1+bonus p i j)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem entry_bound (e : extra S) (i j) :
    entry (stage S) none i j ≤ amp S i j := by
  rw [e.lift,amp,factors]
  apply mul_le_mul_of_nonneg_left _ (entry_nn _ _ _)
  exact prod_le_prod₀ (fun p h => (factor_cover (e p h).1 (e p h).2.1 i j).1)
    (fun p h => (factor_cover (e p h).1 (e p h).2.1 i j).2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem amp_expansion (S : Finset ℕ) (i j) :
    amp S i j = ∑ U ∈ S.powerset, cost U * congr (span U) i j := by
  rw [amp,prod_one_add,mul_sum]
  refine sum_congr rfl fun U _ => ?_
  simp only [bonus,prod_ite_zero,congr,span_iff,cost]
  split_ifs <;> simp [mul_comm]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem amp_one (S : Finset ℕ) (k) :
    amp S 0 k = entry W none 0 k * marked S k := by
  rw [amp,marked,charge,prod_filter]
  refine congrArg _ (prod_congr rfl fun p _ => ?_)
  have w : 0 ≡ k [MOD ord p] ↔ ord p ∣ k :=
    ⟨fun h => Nat.modEq_zero_iff_dvd.mp h.symm,fun h => (Nat.modEq_zero_iff_dvd.mpr h).symm⟩
  rw [bonus]
  by_cases z : ord p ∣ k
  · rw [ite_eq_left (w.mpr z),ite_eq_left z]
  rw [ite_eq_right (mt w.mp z),ite_eq_right z,add_zero]

end
end R124.Paper.Wave
end

-- R124Port.WaveAcross
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def diagonalCost (S : Finset ℕ) (L : ℕ) :=
  ∑ U ∈ S.powerset, cost U / (max L (span U):ℕ)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def pref (S : Finset ℕ) (n : ℕ) :=
  ∑ U ∈ S.powerset with span U ≤ n, cost U

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem pref_le (e : extra S) (n : ℕ) :
    pref S n ≤ charge (S.filter (fun p => ord p ≤ n)) := by
  rw [pref,charge,prod_one_add]
  apply sum_le_sum_of_subset_of_nonneg
  · intro U h
    obtain ⟨t,y⟩ := mem_filter.mp h
    have b := mem_powerset.mp t
    have f := span_pos (e.sub b)
    refine mem_powerset.mpr fun p x => mem_filter.mpr ⟨b x,?_⟩
    exact (Nat.le_of_dvd f (Finset.dvd_lcm x)).trans y
  intro U h _
  exact cost_nn (e.sub ((mem_powerset.mp h).trans (filter_subset _ _)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem cost_diff (S : Finset ℕ) (L : ℕ) :
    diagonalCost S L - diagonalCost S (L+1) =
    (1/(L:ℝ)-1/(↑L+1))*pref S L := by
  rw [diagonalCost,diagonalCost,←sum_sub_distrib,pref,sum_filter,mul_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases y : span U ≤ L
  · rw [ite_eq_left y,max_eq_left y,max_eq_left (Nat.le_succ_of_le y),Nat.cast_succ]
    ring
  rw [ite_eq_right y,max_eq_right (not_le.mp y).le,max_eq_right (not_le.mp y),mul_zero,sub_self]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def potential (n : ℕ) := (Real.log n+1)/n

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem price_step (p : 0 < n) :
    (1/(n:ℝ)-1/((n:ℝ)+1))*Real.log n ≤ potential n - potential (n+1) := by
  have a := Nat.cast_pos (α:=ℝ) |>.mpr p
  have b : 0 < (n:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne',show ((n:ℝ)+1)/n-1=1/n by field_simp;ring] at h
  have g := div_le_div_of_nonneg_right h b.le
  rw [potential,potential,Nat.cast_succ]
  field_simp at g ⊢
  linarith only [g]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem terminal_cost (e : extra S) (u : (stage S).totient ≤ M) :
    diagonalCost S M = pref S M / M := by
  have h (U) (a : U ∈ S.powerset) : span U ≤ M :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos _))
      (span_phase e (mem_powerset.mp a))).trans u
  rw [diagonalCost,pref,filter_true_of_mem h,sum_div]
  exact sum_congr rfl fun U a => by rw [max_eq_left (h _ a)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem diagonal_le (e : extra S) (p : 0 < L) (x : 0 ≤ A)
    (g : ∀ n ≥ L, pref S n ≤ A*Real.log n) :
    diagonalCost S L ≤ A*potential L := by
  let M := max L (stage S).totient
  have h : L ≤ M := le_max_left _ _
  have y (n : ℕ) (u : L ≤ n) :
      diagonalCost S n - diagonalCost S (n+1) ≤
        A*potential n - A*potential (n+1) := by
    have c := p.trans_le u
    have b := Nat.cast_pos (α:=ℝ) |>.mpr c
    have v := sub_nonneg.mpr (one_div_le_one_div_of_le b (le_add_of_nonneg_right zero_le_one))
    rw [cost_diff,←mul_sub]
    exact (mul_le_mul_of_nonneg_left (g n u) v).trans
      ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left (price_step c) x))
  have k := sum_le_sum (s:=Ico L M) (fun i hi => y i (mem_Ico.mp hi).1)
  have step (f : ℕ → ℝ) :
      (∑ i ∈ Ico L M, (f i-f (i+1))) = f L - f M := by
    have q := sum_Ico_sub (fun i => -f i) h
    simpa only [neg_sub_neg] using q
  rw [step (diagonalCost S),step (fun i => A*potential i)] at k
  have q : diagonalCost S M ≤ A*potential M := by
    rw [terminal_cost e (le_max_right _ _),potential,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (g _ h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) x)
  linarith only [k,q]

end
end R124.Paper.Wave
end

-- R124Port.WaveTotal
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem avg_le (h : ∀ i, f i ≤ g i) (n : ℕ) : avg n f ≤ avg n g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem avg_swap_sum {α : Type*} (z : Finset α) (c : α → ℝ)
    (v : α → ℕ → ℝ) (n : ℕ) :
    avg n (fun i => ∑ U ∈ z, c U * v U i) = ∑ U ∈ z, c U * avg n (v U) := by
  rw [avg,sum_comm,sum_div]
  simp only [←mul_sum,avg,mul_div_assoc]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem amp_pair (M) (S : Finset ℕ) :
    pairAvg M M (amp S) =
      ∑ U ∈ S.powerset, cost U*pairAvg M M (congr (span U)) := by
  have a (i) : avg M (amp S i) =
      ∑ U ∈ S.powerset, cost U * avg M (congr (span U) i) := by
    rw [←avg_swap_sum _ cost (fun U => congr (span U) i)]
    exact congrArg (avg M) (funext (amp_expansion S i))
  rw [pairAvg]
  simp only [a]
  exact avg_swap_sum _ cost (fun U i => avg M (congr (span U) i)) _

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem taper_amp (S : Finset ℕ) (L) :
    taper L (amp S 0) =
      ∑ U ∈ S.powerset, cost U*taper L (congr (span U) 0) := by
  have h (i) : ((L:ℝ)-i)*amp S 0 i =
      ∑ U ∈ S.powerset, cost U*(((L:ℝ)-i)*congr (span U) 0 i) := by
    rw [amp_expansion,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  simp only [taper,weighted,h]
  rw [sum_comm,mul_sum,sum_div]
  refine sum_congr rfl fun U _ => ?_
  rw [←mul_sum]
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem compression (e : extra S) (p : 0 < L) :
    total (stage S) none ≤
      entry W none 0 0 * diagonalCost S L +
        taper L (fun k => entry W none 0 k * marked S k) := by
  have positive := Nat.totient_pos.mpr (NeZero.pos (stage S))
  have core := Nat.totient_dvd_of_dvd (core_dvd S)
  have g : total (stage S) none ≤ pairAvg (stage S).totient (stage S).totient (amp S) := by
    rw [← total_mean]
    exact avg_le (fun i => avg_le (entry_bound e i) _) _
  refine g.trans ?_
  rw [amp_pair,← show amp S 0 = fun k => entry W none 0 k * marked S k from funext (amp_one S),
    taper_amp,diagonalCost,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun U h => ?_
  have a := mem_powerset.mp h
  refine (mul_le_mul_of_nonneg_left (residue_mean p positive core (span_phase e a))
    (cost_nn (e.sub a))).trans_eq ?_
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def window : ℕ := 65536
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def cutoffPrime : ℕ := 2097152
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def short (S : Finset ℕ) (k : ℕ) := marked (S.filter (· ≤ cutoffPrime)) k
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def correction (k : ℕ) := 1+(k:ℝ)/43974500

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem count_pos : 0 < window := by decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem budget (p : entry W none 0 0 ≤ 7.94) (e : extra S)
    (g : ∀ n ≥ window, pref S n ≤ 0.64*Real.log n) :
    entry W none 0 0 * diagonalCost S window ≤ 0.00095 := by
  have h := diagonal_le e count_pos (by norm_num : (0:ℝ) ≤ 0.64) g
  have a : Real.log window ≤ 11.2 := by
    rw [show (window:ℝ) = 2^16 by norm_num [window],Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have t : diagonalCost S window ≤ 0.64*((11.2+1)/65536) := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [potential,show (window:ℝ) = 65536 by norm_num [window]]
    exact div_le_div_of_nonneg_right (add_le_add_left a _) (by norm_num)
  rw [mul_comm]
  exact (mul_le_mul t p (entry_nn _ _ _) (by norm_num)).trans (by norm_num)

end
end R124.Paper.Wave
end

-- R124Port.WaveRadical
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

open Moment

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def component : List ℕ := [2,3,5,7,13,17] ++ axes.map Axis.p
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def ground := component.toFinset

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem quality : component.all (fun p => decide (p ≤ 1500)) = true := by
  decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def uniqueTest : List ℕ → Bool
  | [] => true
  | p::ps => ps.all (fun q => p != q) && uniqueTest ps

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem unique_ok {xs : List ℕ} (h : uniqueTest xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p xs ih =>
    simp only [uniqueTest,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun e => h.1 p e rfl,ih h.2⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem unique_ground : component.Nodup := unique_ok (by decide +kernel)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem product_eq : component.prod = 2*W := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ratio_lo : 12*(component.map fun p => p-1).prod ≤ component.prod := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ratio_hi : 100*component.prod ≤ 1201*(component.map fun p => p-1).prod := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem component_prime {rs : List Axis} (h : Moment.valid rs = true)
    {p : ℕ} (y : p ∈ rs.map Axis.p) : p.Prime := by
  induction rs with
  | nil => simp at y
  | cons a rs ih =>
    obtain ⟨u,_,r⟩ := valid_cons h
    rw [List.map_cons,List.mem_cons] at y
    rcases y with rfl|y
    · exact u.prime
    exact ih r y

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ground_ok : Euler.sound ground := by
  intro p h
  rcases List.mem_append.mp (List.mem_toFinset.mp h) with a|a
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  exact component_prime axes_checked a
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ground_size : ∀ p ∈ ground, p ≤ 1500 :=
  fun p h => (of_decide_eq_true (List.all_eq_true.mp quality p (List.mem_toFinset.mp h)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ground_eq : Euler.pack ground = 2*W := by
  rw [←product_eq,Euler.pack,ground,List.prod_toFinset _ unique_ground]
  exact congrArg List.prod (List.map_id _)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ground_mem : p ∈ ground ↔ p.Prime ∧ p ∣ 2*W := by
  rw [←ground_eq]
  conv_lhs => rw [←ground_ok.factors]
  exact ⟨fun h => ⟨Nat.prime_of_mem_primeFactors h,Nat.dvd_of_mem_primeFactors h⟩,
    fun h => Nat.mem_primeFactors.mpr ⟨h.1,h.2,ground_ok.pos.ne'⟩⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem tiny_ground : (List.range 491).all
    (fun p => decide (2 < p → ¬p.Coprime (2*W))) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem outside (e : extra S) (h : p ∈ S) : p ∉ ground := by
  obtain ⟨q,a,z⟩ := e p h
  intro t
  exact (q.dvd_mul.mp (ground_mem.mp t).2).elim (fun k => a.not_ge (Nat.le_of_dvd
    (by decide) k)) z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem large (e : extra S) (h : p ∈ S) : 491 ≤ p := by
  by_contra! t
  have y := e p h
  exact of_decide_eq_true (List.all_eq_true.mp tiny_ground p (List.mem_range.mpr t))
    y.2.1 (y.1.coprime_iff_not_dvd.mpr (fun u => outside e h (ground_mem.mpr ⟨y.1,u⟩)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem phi_product (e : Euler.sound S) :
    (Euler.pack S).totient = ∏ p ∈ S, (p-1) := by
  induction S using Finset.induction_on with
  | empty => simp [Euler.pack]
  | @insert p S g ih =>
    have x := e.sub (subset_insert p S)
    have y := e _ (mem_insert_self p S)
    rw [Euler.pack_insert g,Nat.totient_mul (x.coprime y g),Nat.totient_prime y,ih x,prod_insert g]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem phi_twice {w : ℕ} (t : Nat.Coprime 2 w) : (2*w).totient = w.totient := by
  rw [Nat.totient_mul t,Nat.totient_prime Nat.prime_two,show 2-1=(1:ℕ) by rfl, one_mul]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem phi_ground : W.totient = (component.map fun p => p-1).prod :=
  (phi_twice W_odd).symm.trans ((congrArg Nat.totient ground_eq.symm).trans
    ((phi_product ground_ok).trans (List.prod_toFinset _ unique_ground)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem upper_cap_aux {m n : ℕ} (a : 0 < n) (t : 100*(2*m) ≤ 1201*n) :
    (m:ℝ)/n ≤ 6.005 := by
  have u : (100:ℝ)*(2*m) ≤ 1201*n := by exact_mod_cast t
  rw [div_le_iff₀ (Nat.cast_pos.mpr a)]
  linarith only [u]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem upper_cap : cap W ≤ 6.005 := by
  apply upper_cap_aux Wφ
  rw [phi_ground,←product_eq]
  exact ratio_hi

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def primeFactor (p : ℕ) := (1-1/(p:ℝ))⁻¹
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem primeFactor_eq (h : p.Prime) : primeFactor p = (p:ℝ)/(↑(p-1:ℕ):ℝ) := by
  have a := Nat.cast_pos (α:=ℝ) |>.mpr h.pos
  rw [primeFactor,Nat.cast_sub h.one_lt.le,Nat.cast_one,
    show 1 - 1/(p:ℝ) = (p-1:ℝ)/p by field_simp,inv_div]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ground_fee_aux {xs : List ℕ} (u : xs.Nodup)
    (e : Euler.sound xs.toFinset) (z : 12*(xs.map fun p => p-1).prod ≤ xs.prod) :
    12 ≤ ∏ p ∈ xs.toFinset, primeFactor p := by
  rw [prod_congr rfl (fun p h => primeFactor_eq (e p h)),prod_div_distrib,
    ←Nat.cast_prod,←Nat.cast_prod]
  have a : 0 < ∏ p ∈ xs.toFinset, (p-1) :=
    prod_pos fun p h => Nat.sub_pos_of_lt (e p h).one_lt
  rw [le_div_iff₀ (Nat.cast_pos.mpr a),List.prod_toFinset _ u,List.prod_toFinset _ u,
    show (xs.map (fun p => p)) = xs from List.map_id _]
  exact_mod_cast z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ground_fee : 12 ≤ ∏ p ∈ ground, primeFactor p :=
  ground_fee_aux unique_ground ground_ok ratio_lo

end
end R124.Paper.Wave
end

-- R124Port.WaveZeta
-- Adapted from OrderCore in goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7.
-- Copyright 2026 Andrew D. Droll and contributors, goldbach-frontier, Apache-2.0.
-- New namespace and sharper prime sum by keeping the factorial rounding error.
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

open MeasureTheory

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma prod_one_add_le_exp (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ s, 0 ≤ f p) :
    (∏ p ∈ s, (1 + f p)) ≤ Real.exp (∑ p ∈ s, f p) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun p hp => by linarith [hf p hp])
    (fun p _ => by linarith [Real.add_one_le_exp (f p)])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma sum_telescope_le {s : Finset ℕ} {a : ℕ} {f g : ℕ → ℝ}
    (hs : ∀ j ∈ s, a ≤ j)
    (hf : ∀ j ∈ s, f j ≤ g j - g (j + 1))
    (hg : ∀ j ≥ a, 0 ≤ g j)
    (hg' : ∀ j ≥ a, g (j + 1) ≤ g j) :
    (∑ j ∈ s, f j) ≤ g a := by
  let b := max a (s.sup id + 1)
  have hab : a ≤ b := le_max_left _ _
  have hs' : s ⊆ Ico a b := by
    intro j hj
    have hle : j ≤ s.sup id := le_sup (f := id) hj
    exact mem_Ico.mpr ⟨hs j hj, (Nat.lt_succ_of_le hle).trans_le (le_max_right _ _)⟩
  calc
    (∑ j ∈ s, f j) ≤ ∑ j ∈ s, (g j - g (j + 1)) := sum_le_sum hf
    _ ≤ ∑ j ∈ Ico a b, (g j - g (j + 1)) :=
      sum_le_sum_of_subset_of_nonneg hs' fun j hj _ => sub_nonneg.mpr (hg' j (mem_Ico.mp hj).1)
    _ = g a - g b := by
      rw [sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub (fun i => g (a + i)) (b - a)
      have h' : a + (b - a) = b := by omega
      simpa [Nat.add_assoc, h', neg_sub] using congrArg Neg.neg h
    _ ≤ g a := sub_le_self _ (hg b hab)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma log_prime_product_le {s : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hs : s ⊆ n.primeFactors) :
    (∑ p ∈ s, Real.log p) ≤ Real.log n := by
  have hp (p : ℕ) (hp : p ∈ s) : 0 < p := (Nat.prime_of_mem_primeFactors (hs hp)).pos
  have h : (∏ p ∈ s, p) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hs).trans n.prod_primeFactors_dvd)
  rw [← Real.log_prod (fun p hp' => Nat.cast_ne_zero.mpr (hp p hp').ne'), ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos hp) (by exact_mod_cast h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma prime_count_log_le {s : Finset ℕ} {n : ℕ} {w : ℝ} (hn : n ≠ 0)
    (hs : s ⊆ n.primeFactors) (hw : 0 < w) (hsw : ∀ p ∈ s, w ≤ (p : ℝ)) :
    (s.card : ℝ) * Real.log w ≤ Real.log n := by
  calc
    _ = ∑ _p ∈ s, Real.log w := by simp
    _ ≤ ∑ p ∈ s, Real.log p :=
      sum_le_sum fun p hp => Real.log_le_log hw (hsw p hp)
    _ ≤ _ := log_prime_product_le hn hs

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
private lemma log_over_prime_le {s : Finset ℕ} {w : ℕ} (hw : 1 ≤ w)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ w) :
    (∑ p ∈ s, Real.log p / (p : ℝ)) ≤ Real.log w + 1.4 := by
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hsub : s ⊆ w.factorial.primeFactors := by
    intro p hp
    obtain ⟨hprime, hle⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_factorial hprime.pos hle,
      Nat.factorial_ne_zero w⟩
  have hd (p : ℕ) (hp : p ∈ s) :
      (w : ℝ) * (Real.log p / (p : ℝ)) ≤
        ((w.factorial.factorization p : ℕ) : ℝ) * Real.log p + Real.log p := by
    obtain ⟨hprime, hpw⟩ := hs p hp
    have hpf : w / p ≤ w.factorial.factorization p := by
      rw [Nat.factorization_factorial hprime (b := Nat.log p w + 2) (by omega)]
      have hmem : 1 ∈ Ico 1 (Nat.log p w + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa using (single_le_sum (f := fun i => w / p ^ i) (fun i _ => Nat.zero_le _) hmem)
    have hwp : w ≤ (w.factorial.factorization p + 1) * p := by
      have hm := Nat.div_add_mod w p
      have hmod := Nat.mod_lt w hprime.pos
      nlinarith
    have t : (w:ℝ) / p ≤ (w.factorial.factorization p : ℝ) + 1 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hprime.pos)]
      exact_mod_cast hwp
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have e := mul_le_mul_of_nonneg_right t hlog
    rw [add_mul,one_mul] at e
    exact le_trans (le_of_eq (by ring)) e
  have hfac : Real.log (w.factorial : ℝ) =
      ∑ p ∈ w.factorial.primeFactors, (w.factorial.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero w)]
    rw [Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hlogfac : Real.log (w.factorial : ℝ) ≤ (w : ℝ) * Real.log w := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Real.log_prod]
    · calc
        _ ≤ ∑ _j ∈ range w, Real.log w := by
          apply sum_le_sum fun j hj => Real.log_le_log (by positivity) ?_
          exact_mod_cast (show j + 1 ≤ w from mem_range.mp hj)
        _ = _ := by simp
    · intro j _
      positivity
  have hnon (p : ℕ) (hp : p ∈ w.factorial.primeFactors) :
      0 ≤ (w.factorial.factorization p : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
  have b : (∑ p ∈ s, Real.log p) ≤ 1.4 * (w:ℝ) := by
    have z := Chebyshev.theta_le_log4_mul_x hw'.le
    rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast] at z
    have x : Real.log 4 ≤ 1.4 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
      linarith only [Real.log_two_lt_d9]
    refine le_trans ?_ (z.trans (mul_le_mul_of_nonneg_right x hw'.le))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p u _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp u).2.one_lt.le))
    exact fun p u => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(hs p u).2⟩,(hs p u).1⟩
  have y := sum_le_sum hd
  rw [←mul_sum,sum_add_distrib] at y
  have r := (sum_le_sum_of_subset_of_nonneg hsub (fun p t _ => hnon p t)).trans
    (hfac.symm.le.trans hlogfac)
  exact (mul_le_mul_iff_right₀ hw').mp (y.trans ((add_le_add r b).trans_eq (by ring)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma log_over_gap_le {s : Finset ℕ} {w : ℕ} (hw : 1 ≤ w)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ w) :
    (∑ p ∈ s, Real.log p / ((p : ℝ) - 1)) ≤ Real.log w + 1.4 + 2 := by
  let g : ℕ → ℝ := fun j => (2 + Real.log j) / (j : ℝ)
  have hstep (j : ℕ) (hj : 1 ≤ j) :
      Real.log (j + 1 : ℕ) / (((j + 1 : ℕ) : ℝ) * (j : ℝ)) ≤ g j - g (j + 1) := by
    have hpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have he := Real.log_le_sub_one_of_pos (div_pos (show 0 < (j : ℝ) + 1 by positivity) hpos)
    rw [Real.log_div (by positivity : (j : ℝ) + 1 ≠ 0) hpos.ne'] at he
    have ha : Real.log ((j : ℝ) + 1) - Real.log j ≤ 1 / (j : ℝ) := by
      convert he using 1
      field_simp
      ring
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ (j : ℝ) + 1 by positivity)
    have hc : ((j : ℝ) + 1) * (1 / j) ≤ 2 := by
      have hrewrite : ((j : ℝ) + 1) * (1 / j) = 1 + 1 / j := by field_simp
      rw [hrewrite]
      linarith [div_le_one hpos |>.mpr hj']
    dsimp [g]
    push_cast
    field_simp [hpos, show 0 < (j : ℝ) + 1 by positivity]
    nlinarith
  have hsum : (∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 := by
    have hge (p : ℕ) (hp : p ∈ s) : 2 ≤ p := (hs p hp).1.two_le
    calc
      _ = ∑ j ∈ s.image (· - 1),
          Real.log (j + 1 : ℕ) / (((j + 1 : ℕ) : ℝ) * (j : ℝ)) := by
        rw [sum_image]
        · refine sum_congr rfl fun p hp => ?_
          rw [Nat.sub_add_cancel (show 1 ≤ p by have := hge p hp; omega),
            Nat.cast_sub (show 1 ≤ p by have := hge p hp; omega), Nat.cast_one]
        · intro p hp q hq h
          change p - 1 = q - 1 at h
          have := hge p hp
          have := hge q hq
          omega
      _ ≤ g 1 := by
        apply sum_telescope_le (g := g)
        · intro j hj
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
          have := hge p hp
          omega
        · intro j hj
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
          exact hstep _ (by have := hge p hp; omega)
        · intro j hj
          exact div_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hj : (1 : ℝ) ≤ j)])
            (Nat.cast_nonneg _)
        · intro j hj
          have hpos : 0 ≤ Real.log (j + 1 : ℕ) / (((j + 1 : ℕ) : ℝ) * (j : ℝ)) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j + 1 by omega))) (by positivity)
          exact sub_nonneg.mp (hpos.trans (hstep j hj))
      _ = 2 := by simp [g]
  have he (p : ℕ) (hp : p ∈ s) :
      Real.log p / ((p : ℝ) - 1) = Real.log p / (p : ℝ) +
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast (hs p hp).1.one_lt
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [sum_congr rfl he, sum_add_distrib]
  exact add_le_add (log_over_prime_le hw hs) hsum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma rpow_series_le (η : ℝ) (hη : 0 < η) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - η)) ≤ 1 + 1 / η := by
  have hα : (-1 - η : ℝ) < -1 := by linarith
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - η)) := Real.summable_nat_rpow.mpr hα
  have hi := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-1 - η)) 1
    (fun a ha b _ hab => Real.rpow_le_rpow_of_nonpos
      (show 0 < a by exact zero_lt_one.trans_le (by simpa using ha)) hab (by linarith))
    (integrableOn_Ioi_rpow_of_lt hα (by norm_num : (0 : ℝ) < (1 : ℕ)))
    (fun x hx => by
      have h : (1 : ℝ) < x := by simpa using hx
      exact Real.rpow_nonneg (zero_le_one.trans h.le) _)
  rw [integral_Ioi_rpow_of_lt hα (by norm_num : (0 : ℝ) < (1 : ℕ))] at hi
  have ht : (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-1 - η)) ≤ 1 / η := by
    simpa only [Nat.cast_one, Real.one_rpow, show (-1 - η + 1) = -η by ring,
      div_neg, neg_div, neg_neg] using hi
  have htail : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-1 - η)) :=
    hs.comp_injective Nat.succ_injective
  rw [hs.tsum_eq_zero_add, htail.tsum_eq_zero_add]
  simpa [Real.zero_rpow (show -1 - η ≠ 0 by linarith)] using add_le_add_left ht 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma finite_zeta_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {η : ℝ} (hη : 0 < η) :
    (∏ p ∈ s, (1 - (p : ℝ) ^ (-1 - η))⁻¹) ≤ 1 + 1 / η := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ) ^ (-1 - η)
    map_one' := by simp
    map_mul' := fun a b => by
      simp only [Nat.cast_mul]
      exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b) }
  have hsf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsf s
  rw [filter_true_of_mem hs] at he
  change (∏ p ∈ s, (1 - f p)⁻¹) ≤ _
  rw [he]
  exact (tsum_comp_le_tsum_of_inj hsf (fun _ => by exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    Subtype.val_injective).trans (rpow_series_le _ hη)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma inverse_factor_le {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    (1 - 1 / p)⁻¹ ≤ (1 - p ^ (-1 - η))⁻¹ * Real.exp (η * Real.log p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hb : 0 < 1 - p ^ (-1 - η) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
  have he : p ^ (-1 - η) = p⁻¹ * Real.exp (-(η * Real.log p)) := by
    rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    ring_nf
  have hfrac : (1 - p ^ (-1 - η)) / (1 - 1 / p) =
      1 + (1 - Real.exp (-(η * Real.log p))) / (p - 1) := by
    rw [he]
    field_simp [hp0.ne', (sub_pos.mpr hp).ne', ha.ne']
    ring
  calc
    _ = (1 - p ^ (-1 - η))⁻¹ * ((1 - p ^ (-1 - η)) / (1 - 1 / p)) := by
      field_simp [hb.ne', ha.ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
      rw [hfrac]
      have h := div_le_div_of_nonneg_right
        (show 1 - Real.exp (-(η * Real.log p)) ≤ η * Real.log p by
          linarith [Real.add_one_le_exp (-(η * Real.log p))]) (sub_nonneg.mpr hp.le)

      linarith [Real.add_one_le_exp (η * Real.log p / (p - 1))]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem primeFactor_nn (h : p.Prime) : 0 ≤ primeFactor p := by
  rw [primeFactor_eq h];positivity

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem log_cover (u : 0 < w) (h : ∀ p ∈ S, p.Prime ∧ p ≤ w)
    (x : 0 < Real.log w) :
    (∏ p ∈ S, primeFactor p) ≤
      (1+Real.log w)*Real.exp (1+3.4/Real.log w) := by
  let δ := 1/Real.log w
  have y : 0 < δ := by unfold δ;positivity
  have a := log_over_gap_le u h
  have v := finite_zeta_le (fun p hp => (h p hp).1) y
  have hh : 1+1/δ = 1+Real.log w := by simp [δ]
  have z : (∑ p ∈ S, δ * Real.log p/((p:ℝ)-1)) ≤ 1+3.4/Real.log w := by
    simp_rw [mul_div_assoc]
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left a y.le).trans_eq ?_
    unfold δ
    field_simp
    ring
  refine le_trans (b:=∏ p ∈ S, ((1-(p:ℝ)^(-1-δ))⁻¹ *
    Real.exp (δ * Real.log p/((p:ℝ)-1)))) ?_ ?_
  · exact prod_le_prod₀ (fun p t => primeFactor_nn (h p t).1)
      (fun p t => inverse_factor_le (by exact_mod_cast (h p t).1.one_lt) y)
  rw [prod_mul_distrib,←Real.exp_sum]
  refine mul_le_mul (v.trans_eq hh) (Real.exp_le_exp.mpr z)
    (Real.exp_pos _).le (by positivity)

end
end R124.Paper.Wave
end

-- R124Port.WaveGround
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def supplement (p : ℕ) := 1/((p:ℝ)*(p-2:ℝ))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem supplement_nn (q : 2 < p) : 0 ≤ supplement p :=
  one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.ofNat_le_cast.mpr q.le)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem supplement_sum (e : extra S) :
    (∑ p ∈ S, supplement p) ≤ 0.003 := by
  let g (j : ℕ) := 1/((j:ℝ)-2)
  have t := sum_telescope_le (g:=g) (f:=supplement) (a:=491) (fun _ h => large e h)
  refine (t ?_ ?_ ?_).trans (by norm_num [g])
  · intro p q
    have a : 491 ≤ (p:ℝ) := by exact_mod_cast large e q
    have x : 0 < (p:ℝ)-2 := by linarith
    have y : 0 < (p:ℝ)-1 := by linarith
    have z : 0 < (p:ℝ) := by linarith
    simp only [supplement,g,Nat.cast_succ,show (p:ℝ)+1-2=p-1 by ring]
    field_simp
    nlinarith
  · intro j t
    have r : 491 ≤ (j:ℝ) := by exact_mod_cast t
    exact one_div_nonneg.mpr (by linarith)
  intro j t
  have r : 491 ≤ (j:ℝ) := by exact_mod_cast t
  simp only [g,Nat.cast_succ]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem factor_identity (q : 2 < p) :
    1+fee p = primeFactor p * (1+supplement p) := by
  have x : (2:ℝ) < p := by exact_mod_cast q
  have a : 0 < (p:ℝ)-2 := by linarith
  have b : 0 < (p:ℝ)-1 := by linarith
  have c : 0 < (p:ℝ) := by linarith
  have y : 1-1/(p:ℝ) = ((p:ℝ)-1)/p := by field_simp
  rw [primeFactor,y,inv_div,fee,supplement]
  field_simp
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem cover_extra (e : extra S) (l : 1500 ≤ w) (v : ∀ p ∈ S, p ≤ w)
    (x : 0 < Real.log w) :
    12*charge S ≤ (1+Real.log w)*Real.exp (1+3.4/Real.log w+0.003) := by
  have y : Disjoint ground S := disjoint_left.mpr fun _ a h => outside e h a
  have b : ∀ p ∈ ground ∪ S, p.Prime ∧ p ≤ w := by
    intro p h
    rcases mem_union.mp h with t|t
    · exact ⟨ground_ok _ t,(ground_size _ t).trans l⟩
    exact ⟨(e p t).1,v p t⟩
  have g := log_cover (by omega : 0 < w) b x
  rw [prod_union y] at g
  have z := (prod_one_add_le_exp S supplement
    (fun p h => supplement_nn (e p h).2.1)).trans (Real.exp_le_exp.mpr (supplement_sum e))
  rw [charge,prod_congr rfl (fun p h => factor_identity (e p h).2.1),prod_mul_distrib,
    ←mul_assoc,Real.exp_add _ 0.003,←mul_assoc]
  refine mul_le_mul ((mul_le_mul_of_nonneg_right ground_fee ?_).trans g) z ?_ ?_
  · exact prod_nonneg fun p h => primeFactor_nn (e p h).1
  · exact prod_nonneg fun p h => add_nonneg zero_le_one (supplement_nn (e p h).2.1)
  positivity

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def mers (n : ℕ) := ∏ i ∈ box n, (2^i-1:ℕ)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem mpos (h : 0 < i) : 0 < 2^i-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) h.ne')
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem mers_pos (n) : 0 < mers n :=
  prod_pos fun _ h => mpos (mem_Icc.mp h).1

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem log_mers (n) : Real.log (mers n) ≤ ((n^2:ℕ):ℝ) := by
  rw [mers,Nat.cast_prod,Real.log_prod]
  · calc
      _ ≤ ∑ _ ∈ box n, (n:ℝ) := by
        refine sum_le_sum fun i h => ?_
        have p := (mem_Icc.mp h).1
        have a := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (mpos p))
          (Nat.cast_le.mpr (Nat.sub_le (2^i) 1))
        rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at a
        exact a.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _)
          (by linarith only [Real.log_two_lt_d9])).trans (Nat.cast_le.mpr (mem_Icc.mp h).2))
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_box,Nat.cast_pow,sq]
  exact fun i h => (Nat.cast_pos.mpr (mpos (mem_Icc.mp h).1)).ne'

end
end R124.Paper.Wave
end

-- R124Port.WaveGrowth
section
namespace R124.Paper.Wave
open Finset Local Center Tower
open scoped Classical R124.Paper.Tower
noncomputable section
variable {q d w a b c r s t p n m i j k l h L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {f g : ℕ → ℝ} {G : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem count_large (e : extra S) (u : 0 < n) (l : 0 < w)
    (z : ∀ p ∈ S, p ∣ n) (g : ∀ p ∈ S, w < p) :
    (#S:ℝ)*Real.log w ≤ Real.log n := by
  apply prime_count_log_le u.ne' _ (Nat.cast_pos.mpr l)
    (fun p h => Nat.cast_le.mpr (g p h).le)
  exact fun p h => Nat.mem_primeFactors.mpr ⟨(e p h).1,z p h,u.ne'⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem charges_big (e : extra S) (l : 4 ≤ w) (g : ∀ p ∈ S, w < p)
    (h : (#S:ℝ)*Real.log w ≤ w) (x : 0 < Real.log w) :
    charge S ≤ Real.exp (2/Real.log w) := by
  have a : (4:ℝ) ≤ w := by exact_mod_cast l
  refine (prod_one_add_le_exp S fee (fun p h => fee_nn (e p h).2.1)).trans
    (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ ∑ _ ∈ S, 2/(w:ℝ) := by
      refine sum_le_sum fun p u => ?_
      have q : (w:ℝ) < p := Nat.cast_lt.mpr (g p u)
      rw [fee,show 2/(w:ℝ) = 1/((w:ℝ)/2) by ring]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ ≤ 2/Real.log w := by
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_div_iff₀ (by linarith) x]
      linarith only [h]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem log_min (t : window ≤ n) : 11 ≤ Real.log n := by
  have a : (2:ℝ)^16 ≤ n := by
    exact_mod_cast (show 2^16 ≤ n from t)
  have z := Real.log_le_log (by positivity) a
  rw [Real.log_pow] at z
  norm_num at z
  linarith only [Real.log_two_gt_d9,z]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem exp_max : Real.exp (1.25:ℝ) ≤ 3.5 := by
  have y : Real.exp 1.25 ^ 4 ≤ (3.5:ℝ)^4 := by
    rw [←Real.exp_nat_mul,show ((4:ℕ):ℝ)*1.25=5 by norm_num,
      show (5:ℝ)=((5:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _).trans (by norm_num)
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : 4 ≠ 0)).mp y

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem small_charge (h : 11 ≤ x)
    (y : 12*A ≤ (1+2*x)*Real.exp (1+3.4/(2*x)+0.003))
    (z : B ≤ Real.exp (2/(2*x))) (nn : 0 ≤ B) :
    A*B ≤ 0.64*x := by
  have b := mul_le_mul y z nn (by positivity)
  rw [mul_assoc 12,mul_assoc,←Real.exp_add] at b
  have w : 1+3.4/(2*x)+0.003+2/(2*x) ≤ 1.25 := by
    field_simp
    linarith
  have d := b.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr w).trans exp_max)
    (by positivity))
  linarith only [d,h]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem growth (e : extra S) (t : window ≤ n) (u : ∀ p ∈ S, ord p ≤ n) :
    charge S ≤ 0.64*Real.log n := by
  let w := n^2
  let D := S.filter (fun p => p ≤ w)
  let E := S.filter (fun p => ¬p ≤ w)
  have z : w ≥ 1500 := by
    have : 65536 ≤ n := t
    unfold w;nlinarith
  have a : Real.log w = 2*Real.log n := by simp [w,Real.log_pow]
  have b : 0 < Real.log w := by rw [a];linarith only [log_min t]
  have f : extra E := e.sub (filter_subset _ _)
  have g : ∀ p ∈ E, w < p := fun _ h => not_le.mp (mem_filter.mp h).2
  have c : ∀ p ∈ E, p ∣ mers n := by
    intro p h
    have r := f p h
    have m : ord p ∈ box n := mem_Icc.mpr
      ⟨ord_pos r.1 r.2.1,u p (mem_filter.mp h).1⟩
    exact ((mersenne _).mp dvd_rfl).trans (dvd_prod_of_mem (fun i => (2^i-1:ℕ)) m)
  have v := (count_large f (mers_pos n) (by omega : 0 < w) c g).trans (log_mers n)
  have upp := charges_big f (by omega) g v b
  have low := cover_extra (e.sub (show D ⊆ S from filter_subset _ _)) z
    (fun p h => (mem_filter.mp h).2) b
  rw [a] at upp low
  have y : charge S = charge D*charge E :=
    (prod_filter_mul_prod_filter_not S (· ≤ w) (fun p => 1+fee p)).symm
  rw [y]
  exact small_charge (log_min t) low upp (charge_pos f).le

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem pref_growth (e : extra S) (n) (t : window ≤ n) :
    pref S n ≤ 0.64*Real.log n :=
  (pref_le e _).trans (growth (e.sub (filter_subset _ _)) t (fun _ h => (mem_filter.mp h).2))

end
end R124.Paper.Wave
end
