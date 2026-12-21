import Conjectures.Goldbach.LinnikThreeUnconditional.Basic03
import Conjectures.Goldbach.LinnikThreeUnconditional.Square01
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Conjectures.Goldbach.LinnikThreeUnconditional.Basic02
import Conjectures.Goldbach.LinnikThreeUnconditional.Arcs01
import Main

-- R124Port.EulerCRT
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

set_option maxHeartbeats 940000 in
structure Law (δ : ℕ → ℕ → ℝ) : Prop where
  periodic : ∀ {m x y : ℕ}, x ≡ y [MOD m] → δ m x = δ m y
  crt : ∀ {m n : ℕ}, m.Coprime n → ∀ x, δ (m*n) x = δ m x * δ n x

set_option maxHeartbeats 940000 in
theorem units_law : Law unitDensity := by
  constructor
  · intro m x y h
    have e : x.Coprime m ↔ y.Coprime m := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,h.gcd_eq]
    simp only [unitDensity,e]
  · intro m n c x
    simp only [unitDensity,Nat.coprime_mul_iff_right,Nat.totient_mul c,
      Nat.cast_mul]
    split_ifs <;> first | (exfalso; tauto) | ring

set_option maxHeartbeats 940000 in
theorem flat_law : Law flat :=
  ⟨fun _ => rfl,fun {_ _} _ _ => by simp [flat,mul_comm]⟩

set_option maxHeartbeats 940000 in
def mark (P : Prop) : ℝ := if P then 1 else 0

set_option maxHeartbeats 940000 in
theorem mark_true {P : Prop} (h : P) : mark P = 1 := by rw [mark,ite_eq_left h]
set_option maxHeartbeats 940000 in
theorem mark_false {P : Prop} (h : ¬P) : mark P = 0 := by rw [mark,ite_eq_right h]

set_option maxHeartbeats 940000 in
theorem mark_and (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [mark,p,q]

set_option maxHeartbeats 940000 in
theorem density_empty (δ : ℕ → ℕ → ℝ) (q : ℕ) {P : ℕ → Prop} (h : ¬ ∃ a, P a) :
    densityFor δ q P = 0 := by rw [densityFor,dite_eq_right h]

set_option maxHeartbeats 940000 in
theorem density_class {δ : ℕ → ℕ → ℝ} (hd : Law δ) {q a : ℕ} {P : ℕ → Prop}
    (hp : Single P q) (ha : P a) : densityFor δ q P = δ q a := by
  have h : ∃ z, P z := ⟨a,ha⟩
  rw [densityFor,dite_eq_left h]
  exact hd.periodic ((hp _ ha _).mp (choose_spec h))

set_option maxHeartbeats 940000 in
theorem extend {δ : ℕ → ℕ → ℝ} (hd : Law δ) {q p : ℕ} {P : ℕ → Prop}
    (hp : Single P q) (c : q.Coprime p) (a : ℕ) :
    densityFor δ (q.lcm p) (fun k => P k ∧ residue p a k) =
      densityFor δ q P * δ p a := by
  by_cases h : ∃ z, P z
  · obtain ⟨z,hz⟩ := h
    obtain ⟨x,hx,ha⟩ := Nat.chineseRemainder c z a
    have vx := (hp z hz x).mpr hx
    rw [density_class hd (hp.inter (single_res p a)) (a:=x) ⟨vx,ha⟩,density_class hd hp vx,
      c.lcm_eq_mul,hd.crt c,hd.periodic ha]
  · rw [density_empty _ _ (show ¬ ∃ k, P k ∧ residue p a k from fun ⟨k,hk⟩ => h ⟨_,hk.1⟩),
      density_empty δ _ h,zero_mul]

set_option maxHeartbeats 940000 in
theorem restrict {q : ℕ} (δ : ℕ → ℕ → ℝ) {P R : ℕ → Prop} {Q : Prop}
    (h : ∀ k, P k → (R k ↔ Q)) :
    densityFor δ q (fun k => P k ∧ R k) = densityFor δ q P * mark Q := by
  by_cases e : Q
  · have he : (fun k => P k ∧ R k) = P :=
      funext fun k => propext ⟨And.left,fun hk => ⟨hk,(h k hk).mpr e⟩⟩
    rw [he,mark_true e,mul_one]
  · rw [density_empty δ q (show ¬ ∃ k, P k ∧ R k from
        fun ⟨k,hk⟩ => e ((h k hk.1).mp hk.2)),mark_false e,mul_zero]

set_option maxHeartbeats 940000 in
theorem density_shift {δ : ℕ → ℕ → ℝ} (hd : Law δ) {q p w b : ℕ} {P : ℕ → Prop}
    (hp : Single P q) (sub : ∀ k, P k → residue w b k) (dq : w ∣ q)
    (free : ¬ p ∣ w → q.Coprime p) (a : ℕ) :
    densityFor δ (q.lcm p) (fun k => P k ∧ residue p a k) =
      densityFor δ q P * (if p ∣ w then mark (residue p a b) else δ p a) := by
  split
  · rename_i h
    rw [Nat.lcm_eq_left (h.trans dq)]
    apply restrict
    intro k hk
    have eq : k ≡ b [MOD p] := (sub k hk : k ≡ b [MOD w]).of_dvd h
    exact ⟨fun h' => eq.symm.trans h',fun h' => eq.trans h'⟩
  · rename_i h
    exact extend hd hp (free h) a

set_option maxHeartbeats 940000 in
structure Target (r : ℕ → ℕ) (d : ℕ) : Prop where
  compat : ∀ {m n : ℕ}, 0 < m → 0 < n → m ∣ n → r n ≡ r m [MOD m]
  zero : ∀ {p : ℕ}, 0 < p → (p ∣ r p ↔ p ∣ d)

set_option maxHeartbeats 940000 in
theorem target_const (d : ℕ) : Target (fun _ => d) d :=
  ⟨fun _ _ _ => .refl _,fun _ => Iff.rfl⟩

set_option maxHeartbeats 940000 in
theorem minus (d : ℕ) {m : ℕ} (h : 0 < m) (k : ℕ) :
    residue m (opposite d m) k ↔ m ∣ k + d := by
  have a : opposite d m + d ≡ 0 [MOD m] := by
    have t : d ≡ d % m [MOD m] := by simp [Nat.ModEq]
    apply (t.add_left (opposite d m)).trans
    rw [opposite,Nat.sub_add_cancel (Nat.mod_lt d h).le]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun e => ((e : k ≡ opposite d m [MOD m]).add_right d).trans a,
    fun e => Nat.ModEq.add_right_cancel (Nat.ModEq.refl d) (e.trans a.symm)⟩

set_option maxHeartbeats 940000 in
theorem target_opp (d : ℕ) : Target (opposite d) d := by
  constructor
  · intro m n hm h dv
    have dn : m ∣ opposite d n + d :=
      dv.trans ((minus d h _).mp (.refl _))
    exact (minus d hm _).mpr dn
  · intro p pp
    have e := minus d pp 0
    rw [zero_add,residue,show (0 ≡ opposite d p [MOD p]) ↔ opposite d p ≡ 0 [MOD p]
      from ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩,Nat.modEq_zero_iff_dvd] at e
    exact e

end
end R124.Paper.Euler
end

-- R124Port.EulerShift
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

variable {r : ℕ → ℕ} {d w b u v p : ℕ} {δ : ℕ → ℕ → ℝ}

set_option maxHeartbeats 940000 in
def condition (w b : ℕ) (r : ℕ → ℕ) (u v k : ℕ) :=
  (residue w b k ∧ residue u (r u) k) ∧ residue v 0 k

set_option maxHeartbeats 940000 in
def modulus (w u v : ℕ) := (w.lcm u).lcm v

set_option maxHeartbeats 940000 in
def den (w b : ℕ) (r : ℕ → ℕ) (δ : ℕ → ℕ → ℝ) (u v : ℕ) : ℝ :=
  densityFor δ (modulus w u v) (condition w b r u v)

set_option maxHeartbeats 940000 in
theorem single_cond (w b : ℕ) (r : ℕ → ℕ) (u v : ℕ) :
    Single (condition w b r u v) (modulus w u v) :=
  ((single_res w b).inter (single_res u (r u))).inter (single_res v 0)

set_option maxHeartbeats 940000 in
theorem add_prime {x y : ℕ} (cop : x.Coprime y)
    (m : ℕ) {a a₁ a₂ : ℕ} (hx : a ≡ a₁ [MOD x]) (hy : a ≡ a₂ [MOD y]) :
    residue (x*y) a m ↔ residue x a₁ m ∧ residue y a₂ m := by
  rw [← cop.lcm_eq_mul,residue,← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact and_congr ⟨fun h => h.trans hx,fun h => Nat.ModEq.trans h hx.symm⟩
    ⟨fun h => h.trans hy,fun h => Nat.ModEq.trans h hy.symm⟩

set_option maxHeartbeats 940000 in
theorem left_cond (r0 : Target r d) (hu : 0 < u) (hp : 0 < p) (cp : p.Coprime u)
    (w b v : ℕ) :
    condition w b r (p*u) v =
      fun k => condition w b r u v k ∧ residue p (r p) k := by
  funext k
  have e := add_prime cp k
    (r0.compat hp (Nat.mul_pos hp hu) (dvd_mul_right p u))
    (r0.compat hu (Nat.mul_pos hp hu) (dvd_mul_left u p))
  unfold condition
  rw [e]
  apply propext
  tauto

set_option maxHeartbeats 940000 in
theorem right_cond (cp : p.Coprime v) (w b u : ℕ) (r : ℕ → ℕ) :
    condition w b r u (p*v) =
      fun k => condition w b r u v k ∧ residue p 0 k := by
  funext k
  have e := add_prime cp k (Nat.ModEq.refl (n:=p) 0) (Nat.ModEq.refl (n:=v) 0)
  unfold condition
  rw [e]
  apply propext
  tauto

set_option maxHeartbeats 940000 in
theorem left_mod (cp : p.Coprime u) (w v : ℕ) :
    modulus w (p*u) v = (modulus w u v).lcm p := by
  unfold modulus
  rw [← cp.lcm_eq_mul,Nat.lcm_comm p u,← Nat.lcm_assoc,Nat.lcm_assoc,
    Nat.lcm_comm p v,← Nat.lcm_assoc]

set_option maxHeartbeats 940000 in
theorem right_mod (cp : p.Coprime v) (w u : ℕ) :
    modulus w u (p*v) = (modulus w u v).lcm p := by
  unfold modulus
  rw [← cp.lcm_eq_mul,Nat.lcm_comm p v,← Nat.lcm_assoc (w.lcm u) v p]

set_option maxHeartbeats 940000 in
theorem fresh (hp : p.Prime) (pu : p.Coprime u) (pv : p.Coprime v)
    (nw : ¬ p ∣ w) : (modulus w u v).Coprime p := by
  rw [Nat.coprime_comm]
  exact ((hp.coprime_iff_not_dvd.mpr nw).mul_right pu |>.mul_right pv).of_dvd_right
    ((Nat.lcm_dvd_mul _ _).trans (Nat.mul_dvd_mul (Nat.lcm_dvd_mul w u) (dvd_refl v)))

set_option maxHeartbeats 940000 in
def scale (w b p a : ℕ) (δ : ℕ → ℕ → ℝ) : ℝ :=
  if p ∣ w then mark (residue p a b) else δ p a

set_option maxHeartbeats 940000 in
theorem left_rule (hd : Law δ) (r0 : Target r d) (hu : 0 < u) (hp : p.Prime)
    (pu : p.Coprime u) (pv : p.Coprime v) (w b : ℕ) :
    den w b r δ (p*u) v = den w b r δ u v * scale w b p (r p) δ := by
  unfold den
  rw [left_cond r0 hu hp.pos pu,left_mod pu]
  exact density_shift hd (single_cond w b r u v) (fun _ h => h.1.1)
    ((Nat.dvd_lcm_left w u).trans (Nat.dvd_lcm_left _ v)) (fresh hp pu pv) _

set_option maxHeartbeats 940000 in
theorem right_rule (hd : Law δ) (hp : p.Prime) (pu : p.Coprime u) (pv : p.Coprime v)
    (w b : ℕ) (r : ℕ → ℕ) :
    den w b r δ u (p*v) = den w b r δ u v * scale w b p 0 δ := by
  unfold den
  rw [right_cond pv,right_mod pv]
  exact density_shift hd (single_cond w b r u v) (fun _ h => h.1.1)
    ((Nat.dvd_lcm_left w u).trans (Nat.dvd_lcm_left _ v)) (fresh hp pu pv) _

set_option maxHeartbeats 940000 in
theorem both_rule (hd : Law δ) (r0 : Target r d) (hu : 0 < u) (hp : p.Prime)
    (pu : p.Coprime u) (pv : p.Coprime v) (w b : ℕ) :
    den w b r δ (p*u) (p*v) = den w b r δ u v * scale w b p (r p) δ * mark (p ∣ d) := by
  rw [← left_rule hd r0 hu hp pu pv]
  unfold den
  rw [right_cond pv,right_mod pv,Nat.lcm_eq_left
    (show p ∣ modulus w (p*u) v from (dvd_mul_right p u).trans
      ((Nat.dvd_lcm_right w _).trans (Nat.dvd_lcm_left _ v)))]
  refine restrict δ ?_
  intro k h
  rw [left_cond r0 hu hp.pos pu] at h
  rw [residue,Nat.modEq_zero_iff_dvd]
  exact ((h.2 : k ≡ r p [MOD p]).dvd_iff dvd_rfl).trans (r0.zero hp.pos)

set_option maxHeartbeats 940000 in
theorem den_one (hd : Law δ) (w b : ℕ) (r : ℕ → ℕ) :
    den w b r δ 1 1 = δ w b := by
  rw [den,density_class hd (single_cond w b r 1 1)
    (a:=b) ⟨⟨Nat.ModEq.refl b,Nat.modEq_one⟩,Nat.modEq_one⟩]
  simp [modulus]

set_option maxHeartbeats 940000 in
theorem mixed_den (w b : ℕ) (r : ℕ → ℕ) (u : ℕ) :
    den w b r unitDensity u 1 =
      densityFor unitDensity (w.lcm u) (fun k => residue w b k ∧ residue u (r u) k) := by
  have e : condition w b r u 1 = (fun k => residue w b k ∧ residue u (r u) k) :=
    funext fun _ => propext ⟨And.left, fun h => ⟨h,Nat.modEq_one⟩⟩
  rw [den,e,modulus,Nat.lcm_eq_left (one_dvd _)]

end
end R124.Paper.Euler
end

-- R124Port.EulerBlock
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

variable {p D E : ℕ}

set_option maxHeartbeats 940000 in
def blockSum (D : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ u ∈ D.divisors, TypeOne.coeff D u * f u

set_option maxHeartbeats 940000 in
theorem block_at_one (f : ℕ → ℝ) : blockSum 1 f = f 1 := by
  simp [blockSum,TypeOne.coeff]

set_option maxHeartbeats 940000 in
theorem block_zero (bad : ¬ Squarefree D) (f : ℕ → ℝ) : blockSum D f = 0 := by
  simp [blockSum,TypeOne.coeff,ArithmeticFunction.moebius_eq_zero_of_not_squarefree bad]

set_option maxHeartbeats 940000 in
theorem block_congr {f g : ℕ → ℝ} (h : ∀ u ∈ D.divisors, f u = g u) :
    blockSum D f = blockSum D g :=
  sum_congr rfl fun u hu => by rw [h u hu]

set_option maxHeartbeats 940000 in
theorem block_constant (D : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    blockSum D (fun u => f u * c) = blockSum D f * c := by
  simp only [blockSum,Finset.sum_mul,mul_assoc]

set_option maxHeartbeats 940000 in
theorem blend_blocks (N : ℕ) (f : ℕ → ℝ) :
    blend N f = ∑ D ∈ box (radius N), blockSum D f := by
  have e (D : ℕ) (h : D ∈ box (radius N)) :
      blockSum D f = ∑ u ∈ box (radius N),
        if u ∣ D then TypeOne.coeff D u * f u else (0:ℝ) := by
    rw [blockSum,divisors_box h,sum_filter]
  rw [sum_congr rfl e,sum_comm]
  simp only [blend,gain,sum_filter,Finset.sum_mul,ite_mul,zero_mul]

set_option maxHeartbeats 940000 in
theorem block_exchange {ι : Type} (D : ℕ) (s : Finset ι) (f : ℕ → ι → ℝ) :
    blockSum D (fun u => ∑ i ∈ s, f u i) = ∑ i ∈ s, blockSum D (fun u => f u i) := by
  simp only [blockSum, Finset.mul_sum]
  rw [sum_comm]

set_option maxHeartbeats 940000 in
theorem split_div (hp : p.Prime) (cp : p.Coprime D) (hd : 0 < D) (f : ℕ → ℝ) :
    ∑ x ∈ (p*D).divisors, f x = ∑ x ∈ D.divisors, (f x + f (p*x)) := by
  have pp := hp.pos
  have nz := (Nat.mul_pos pp hd).ne'
  have m (u : ℕ) (hu : u ∈ D.divisors) : ¬ p ∣ u :=
    fun h => hp.coprime_iff_not_dvd.mp cp (h.trans (Nat.dvd_of_mem_divisors hu))
  have div : (p*D).divisors = D.divisors ∪ D.divisors.image (p*·) := by
    ext u
    rw [Nat.mem_divisors,mem_union,mem_image]
    constructor
    · rintro ⟨dvd,_⟩
      by_cases g : p ∣ u
      · obtain ⟨k,rfl⟩ := g
        exact Or.inr ⟨k,Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left pp dvd,hd.ne'⟩,rfl⟩
      exact Or.inl (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr g).symm.dvd_of_dvd_mul_left dvd,hd.ne'⟩)
    · rintro (h|⟨k,h,rfl⟩)
      · exact ⟨(Nat.dvd_of_mem_divisors h).trans (dvd_mul_left _ _),nz⟩
      exact ⟨Nat.mul_dvd_mul (dvd_refl _) (Nat.dvd_of_mem_divisors h),nz⟩
  have ds : Disjoint D.divisors (D.divisors.image (p*·)) := by
    apply disjoint_left.mpr
    intro u hu e
    obtain ⟨k,_,rfl⟩ := mem_image.mp e
    exact m _ hu (dvd_mul_right _ _)
  rw [div,sum_union ds,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pp h),
    sum_add_distrib]

set_option maxHeartbeats 940000 in
theorem coeff_left (hp : p.Prime) (cp : p.Coprime D) {u : ℕ} (hu : u ∈ D.divisors) :
    TypeOne.coeff (p*D) u = TypeOne.coeff D u / ((p:ℝ)-1) := by
  have d := Nat.dvd_of_mem_divisors hu
  have c := cp.of_dvd_right (Nat.div_dvd_of_dvd d)
  unfold TypeOne.coeff
  rw [Nat.mul_div_assoc p d,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (show Nat.gcd p D = 1 from cp),
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (show Nat.gcd p (D/u) = 1 from c),
    ArithmeticFunction.moebius_apply_prime hp,Nat.totient_mul cp,
    Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

set_option maxHeartbeats 940000 in
theorem coeff_right (hp : p.Prime) (cp : p.Coprime D) (u : ℕ) :
    TypeOne.coeff (p*D) (p*u) = - (p:ℝ) * TypeOne.coeff D u / ((p:ℝ)-1) := by
  unfold TypeOne.coeff
  rw [Nat.mul_div_mul_left D u hp.pos,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (show Nat.gcd p D = 1 from cp),
    ArithmeticFunction.moebius_apply_prime hp,Nat.totient_mul cp,
    Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

set_option maxHeartbeats 940000 in
def splitOp (p : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ := (f u - p*f (p*u))/((p:ℝ)-1)

set_option maxHeartbeats 940000 in
theorem split_block (hp : p.Prime) (cp : p.Coprime D) (hd : 0 < D) (f : ℕ → ℝ) :
    blockSum (p*D) f = blockSum D (splitOp p f) := by
  rw [blockSum,split_div hp cp hd,blockSum]
  refine sum_congr rfl fun u hu => ?_
  rw [coeff_left hp cp hu,coeff_right hp cp,splitOp]
  ring

set_option maxHeartbeats 940000 in
def two (D E : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  blockSum D fun u => blockSum E (f u)

set_option maxHeartbeats 940000 in
theorem two_comm (D E : ℕ) (f : ℕ → ℕ → ℝ) :
    two D E f = two E D (fun v u => f u v) := by
  simp only [two,blockSum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

set_option maxHeartbeats 940000 in
theorem two_congr {f g : ℕ → ℕ → ℝ}
    (h : ∀ u ∈ D.divisors, ∀ v ∈ E.divisors, f u v = g u v) :
    two D E f = two D E g :=
  block_congr fun u hu => block_congr (h u hu)

set_option maxHeartbeats 940000 in
theorem two_const (D E : ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    two D E (fun u v => f u v*c) = two D E f * c := by
  simp_rw [two,block_constant]

set_option maxHeartbeats 940000 in
theorem two_left (hp : p.Prime) (cp : p.Coprime D) (hd : 0 < D)
    (E : ℕ) (f : ℕ → ℕ → ℝ) :
    two (p*D) E f = two D E (fun u v => splitOp p (fun x => f x v) u) := by
  rw [two_comm,two_comm D E,two,two]
  exact block_congr fun v _ => split_block hp cp hd _

set_option maxHeartbeats 940000 in
theorem two_right (hp : p.Prime) (cp : p.Coprime E) (he : 0 < E)
    (D : ℕ) (f : ℕ → ℕ → ℝ) :
    two D (p*E) f = two D E (fun u => splitOp p (f u)) :=
  block_congr fun _ _ => split_block hp cp he _

end
end R124.Paper.Euler
end

-- R124Port.EulerFactors
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

set_option maxHeartbeats 940000 in
def localTerm (p k : ℕ) : ℝ := (1 - p * mark (p ∣ k)) / (p - (1:ℝ))
set_option maxHeartbeats 940000 in
def sing (p d : ℕ) : ℝ := (p * mark (p ∣ d) - 1) / (p - (1:ℝ))^2

set_option maxHeartbeats 940000 in
structure Fit (w b b' d : ℕ) (r : ℕ → ℕ) : Prop extends Target r d where
  match_b : ∀ p : ℕ, p.Prime → p ∣ w → (residue p (r p) b ↔ p ∣ b')

variable {r : ℕ → ℕ} {d w b b' p D E : ℕ} {δ : ℕ → ℕ → ℝ}

set_option maxHeartbeats 940000 in
theorem fit_plus (w b d : ℕ) : Fit w b (b+d) d (opposite d) :=
  ⟨target_opp d,fun _ hp _ => minus _ hp.pos _⟩

set_option maxHeartbeats 940000 in
theorem fit_minus (w b d : ℕ) : Fit w (b+d) b d (fun _ => d) := by
  refine ⟨target_const d,fun p _ _ => ?_⟩
  rw [residue,← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => Nat.ModEq.add_right_cancel (Nat.ModEq.refl d) (by simpa using h),
    fun h => by simpa using h.add_right d⟩

set_option maxHeartbeats 940000 in
theorem fit_sum {w b b' d : ℕ} (e : b+b' ≡ d [MOD w]) :
    Fit w b b' d (fun _ => d) := by
  refine ⟨target_const d,fun p _ hw => ?_⟩
  rw [residue,← Nat.modEq_zero_iff_dvd]
  have h := e.of_dvd hw
  exact ⟨fun g => Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) (by simpa using h.trans g.symm),
    fun g => (show b ≡ b+b' [MOD p] by simpa using (g.symm.add_left b)).trans h⟩

set_option maxHeartbeats 940000 in
theorem inside_left (fit : Fit w b b' d r) (hp : p.Prime) (pw : p ∣ w)
    (pu : p.Coprime D) (hd : 0 < D) (δ : ℕ → ℕ → ℝ) (E : ℕ) :
    two (p*D) E (den w b r δ) = two D E (den w b r δ) * localTerm p b' := by
  rw [two_left hp pu hd,← two_const]
  refine two_congr fun u hu v _ => ?_
  have cp := pu.of_dvd_right (Nat.dvd_of_mem_divisors hu)
  have e : den w b r δ (p*u) v = den w b r δ u v * mark (p ∣ b') := by
    unfold den
    rw [left_cond fit.toTarget (Nat.pos_of_mem_divisors hu) hp.pos cp,left_mod cp,
      Nat.lcm_eq_left (show p ∣ modulus w u v from pw.trans ((Nat.dvd_lcm_left w u).trans (Nat.dvd_lcm_left _ v)))]
    apply restrict
    intro k hk
    have q := (show k ≡ b [MOD w] from hk.1.1).of_dvd pw
    exact Iff.trans (show residue p (r p) k ↔ residue p (r p) b from
      ⟨fun x => q.symm.trans x,fun x => q.trans x⟩) (fit.match_b p hp pw)
  rw [splitOp,e,localTerm];ring

set_option maxHeartbeats 940000 in
theorem inside_right (hp : p.Prime) (pw : p ∣ w) (pv : p.Coprime E) (he : 0 < E)
    (b : ℕ) (r : ℕ → ℕ) (δ : ℕ → ℕ → ℝ) (D : ℕ) :
    two D (p*E) (den w b r δ) = two D E (den w b r δ) * localTerm p b := by
  rw [two_right hp pv he,← two_const]
  refine two_congr fun u _ v hv => ?_
  have cp := pv.of_dvd_right (Nat.dvd_of_mem_divisors hv)
  have e : den w b r δ u (p*v) = den w b r δ u v * mark (p ∣ b) := by
    unfold den
    rw [right_cond cp,right_mod cp,
      Nat.lcm_eq_left (show p ∣ modulus w u v from pw.trans ((Nat.dvd_lcm_left w u).trans (Nat.dvd_lcm_left _ v)))]
    apply restrict
    intro k hk
    rw [residue,Nat.modEq_zero_iff_dvd]
    exact (show k ≡ b [MOD w] from hk.1.1).dvd_iff pw
  rw [splitOp,e,localTerm];ring

set_option maxHeartbeats 940000 in
theorem prime_delta (t : Target r d) (hp : p.Prime) :
    (1 - p * unitDensity p (r p))/((p:ℝ)-1) = sing p d := by
  have n : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have e : (r p).Coprime p ↔ ¬p ∣ d := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,t.zero hp.pos]
  unfold sing unitDensity
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  by_cases c : p ∣ d
  · rw [mark_true c,ite_eq_right (e.not.mpr (not_not.mpr c))]
    field_simp
    ring
  rw [mark_false c,ite_eq_left (e.mpr c)]
  field_simp
  ring

set_option maxHeartbeats 940000 in
theorem outside_mixed (t : Target r d) (hp : p.Prime) (pw : ¬ p ∣ w)
    (pu : p.Coprime D) (hd : 0 < D) (b : ℕ) :
    two (p*D) 1 (den w b r unitDensity) =
      two D 1 (den w b r unitDensity) * sing p d := by
  rw [two_left hp pu hd,← two_const]
  refine two_congr fun u hu v hv => ?_
  have cp := pu.of_dvd_right (Nat.dvd_of_mem_divisors hu)
  have cq := (Nat.coprime_one_right p).of_dvd_right (Nat.dvd_of_mem_divisors hv)
  rw [splitOp,left_rule units_law t (Nat.pos_of_mem_divisors hu) hp cp cq,
    scale,ite_eq_right pw,← prime_delta t hp]
  ring

set_option maxHeartbeats 940000 in
theorem outside_left (t : Target r d) (hp : p.Prime) (pw : ¬p ∣ w)
    (pu : p.Coprime D) (pv : p.Coprime E) (hd : 0 < D) (b : ℕ) :
    two (p*D) E (den w b r flat) = 0 := by
  rw [two_left hp pu hd,← zero_mul (two D E (den w b r flat)),mul_comm (0:ℝ),← two_const]
  refine two_congr fun u hu v hv => ?_
  have cp := pu.of_dvd_right (Nat.dvd_of_mem_divisors hu)
  have cq := pv.of_dvd_right (Nat.dvd_of_mem_divisors hv)
  rw [splitOp,left_rule flat_law t (Nat.pos_of_mem_divisors hu) hp cp cq,scale,ite_eq_right pw,flat]
  have nz : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← mul_assoc,mul_right_comm _ (den _ _ _ _ _ _),mul_one_div_cancel nz]
  simp

set_option maxHeartbeats 940000 in
theorem outside_right (hp : p.Prime) (pw : ¬p ∣ w)
    (pu : p.Coprime D) (pv : p.Coprime E) (he : 0 < E) (b : ℕ) (r : ℕ → ℕ) :
    two D (p*E) (den w b r flat) = 0 := by
  rw [two_right hp pv he,← zero_mul (two D E (den w b r flat)),mul_comm (0:ℝ),← two_const]
  refine two_congr fun u hu v hv => ?_
  have cp := pu.of_dvd_right (Nat.dvd_of_mem_divisors hu)
  have cq := pv.of_dvd_right (Nat.dvd_of_mem_divisors hv)
  rw [splitOp,right_rule flat_law hp cp cq,scale,ite_eq_right pw,flat]
  have nz : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← mul_assoc,mul_right_comm _ (den _ _ _ _ _ _),mul_one_div_cancel nz]
  simp

set_option maxHeartbeats 940000 in
theorem outside_both (t : Target r d) (hp : p.Prime) (pw : ¬p ∣ w)
    (pu : p.Coprime D) (pv : p.Coprime E) (hd : 0 < D) (he : 0 < E) (b : ℕ) :
    two (p*D) (p*E) (den w b r flat) = two D E (den w b r flat)*sing p d := by
  rw [two_left hp pu hd,two_right hp pv he,← two_const]
  refine two_congr fun u hu v hv => ?_
  have cp := pu.of_dvd_right (Nat.dvd_of_mem_divisors hu)
  have cq := pv.of_dvd_right (Nat.dvd_of_mem_divisors hv)
  simp only [splitOp]
  rw [both_rule flat_law t (Nat.pos_of_mem_divisors hu) hp cp cq,
    left_rule flat_law t (Nat.pos_of_mem_divisors hu) hp cp cq,
    right_rule flat_law hp cp cq,scale,scale,ite_eq_right pw,ite_eq_right pw,flat,flat,sing]
  have n : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have nz : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

end
end R124.Paper.Euler
end

-- R124Port.EulerSubset
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

set_option maxHeartbeats 940000 in
def sound (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p
set_option maxHeartbeats 940000 in
def pack (s : Finset ℕ) := ∏ p ∈ s, p
set_option maxHeartbeats 940000 in
def localBlock (k : ℕ) (s : Finset ℕ) := ∏ p ∈ s, localTerm p k
set_option maxHeartbeats 940000 in
def outside (d : ℕ) (s : Finset ℕ) := ∏ p ∈ s, sing p d

variable {s t i j : Finset ℕ} {r : ℕ → ℕ} {w b b' d p : ℕ}

set_option maxHeartbeats 940000 in
theorem sound.sub (hs : sound s) (sub : t ⊆ s) : sound t :=
  fun p hp => hs p (sub hp)

set_option maxHeartbeats 940000 in
theorem sound.union (hs : sound s) (ht : sound t) : sound (s ∪ t) := by
  intro p hp
  exact (mem_union.mp hp).elim (hs p) (ht p)

set_option maxHeartbeats 940000 in
theorem sound.pos (hs : sound s) : 0 < pack s := prod_pos (fun p hp => (hs p hp).pos)

set_option maxHeartbeats 940000 in
theorem sound.factors (hs : sound s) : (pack s).primeFactors = s := Nat.primeFactors_prod hs

set_option maxHeartbeats 940000 in
theorem sound.sq (hs : sound s) : Squarefree (pack s) := by
  have h := Nat.squarefree_prod_primeFactors (pack s)
  rw [hs.factors] at h
  exact h

set_option maxHeartbeats 940000 in
theorem sound.coprime (hs : sound s) (hp : p.Prime) (h : p ∉ s) : p.Coprime (pack s) := by
  rw [hp.coprime_iff_not_dvd]
  intro d
  apply h
  rw [← hs.factors]
  exact Nat.mem_primeFactors.mpr ⟨hp,d,hs.pos.ne'⟩

set_option maxHeartbeats 940000 in
theorem pack_insert (h : p ∉ s) : pack (insert p s) = p*pack s := prod_insert h

set_option maxHeartbeats 940000 in
theorem pack_union (h : Disjoint s t) : pack (s ∪ t) = pack s*pack t :=
  prod_union h

set_option maxHeartbeats 940000 in
theorem inside (w : ℕ) : sound w.primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp

set_option maxHeartbeats 940000 in
theorem in_left (fit : Fit w b b' d r) (hi : i ⊆ w.primeFactors)
    (hs : sound s) (sep : Disjoint s w.primeFactors)
    (E : ℕ) (δ : ℕ → ℕ → ℝ) :
    two (pack i * pack s) E (den w b r δ) =
      two (pack s) E (den w b r δ) * localBlock b' i := by
  induction i using Finset.induction_on with
  | empty => simp [pack,localBlock]
  | @insert p i h ih =>
    have pp := hi (mem_insert_self _ _)
    obtain ⟨hp,pw,_⟩ := Nat.mem_primeFactors.mp pp
    have sub : i ⊆ w.primeFactors := (subset_insert _ _).trans hi
    have ip := (inside w).sub sub
    have cp := (ip.coprime hp h).mul_right
      (hs.coprime hp (disjoint_right.mp sep pp))
    rw [pack_insert h,mul_assoc,inside_left fit hp pw cp (Nat.mul_pos ip.pos hs.pos),ih sub,
      localBlock,localBlock,prod_insert h]; ring

set_option maxHeartbeats 940000 in
theorem in_right (b : ℕ) (r : ℕ → ℕ) (hj : j ⊆ w.primeFactors)
    (ht : sound t) (sep : Disjoint t w.primeFactors)
    (D : ℕ) (δ : ℕ → ℕ → ℝ) :
    two D (pack j * pack t) (den w b r δ) =
      two D (pack t) (den w b r δ) * localBlock b j := by
  induction j using Finset.induction_on with
  | empty => simp [pack,localBlock]
  | @insert p j h ih =>
    have pp := hj (mem_insert_self _ _)
    obtain ⟨hp,pw,_⟩ := Nat.mem_primeFactors.mp pp
    have sub : j ⊆ w.primeFactors := (subset_insert _ _).trans hj
    have jp := (inside w).sub sub
    have cp := (jp.coprime hp h).mul_right
      (ht.coprime hp (disjoint_right.mp sep pp))
    rw [pack_insert h,mul_assoc,inside_right hp pw cp (Nat.mul_pos jp.pos ht.pos),ih sub,
      localBlock,localBlock,prod_insert h]; ring

set_option maxHeartbeats 940000 in
theorem mixed_factor (t0 : Target r d) (hw : 0 < w) (hs : sound s)
    (sep : Disjoint s w.primeFactors) (b : ℕ) :
    two (pack s) 1 (den w b r unitDensity) = unitDensity w b * outside d s := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [pack,prod_empty,two,block_at_one,den_one units_law,outside,mul_one]
  | @insert p s h ih =>
    have pp := hs p (mem_insert_self _ _)
    have ss := hs.sub (subset_insert p s)
    have pw : ¬p ∣ w :=
      fun q => disjoint_left.mp sep (mem_insert_self _ _) (Nat.mem_primeFactors.mpr ⟨pp,q,hw.ne'⟩)
    rw [pack_insert h,outside_mixed t0 pp pw (ss.coprime pp h) ss.pos,
      ih ss (Disjoint.mono_left (subset_insert _ _) sep),outside,outside,prod_insert h]
    ring

set_option maxHeartbeats 940000 in
theorem pair_diag (t0 : Target r d) (hw : 0 < w) (hs : sound s)
    (sep : Disjoint s w.primeFactors) (b : ℕ) :
    two (pack s) (pack s) (den w b r flat) = (1/(w:ℝ)) * outside d s := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [pack,prod_empty,two,block_at_one,den_one flat_law,outside,mul_one,flat]
  | @insert p s h ih =>
    have pp := hs p (mem_insert_self _ _)
    have ss := hs.sub (subset_insert p s)
    have pw : ¬p ∣ w :=
      fun q => disjoint_left.mp sep (mem_insert_self _ _) (Nat.mem_primeFactors.mpr ⟨pp,q,hw.ne'⟩)
    rw [pack_insert h,outside_both t0 pp pw (ss.coprime pp h) (ss.coprime pp h) ss.pos ss.pos,
      ih ss (Disjoint.mono_left (subset_insert _ _) sep),outside,outside,prod_insert h]
    ring

set_option maxHeartbeats 940000 in
theorem pair_ortho (t0 : Target r d) (hw : 0 < w) (hs : sound s) (ht : sound t)
    (ds : Disjoint s w.primeFactors) (dt : Disjoint t w.primeFactors) (b : ℕ) :
    two (pack s) (pack t) (den w b r flat) =
      if s = t then (1/(w:ℝ)) * outside d s else 0 := by
  split
  · rename_i h;subst t;exact pair_diag t0 hw hs ds b
  rename_i ne
  by_cases sub : s ⊆ t
  · obtain ⟨p,pt,ps⟩ := not_subset.mp (fun h => ne (Subset.antisymm sub h) : ¬t ⊆ s)
    have pp := ht p pt
    have pw : ¬p ∣ w := fun q => disjoint_left.mp dt pt (Nat.mem_primeFactors.mpr ⟨pp,q,hw.ne'⟩)
    have vt := ht.sub (erase_subset p t)
    have eq : pack t = p * pack (t.erase p) :=
      (congrArg pack (insert_erase pt)).symm.trans (pack_insert (notMem_erase _ _))
    rw [eq]
    exact outside_right pp pw (hs.coprime pp ps) (vt.coprime pp (notMem_erase _ _)) vt.pos b r
  obtain ⟨p,ps,pt⟩ := not_subset.mp sub
  have pp := hs p ps
  have pw : ¬p ∣ w := fun q => disjoint_left.mp ds ps (Nat.mem_primeFactors.mpr ⟨pp,q,hw.ne'⟩)
  have vs := hs.sub (erase_subset p s)
  have eq : pack s = p * pack (s.erase p) :=
    (congrArg pack (insert_erase ps)).symm.trans (pack_insert (notMem_erase _ _))
  rw [eq]
  exact outside_left t0 pp pw (vs.coprime pp (notMem_erase _ _)) (ht.coprime pp pt) vs.pos b

end
end R124.Paper.Euler
end

-- R124Port.EulerIndex
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

set_option maxHeartbeats 940000 in
structure Pool (w R : ℕ) (A : Finset ℕ) : Prop where
  good : sound A
  sep : Disjoint A w.primeFactors
  cover : ∀ p : ℕ, p.Prime → p ≤ R → p ∉ w.primeFactors → p ∈ A

set_option maxHeartbeats 940000 in
def primes (w Y : ℕ) : Finset ℕ :=
  (Icc 1 Y).filter (fun p => p.Prime ∧ p ∉ w.primeFactors)

set_option maxHeartbeats 940000 in
def innerSet (w R : ℕ) (s : Finset ℕ) : Finset (Finset ℕ) :=
  w.primeFactors.powerset.filter (fun i => pack i * pack s ≤ R)

set_option maxHeartbeats 940000 in
def partialBlock (w R b : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ i ∈ innerSet w R s, localBlock b i

variable {A s i : Finset ℕ} {w R Y : ℕ}

set_option maxHeartbeats 940000 in
theorem primes_pool (w : ℕ) (h : R ≤ Y) : Pool w R (primes w Y) := by
  refine ⟨fun _ hp => (mem_filter.mp hp).2.1,
    disjoint_left.mpr (fun _ hp => (mem_filter.mp hp).2.2),fun p hp e r => ?_⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,e.trans h⟩,hp,r⟩

set_option maxHeartbeats 940000 in
theorem index_parts (h : Pool w R A) (hs : s ∈ A.powerset) (hi : i ∈ innerSet w R s) :
    sound (i ∪ s) ∧ Disjoint i s ∧ pack i * pack s ≤ R ∧
    (i ∪ s) \ w.primeFactors = s ∧ (i ∪ s) ∩ w.primeFactors = i := by
  have fi := mem_filter.mp hi
  have isub := mem_powerset.mp fi.1
  have ssub := mem_powerset.mp hs
  have ds := h.sep.mono_left ssub
  refine ⟨((inside w).sub isub).union (h.good.sub ssub), ds.symm.mono_left isub,
    fi.2,?_,?_⟩
  · ext p
    rw [mem_sdiff,mem_union]
    exact ⟨fun q => q.1.resolve_left (fun e => q.2 (isub e)),
      fun m => ⟨Or.inr m,disjoint_left.mp ds m⟩⟩
  · ext p
    rw [mem_inter,mem_union]
    exact ⟨fun q => q.1.resolve_right (disjoint_right.mp ds q.2),
      fun m => ⟨Or.inl m,isub m⟩⟩

set_option maxHeartbeats 940000 in
theorem reindex (h : Pool w R A) (f : ℕ → ℝ) (off : ∀ n, ¬Squarefree n → f n = 0) :
    ∑ n ∈ box R, f n = ∑ s ∈ A.powerset, ∑ i ∈ innerSet w R s, f (pack i * pack s) := by
  have rem : ∑ n ∈ box R with Squarefree n, f n = ∑ n ∈ box R, f n :=
    sum_filter_of_ne (fun n _ hn => by_contra fun z => hn (off n z))
  rw [← rem,sum_sigma']
  symm
  refine sum_bij (fun x _ => pack x.2 * pack x.1) ?_ ?_ ?_ (by intros;rfl)
  · rintro ⟨s,i⟩ hx
    obtain ⟨hs,hi⟩ := mem_sigma.mp hx
    obtain ⟨ok,sep,le,_⟩ := index_parts h hs hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,le⟩,?_⟩
    · exact (pack_union sep) ▸ ok.pos
    · exact (pack_union sep) ▸ ok.sq
  · rintro ⟨s,i⟩ hx ⟨t,j⟩ hy e
    obtain ⟨hs,hi⟩ := mem_sigma.mp hx
    obtain ⟨ht,hj⟩ := mem_sigma.mp hy
    obtain ⟨a,c,_,u,v⟩ := index_parts h hs hi
    obtain ⟨a',c',_,u',v'⟩ := index_parts h ht hj
    have m : i ∪ s = j ∪ t := by
      rw [← a.factors,← a'.factors,pack_union c,pack_union c']
      exact congrArg Nat.primeFactors e
    have ss : s = t := u.symm.trans ((congrArg (· \ w.primeFactors) m).trans u')
    have ii : i = j := v.symm.trans ((congrArg (· ∩ w.primeFactors) m).trans v')
    rw [ss,ii]
  · intro n hn
    obtain ⟨hb,sq⟩ := mem_filter.mp hn
    let i := n.primeFactors ∩ w.primeFactors
    let s := n.primeFactors \ w.primeFactors
    have a : i ∪ s = n.primeFactors := by
      ext p
      simp only [i,s,mem_union,mem_inter,mem_sdiff];tauto
    have c : Disjoint i s := disjoint_left.mpr fun _ ip sp =>
      (mem_sdiff.mp sp).2 (mem_inter.mp ip).2
    have e : pack i * pack s = n := by
      rw [← pack_union c,a]; exact Nat.prod_primeFactors_of_squarefree sq
    refine ⟨⟨s,i⟩,mem_sigma.mpr ⟨mem_powerset.mpr ?_,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,?_⟩⟩,e⟩
    · intro p hp
      obtain ⟨pn,pw⟩ := mem_sdiff.mp hp
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp pn
      exact h.cover p pp ((Nat.le_of_dvd (mem_Icc.mp hb).1 dv).trans (mem_Icc.mp hb).2) pw
    · change pack i * pack s ≤ R
      rw [e];exact (mem_Icc.mp hb).2

set_option maxHeartbeats 940000 in
theorem blend_expand {N : ℕ} (h : Pool w (radius N) A) (f : ℕ → ℝ) :
    blend N f = ∑ s ∈ A.powerset, ∑ i ∈ innerSet w (radius N) s,
      blockSum (pack i * pack s) f := by
  rw [blend_blocks]
  exact reindex h _ (fun _ bad => block_zero bad f)

set_option maxHeartbeats 940000 in
theorem inner_full (h : w * pack s ≤ R) (hw : 0 < w) :
    innerSet w R s = w.primeFactors.powerset := by
  apply filter_true_of_mem
  intro i hi
  have dvd : pack i ∣ w :=
    (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp hi)).trans
      (Nat.prod_primeFactors_dvd w)
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd hw dvd)).trans h

end
end R124.Paper.Euler
end

-- R124Port.EulerLocal
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

variable {p w R b : ℕ} {s : Finset ℕ}

set_option maxHeartbeats 940000 in
theorem ppositive (hp : Nat.Prime p) : 0 < (p:ℝ)-1 :=
  sub_pos.mpr (by exact_mod_cast hp.one_lt)

set_option maxHeartbeats 940000 in
theorem local_bad (hp : p.Prime) (hd : p ∣ b) : localTerm p b = -1 := by
  rw [localTerm, mark_true hd, div_eq_iff (ppositive hp).ne'];ring

set_option maxHeartbeats 940000 in
theorem local_good (hp : p.Prime) (hd : ¬p ∣ b) :
    1 + localTerm p b = p / (↑(p-1:ℕ):ℝ) := by
  rw [localTerm, mark_false hd, Nat.cast_sub hp.one_le,Nat.cast_one]
  have t := ppositive hp
  field_simp
  ring

set_option maxHeartbeats 940000 in
theorem local_abs (hp : p.Prime) (b : ℕ) : |localTerm p b| ≤ 1 := by
  by_cases h : p ∣ b
  · rw [local_bad hp h];norm_num
  rw [localTerm,mark_false h,mul_zero,sub_zero,abs_of_pos (one_div_pos.mpr (ppositive hp)),
    div_le_one (ppositive hp)]
  linarith only [show (2:ℝ) ≤ p by exact_mod_cast hp.two_le]

set_option maxHeartbeats 940000 in
def localBase (w b : ℕ) : ℝ := w * unitDensity w b

set_option maxHeartbeats 940000 in
theorem full_block (hw : 0 < w) (b : ℕ) :
    ∑ i ∈ w.primeFactors.powerset, localBlock b i = localBase w b := by
  unfold localBlock localBase
  rw [← prod_one_add,unitDensity]
  by_cases h : b.Coprime w
  · rw [ite_eq_left h]
    have e (p : ℕ) (hp : p ∈ w.primeFactors) :
        1 + localTerm p b = p / (↑(p-1:ℕ):ℝ) := by
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact local_good pp (pp.coprime_iff_not_dvd.mp (h.symm.of_dvd_left dv))
    rw [prod_congr rfl e,prod_div_distrib,← Nat.cast_prod,← Nat.cast_prod,
      mul_one_div]
    have x : 0 < ∏ i ∈ w.primeFactors, (i-1) := prod_pos fun i hi =>
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hi).one_lt
    have y := Nat.totient_pos.mpr hw
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (by rw [mul_comm, Nat.totient_mul_prod_primeFactors]
      : (∏ i ∈ w.primeFactors,i)*w.totient = w * ∏ i ∈ w.primeFactors, (i-1))
  · rw [ite_eq_right h,mul_zero]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (Nat.coprime_iff_gcd_eq_one.not.mp h)
    obtain ⟨pb,pw⟩ := Nat.dvd_gcd_iff.mp d
    exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,pw,hw.ne'⟩)
      (by rw [local_bad hp pb];ring)

set_option maxHeartbeats 940000 in
theorem partial_full (hw : 0 < w) (h : w * pack s ≤ R) (b : ℕ) :
    partialBlock w R b s = localBase w b := by
  rw [partialBlock,inner_full h hw,full_block hw]

set_option maxHeartbeats 940000 in
def count (w : ℕ) : ℝ := #w.primeFactors.powerset

set_option maxHeartbeats 940000 in
theorem count_nonneg (w : ℕ) : 0 ≤ count w := Nat.cast_nonneg _

set_option maxHeartbeats 940000 in
theorem sum_abs (w b : ℕ) (T : Finset (Finset ℕ)) (sub : T ⊆ w.primeFactors.powerset) :
    |∑ i ∈ T, localBlock b i| ≤ count w := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Finset ℕ) (hi : i ∈ T) : |localBlock b i| ≤ 1 := by
    rw [localBlock,Finset.abs_prod]
    exact prod_le_one₀ (fun p _ => abs_nonneg _)
      (fun p hp => local_abs ((inside w).sub (mem_powerset.mp (sub hi)) p hp) b)
  refine (sum_le_card_nsmul _ _ (1:ℝ) h).trans ?_
  rw [nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card sub)

set_option maxHeartbeats 940000 in
theorem partial_abs (w R b : ℕ) (s : Finset ℕ) : |partialBlock w R b s| ≤ count w :=
  sum_abs w b _ (filter_subset _ _)

set_option maxHeartbeats 940000 in
theorem base_abs (hw : 0 < w) (b : ℕ) : |localBase w b| ≤ count w := by
  rw [← full_block hw]; exact sum_abs w b _ (Subset.refl _)

set_option maxHeartbeats 940000 in
theorem discrepancy (w R b : ℕ) (s : Finset ℕ) (hw : 0 < w) :
    |localBase w b - partialBlock w R b s| ≤ count w := by
  rw [← full_block hw,partialBlock,innerSet,← sum_sdiff_eq_sub (filter_subset _ _)]
  exact sum_abs _ _ _ sdiff_subset

end
end R124.Paper.Euler
end

-- R124Port.EulerMain
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

variable {A : Finset ℕ} {w N b b' d : ℕ} {r r' : ℕ → ℕ}

set_option maxHeartbeats 940000 in
theorem mix_identity (fit : Fit w b b' d r) (hw : 0 < w) (h : Pool w (radius N) A) :
    mixedMain N w b r =
    ∑ s ∈ A.powerset, outside d s * localBase w b * partialBlock w (radius N) b' s / w := by
  rw [mixedMain,blend_expand h]
  refine sum_congr rfl fun s hs => ?_
  have sub := mem_powerset.mp hs
  have ss := h.good.sub sub
  have ds := h.sep.mono_left sub
  rw [partialBlock,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have a := mem_powerset.mp (mem_filter.mp hi).1
  have t (D : ℕ) : two D 1 (den w b r unitDensity) =
      blockSum D (fun u => densityFor unitDensity (w.lcm u)
        (fun k => residue w b k ∧ residue u (r u) k)) := by
    simp_rw [two,block_at_one,mixed_den]
  rw [← t,in_left fit a ss ds,mixed_factor fit.toTarget hw ss ds,localBase]
  have p : (w:ℝ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 940000 in
theorem two_expand (h : Pool w (radius N) A) (f : ℕ → ℕ → ℝ) :
    blend N (fun u => blend N (f u)) =
    ∑ s ∈ A.powerset, ∑ i ∈ innerSet w (radius N) s,
    ∑ t ∈ A.powerset, ∑ j ∈ innerSet w (radius N) t,
      two (pack i * pack s) (pack j * pack t) f := by
  simp_rw [blend_expand h,block_exchange,two]

set_option maxHeartbeats 940000 in
theorem double_identity (fit : Fit w b b' d r) (hw : 0 < w) (h : Pool w (radius N) A) :
    doubleMain N w b r = ∑ s ∈ A.powerset,
      outside d s * partialBlock w (radius N) b' s * partialBlock w (radius N) b s / w := by
  change blend N (fun u => blend N (den w b r flat u)) = _
  rw [two_expand h]
  refine sum_congr rfl fun s hs => ?_
  have sub := mem_powerset.mp hs
  have ss := h.good.sub sub
  have ds := h.sep.mono_left sub
  rw [partialBlock,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have a := mem_powerset.mp (mem_filter.mp hi).1
  rw [sum_eq_single_of_mem s hs]
  · rw [partialBlock,Finset.mul_sum,Finset.sum_div]
    refine sum_congr rfl fun j hj => ?_
    have c := mem_powerset.mp (mem_filter.mp hj).1
    rw [in_left fit a ss ds,in_right b r c ss ds,pair_diag fit.toTarget hw ss ds]
    ring
  · intro t ht ne
    refine sum_eq_zero fun j hj => ?_
    have c := mem_powerset.mp (mem_filter.mp hj).1
    have v := mem_powerset.mp ht
    have st := h.good.sub v
    have dt := h.sep.mono_left v
    rw [in_left fit a ss ds,in_right b r c st dt,pair_ortho fit.toTarget hw ss st ds dt,
      ite_eq_right (Ne.symm ne),zero_mul,zero_mul]

set_option maxHeartbeats 940000 in
def reference (w b b' d : ℕ) (A : Finset ℕ) : ℝ :=
  localBase w b * localBase w b' / w * ∏ p ∈ A, (1 + sing p d)

set_option maxHeartbeats 940000 in
def loss (w R b b' d : ℕ) (s : Finset ℕ) : ℝ :=
  outside d s * (localBase w b - partialBlock w R b s) *
    (localBase w b' - partialBlock w R b' s) / w

set_option maxHeartbeats 940000 in
theorem exact_main (f : Fit w b b' d r) (g : Fit w b' b d r')
    (hw : 0 < w) (h : Pool w (radius N) A) :
    reference w b b' d A - finiteMain N w b b' r r' =
      ∑ s ∈ A.powerset, loss w (radius N) b b' d s := by
  rw [reference,Finset.prod_one_add,Finset.mul_sum,finiteMain,mix_identity f hw h,
    mix_identity g hw h,double_identity f hw h,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [loss, outside]
  ring

set_option maxHeartbeats 940000 in
theorem loss_vanish {w R : ℕ} (hw : 0 < w) (b b' d : ℕ) {s : Finset ℕ}
    (e : w * pack s ≤ R) : loss w R b b' d s = 0 := by
  rw [loss,partial_full hw e b,sub_self,mul_zero,zero_mul,zero_div]

set_option maxHeartbeats 940000 in
theorem loss_abs {w : ℕ} (hw : 0 < w) (R b b' d : ℕ) (s : Finset ℕ) :
    |loss w R b b' d s| ≤ |outside d s| * (count w)^2 / w := by
  rw [loss,abs_div,abs_of_pos (by positivity : 0 < (w:ℝ)),abs_mul,abs_mul,sq,
    ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (discrepancy w R b s hw) (abs_nonneg _))
    (discrepancy w R b' s hw) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (count_nonneg _)))
      (Nat.cast_nonneg _)

end
end R124.Paper.Euler
end

-- R124Port.EulerMass
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

open Filter

set_option maxHeartbeats 940000 in
def mass (p d : ℕ) := |sing p d| * (p:ℝ)^((1:ℝ)/4)
set_option maxHeartbeats 940000 in
def decay (x : ℕ) : ℝ := 4 * (x:ℝ)^(-(7:ℝ)/4)
set_option maxHeartbeats 940000 in
def universal := Real.exp (∑' x : ℕ, decay x)

set_option maxHeartbeats 940000 in
theorem universal_pos : 0 < universal := Real.exp_pos _

set_option maxHeartbeats 940000 in
theorem decay_sum : Summable decay :=
  (Real.summable_nat_rpow.mpr (by norm_num : -(7:ℝ)/4 < -1)).mul_left 4

set_option maxHeartbeats 940000 in
theorem p_decay {p d : ℕ} (hp : Nat.Prime p) (h : ¬p ∣ d) :
    mass p d ≤ decay p := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have px := ppositive hp
  rw [mass,sing,mark_false h,mul_zero,zero_sub,abs_div,abs_neg,abs_one,abs_of_pos (by positivity),
    decay,show -(7:ℝ)/4 = 1/4 - ((2:ℕ):ℝ) by norm_num,Real.rpow_sub_natCast pp.ne']
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have u : (p:ℝ)^2 ≤ 4*((p:ℝ)-1)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (p:ℝ)^((1:ℝ)/4) by positivity)]

set_option maxHeartbeats 940000 in
theorem p_mass {p d : ℕ} (hp : Nat.Prime p) (h : p ∣ d) :
    mass p d ≤ 2 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have px := ppositive hp
  have e : (p:ℝ)^((1:ℝ)/4) ≤ p :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ p)
      (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _)
  rw [mass,sing,mark_true h,mul_one,abs_of_pos (by positivity),sq,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),← mul_assoc,mul_comm 2,mul_assoc]
  have n : (p:ℝ)^((1:ℝ)/4) ≤ 2*(p-1:ℝ) := by linarith
  exact mul_le_mul_of_nonneg_left n px.le

set_option maxHeartbeats 940000 in
theorem maj_local {p : ℕ} (hp : p.Prime) (d : ℕ) :
    1 + mass p d ≤ (if p ∣ d then 4 else 1)*Real.exp (decay p) := by
  by_cases h : p ∣ d
  · rw [ite_eq_left h]
    have a : 0 ≤ decay p := by unfold decay;positivity
    linarith only [a,Real.add_one_le_exp (decay p),p_mass hp h]
  rw [ite_eq_right h,one_mul,add_comm]
  exact (add_le_add (p_decay hp h) le_rfl).trans (Real.add_one_le_exp _)

set_option maxHeartbeats 940000 in
theorem pf_count {d : ℕ} (hd : 0 < d) :
    2^(#d.primeFactors) ≤ #d.divisors := by
  rw [← card_powerset]
  refine card_le_card_of_injOn pack ?_ ?_
  · intro s hs
    refine Nat.mem_divisors.mpr ⟨?_,hd.ne'⟩
    exact (prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hs)).trans
      (Nat.prod_primeFactors_dvd d)
  · intro s hs t ht e
    rw [← ((inside d).sub (mem_powerset.mp hs)).factors,e,((inside d).sub (mem_powerset.mp ht)).factors]

set_option maxHeartbeats 940000 in
theorem many_divide {d : ℕ} (hd : 0 < d) {A : Finset ℕ} (h : sound A) :
    (∏ p ∈ A, if p ∣ d then (4:ℝ) else 1) ≤ (#d.divisors:ℝ)^2 := by
  have c : #{p ∈ A | p ∣ d} ≤ #d.primeFactors := by
    refine card_le_card (fun p hp => ?_)
    obtain ⟨m,e⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h p m,e,hd.ne'⟩
  rw [← prod_filter,prod_const,show (4:ℝ) = 2^2 by norm_num,← pow_mul,
    mul_comm (2:ℕ),pow_mul]
  exact_mod_cast Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) c).trans
    (pf_count hd)) 2

set_option maxHeartbeats 940000 in
theorem product_mass {d : ℕ} (hd : 0 < d) {A : Finset ℕ} (h : sound A) :
    (∏ p ∈ A, (1 + mass p d)) ≤ (#d.divisors:ℝ)^2 * universal := by
  have a (p : ℕ) : 0 ≤ 1 + mass p d := by unfold mass;positivity
  refine (prod_le_prod₀ (fun p _ => a p) (fun p hp => maj_local (h p hp) d)).trans ?_
  rw [prod_mul_distrib,← Real.exp_sum]
  exact mul_le_mul (many_divide hd h)
    (Real.exp_monotone (decay_sum.sum_le_tsum A (fun p _ => by unfold decay;positivity)))
    (Real.exp_pos _).le (sq_nonneg _)

set_option maxHeartbeats 940000 in
theorem mass_expand (s : Finset ℕ) (d : ℕ) :
    ∏ p ∈ s, mass p d = |outside d s| * (pack s:ℝ)^((1:ℝ)/4) := by
  induction s using Finset.induction_on with
  | empty => simp [outside,pack]
  | @insert p s h ih =>
    rw [prod_insert h,ih,pack_insert h,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
      outside,outside,prod_insert h,abs_mul,mass]
    ring

set_option maxHeartbeats 940000 in
theorem mass_bound {d : ℕ} (hd : 0 < d) {A : Finset ℕ} (h : sound A) :
    (∑ s ∈ A.powerset, |outside d s| * (pack s:ℝ)^((1:ℝ)/4)) ≤
    (#d.divisors:ℝ)^2 * universal := by
  have m := product_mass hd h
  rw [prod_one_add] at m
  simpa only [mass_expand] using m

end
end R124.Paper.Euler
end

-- R124Port.EulerTail
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

open Filter

set_option maxHeartbeats 940000 in
def factor (w : ℕ) : ℝ := (count w)^2 * (w:ℝ)^((1:ℝ)/4) / w

set_option maxHeartbeats 940000 in
theorem factor_nonneg (w : ℕ) : 0 ≤ factor w := by unfold factor;positivity

set_option maxHeartbeats 940000 in
theorem weighted_loss {w : ℕ} (hw : 0 < w) (R b b' d : ℕ) (s : Finset ℕ) :
    (R:ℝ)^((1:ℝ)/4) * |loss w R b b' d s| ≤
    factor w * (|outside d s| * (pack s:ℝ)^((1:ℝ)/4)) := by
  by_cases e : w * pack s ≤ R
  · rw [loss_vanish hw b b' d e,abs_zero,mul_zero]
    exact mul_nonneg (factor_nonneg _) (by positivity)
  have t : (R:ℝ)^((1:ℝ)/4) ≤ (w:ℝ)^((1:ℝ)/4) * (pack s:ℝ)^((1:ℝ)/4) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (le_of_not_ge e)) (by norm_num)
  exact (mul_le_mul t (loss_abs hw R b b' d s) (abs_nonneg _) (by positivity)).trans_eq
    (by unfold factor;ring)

set_option maxHeartbeats 940000 in
theorem error {w N b b' d : ℕ} {A : Finset ℕ} {r r' : ℕ → ℕ}
    (hw : 0 < w) (hd : 0 < d) (f : Fit w b b' d r) (g : Fit w b' b d r')
    (h : Pool w (radius N) A) :
    (radius N:ℝ)^((1:ℝ)/4) * |reference w b b' d A - finiteMain N w b b' r r'| ≤
      factor w * ((#d.divisors:ℝ)^2 * universal) := by
  rw [exact_main f g hw h]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_bound hd h.good) (factor_nonneg w))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun s _ => weighted_loss hw _ _ _ _ s

set_option maxHeartbeats 940000 in
theorem radius_root {N : ℕ} (hn : 1 ≤ N) :
    (N:ℝ)^(0.1249975:ℝ) ≤ 2*(radius N:ℝ)^((1:ℝ)/4) := by
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ (N:ℝ)^((49999:ℝ)/100000) := Real.one_le_rpow np (by norm_num)
  have pr : (1:ℝ) ≤ radius N :=
    by exact_mod_cast (Nat.le_floor (by simpa using hn1) : 1 ≤ radius N)
  have s : (N:ℝ)^((49999:ℝ)/100000) ≤ 2 * (radius N:ℝ) := by
    have l : (N:ℝ)^((49999:ℝ)/100000) < (radius N:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have a : (2:ℝ)^((1:ℝ)/4) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _)
  rw [show (0.1249975:ℝ) = (49999/100000) * (1/4) by norm_num,
    Real.rpow_mul (by positivity)]
  refine (Real.rpow_le_rpow (by positivity) s (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right a (by positivity)

set_option maxHeartbeats 940000 in
theorem div_small :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      (#d.divisors:ℝ)^2 ≤ (N:ℝ)^(0.01:ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Det.ceiling_small 1 2 (by norm_num : (0:ℝ) < 0.01))] with N hn
  intro d hd dn
  have v : #d.divisors ≤ Det.ceiling N :=
    le_sup (f:=fun i : ℕ => #i.divisors) (mem_Icc.mpr ⟨hd,dn⟩)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr v) 2).trans
    (hn N (by rw [pow_one]))

set_option maxHeartbeats 940000 in
theorem uniform {w : ℕ} (hw : 0 < w) :
    ∀ᶠ N : ℕ in atTop, ∀ (d b b' : ℕ) (r r' : ℕ → ℕ) (A : Finset ℕ),
      0 < d → d ≤ N → Fit w b b' d r → Fit w b' b d r' → Pool w (radius N) A →
      |reference w b b' d A - finiteMain N w b b' r r'| ≤ (N:ℝ)^(-0.11:ℝ) := by
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0049975)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,div_small,
    t.eventually_ge_atTop (2 * factor w * universal)] with N hn sv stiff
  intro d b b' r r' A hd dn f g h
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have e := error hw hd f g h
  change 2 * factor w * universal ≤ (N:ℝ)^(0.0049975:ℝ) at stiff
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^(0.1249975:ℝ) by positivity)
  calc
    _ ≤ 2 * ((radius N:ℝ)^((1:ℝ)/4) *
          |reference w b b' d A - finiteMain N w b b' r r'|) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (radius_root hn) (abs_nonneg _)
    _ ≤ 2 * (factor w * ((#d.divisors:ℝ)^2 * universal)) :=
      mul_le_mul_of_nonneg_left e (by norm_num)
    _ = 2 * factor w * universal * (#d.divisors:ℝ)^2 := by ring
    _ ≤ (N:ℝ)^(0.0049975:ℝ) * (N:ℝ)^(0.01:ℝ) :=
      mul_le_mul stiff (sv _ hd dn) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add np,← Real.rpow_add np];norm_num

end
end R124.Paper.Euler
end

-- R124Port.EulerProduct
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

open Filter Topology

set_option maxHeartbeats 940000 in
def term (w d p : ℕ) : ℝ := if p.Prime ∧ p ∉ w.primeFactors then sing p d else 0
set_option maxHeartbeats 940000 in
def singular (w d : ℕ) : ℝ := ∏' p : ℕ, (1 + term w d p)

set_option maxHeartbeats 940000 in
def main (w b b' d : ℕ) : ℝ := localBase w b * localBase w b' / w * singular w d

set_option maxHeartbeats 940000 in
theorem term_summable (w : ℕ) {d : ℕ} (hd : 0 < d) : Summable (term w d) := by
  apply decay_sum.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop d] with p hp
  rw [term,Real.norm_eq_abs]
  split
  · rename_i h
    have nd : ¬ p ∣ d := fun e => not_le_of_gt hp (Nat.le_of_dvd hd e)
    have e := Real.one_le_rpow (by exact_mod_cast h.1.one_le : (1:ℝ) ≤ p)
      (by norm_num : (0:ℝ) ≤ 1/4)
    exact (le_mul_of_one_le_right (abs_nonneg _) e).trans (p_decay h.1 nd)
  · rw [abs_zero]; unfold decay; positivity

set_option maxHeartbeats 940000 in
theorem term_limit (w : ℕ) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun Y => ∏ p ∈ primes w Y, (1 + sing p d)) atTop (𝓝 (singular w d)) := by
  have m := Real.multipliable_one_add_of_summable (term_summable w hd)
  refine (m.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)).congr ?_
  intro Y
  change ∏ p ∈ range (Y+1), (1+term w d p) = _
  have e : (range (Y+1)).filter (fun p => p.Prime ∧ p ∉ w.primeFactors) = primes w Y := by
    ext p
    simp only [primes,mem_filter,mem_range,mem_Icc]
    exact ⟨fun x => ⟨⟨x.2.1.one_le,Nat.lt_succ_iff.mp x.1⟩,x.2⟩,
      fun x => ⟨Nat.lt_succ_iff.mpr x.1.2,x.2⟩⟩
  rw [← e,prod_filter]
  refine prod_congr rfl fun p _ => ?_
  unfold term
  split <;> simp

set_option maxHeartbeats 940000 in
theorem main_limit (w b b' : ℕ) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun Y => reference w b b' d (primes w Y)) atTop (𝓝 (main w b b' d)) :=
  (term_limit w hd).const_mul _

set_option maxHeartbeats 940000 in
theorem uniform_product {w : ℕ} (hw : 0 < w) :
    ∀ᶠ N : ℕ in atTop, ∀ (d b b' : ℕ) (r r' : ℕ → ℕ),
      0 < d → d ≤ N → Fit w b b' d r → Fit w b' b d r' →
      |main w b b' d - finiteMain N w b b' r r'| ≤ (N:ℝ)^(-0.11:ℝ) := by
  filter_upwards [uniform hw] with N e
  intro d b b' r r' hd dn f g
  apply le_of_tendsto ((main_limit w b b' hd).sub_const (finiteMain N w b b' r r')).abs
  filter_upwards [eventually_ge_atTop (radius N)] with Y hy
  exact e d b b' r r' _ hd dn f g (primes_pool _ hy)

set_option maxHeartbeats 940000 in
theorem local_nonneg (w b : ℕ) : 0 ≤ localBase w b := by
  unfold localBase unitDensity
  split <;> positivity

set_option maxHeartbeats 940000 in
theorem sing_nonneg {p : ℕ} (hp : p.Prime) (d : ℕ) : 0 ≤ 1 + sing p d := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have z := ppositive hp
  rw [sing,add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ (by positivity)]
  by_cases hd : p ∣ d
  · rw [mark_true hd];nlinarith
  rw [mark_false hd];nlinarith

set_option maxHeartbeats 940000 in
theorem singular_nonneg (w : ℕ) {d : ℕ} (hd : 0 < d) : 0 ≤ singular w d := by
  refine ge_of_tendsto (term_limit w hd) (Eventually.of_forall fun Y => ?_)
  exact Finset.prod_nonneg (fun p hp => sing_nonneg (mem_filter.mp hp).2.1 d)

set_option maxHeartbeats 940000 in
theorem main_nonneg (w b b' : ℕ) {d : ℕ} (hd : 0 < d) : 0 ≤ main w b b' d :=
  mul_nonneg (div_nonneg (mul_nonneg (local_nonneg _ _) (local_nonneg _ _))
    (Nat.cast_nonneg _)) (singular_nonneg _ hd)

end
end R124.Paper.Euler
end

-- R124Port.SieveGeometry
section
namespace R124.Paper.Switch
noncomputable section

set_option maxHeartbeats 1100000 in
def v (s : ℝ) : ℝ := min ((1+s)/2) (min ((32-34*s)/39) (57/64-3*s/2))

set_option maxHeartbeats 1100000 in
theorem caps (s : ℝ) :
    v s ≤ (1+s)/2 ∧ v s ≤ (32-34*s)/39 ∧ v s ≤ 57/64-3*s/2 :=
  ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
   le_trans (min_le_right _ _) (min_le_right _ _)⟩

set_option maxHeartbeats 1100000 in
theorem formula (s : ℝ) :
    v s = if s ≤ 25/128 then (1+s)/2 else 57/64-3*s/2 := by
  unfold v
  split
  · exact min_eq_left (le_min (by linarith) (by linarith))
  · rw [min_eq_right (show 57/64-3*s/2 ≤ (32-34*s)/39 by linarith)]
    exact min_eq_right (by linarith)

set_option maxHeartbeats 1100000 in
theorem excess {s : ℝ} (h : s ≤ 2/9) : 1/3+1/576 ≤ v s-s := by
  rw [formula]; split <;> linarith

set_option maxHeartbeats 1100000 in
theorem room {x : ℝ} (h : x ≤ 25/128) : 3*x+3/256 ≤ v x := by
  rw [formula, ite_eq_left h]; linarith

set_option maxHeartbeats 1100000 in
theorem decrease {s t : ℝ} (h : s ≤ t) : v t-t ≤ v s-s := by
  rw [formula, formula]; split <;> split <;> linarith

set_option maxHeartbeats 1100000 in
theorem corner {l s u : ℝ} (hl : l ≤ s) (hu : s ≤ u) : min (v l) (v u) ≤ v s := by
  have c := (caps l).1
  have d := (caps u).2.2
  have e := min_le_left (v l) (v u)
  have f := min_le_right (v l) (v u)
  rw [formula s]; split <;> linarith

set_option maxHeartbeats 1100000 in
theorem cube {x X l s u : ℝ} (hx : x ≤ X)
    (hl : l ≤ s) (hu : s ≤ u)
    (hc : (1+X)/2 < min (v l) (v u)) (hd : 2*X < v u-u) :
    max (v x) (2*x+s) < v s := by
  have hc' := hc.trans_le (corner hl hu)
  have hd' := hd.trans_le (decrease hu)
  exact max_lt (by linarith [(caps x).1]) (by linarith)

set_option maxHeartbeats 1100000 in
theorem dispersion {s T u A C δ : ℝ}
    (ha : A ≤ u-δ) (hc : C ≤ T-s-u+δ) (ht : T+2*δ ≤ v s)
    (hd : 0 < δ) :
    A < u ∧ 2*u+s+2*C ≤ 1-2*δ ∧
    7/32+u+A+5*s+2*C ≤ 2-3*δ ∧
    (1+2*(7/32))*u+A+(5-2*(7/32))*s+(2+2*(7/32))*C ≤ 2-3*δ := by
  obtain ⟨a,b,c⟩ := caps s
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1100000 in
def Fits : List ℝ → ℝ → Prop
  | [], _ => True
  | t::ts, R => 2*t ≤ R ∧ Fits ts (R-t)

set_option maxHeartbeats 1100000 in
theorem allocate (xs : List ℝ) (A C : ℝ)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (h : Fits xs (A+C)) :
    ∃ ys zs : List ℝ, xs.Perm (ys++zs) ∧ ys.sum ≤ A ∧ zs.sum ≤ C := by
  induction xs generalizing A C with
  | nil => exact ⟨[],[],List.Perm.refl _,by simpa,by simpa⟩
  | cons t ts ih =>
    rw [Fits] at h
    by_cases he : t ≤ A
    · obtain ⟨ys,zs,p,m,n⟩ := ih (A-t) C (by linarith) hc
        (by rw [show A-t+C=A+C-t by ring]; exact h.2)
      exact ⟨t::ys,zs,List.Perm.cons t p,by rw [List.sum_cons]; linarith,n⟩
    · obtain ⟨ys,zs,p,m,n⟩ := ih A (C-t) ha (by linarith [h.1])
        (by rw [show A+(C-t)=A+C-t by ring]; exact h.2)
      exact ⟨ys,t::zs,(List.Perm.cons t p).trans (List.perm_middle.symm),m,
        by rw [List.sum_cons]; linarith⟩

end
end R124.Paper.Switch
end

-- R124Port.MarkedSieve
section
namespace R124.Paper.Marked
open Finset
noncomputable section

set_option maxHeartbeats 1000000 in
def before (P : Finset ℕ) (z : ℕ) := P.filter (· < z)
set_option maxHeartbeats 1000000 in
def alive (D : Finset ℕ) (z : ℕ) : ℝ := if ∀ p ∈ D, z ≤ p then 1 else 0

set_option maxHeartbeats 1000000 in
theorem least_hit {D P : Finset ℕ} (h : D ⊆ P) (z : ℕ) :
    alive D z = 1 - ∑ p ∈ before P z, if p ∈ D then alive D p else 0 := by
  by_cases g : ∀ p ∈ D, z ≤ p
  · have f : ∀ p ∈ before P z, (if p ∈ D then alive D p else 0) = 0 := by
      intro p hp
      exact ite_eq_right fun a => (not_lt_of_ge (g p a)) (mem_filter.mp hp).2
    rw [sum_eq_zero f,alive,ite_eq_left g,sub_zero]
  · have w : ∃ p ∈ D, p < z := by push Not at g; exact g
    obtain ⟨q,hq,lq⟩ := w
    have n : D.Nonempty := ⟨q,hq⟩
    let p := D.min' n
    have hp : p ∈ D := min'_mem _ _
    have m : ∀ i ∈ D, p ≤ i := fun i hi => min'_le _ i hi
    have v : p ∈ before P z := mem_filter.mpr ⟨h hp,(m q hq).trans_lt lq⟩
    rw [sum_eq_single_of_mem p v,ite_eq_left hp,alive,alive,ite_eq_right g,ite_eq_left m,sub_self]
    intro i _ ne
    split
    next hi =>
      have f : ¬ ∀ j ∈ D, i ≤ j := fun a => ne (le_antisymm (a p hp) (m i hi))
      exact ite_eq_right f
    next => rfl

variable {ι : Type*} (rows : Finset ι) (w : ι → ℝ) (D : ι → Finset ℕ)
set_option maxHeartbeats 1000000 in
def base (A : Finset ℕ) : ℝ := ∑ i ∈ rows, if A ⊆ D i then w i else 0
set_option maxHeartbeats 1000000 in
def count (A : Finset ℕ) (z : ℕ) : ℝ :=
  ∑ i ∈ rows, if A ⊆ D i then w i * alive (D i) z else 0

set_option maxHeartbeats 1000000 in
theorem buchstab (P : Finset ℕ) (d : ∀ i ∈ rows, D i ⊆ P) (A : Finset ℕ) (z : ℕ) :
    count rows w D A z = base rows w D A -
      ∑ p ∈ before P z, count rows w D (insert p A) p := by
  unfold count base
  rw [sum_comm (s := before P z), ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [least_hit (d i hi),mul_sub,mul_one,mul_sum]
  by_cases a : A ⊆ D i
  · simp only [insert_subset_iff,a,and_true,ite_true,mul_ite,mul_zero]
  · simp only [insert_subset_iff,a,and_false,ite_false,sum_const_zero,sub_zero]

set_option maxHeartbeats 1000000 in
theorem two_steps (P : Finset ℕ) (d : ∀ i ∈ rows, D i ⊆ P) (p : ℕ) :
    count rows w D {p} p = base rows w D {p} -
      (∑ q ∈ before P p, base rows w D {q,p}) +
      ∑ q ∈ before P p, ∑ l ∈ before P q, count rows w D {l,q,p} l := by
  rw [buchstab rows w D P d {p} p]
  have e : ∀ q, count rows w D {q,p} q = base rows w D {q,p} -
      ∑ l ∈ before P q, count rows w D {l,q,p} l :=
    fun q => buchstab rows w D P d {q,p} q
  simp_rw [e]
  rw [sum_sub_distrib]
  ring

set_option maxHeartbeats 1000000 in
theorem switched (P : Finset ℕ) (d : ∀ i ∈ rows, D i ⊆ P) (z : ℕ)
    (U L V B G : ℝ)
    (hu : base rows w D ∅ ≤ U)
    (hl : L ≤ ∑ p ∈ before P z, base rows w D {p})
    (hv : (∑ p ∈ before P z, ∑ q ∈ before P p, base rows w D {q,p}) ≤ V)
    (hb : B + G ≤ ∑ p ∈ before P z, ∑ q ∈ before P p, ∑ l ∈ before P q,
      count rows w D {l,q,p} l) :
    count rows w D ∅ z ≤ U - (L - V + B) - G := by
  rw [buchstab rows w D P d ∅ z]
  have a : ∀ p, count rows w D (insert p ∅) p = base rows w D {p} -
      (∑ q ∈ before P p, base rows w D {q,p}) +
      ∑ q ∈ before P p, ∑ l ∈ before P q, count rows w D {l,q,p} l :=
    fun p => two_steps rows w D P d p
  simp_rw [a]
  rw [sum_add_distrib,sum_sub_distrib]
  linarith only [hu,hl,hv,hb]

end
end R124.Paper.Marked
end

-- R124Port.DiagonalLimit
section
namespace R124.Paper.Center
open Filter Finset Local
noncomputable section

set_option maxHeartbeats 750000 in
theorem eventual_radius (w : ℕ) : ∀ᶠ N : ℕ in atTop, w ≤ radius N := by
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 49999/100000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually_ge_atTop (w:ℝ)] with N h
  exact Nat.le_floor h

set_option maxHeartbeats 750000 in
theorem per_term {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ,
    Real.log N/2 * second w f i - gapValue N w f (i,i) ≤
      ((Real.log 2+η)/2 * (1-0.49999)) * cutoff N * second w f i +
        245000 * η * cutoff N := by
  filter_upwards [eventually_gt_atTop 0,eventual_radius w,short_tail h.positive hη,
    log_cut hη,Arcs.sharp_cutoff] with N hn r tail upper rough
  intro i
  have pos : 1 ≤ radius N / w := Nat.div_pos r h.positive
  have top : w * (radius N/w) ≤ radius N := Nat.mul_div_le _ _
  refine (diagonal_bound h hn pos top i).trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ (second_nonneg _ _ _)) ?_)
  · linarith only [upper,gain_lower hn]
  · linarith only [tail,mul_le_mul_of_nonneg_left rough hη.le,
      mul_nonneg hη.le (Nat.cast_nonneg (α:=ℝ) (cutoff N))]

set_option maxHeartbeats 750000 in
theorem rate_control {ε η : ℝ} (_e : 0 < ε) (v : 0 < η)
    (h : η ≤ 1) (m : η ≤ ε/250000) :
    (Real.log 2+η)/2 * (1-0.49999) * (1.32+η) + 245000*η ≤
    Real.log 2/2 * (1-0.49999) * 1.32 + ε := by
  linarith only [v,m,mul_le_mul_of_nonneg_right h v.le,
    mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le v.le]

set_option maxHeartbeats 750000 in
theorem main_diag_limit (hd : momentD W weight ≤ 1.32) :
    Upper mainDiag (Real.log 2/2 * (1-0.49999) * 1.32) := by
  intro ε e
  let η := min (1:ℝ) (ε/250000)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have lo : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [(per_term actual hη).filter_mono lo,
    (second_bound actual W_odd hd hη).filter_mono lo,(cutoff_tendsto.eventually_gt_atTop 0).filter_mono lo] with N p s n
  let L := cutoff N
  have l : 0 < (L:ℝ) := by exact_mod_cast n
  let c := (Real.log 2+η)/2 * (1-0.49999)
  have v : 0 ≤ c := by unfold c; positivity
  have u := sum_le_sum (s:=box L) (fun i _ => p i)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_box] at u
  rw [mainDiag,div_le_iff₀ (by positivity)]
  refine u.trans ?_
  calc
    _ ≤ c * L * ((1.32+η)*L) + L * (245000*η*L) := add_le_add (mul_le_mul_of_nonneg_left s (mul_nonneg v l.le)) le_rfl
    _ = (c * (1.32+η) + 245000*η) * (L:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rate_control e hη (min_le_left _ _) (min_le_right _ _))
      (sq_nonneg (L:ℝ))

set_option maxHeartbeats 750000 in
theorem diagonal_of_moment (g : DirichletGRH) (hd : momentD W weight ≤ 1.32) :
    Upper (fun n => diag n (cutoff n) weight (residual n))
      (Real.log 2/2 * (1-0.49999) * 1.32) := diag_limit g (main_diag_limit hd)

end
end R124.Paper.Center
end

-- R124Port.Reduction
section
namespace R124.Paper.Center
open Local Arcs Model
noncomputable section

structure Remaining (select : ℕ → Bool) : Prop where
  localFactors : FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  primePairs : Upper (fun n => cross n (cutoff n) weight mang - 3.414 * mainOff n) 0
  majorArcs : majorSmall
  rows : ∀ r ∈ models, select r.pos = true → ∃ v, ArithmeticRow r v

theorem arithmetic (g : DirichletGRH) {select : ℕ → Bool} (h : Remaining select) :
    Arithmetic select :=
  ⟨accuracy g h.localFactors,
    ⟨diagonal_of_moment g h.diagonal,off_limit g h.differences,off_sieve g h.primePairs⟩,
    h.majorArcs,h.rows⟩

theorem existence_of_remaining (g : PrimitiveGRH) (h : Remaining Subtable.small) : Existence :=
  three_powers (arithmetic (all_of_primitive g) h)

theorem quantitative_of_remaining (g : PrimitiveGRH) (h : Remaining Subtable.large)
    (hn : 0.92 ≤ normalizer) (hp : PairUpper) (hs : SideMoment) : Claim :=
  three_powers_quantitative (arithmetic (all_of_primitive g) h) hn hp hs

end
end R124.Paper.Center
end

-- R124Port.PrimeTransfer
section
namespace R124.Paper.PrimeTransfer
open Center Local Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

set_option maxHeartbeats 1200000 in
def pairs (N : ℕ) (ij : Pair) := (coincident N ij).filter fun a =>
  a.1.Prime ∧ a.2.Prime

set_option maxHeartbeats 1200000 in
def perClass (N : ℕ) (ij : Pair) (b : ℕ) : ℝ :=
  (#{a ∈ pairs N ij | a.1 % W = b} : ℝ) * (Real.log N^2 / (2*N))

set_option maxHeartbeats 1200000 in
def weighted (f : ℕ → ℝ) (ij : Pair) :=
  ∑ b ∈ range W, weight (b+2^ij.1)^2 * f b

set_option maxHeartbeats 1200000 in
def average (N : ℕ) (f : Pair → ℕ → ℝ) :=
  (∑ ij ∈ off (cutoff N), weighted (f ij) ij)/(cutoff N:ℝ)^2

set_option maxHeartbeats 1200000 in
theorem weightSq (j : ℕ) : weight j^2 ≤ 490000 := by
  have t := actual.bounded j
  have r := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at r
  exact r.trans_eq (by norm_num)

set_option maxHeartbeats 1200000 in
theorem bad (N : ℕ) (ij : Pair) :
    (((coincident N ij) \ pairs N ij).filter (fun a => pairWt N weight mang ij a ≠ 0)).card
       ≤ 2 * Nat.sqrt N * Nat.log 2 N := by
  let p : ℕ → Pair := fun x => (x,x+2^ij.1-2^ij.2)
  let q : ℕ → Pair := fun y => (y+2^ij.2-2^ij.1,y)
  have sub : ((coincident N ij \ pairs N ij).filter (fun a => pairWt N weight mang ij a ≠ 0))
      ⊆ (highPowers N).image p ∪ (highPowers N).image q := by
    rintro ⟨x,y⟩ ha
    obtain ⟨dif,nz⟩ := mem_filter.mp ha
    obtain ⟨co,no⟩ := mem_sdiff.mp dif
    obtain ⟨inbox,h⟩ := mem_filter.mp co
    have xn := (mem_Icc.mp (mem_product.mp inbox).1).2
    have yn := (mem_Icc.mp (mem_product.mp inbox).2).2
    change x+2^ij.1 = y+2^ij.2 at h
    by_cases px : x.Prime
    · have py : ¬y.Prime := fun hp => no (mem_filter.mpr ⟨co,px,hp⟩)
      have c : Λ y ≠ 0 := fun z => nz (by simp [pairWt,mang,z])
      have d := mem_highPowers (n:=y) yn (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp c) py
      exact mem_union_right _ (mem_image.mpr ⟨y,d,Prod.ext (by simp only [q];omega) rfl⟩)
    · have c : Λ x ≠ 0 := fun z => nz (by simp [pairWt,mang,z])
      have d := mem_highPowers (n:=x) xn (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp c) px
      exact mem_union_left _ (mem_image.mpr ⟨x,d,Prod.ext rfl (by simp only [p];omega)⟩)
  have s : #(highPowers N) ≤ Nat.sqrt N * Nat.log 2 N := by
    exact card_image_le.trans_eq (by rw [card_product,card_box,card_box])
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  exact ((Nat.add_le_add (card_image_le.trans s) (card_image_le.trans s))).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem logBound {N : ℕ} {a ij : Pair} (ha : a ∈ coincident N ij) :
    pairWt N weight mang ij a ≤ weight (a.1+2^ij.1)^2 * (Real.log N^2/(2*N)) := by
  have e : ∀ x ∈ box N, Λ x ≤ Real.log N := by
    intro x hx
    obtain ⟨u,v⟩ := mem_Icc.mp hx
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast u) (by exact_mod_cast v))
  obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp ha).1
  rw [pair_meets (mem_filter.mp ha).2,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by positivity)
  rw [sq]
  exact mul_le_mul (e _ u) (e _ v) ArithmeticFunction.vonMangoldt_nonneg
    (ArithmeticFunction.vonMangoldt_nonneg.trans (e _ u))

set_option maxHeartbeats 1200000 in
theorem good (N : ℕ) (ij : Pair) :
    (∑ a ∈ pairs N ij, pairWt N weight mang ij a) ≤ weighted (perClass N ij) ij := by
  have p (a : Pair) (_ : a ∈ pairs N ij) : a.1 % W ∈ range W :=
    mem_range.mpr (Nat.mod_lt _ actual.positive)
  rw [← sum_fiberwise_of_maps_to p,weighted]
  refine sum_le_sum fun b _ => ?_
  unfold perClass
  rw [mul_left_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hb,hb'⟩ := mem_filter.mp ha
  have eq : a.1 ≡ b [MOD W] := by rw [← hb']; exact (Nat.mod_modEq _ _).symm
  have l := logBound (mem_filter.mp hb).1
  rwa [actual.periodic (eq.add_right (2^ij.1))] at l

set_option maxHeartbeats 1200000 in
theorem prime_inner (N : ℕ) (ij : Pair) :
    inner N weight mang ij ≤ weighted (perClass N ij) ij + 196*deleteCost N := by
  have g : pairs N ij ⊆ coincident N ij := filter_subset _ _
  let F := pairWt N weight mang ij
  let c := (coincident N ij \ pairs N ij).filter fun a => F a ≠ 0
  have eq : ∑ a ∈ c, F a = ∑ a ∈ coincident N ij \ pairs N ij, F a := by
    refine sum_subset (filter_subset _ _) fun a ha no => ?_
    exact by_contra fun h => no (mem_filter.mpr ⟨ha,h⟩)
  rw [inner,← sum_sdiff g,add_comm]
  refine add_le_add (good N ij) ?_
  change (∑ a ∈ coincident N ij \ pairs N ij, F a) ≤ _
  rw [← eq]
  have p : 0 ≤ perPair N := by unfold perPair; positivity
  calc
    _ ≤ ∑ _a ∈ c, 196*perPair N := by
      refine sum_le_sum fun a ha => (logBound (mem_sdiff.mp (mem_filter.mp ha).1).1).trans ?_
      refine (mul_le_mul_of_nonneg_right (weightSq _) (by positivity)).trans_eq ?_
      unfold perPair
      ring
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,deleteCost,mul_left_comm (196:ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have t : c.card ≤ 2*Nat.sqrt N*Nat.log 2 N+1 := (bad N ij).trans (by omega)
      exact_mod_cast t

set_option maxHeartbeats 1200000 in
def Rows (K : ℕ → Pair → ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in EvenLarge, ∀ ij ∈ off (cutoff N), ∀ b ∈ range W,
     0 ≤ K N ij b ∧ perClass N ij b ≤ (c+ε)*K N ij b + ε

set_option maxHeartbeats 1200000 in
theorem sum_bound {K : ℕ → Pair → ℕ → ℝ} {c ε : ℝ} {N : ℕ}
    (hL : 0 < cutoff N) (he : 0 < ε) (hc : c+ε ≤ 3.414)
    (h : ∀ ij ∈ off (cutoff N), ∀ b ∈ range W,
      0 ≤ K N ij b ∧ perClass N ij b ≤ (c+ε)*K N ij b + ε) :
    cross N (cutoff N) weight mang ≤ 3.414 * average N (K N) +
      (W * (490000*ε) + 196*deleteCost N) := by
  let L := cutoff N
  have line : ∀ ij ∈ off L, inner N weight mang ij ≤
      3.414 * weighted (K N ij) ij + (W * (490000*ε) + 196*deleteCost N) := by
    intro ij hj
    refine (prime_inner N ij).trans ?_
    rw [← add_assoc]
    apply add_le_add_left
    calc
      weighted (perClass N ij) ij ≤ ∑ b ∈ range W,
          (3.414 * (weight (b+2^ij.1)^2 * K N ij b) + 490000*ε) := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨p,u⟩ := h ij hj b hb
        have t := u.trans (add_le_add (mul_le_mul_of_nonneg_right hc p) le_rfl)
        have v := mul_le_mul_of_nonneg_left t (sq_nonneg (weight (b+2^ij.1)))
        linarith only [v,mul_le_mul_of_nonneg_right (weightSq (b+2^ij.1)) he.le]
      _ = _ := by rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range,weighted]
  have a := sum_le_sum line
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at a
  have cs : ((off L).card:ℝ) ≤ (L:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (by simp)
  have cp : 0 ≤ deleteCost N := by unfold deleteCost perPair; positivity
  have ct := mul_le_mul_of_nonneg_right cs (show 0 ≤ W * (490000*ε) + 196*deleteCost N by positivity)
  have lp : 0 < (L:ℝ)^2 := pow_pos (by exact_mod_cast hL) _
  unfold cross average
  rw [← mul_div_assoc,div_le_iff₀ lp,add_mul,div_mul_cancel₀ _ lp.ne']
  change (∑ ij ∈ off L, inner N weight mang ij) ≤ 3.414 * (∑ ij ∈ off L, weighted (K N ij) ij) +
      (W * (490000*ε) + 196*deleteCost N) * (L:ℝ)^2
  linarith only [a,ct]

set_option maxHeartbeats 1200000 in
theorem transfer {K : ℕ → Pair → ℕ → ℝ} {c : ℝ} (hc : c < 3.414)
    (s : Rows K c) (local_estimate : Upper (fun n => average n (K n)-mainOff n) 0) :
    Upper (fun n => cross n (cutoff n) weight mang - 3.414 * mainOff n) 0 := by
  intro ε he
  let η := min (3.414-c) (ε / ((W:ℝ)*2000000))
  have wp : 0 < (W:ℝ) := by exact_mod_cast W_pos
  have hp : 0 < η := lt_min (by linarith) (by positivity)
  have a : c+η ≤ 3.414 := by linarith only [show η ≤ 3.414-c from min_le_left _ _]
  have v : W * (490000*η) ≤ ε/4 := by
    have e := (le_div_iff₀ (by positivity : (0:ℝ)<(W:ℝ)*2000000)).mp
      (show η ≤ ε / ((W:ℝ)*2000000) from min_le_right _ _)
    linarith only [e,he]
  have lo : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [s η hp, local_estimate (ε/10) (by positivity),
    (cutoff_tendsto.eventually_gt_atTop 0).filter_mono lo,
    (deleteCost_tendsto.eventually (ge_mem_nhds
      (show (0:ℝ) < ε/1000 by positivity))).filter_mono lo] with N d e p g
  have u := sum_bound (K:=K) p hp a d
  linarith only [u,e,g,v,he]

end
end R124.Paper.PrimeTransfer
end

-- R124Port.SieveTransfer
section
namespace R124.Paper.PrimeTransfer
open Center Local Finset Filter Topology Marked
noncomputable section

set_option maxHeartbeats 1000000 in
def candidates (N : ℕ) (ij : Pair) (b : ℕ) :=
  (coincident N ij).filter fun a => a.1.Prime ∧ a.1 % W = b
set_option maxHeartbeats 1000000 in
def startWeight (N : ℕ) (H : Finset ℕ) (a : Pair) : ℝ :=
  if ∀ p ∈ H, ¬ p ∣ a.2 then Real.log N^2 / (2*N) else 0
set_option maxHeartbeats 1000000 in
def marks (P : Finset ℕ) (a : Pair) := P.filter (· ∣ a.2)
set_option maxHeartbeats 1000000 in
def validMarks (N : ℕ) (H : Finset ℕ) :=
  ∀ p ∈ H, p.Prime ∧ p*p ≤ N

set_option maxHeartbeats 1000000 in
theorem sifted_upper {N : ℕ} (hn : 2 ≤ N) (ij : Pair) (b : ℕ)
    {H P : Finset ℕ} (hh : validMarks N H) (hp : validMarks N P) :
    perClass N ij b ≤
      count (candidates N ij b) (startWeight N H) (marks P) ∅ (N+1) + deleteCost N := by
  let c := candidates N ij b
  let A := {a ∈ pairs N ij | a.1 % W = b}
  let k := Real.log N^2 / (2*N)
  let f (a : Pair) := startWeight N H a * alive (marks P a) (N+1)
  have kp : 0 ≤ k := by unfold k; positivity
  have fp : ∀ a, 0 ≤ f a := by
    intro a
    unfold f startWeight alive
    split <;> split <;> positivity
  have sub : A ⊆ c := by
    intro a ha
    obtain ⟨x,y⟩ := mem_filter.mp ha
    obtain ⟨i,j,_⟩ := mem_filter.mp x
    exact mem_filter.mpr ⟨i,j,y⟩
  have subhigh : A.filter (fun a => a.2*a.2 ≤ N) ⊆
      (highPowers N).image (fun y => (y+2^ij.2-2^ij.1,y)) := by
    intro a ha
    obtain ⟨x,y⟩ := mem_filter.mp ha
    obtain ⟨i,_,j⟩ := mem_filter.mp (mem_filter.mp x).1
    have e : a.1+2^ij.1=a.2+2^ij.2 := (mem_filter.mp i).2
    exact mem_image.mpr ⟨_,small_in_cover hn j y,Prod.ext (by dsimp;omega) rfl⟩
  have per : ∀ a ∈ A, k ≤ f a + (if a.2*a.2 ≤ N then k else 0) := by
    intro a ha
    by_cases h : a.2*a.2 ≤ N
    · rw [ite_eq_left h]; exact le_add_of_nonneg_left (fp _)
    have z : a.2.Prime := (mem_filter.mp (mem_filter.mp ha).1).2.2
    have nn (J : Finset ℕ) (hj : validMarks N J) (p : ℕ) (pj : p ∈ J) : ¬p ∣ a.2 := by
      intro u
      have eq := (Nat.prime_dvd_prime_iff_eq (hj _ pj).1 z).mp u
      exact h (eq ▸ (hj _ pj).2)
    have empty : marks P a = ∅ := filter_eq_empty_iff.mpr (nn P hp)
    unfold f startWeight
    rw [ite_eq_left (nn H hh)]
    simp [k,alive,empty,h]
  have y := sum_le_sum per
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at y
  unfold count
  simp only [empty_subset,ite_true]
  refine y.trans (add_le_add (sum_le_sum_of_subset_of_nonneg sub fun a _ _ => fp a) ?_)
  have sz : (A.filter (fun a => a.2*a.2 ≤ N)).card ≤ Nat.sqrt N * Nat.log 2 N :=
    (card_le_card subhigh).trans (card_image_le.trans (card_image_le.trans_eq
      (by rw [card_product,card_box,card_box])))
  have sz' : (↑(A.filter (fun a => a.2*a.2 ≤ N)).card:ℝ) ≤
      2 * (Nat.sqrt N:ℝ) * Nat.log 2 N + 1 := by
    exact_mod_cast (show (A.filter (fun a => a.2*a.2 ≤ N)).card ≤
      2 * Nat.sqrt N * Nat.log 2 N + 1 by nlinarith)
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact mul_le_mul sz' (by unfold k perPair; field_simp; nlinarith [sq_nonneg (Real.log N)])
    kp (by positivity)

set_option maxHeartbeats 1000000 in
def LayerBounds (N : ℕ) (ij : Pair) (b : ℕ) (K ε A L V B G : ℝ) : Prop :=
  0 ≤ K ∧ ∃ H P : Finset ℕ, validMarks N H ∧ validMarks N P ∧
    let r := candidates N ij b
    let w := startWeight N H
    let d := marks P
    let e := ε*(K+1)
    base r w d ∅ ≤ A*K+e ∧
    L*K-e ≤ ∑ p ∈ before P (N+1), base r w d {p} ∧
    (∑ p ∈ before P (N+1), ∑ q ∈ before P p, base r w d {q,p}) ≤ V*K+e ∧
    (B+G)*K-e ≤ ∑ p ∈ before P (N+1), ∑ q ∈ before P p, ∑ l ∈ before P q,
      count r w d {l,q,p} l

set_option maxHeartbeats 1000000 in
def Distribution (K : ℕ → Pair → ℕ → ℝ) (A L V B G : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in EvenLarge, ∀ ij ∈ off (cutoff N), ∀ b ∈ range W,
    LayerBounds N ij b (K N ij b) ε A L V B G

set_option maxHeartbeats 1000000 in
theorem row_of_layer {N b : ℕ} {ij : Pair} {K ε A L V B G : ℝ}
    (hn : 2 ≤ N) (he : 0 < ε) (he' : deleteCost N ≤ ε/5)
    (bounds : LayerBounds N ij b K (ε/5) A L V B G) :
    0 ≤ K ∧ perClass N ij b ≤ (A-(L-V+B)-G+ε)*K + ε := by
  obtain ⟨k,H,P,x,y,h₁,h₂,h₃,h₄⟩ := bounds
  let e := ε/5 * (K + 1)
  let w := startWeight N H
  let r := candidates N ij b
  have t := switched r w (marks P) P (fun a _ => filter_subset _ _) (N+1)
    (A*K + e) (L*K - e) (V*K + e)
    (B*K - e) (G*K) h₁ h₂ h₃
    (by rw [show B*K - e + G*K = (B+G)*K - e by ring]; exact h₄)
  refine ⟨k,(sifted_upper hn ij b x y).trans ?_⟩
  have g := mul_nonneg he.le k
  unfold e r w at t
  linarith only [g,t,he']

set_option maxHeartbeats 1000000 in
theorem rows_of_layers {K : ℕ → Pair → ℕ → ℝ} {A L V B G : ℝ}
    (h : Distribution K A L V B G) : Rows K (A-(L-V+B)-G) := by
  intro ε he
  have lo : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [h (ε/5) (by positivity),(eventually_ge_atTop 2).filter_mono lo,
    (deleteCost_tendsto.eventually (ge_mem_nhds (show (0:ℝ) < ε/5 by positivity))).filter_mono lo]
    with N u hn he'
  intro ij hj b hb
  exact row_of_layer hn he he' (u ij hj b hb)

set_option maxHeartbeats 1000000 in
theorem of_layers {K : ℕ → Pair → ℕ → ℝ} {A L V B G : ℝ}
    (distribution : Distribution K A L V B G)
    (stop : A-(L-V+B) ≤ 34420270280489756 / 10^16)
    (gain : 301167956520701 / 10^16 ≤ G)
    (local_estimate : Upper (fun n => average n (K n)-mainOff n) 0) :
    Upper (fun n => cross n (cutoff n) weight mang - 3.414 * mainOff n) 0 :=
  transfer (by linarith only [stop,gain]) (rows_of_layers distribution) local_estimate

end
end R124.Paper.PrimeTransfer
end

-- R124Port.OrientedSieve
section
namespace R124.Paper.PrimeTransfer
open Center Local Finset Filter Topology
noncomputable section

set_option maxHeartbeats 1000000 in
def centerClass (N : ℕ) (ij : Pair) (b : ℕ) : ℝ :=
  let d := 2^ij.1 - 2^ij.2
  ((N-d:ℕ):ℝ) * finiteMain N W b (b+d) (opposite d) (fun _ => d) / (2*N)

set_option maxHeartbeats 1000000 in
theorem directed_classes (N : ℕ) (ij : Pair) (ho : (2:ℕ)^ij.2 ≤ 2^ij.1) :
    directedValue N W weight ij = weighted (centerClass N ij) ij := by
  simp only [directedValue,predicted,weighted,pairFactor,centerClass,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [add_assoc, Nat.sub_add_cancel ho]
  ring

set_option maxHeartbeats 1000000 in
def OrderedLayers (A L V B G : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in EvenLarge, ∀ ij ∈ off (cutoff N),
    (2:ℕ)^ij.2 ≤ 2^ij.1 → ∀ b ∈ range W, ∃ K : ℝ,
    LayerBounds N ij b K ε A L V B G ∧ K ≤ centerClass N ij b + ε

set_option maxHeartbeats 1000000 in
theorem one_orientation {N : ℕ} {ij : Pair} {A L V B G δ : ℝ} (hn : 2 ≤ N)
    (ho : (2:ℕ)^ij.2 ≤ 2^ij.1) (he : 0 < δ) (hd : deleteCost N ≤ δ)
    (hc : A-(L-V+B)-G+5*δ ≤ 3.414)
    (h : ∀ b ∈ range W, ∃ K : ℝ,
      LayerBounds N ij b K δ A L V B G ∧ K ≤ centerClass N ij b + δ) :
    inner N weight mang ij ≤ 3.414 * directedValue N W weight ij +
      ((W:ℝ)*(4900000*δ) + 196*δ) := by
  rw [directed_classes N ij ho]
  apply (prime_inner N ij).trans
  rw [← add_assoc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hd (by norm_num))
  calc
    weighted (perClass N ij) ij ≤ ∑ b ∈ range W,
        (3.414 * (weight (b+2^ij.1)^2 * centerClass N ij b) + 4900000*δ) := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨K,u,v⟩ := h b hb
      obtain ⟨pos,m⟩ := row_of_layer (ε:=5*δ) hn (by positivity) (by linarith)
        (by rw [show 5*δ/5=δ by ring]; exact u)
      have e : perClass N ij b ≤ 3.414 * centerClass N ij b + 10*δ := by
        linarith only [m,v,he,mul_le_mul_of_nonneg_right hc pos]
      linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (weight (b+2^ij.1))),
        mul_le_mul_of_nonneg_right (weightSq (b+2^ij.1)) he.le]
    _ = _ := by rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range,weighted]

set_option maxHeartbeats 1000000 in
theorem of_ordered {A L V B G : ℝ} (h : OrderedLayers A L V B G)
    (stop : A-(L-V+B) ≤ 34420270280489756 / 10^16)
    (gain : 301167956520701 / 10^16 ≤ G) :
    Upper (fun n => cross n (cutoff n) weight mang - 3.414 * mainOff n) 0 := by
  intro ε he
  let δ := min (1/3000:ℝ) (ε / (4900000*W + 196))
  have hp : 0 < δ := lt_min (by norm_num) (by positivity)
  have hc : A-(L-V+B)-G+5*δ ≤ 3.414 := by
    linarith only [stop,gain,show δ ≤ 1/3000 from min_le_left _ _]
  have he' : (W:ℝ)*(4900000*δ)+196*δ ≤ ε := by
    have t := (le_div_iff₀ (by positivity : 0 < 4900000*(W:ℝ) + 196)).mp
      (show δ ≤ ε/(4900000*W+196) from min_le_right _ _)
    linarith only [t]
  have lo : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [h δ hp,(eventually_ge_atTop 2).filter_mono lo,
    (cutoff_tendsto.eventually_gt_atTop 0).filter_mono lo,
    (deleteCost_tendsto.eventually (ge_mem_nhds hp)).filter_mono lo] with N q hn hl hd
  have each (ij) (hi : ij ∈ off (cutoff N)) :
      inner N weight mang ij ≤ 3.414 * gapValue N W weight ij + ε := by
    unfold gapValue
    split
    · next ho => exact (one_orientation hn ho hp hd hc (q ij hi ho)).trans (by gcongr)
    · next ho =>
        have hj : ij.swap ∈ off (cutoff N) := by
          obtain ⟨a,b⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp a).2,(mem_product.mp a).1⟩,
            Ne.symm b⟩
        have o : (2:ℕ)^ij.swap.2 ≤ 2^ij.swap.1 := le_of_not_ge ho
        rw [swap_inner N weight mang ij]
        exact (one_orientation hn o hp hd hc (q _ hj o)).trans (by gcongr)
  have total := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at total
  have cs : ((off (cutoff N)).card:ℝ) ≤ (cutoff N:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (by simp)
  simp only [cross,mainOff,zero_add,← mul_div_assoc,← sub_div]
  rw [div_le_iff₀ (by positivity)]
  linarith only [total,mul_le_mul_of_nonneg_right cs he.le]

end
end R124.Paper.PrimeTransfer
end

-- R124Port.EulerGap
section
namespace R124.Paper.Euler
open Center Finset TypeOne
noncomputable section
open Classical

open Local Filter Topology PrimeTransfer
set_option maxHeartbeats 940000 in
def shift (ij : Pair) := 2^ij.1 - 2^ij.2

set_option maxHeartbeats 940000 in
def classMain (N : ℕ) (ij : Pair) (b : ℕ) :=
  let d := shift ij
  ((N-d:ℕ):ℝ) * main W b (b+d) d / (2*N)

set_option maxHeartbeats 940000 in
theorem small_power {i N : ℕ} (hn : 2 ≤ N) (hi : 1 ≤ i) (h : i ≤ cutoff N) :
    ((2^i : ℕ):ℝ) ≤ (N:ℝ) / (16 * Real.logb 2 N) := by
  have p : (2:ℝ) ≤ N := by exact_mod_cast hn
  have l : 1 ≤ Real.logb 2 N :=
    (Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) p)
  have q : 0 < (N:ℝ) / (16 * Real.logb 2 N) := by positivity
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,← Real.le_logb_iff_rpow_le
    (by norm_num : (1:ℝ)<2) q]
  exact (Nat.le_floor_iff' (Nat.one_le_iff_ne_zero.mp hi)).mp h

set_option maxHeartbeats 940000 in
theorem small_power_le {i N : ℕ} (hn : 2 ≤ N) (hi : 1 ≤ i) (h : i ≤ cutoff N) :
    16 * 2^i ≤ N := by
  have p : (2:ℝ) ≤ N := by exact_mod_cast hn
  have l : 1 ≤ Real.logb 2 N :=
    (Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) p)
  have a := (le_div_iff₀ (by positivity)).mp (small_power hn hi h)
  have z := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ ↑(2^i:ℕ) by positivity)
  exact_mod_cast (show 16 * ((2^i:ℕ):ℝ) ≤ (N:ℝ) by linarith only [z,a])

set_option maxHeartbeats 940000 in
theorem positive_shift {N : ℕ} {ij : Pair} (hn : 2 ≤ N) (hi : ij ∈ off (cutoff N))
    (ho : (2:ℕ)^ij.2 ≤ 2^ij.1) :
    0 < shift ij ∧ shift ij ≤ N := by
  obtain ⟨sq,ne⟩ := mem_filter.mp hi
  have t := mem_Icc.mp (mem_product.mp sq).1
  have a := small_power_le hn t.1 t.2
  have n : (2:ℕ)^ij.1 ≠ 2^ij.2 :=
    fun e => ne ((pow_right_strictMono₀ (by norm_num : (1:ℕ) < 2)).injective e)
  exact ⟨Nat.sub_pos_of_lt (lt_of_le_of_ne ho (Ne.symm n)),(Nat.sub_le _ _).trans
    ((Nat.le_mul_of_pos_left _ (by norm_num : 0<16)).trans a)⟩

set_option maxHeartbeats 940000 in
theorem gap_estimate :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N), (2:ℕ)^ij.2 ≤ 2^ij.1 →
      ∀ b : ℕ, |classMain N ij b - centerClass N ij b| ≤ (N:ℝ)^(-0.11:ℝ) := by
  filter_upwards [uniform_product W_pos,eventually_ge_atTop 2] with N h hn
  intro ij hi ho b
  obtain ⟨hd,dn⟩ := positive_shift hn hi ho
  let d := shift ij
  have a := h d b _ _ _ hd dn (fit_plus W b d) (fit_minus W b d)
  have p : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
  have u : ((N-d:ℕ):ℝ) ≤ N := by exact_mod_cast (Nat.sub_le N d)
  let v := finiteMain N W b (b+d) (opposite d) (fun _ => d)
  change |((N-d:ℕ):ℝ) * main W b (b+d) d / (2*N) - ((N-d:ℕ):ℝ)*v/(2*N)| ≤ _
  rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*N),
    abs_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ (by positivity),mul_comm _ (2*(N:ℝ))]
  exact mul_le_mul (u.trans (by linarith)) a (abs_nonneg _) (by positivity)

set_option maxHeartbeats 940000 in
theorem sum_estimate {w : ℕ} (hw : 0 < w) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, 0 < a → a ≤ N → ∀ b : ℕ,
      let b' := a+opposite b w
      |main w b b' a - finiteMain N w b b' (fun _ => a) (fun _ => a)| ≤
        (N:ℝ)^(-0.11:ℝ) := by
  filter_upwards [uniform_product hw] with N h
  intro a ha an b
  have e : b+(a+opposite b w) ≡ a [MOD w] := by
    have g := (minus b hw (opposite b w)).mp (Nat.ModEq.refl _)
    rw [show b + (a+opposite b w) = a + (opposite b w + b) by ring]
    simpa using (Nat.modEq_zero_iff_dvd.mpr g).add_left a
  have e' : a+opposite b w+b ≡ a [MOD w] := by rw [add_comm _ b]; exact e
  exact h _ _ _ _ _ ha an (fit_sum e) (fit_sum e')

end
end R124.Paper.Euler
end

-- R124Port.Tight
section
namespace R124.Paper

theorem three_small {N i j k : ℕ} (hn : 2 ≤ N) (hi : 1 ≤ i) (ij : i < j)
    (jk : j < k) (hk : k ≤ cutoff N) :
    64 * ((2^i + 2^j + 2^k : ℕ) : ℝ) * Real.logb 2 N ≤ 7 * (N : ℝ) := by
  have p : (2:ℝ) ≤ N := by exact_mod_cast hn
  have l : 1 ≤ Real.logb 2 N :=
    (Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) p)
  have a := (le_div_iff₀ (by positivity)).mp
    (Euler.small_power hn (by omega : 1 ≤ k) hk)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i + 2 ≤ k)
  have c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j + 1 ≤ k)
  rw [pow_add, show (2:ℕ)^2 = 4 by decide] at b
  rw [pow_succ] at c
  have u : (4:ℝ) * ((2^i + 2^j + 2^k : ℕ) : ℝ) ≤ 7 * ((2^k : ℕ) : ℝ) := by
    exact_mod_cast (show 4 * (2^i + 2^j + 2^k : ℕ) ≤ 7 * 2^k by omega)
  linarith only [a, mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ Real.logb 2 N)]

theorem sharpen (h : Existence) :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, Even N →
      ∃ p q i j k : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ Odd p ∧ Odd q ∧
        1 ≤ i ∧ i < j ∧ j < k ∧
        k ≤ ⌊Real.logb 2 ((N : ℝ) / (16 * Real.logb 2 N))⌋₊ ∧
        64 * ((2^i + 2^j + 2^k : ℕ) : ℝ) * Real.logb 2 N ≤ 7 * (N : ℝ) ∧
        N = p + q + 2^i + 2^j + 2^k := by
  obtain ⟨m,good⟩ := h
  refine ⟨max 2 m, ?_⟩
  intro N hN he
  have hn := Nat.even_iff.mp he
  obtain ⟨p,q,i,j,k,hp,hq,hne,hi,ij,jk,hk,e⟩ := good N (le_max_right _ _ |>.trans hN) hn
  have size := three_small ((le_max_left _ _).trans hN) hi ij jk hk
  have a := dvd_pow_self 2 (by omega : i ≠ 0)
  have b := dvd_pow_self 2 (by omega : j ≠ 0)
  have c := dvd_pow_self 2 (by omega : k ≠ 0)
  have pp := hp.eq_two_or_odd
  have qq := hq.eq_two_or_odd
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have oq : Odd q := Nat.odd_iff.mpr (by omega)
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact ⟨p,q,i,j,k,hp,hq,lt,op,oq,hi,ij,jk,hk,size,e⟩
  · rw [Nat.add_comm p q] at e
    exact ⟨q,p,i,j,k,hq,hp,gt,oq,op,hi,ij,jk,hk,size,e⟩

end R124.Paper
end

-- R124Port.KnownZeros
section
namespace R124.Paper.Center

theorem primitive_zeros : PrimitiveGRH :=
  LFunction_eq_zero_re_of_isPrimitive

theorem all_zeros : DirichletGRH :=
  all_of_primitive primitive_zeros

end R124.Paper.Center
end
