import Conjectures.Goldbach.LinnikThreeUnconditional.Basic03

-- R124Port.LanePacked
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
def radix : ℕ := 18446744073709551616

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def packed : List ℕ → ℕ
  | [] => 0
  | v::vs => v+radix*packed vs

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def rolled (d : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, v::vs => radix^(i % d)*v + rolled d (i+1) vs

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem roll_small (hd : 0 < d) (i vs) :
    rolled d i vs ≤ radix^(d-1) * vs.sum := by
  induction vs generalizing i with
  | nil => simp [rolled]
  | cons v vs ih =>
    have y := Nat.mod_lt i hd
    rw [rolled,List.sum_cons,mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right v
      (Nat.pow_le_pow_right (by decide : radix > 0) (by omega))) (ih _)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem roll_strict (hd : 0 < d) (h : vs.sum+1 < radix) (i) :
    rolled d i vs < radix^d-1 := by
  refine (roll_small hd _ _).trans_lt ?_
  have u : 0 < radix^(d-1) := pow_pos (by decide) _
  have z := Nat.mul_lt_mul_of_pos_left h u
  rw [mul_add,mul_one,←pow_succ, Nat.sub_add_cancel hd] at z
  omega

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem roll_power (d i : ℕ) : radix^(i % d) ≡ radix^i [MOD radix^d-1] := by
  have g : 1 ≡ radix^d [MOD radix^d-1] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow d _ (by decide : 0 < radix))).mpr dvd_rfl
  have z := (g.pow (i/d)).mul_left (radix^(i % d))
  rwa [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at z

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem roll_mod (d i vs) :
    rolled d i vs ≡ radix^i*packed vs [MOD radix^d-1] := by
  induction vs generalizing i with
  | nil => simp [rolled,packed];rfl
  | cons v vs ih =>
    have t := ((roll_power d i).mul_right v).add (ih (i+1))
    rw [rolled,packed,mul_add,←mul_assoc,←pow_succ]
    exact t

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem roll_decoded (hd : 0 < d) (h : vs.sum+1 < radix) (i) :
    radix^i*packed vs % (radix^d-1) = rolled d i vs := by
  rw [←show rolled d i vs % (radix^d-1) = _ from roll_mod d i vs]
  exact Nat.mod_eq_of_lt (roll_strict hd h _)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
structure Regular (a : Axis) : Prop where
  positive : 0 < a.d
  gpos : 0 < a.g
  divisor : a.g ∣ 24
  inv : 24*(a.d-a.j % a.d) ≡ a.g [MOD a.period]
  cop : a.d.Coprime (24/a.g)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def Axis.index (a : Axis) (s : ℕ) := ((a.d-a.j % a.d)*(s/a.g)) % a.d

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Regular.res (r : Regular a) (t : a.g ∣ s) :
    24*a.index s ≡ s [MOD a.period] := by
  have e : a.period ∣ 24*a.d := by
    rw [Axis.period,mul_comm 24]
    exact mul_dvd_mul_left a.d r.divisor
  have u := Nat.ModEq.mul_left' 24 (Nat.mod_modEq ((a.d-a.j % a.d)*(s/a.g)) a.d)
  have z := (r.inv.mul_right (s/a.g))
  rw [Nat.mul_div_cancel' t,mul_assoc] at z
  exact (u.of_dvd e).trans z

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Regular.hit (r : Regular a) (e : 24*i ≡ s [MOD a.period]) :
    a.period ∣ s ↔ a.d ∣ i := by
  rw [←e.dvd_iff dvd_rfl,Axis.period,mul_comm a.d,←Nat.mul_div_cancel' r.divisor,mul_assoc,
      Nat.mul_dvd_mul_iff_left r.gpos]
  exact ⟨r.cop.dvd_of_dvd_mul_left,fun w => dvd_mul_of_dvd_right w _⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Regular.toll_mod (r : Regular a) (e : 24*i ≡ s [MOD a.period]) (vs : List ℕ) :
    rolled a.d i vs ≡ toll a.period s vs [MOD radix] := by
  induction vs generalizing s i with
  | nil => rfl
  | cons v vs ih =>
    have q : 24*(i+1) ≡ s+24 [MOD a.period] := by rw [mul_add,mul_one]; exact e.add_right _
    simp only [rolled,toll,beq_iff_eq,←Nat.dvd_iff_mod_eq_zero,r.hit e]
    simp only [Nat.dvd_iff_mod_eq_zero]
    apply Nat.ModEq.add _ (ih q)
    split
    next h => rw [h,pow_zero,one_mul]
    next h => exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self radix h) _)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Regular.skipped (r : Regular a) (e : ¬ a.g ∣ s) (vs : List ℕ) :
    toll a.period s vs = 0 := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    have z : ¬a.period ∣ s := fun d => e ((dvd_mul_left _ _).trans d)
    have g : ¬a.g ∣ s+24 := fun d => e ((Nat.dvd_add_iff_left r.divisor).mpr d)
    simp only [toll,beq_iff_eq,←Nat.dvd_iff_mod_eq_zero,ite_eq_right z,ih g,zero_add]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def quickToll (s X : ℕ) (a : Axis) :=
  if s % a.g == 0 then (radix^(a.index s)*X % (radix^a.d-1)) % radix else 0

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Regular.quick (r : Regular a) (h : vs.sum+1 < radix) (s) :
    quickToll s (packed vs) a = toll a.period s vs := by
  simp only [quickToll,beq_iff_eq,←Nat.dvd_iff_mod_eq_zero]
  split
  next e =>
    rw [roll_decoded r.positive h,show rolled _ _ _ % radix = _ from r.toll_mod (r.res e) vs]
    exact Nat.mod_eq_of_lt ((bill_pick _ _ _ 0 0).2.trans_lt (by omega))
  next e => exact (r.skipped e vs).symm

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def Axis.seal (a : Axis) : Bool :=
  decide (0 < a.d ∧ 0 < a.g ∧ a.g ∣ 24 ∧
    (24*(a.d-a.j % a.d)) % a.period = a.g % a.period ∧ a.d.Coprime (24/a.g) ∧
    2 < a.p ∧ a.p ≤ 2097152 ∧ ¬ a.p ∣ 46410 ∧ a.p-2 ∣ supplement ∧
    a.p ∣ 2^a.period-1) &&
    (List.range (a.period-1)).all (fun i => decide (¬ a.p ∣ 2^(i+1)-1))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem sealed_axes : axes.all Axis.seal = true := by decide +kernel

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
structure Complete (a : Axis)  : Prop extends Regular a where
  gt : 2 < a.p
  lim : a.p ≤ 2097152
  outside : ¬ a.p ∣ 46410
  clears : a.p-2 ∣ supplement
  returns : a.p ∣ 2^a.period-1
  prior : ∀ i < a.period-1, ¬ a.p ∣ 2^(i+1)-1

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem complete (h : a ∈ axes) : Complete a := by
  have e := List.all_eq_true.mp sealed_axes a h
  simp only [Axis.seal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at e
  obtain ⟨⟨p,g,d,w,c,y,l,b,f,r⟩,m⟩ := e
  exact ⟨⟨p,g,d,w,c⟩,y,l,b,f,r,m⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def cash (s r X : ℕ) := (r, axes.map (quickToll s X))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem receipts_eq (h : vs.sum+1 < radix) (s : ℕ) :
    receipts s vs = cash s vs.sum (packed vs) := by
  refine Prod.ext rfl (List.map_congr_left ?_)
  intro a e
  exact ((complete e).toRegular.quick h _).symm

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem paid_by {X s : ℕ} {u : Bundle} (t : vs.sum+1 < radix)
    (e : packed vs = X) (w : cash s vs.sum X = u) : receipts s vs = u := by
  rw [receipts_eq t,e,w]

end
end R124.Paper.Moment
end
