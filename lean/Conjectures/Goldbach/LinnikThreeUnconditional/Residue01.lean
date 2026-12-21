import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentIndex
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrTailMoment
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileScaleDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSecondExpense
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSecondSampleBound
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondFinal
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HFullOpen
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileFinish
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentFinal
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MZero
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixArray
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixBox

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecDefs
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
-- The lower bound on the range parameter is relaxed from 0.024 to 0.003.
section
open Goldbach.Dyadic2k.HighModulus Finset Filter
noncomputable section

namespace MR.Rates

structure Fit (ε : ℝ) (H M N Q R A K : ℕ) : Prop where
  mp : 0 < M
  np : 0 < N
  qp : 0 < Q
  rp : 0 < R
  ap : 0 < A
  kp : 0 < K
  ml : H ≤ 10000000*M*N
  mu : M*N ≤ H
  ad : R ≤ 4*A*K ∧ A*K ≤ 2*R
  nlo : 0.003 ≤ r6Log H N
  nhi : r6Log H N ≤ 0.334
  qhi : r6Log H Q + 0.000009 ≤ r6Log H N
  total : r6Log H N + r6Log H R ≤ 0.598
  diag : 2*(r6Log H N+r6Log H R)-1+0.00015+0.60*ε ≤ r6Log H K
  dual : r6Log H K+(r6Log H N-r6Log H Q)/2+0.675*ε ≤ 0.24694

def ScaledMomentAt (ε : ℝ) (m H : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit ε H M N Q R A K → 0 < L →
    (L:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ) →
    (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (T v v' : ℝ),
    ((L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < L ∧ T = (L:ℝ)/H ∧ v' = T*v)) →
    ∀ (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    T^2 * BB.Rates.moment L (N/Q) (N*A) (N*R) K t v' ((Q:ℝ)*R^2/M/T) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

def ScaledMoment (ε : ℝ) : Prop :=
  ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, ScaledMomentAt ε m H

end MR.Rates

namespace MR.First

structure Scales (H L F C K : ℕ) (B U₀ : ℝ) : Prop where
  lp : 0 < L
  lh : L ≤ H
  fp : 0 < F
  fh : F ≤ H
  kp : 0 < K
  kh : K ≤ H
  cp : 0 < C
  ch : C ≤ H
  bp : 0 < B
  bk : B ≤ K
  lo : (L:ℝ)*F*B ≤ (H:ℝ)^(1/10^9:ℝ)*(C:ℝ)^2
  hi : (C:ℝ)^2 ≤ 2*10^8*H*F*B
  eb : 1 ≤ ((H:ℝ)^(1/10^9:ℝ))^100 * U₀ * B
  xb : 1 ≤ (H:ℝ)*B
  u₀ : 1 ≤ U₀
  uh : U₀ ≤ H
  ubk : U₀*B ≤ K
  mh : (⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊:ℝ) ≤ 2*(H:ℝ)^(1/10^9:ℝ)*K
  level : (2*(K:ℝ))^2 ≤ (H:ℝ)^(1/2:ℝ)

namespace Scales
variable {H L F C K : ℕ} {B U₀ : ℝ} (s : Scales H L F C K B U₀)
include s

theorem pos : 0 < H := s.lp.trans_le s.lh

theorem fh₂ : F ≤ H^2 := s.fh.trans (Nat.le_self_pow (by decide) _)

theorem kh₂ : K ≤ H^2 := s.kh.trans (Nat.le_self_pow (by decide) _)

theorem ch₂ : C ≤ H^2 := s.ch.trans (Nat.le_self_pow (by decide) _)

theorem bh₂ : B ≤ (H:ℝ)^2 := s.bk.trans (by exact_mod_cast s.kh₂)

theorem ch₃ : (C:ℝ) ≤ (H:ℝ)^3 := by
  exact_mod_cast s.ch.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem level_of {r t : ℕ} (h : r*t ≤ (2*K)^2) :
    ((r*t:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := (by exact_mod_cast h : ((r*t:ℕ):ℝ) ≤
      (2*(K:ℝ))^2).trans s.level

end Scales
end MR.First
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
-- The lower bound on the range parameter is relaxed from 0.024 to 0.003.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter FIGold
open Wang2.Pack (Weight save)
open JointTenth.Variance (Physical Budget Scale Mixed)
open scoped Classical
namespace MR

structure Rect (H M N : ℕ) (x : Shell) (B α : Weight) : Prop where
  phys : Physical H 2 M N B α
  ml : H ≤ 10000000*M*N
  nlo : 0.003 ≤ r6Log H N
  nhi : r6Log H N ≤ 0.334
  short : Wang2.Pack.Unit x.W α
  bound : ∀ n, |α n| ≤ Real.log H

def MediumBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∃ u : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Weight),
      Rect H M N x B α → Budget 1 u H N α → |action H x (α * B)| ≤ save H p

abbrev Right := ℕ → ℕ → ℂ
abbrev Rows := ℕ → Right

structure Params (ε : ℝ) (H M N Q R A K : ℕ) : Prop where
  fit : Rates.Fit ε H M N Q R A K
  scale : Scale H N Q 1 R
  mixed : Mixed H M Q 1 R
  total : ((Q*R:ℕ):ℝ) ≤ (H:ℝ)^(0.598:ℝ)

structure Family (H Q R : ℕ) (x : Shell) (S : Finset ℕ) (w : Rows) : Prop where
  band : ∀ b ∈ S, b ∈ Ico Q (2*Q)
  unit : ∀ b ∈ S, x.J.Coprime b
  right : ∀ b ∈ S, RightUnits x.J (w b)
  size : ∀ b ∈ S, ∀ r ∈ r4Rs H R, ‖w b 1 r‖ ≤ (r.divisors.card : ℝ)

def Split (H R A K : ℕ) (x : Shell) (ell : Right) : Prop :=
  ∃ y : BB.Rates.Shape H 0 R A K ell,
    (∀ n, y.b n ≠ 0 → Squarefree n) ∧
    (∀ n, y.b n ≠ 0 → x.L.Coprime n) ∧
    (∀ n, y.a n ≠ 0 → x.L.Coprime n)

def Selected (H R A K : ℕ) (x : Shell) (S : Finset ℕ) (w : Rows) : Prop :=
  ∃ I : Finset (ℕ × ℕ), ∃ pick : ℕ → ℕ × ℕ, ∃ z : ℕ × ℕ → Right,
    (I.card:ℝ) ≤ (H : ℝ)^(0.000002 : ℝ) ∧
    (∀ b ∈ S, pick b ∈ I) ∧ (∀ b ∈ S, w b = z (pick b)) ∧
    (∀ i ∈ I, Split H R A K x (z i))

def cellCost (H R : ℕ) (S : Finset ℕ) (w : Rows) (p : ℕ → ℝ) : ℝ :=
  ∑ b ∈ S, (b.divisors.card : ℝ)^2 *
    ‖∑ r ∈ r4Rs H R, w b 1 r * (p (b*r) : ℂ)‖

def CellBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∃ u : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Weight),
      Rect H M N x B α → Budget 1 u H N α →
      ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w → Selected H R A K x S w →
      cellCost H R S w (fun q => centered H x.J q (α * B)) ≤ save H p

def smoothCost (H M N R : ℕ) (x : Shell) (α : ℕ → ℝ) (S : Finset ℕ) (w : Rows) : ℝ :=
  ∑ b ∈ S, BB.Move.moveSmoothBlock H x.J M N R b 1 1 α (w b)

def SmoothBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∃ u : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Weight),
      Rect H M N x B α → Budget 1 u H N α →
      ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w → Selected H R A K x S w →
      smoothCost H M N R x α S w ≤ r4V0 H M N Q 1 p

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPartDefs
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
namespace MR

abbrev Kernel := ℕ × ℕ → ℕ × ℕ → ℂ
abbrev Term := ℕ → ℕ → ℕ → Kernel

def ppK (_J M b : ℕ) : Kernel := fun _ _ => (BB.Move.ppErr M b : ℂ)
def mixK (J M b : ℕ) : Kernel := fun x _ => BB.Move.mixedTerm J M b x
def badSK (J M b : ℕ) : Kernel := fun x y => if r5IsGood x y then 0 else
  ∑ m ∈ r5MS M, (BB.Move.weight M m:ℂ) * (r5S J b m x * star (r5S J b m y))
def badZK (_J M b : ℕ) : Kernel := fun x y => if r5IsGood x y then 0 else
  if x.1 % b = y.1 % b then (BB.Move.mass:ℂ)*M/(b:ℂ) else 0

def part (H N R : ℕ) (α : ℕ → ℝ) (S : Finset ℕ) (w : Rows) (F : ℕ → Kernel) : ℝ :=
  ∑ b ∈ S, (r5Pairs H N R b 1 1 α (w b) (F b)).re

def PartBound (ε : ℝ) (F : Term) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Wang2.Pack.Weight),
      Rect H M N x B α → ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w →
      |part H N R α S w (F x.J M)| ≤ r4V0 H M N Q 1 p

def GoodBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Wang2.Pack.Weight),
      Rect H M N x B α → ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w → Selected H R A K x S w →
      part H N R α S w (BB.Move.goodJJ x.J M) ≤ r4V0 H M N Q 1 p

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrBadFiber
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight)
open scoped Classical
namespace MR.Sharp
variable {ε : ℝ} {H M N Q R A K b m n v r s : ℕ} {x : Shell}
    {B α : Weight} {S : Finset ℕ} {w : Rows}

def shift (x : Shell) (z : ℕ) : ℕ := ((z : ℤ) - x.a).natAbs
def U (H : ℕ) (x : Shell) (m n : ℕ) : ℝ :=
  Real.log H * ((shift x (m*n)).divisors.card : ℝ)^2

theorem U_nonneg (H : ℕ) (x : Shell) (m n : ℕ) : 0 ≤ U H x m n :=
  mul_nonneg (Real.log_natCast_nonneg H) (sq_nonneg _)

theorem shift_pos (hr : Rect H M N x B α) (m : ℕ)
    (hn : n ∈ r5BadNs N α) : 0 < shift x (m*n) := by
  have hu : x.L.Coprime n :=
    Nat.Coprime.of_dvd_left (dvd_mul_left x.L 2) (hr.short n (mem_filter.mp hn).2)
  have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have h₂ := hr.phys.short
  have hne : m*n ≠ x.L := by
    intro he
    have hdn : n ∣ x.L := ⟨m, he.symm.trans (Nat.mul_comm _ _)⟩
    have hnd : n ∣ 1 := hu.gcd_eq_one ▸ Nat.dvd_gcd hdn (dvd_refl n)
    have := Nat.eq_one_of_dvd_one hnd
    omega
  unfold shift
  refine Int.natAbs_pos.mpr (sub_ne_zero.mpr fun he => hne ?_)
  simpa only [Shell.L, Int.natAbs_natCast] using congrArg Int.natAbs he

theorem shift_le (hx : Site ε H x) (hH : 12 ≤ H) (hr : Rect H M N x B α)
    (hm : m ∈ r5MS M) (hn : n ∈ r5BadNs N α) : shift x (m*n) ≤ H^2 := by
  have hu := (mem_Ioc.mp (jt_bad_product hr.phys hm hn)).2
  have hg : 2 * x.a.natAbs ≤ H^2 := hx.gate
  have ht : 12*H ≤ H^2 := by simpa only [pow_two] using Nat.mul_le_mul_right H hH
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_natCast]
  omega

theorem shift_dvd (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (hr' : r ∈ r4Rs H R) (he : m*n ≡ x.J [MOD b*r]) : b*r ∣ shift x (m*n) := by
  obtain ⟨hbl,hbu⟩ := mem_Ico.mp (hw.band b hb)
  have hbp := hp.scale.qpos.trans_le hbl
  have hbh := (hp.scale.ranges hr.phys).2
  have hble : b ≤ H := by omega
  obtain ⟨hrp,_,hru⟩ := r4_zero_r_range hr'
  have hbr : b*r ≤ H^10 := (Nat.mul_le_mul hble (hru.trans hp.scale.cap)).trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right (by have := hx.big; omega) (by decide))
  have h := (Int.natCast_modEq_iff.mpr he).trans (hx.rep _ (Nat.mul_pos hbp hrp) hbr)
  simpa only [shift, Int.natAbs_natCast] using
    Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp h.symm)

private def mass (x : Shell) (α : Weight) (ell : Right) (b m n r : ℕ) : ℝ :=
  ‖r4ZeroTerm ell (fun i => (α i:ℂ)) 1 (n,r) * r5S x.J b m (n,r)‖

private theorem mass_nonneg (x : Shell) (α : Weight) (ell : Right) (b m n r : ℕ) :
    0 ≤ mass x α ell b m n r := norm_nonneg _

private theorem live {ell : Right} (h : mass x α ell b m n r ≠ 0) :
    ell 1 r ≠ 0 ∧ m*n ≡ x.J [MOD b*r] := by
  constructor
  · intro hz
    exact h (by simp [mass,r4ZeroTerm,hz])
  · by_contra he
    change ¬ m*n % (b*r) = x.J % (b*r) at he
    exact h (by simp [mass,r5S,he])

private theorem sum_mass (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (m : ℕ) (hn : n ∈ r5BadNs N α) :
    ∑ r ∈ r4Rs H R, mass x α (w b) b m n r ≤ U H x m n := by
  let t := shift x (m*n)
  have ht : t ≠ 0 := (shift_pos hr m hn).ne'
  have hl := Real.log_natCast_nonneg H
  let L := (r4Rs H R).filter fun r => mass x α (w b) b m n r ≠ 0
  have hs : L ⊆ t.divisors := by
    intro r hr'
    obtain ⟨hr',hl⟩ := mem_filter.mp hr'
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans
      (shift_dvd hx hr hp hw hb hr' (live hl).2),ht⟩
  have he : ∑ r ∈ r4Rs H R, mass x α (w b) b m n r =
      ∑ r ∈ L, mass x α (w b) b m n r := by
    unfold L
    rw [sum_filter]
    exact sum_congr rfl fun r _ => by split <;> simp_all only [ne_eq,not_not]
  rw [he]
  refine le_trans (b := ∑ _ ∈ L, Real.log H * (t.divisors.card:ℝ)) ?_ ?_
  · refine sum_le_sum fun r hr' => ?_
    have hd := Nat.dvd_of_mem_divisors (hs hr')
    obtain ⟨hr',hz⟩ := mem_filter.mp hr'
    have hme : m*n % (b*r) = x.J % (b*r) := (live hz).2
    have hr₀ : (r:ℂ) ≠ 0 := by exact_mod_cast (r4_zero_r_range hr').1.ne'
    simp only [mass, r5S, hme, ite_true, r4ZeroTerm, div_mul_cancel₀ _ hr₀,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hr.bound n) ((hw.size b hb r hr').trans
      (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd ht hd)))) (norm_nonneg _) hl
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)).trans_eq ?_
    change _ = Real.log H * (t.divisors.card:ℝ)^2
    ring

private theorem rearrange (I Y T : Finset ℕ) (D : ℕ → ℕ × ℕ → ℕ × ℕ → ℝ) :
    (∑ u ∈ I ×ˢ Y, ∑ v ∈ I ×ˢ Y, ∑ m ∈ T, D m u v) =
      ∑ m ∈ T, ∑ n ∈ I, ∑ v ∈ I, ∑ r ∈ Y, ∑ s ∈ Y, D m (n,r) (v,s) := by
  simp_rw [sum_comm (s := I ×ˢ Y) (t := T)]
  simp only [sum_product]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_comm

variable {F : ℕ → ℕ → ℂ} {mask : ℕ × ℕ → ℕ × ℕ → Prop} [DecidableRel mask]
    {P : ℕ → ℕ → ℕ → Prop}

def Supports (H M N R b : ℕ) (x : Shell) (α : Weight) (ell : Right)
    (F : ℕ → ℕ → ℂ) (mask : ℕ × ℕ → ℕ × ℕ → Prop) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ m ∈ r5MS M, ∀ n ∈ r5BadNs N α, ∀ v ∈ r5BadNs N α,
    ∀ r ∈ r4Rs H R, ∀ s ∈ r4Rs H R,
    ell 1 r ≠ 0 → ell 1 s ≠ 0 → m*n ≡ x.J [MOD b*r] → m*v ≡ x.J [MOD b*s] →
    F n m ≠ 0 → mask (n,r) (v,s) → P m n v

private def pairCost (x : Shell) (b : ℕ) (α : Weight) (ell : Right)
    (P : ℕ → ℕ → ℕ → Prop) (m : ℕ) (u z : ℕ × ℕ) : ℝ :=
  if P m u.1 z.1 then mass x α ell b m u.1 u.2 * mass x α ell b m z.1 z.2 else 0

private theorem pairCost_nonneg (x : Shell) (b : ℕ) (α : Weight) (ell : Right)
    (P : ℕ → ℕ → ℕ → Prop) (m : ℕ) (u z : ℕ × ℕ) :
    0 ≤ pairCost x b α ell P m u z := by
  unfold pairCost
  split
  · exact mul_nonneg (mass_nonneg ..) (mass_nonneg ..)
  · exact le_rfl

private theorem term_le {ell : Right}
    (hF : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, ‖F n m‖ ≤ 1)
    (hP : Supports H M N R b x α ell F mask P)
    (hn : n ∈ r5BadNs N α) (hv : v ∈ r5BadNs N α)
    (hr : r ∈ r4Rs H R) (hs : s ∈ r4Rs H R) :
    ‖r4ZeroTerm ell (fun i => (α i:ℂ)) 1 (n,r) *
      star (r4ZeroTerm ell (fun i => (α i:ℂ)) 1 (v,s)) *
      (if mask (n,r) (v,s) then
        ∑ m ∈ r5MS M, F n m * (r5S x.J b m (n,r) * star (r5S x.J b m (v,s))) else 0)‖ ≤
      ∑ m ∈ r5MS M, pairCost x b α ell P m (n,r) (v,s) := by
  split
  case isFalse =>
    rw [mul_zero,norm_zero]
    exact sum_nonneg fun m _ => pairCost_nonneg ..
  rename_i hmask
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  have he (a c f u z : ℂ) :
      ‖a * star c * (f * (u * star z))‖ = ‖f‖ * (‖a*u‖ * ‖c*z‖) := by
    simp only [norm_mul,norm_star]
    ring
  rw [he]
  change ‖F n m‖ * (mass x α ell b m n r * mass x α ell b m v s) ≤ _
  by_cases hf : F n m = 0
  · rw [hf,norm_zero,zero_mul]
    exact pairCost_nonneg ..
  by_cases hz : mass x α ell b m n r = 0
  · rw [hz,zero_mul,mul_zero]
    exact pairCost_nonneg ..
  by_cases hy : mass x α ell b m v s = 0
  · rw [hy,mul_zero,mul_zero]
    exact pairCost_nonneg ..
  have h := hP m hm n hn v hv r hr s hs (live hz).1 (live hy).1
    (live hz).2 (live hy).2 hf hmask
  unfold pairCost
  rw [ite_eq_left h]
  exact mul_le_of_le_one_left (mul_nonneg (mass_nonneg ..) (mass_nonneg ..))
    (hF n (mem_filter.mp hn).1 m hm)

theorem fiber_of_support (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (hF : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, ‖F n m‖ ≤ 1)
    (hP : Supports H M N R b x α (w b) F mask P) :
    ‖r5Pairs H N R b 1 1 α (w b) (fun u v => if mask u v then
      ∑ m ∈ r5MS M, F u.1 m * (r5S x.J b m u * star (r5S x.J b m v)) else 0)‖ ≤
    ∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α, ∑ v ∈ r5BadNs N α,
      if P m n v then U H x m n * U H x m v else 0 := by
  let I := r5BadNs N α
  let Y := r4Rs H R
  let Z := r5BadCoords H N R b 1 1 α
  let D := pairCost x b α (w b) P
  have hs : Z ⊆ I ×ˢ Y := by
    intro u hu
    obtain ⟨hu,ha⟩ := mem_filter.mp hu
    obtain ⟨hn,hy⟩ := mem_product.mp (mem_filter.mp hu).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hn,ha⟩,hy⟩
  have hd (u z : ℕ × ℕ) : 0 ≤ ∑ m ∈ r5MS M, D m u z :=
    sum_nonneg fun _ _ => pairCost_nonneg ..
  rw [r5_bad_coords]
  simp only [Nat.mod_one,ite_true]
  refine le_trans (b := ∑ u ∈ Z, ∑ z ∈ Z, ∑ m ∈ r5MS M, D m u z) ?_ ?_
  · refine (norm_sum_le _ _).trans (sum_le_sum fun u hu =>
      (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_))
    obtain ⟨hn,hy⟩ := mem_product.mp (hs hu)
    obtain ⟨hv,hs'⟩ := mem_product.mp (hs hz)
    exact term_le hF hP hn hv hy hs'
  refine le_trans (b := ∑ u ∈ I ×ˢ Y, ∑ z ∈ I ×ˢ Y, ∑ m ∈ r5MS M, D m u z) ?_ ?_
  · refine le_trans (sum_le_sum fun u _ =>
      sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => hd u z)) ?_
    exact sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => sum_nonneg fun z _ => hd u z)
  rw [rearrange]
  refine sum_le_sum fun m _ => sum_le_sum fun n hn => sum_le_sum fun v hv => ?_
  by_cases h : P m n v
  · simp only [D,pairCost,ite_eq_left h]
    rw [← sum_mul_sum]
    exact mul_le_mul (sum_mass hx hr hp hw hb m hn) (sum_mass hx hr hp hw hb m hv)
      (sum_nonneg fun _ _ => mass_nonneg ..) (U_nonneg ..)
  · simp only [D,pairCost,ite_eq_right h,sum_const_zero,le_refl]

theorem fiber (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (F : ℕ → ℕ → ℂ) (hF : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, ‖F n m‖ ≤ 1)
    (mask : ℕ × ℕ → ℕ × ℕ → Prop) [DecidableRel mask] :
    ‖r5Pairs H N R b 1 1 α (w b) (fun u v => if mask u v then
      ∑ m ∈ r5MS M, F u.1 m * (r5S x.J b m u * star (r5S x.J b m v)) else 0)‖ ≤
    ∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α, ∑ v ∈ r5BadNs N α,
      if F n m ≠ 0 ∧ b ∣ shift x (m*n) ∧ b ∣ shift x (m*v) ∧ v ≡ n [MOD b] then
        U H x m n * U H x m v else 0 := by
  refine (fiber_of_support hx hr hp hw hb hF (mask := mask) (P := fun m n v =>
    F n m ≠ 0 ∧ b ∣ shift x (m*n) ∧ b ∣ shift x (m*v) ∧ v ≡ n [MOD b]) ?_).trans_eq ?_
  · intro m _ n _ v _ r hr' s hs _ _ hn hv hf _
    exact ⟨hf,(dvd_mul_right _ _).trans (shift_dvd hx hr hp hw hb hr' hn),
      (dvd_mul_right _ _).trans (shift_dvd hx hr hp hw hb hs hv),
      r5_bad_cancel (hw.unit b hb) (hn.of_dvd (dvd_mul_right _ _))
        (hv.of_dvd (dvd_mul_right _ _))⟩

  · refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun v _ => ?_
    split <;> rfl

end MR.Sharp
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrBad
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight)
open scoped Classical
namespace MR
namespace Sharp

variable {ε : ℝ} {H M N Q R A K a b m n v : ℕ} {x : Shell}
    {B α : Weight} {S : Finset ℕ} {w : Rows}

private def primes (x : Shell) (m n : ℕ) :=
  n.primeFactors ∪ (shift x (m*n)).primeFactors

private def common (H : ℕ) (x : Shell) (b m n v : ℕ) : Prop :=
  b ∣ shift x (m*n) ∧ b ∣ shift x (m*v) ∧
    ∃ p ∈ primes x m n, p ∈ primes x m v ∧ ablRoughPrimeBound H < p ∧ v ≡ n [MOD b*p]

private theorem common_symm (H : ℕ) (x : Shell) (b m n v : ℕ) :
    common H x b m n v ↔ common H x b m v n := by
  constructor <;> rintro ⟨hu,hv,p,ha,hb,hc,hd⟩ <;>
    exact ⟨hv,hu,p,hb,ha,hc,hd.symm⟩

private theorem common_support (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (F : ℕ → ℕ → ℂ) :
    Supports H M N R b x α (w b) F (fun u z => ¬ r5IsGood u z) (common H x b) := by
  intro m _ n hn v hv r hr' s hs hw' _ he hf _ hbad
  have h₁ := shift_dvd hx hr hp hw hb hr' he
  have h₂ := shift_dvd hx hr hp hw hb hs hf
  refine ⟨(dvd_mul_right _ _).trans h₁,(dvd_mul_right _ _).trans h₂,?_⟩
  by_cases h : n.Coprime v
  · have hne : r.gcd s ≠ 1 := fun hc => hbad ⟨h,hc⟩
    obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd hne
    have hpr := hd.trans (Nat.gcd_dvd_left r s)
    have hps := hd.trans (Nat.gcd_dvd_right r s)
    have hcp := (hw.unit b hb).mul_right (Nat.Coprime.of_dvd_right hpr (hw.right b hb 1 r hw'))
    have h₃ := r5_bad_cancel hcp (he.of_dvd (Nat.mul_dvd_mul_left _ hpr))
      (hf.of_dvd (Nat.mul_dvd_mul_left _ hps))
    exact ⟨p,mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hp',hpr.trans ((dvd_mul_left _ _).trans h₁),(shift_pos hr m hn).ne'⟩),
      mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hp',hps.trans ((dvd_mul_left _ _).trans h₂),(shift_pos hr m hv).ne'⟩),
      r5_large_prime hr' hp' hpr,h₃⟩
  · obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (show n.gcd v ≠ 1 from h)
    have hpn := hd.trans (Nat.gcd_dvd_left n v)
    have hpv := hd.trans (Nat.gcd_dvd_right n v)
    have hn₀ := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have hv₀ := (mem_Ioc.mp (mem_filter.mp hv).1).1
    have hmn : m*n ≡ x.J [MOD b] := he.of_dvd (dvd_mul_right _ _)
    have hmv : m*v ≡ x.J [MOD b] := hf.of_dvd (dvd_mul_right _ _)
    have hc : (m*n).Coprime b := hmn.gcd_eq.trans (hw.unit b hb).gcd_eq_one
    have hcp := Nat.Coprime.of_dvd_left hpn (Nat.coprime_mul_iff_left.mp hc).2
    have hvn := (Nat.modEq_zero_iff_dvd.mpr hpv).trans (Nat.modEq_zero_iff_dvd.mpr hpn).symm
    exact ⟨p,mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp',hpn,by omega⟩),
      mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp',hpv,by omega⟩),
      jt_bad_nt hr.phys (mem_filter.mp hn).2 p hp' hpn,
      (Nat.modEq_and_modEq_iff_modEq_mul hcp.symm).mp
        ⟨r5_bad_cancel (hw.unit b hb) hmn hmv,hvn⟩⟩

private theorem common_pairs (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S) :
    ‖r5Pairs H N R b 1 1 α (w b) (badSK x.J M b)‖ ≤
    ∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α, ∑ v ∈ r5BadNs N α,
      if common H x b m n v then U H x m n * U H x m v else 0 := by
  let F (_n m : ℕ) := (BB.Move.weight M m : ℂ)
  have hF : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, ‖F n m‖ ≤ 1 := by
    intro n _ m _
    unfold F
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (BB.Move.weight_nonneg M m)]
    exact (BB.Move.GReal_mem_unit _).2
  have he : badSK x.J M b = fun u z => if ¬r5IsGood u z then
      ∑ m ∈ r5MS M, F u.1 m * (r5S x.J b m u * star (r5S x.J b m z)) else 0 := by
    funext u z
    unfold badSK
    rw [ite_not]
  rw [he]
  exact fiber_of_support hx hr hp hw hb hF (common_support hx hr hp hw hb F)

private def OmegaBudget (H a : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ H^2 →
    (j.primeFactors.card:ℝ) / ablRoughPrimeBound H ≤ ((Real.log H)^a)⁻¹

private theorem prime_budget (h : R5BadScale H N Q 1 R a) (hω : OmegaBudget H a) {j : ℕ}
    (hj : 0 < j) (hjH : j ≤ H^2) (hb : r5Y H N Q 1 ≤ b) :
    ((j.primeFactors.card * (N / (b*(ablRoughPrimeBound H+1)) + 1):ℕ):ℝ) ≤
      (2*N/(r5Y H N Q 1:ℝ))*((Real.log H)^a)⁻¹ := by
  have hf := r5_bad_floor (Nat.mul_pos h.hY h.hz)
    (Nat.mul_le_mul hb (Nat.le_succ _)) h.width
  rw [Nat.cast_mul] at hf ⊢
  refine (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hω j hj hjH) (by positivity))
  exact le_of_eq (by ring)

private theorem common_card (hx : Site ε H x) (hH : 12 ≤ H) (hr : Rect H M N x B α)
    (h : R5BadScale H N Q 1 R a) (hω : OmegaBudget H a) (hb : r5Y H N Q 1 ≤ b)
    (hm : m ∈ r5MS M) (n : ℕ) (hn : n ∈ r5BadNs N α) :
    (((r5BadNs N α).filter (common H x b m n)).card:ℝ) ≤
      if b ∣ shift x (m*n) then 4*N/(r5Y H N Q 1:ℝ)*((Real.log H)^a)⁻¹ else 0 := by
  split
  case isFalse =>
    rename_i he
    have hz : (r5BadNs N α).filter (common H x b m n) = ∅ :=
      eq_empty_of_forall_notMem fun v hv => he (mem_filter.mp hv).2.1
    rw [hz,card_empty,Nat.cast_zero]
  let z := ablRoughPrimeBound H
  let D := primes x m n
  let T (p : ℕ) := (Ioc N (2*N)).filter fun v => z < p ∧ v ≡ n [MOD b*p]
  have hsub : (r5BadNs N α).filter (common H x b m n) ⊆ D.biUnion T := by
    intro v hv
    obtain ⟨hv,_,_,p,ht,_,hz,heq⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨p,ht,mem_filter.mpr ⟨(mem_filter.mp hv).1,hz,heq⟩⟩
  have hT : (D.biUnion T).card ≤ D.card * (N / (b*(z+1)) + 1) := by
    refine card_biUnion_le.trans ?_
    refine le_trans (b := ∑ _ ∈ D, (N / (b*(z+1)) + 1)) ?_ (by simp)
    refine sum_le_sum fun p _ => ?_
    by_cases hz : z < p
    · have hf := abl_card_modEq_fiber_interval_le (c := b*p) (T p)
        ((filter_subset _ _).trans (r5_bad_interval N))
        (fun _ hu _ hv => Nat.ModEq.trans (mem_filter.mp hu).2.2
          (Nat.ModEq.symm (mem_filter.mp hv).2.2))
      exact hf.trans (Nat.succ_le_succ (Nat.div_le_div_left (Nat.mul_le_mul_left _ hz)
        (Nat.mul_pos (h.hY.trans_le hb) (Nat.succ_pos z))))
    · simp [T,hz]
  have hc : D.card ≤ n.primeFactors.card + (shift x (m*n)).primeFactors.card :=
    card_union_le _ _
  have hcard := (card_le_card hsub).trans (hT.trans (Nat.mul_le_mul_right _ hc))
  obtain ⟨hnl,hnu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have hn₀ : 0 < n := by omega
  have hn₁ : n ≤ H^2 :=
    (hnu.trans h.hNH).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.add_mul,Nat.cast_add]
  exact (add_le_add (prime_budget h hω hn₀ hn₁ hb)
    (prime_budget h hω (shift_pos hr m hn) (shift_le hx hH hr hm hn) hb)).trans_eq (by ring)

private theorem bad_point (hx : Site ε H x) (hH : 12 ≤ H) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (h : R5BadScale H N Q 1 R a) (hω : OmegaBudget H a) :
    ‖r5Pairs H N R b 1 1 α (w b) (badSK x.J M b)‖ ≤
      (4*N/(Q:ℝ)*((Real.log H)^a)⁻¹) * ∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α,
        if b ∣ shift x (m*n) then U H x m n ^ 2 else 0 := by
  have hY : r5Y H N Q 1 = Q := by
    rw [r5Y,r4ZeroE,ite_eq_left hp.scale.smallE,mul_one,mul_one]
  have hle : r5Y H N Q 1 ≤ b := hY.trans_le (mem_Ico.mp (hw.band b hb)).1
  refine (common_pairs hx hr hp hw hb).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hsym := r5_symmetric_mass (r5BadNs N α) (common H x b m) (common_symm H x b m)
    (U H x m) (fun n => if b ∣ shift x (m*n) then
      4*N/(r5Y H N Q 1:ℝ)*((Real.log H)^a)⁻¹ else 0)
    (common_card hx hH hr h hω hle hm)
  simp only [sum_filter,hY] at hsym
  rw [mul_sum]
  refine hsym.trans_eq (sum_congr rfl fun n _ => ?_)
  split <;> simp

private theorem modulus_sum (hr : Rect H M N x B α) (S : Finset ℕ)
    (m : ℕ) (hn : n ∈ r5BadNs N α) :
    (∑ b ∈ S, if b ∣ shift x (m*n) then U H x m n ^ 2 else 0) ≤
      (Real.log H)^2 * ((shift x (m*n)).divisors.card:ℝ)^5 := by
  have ht := shift_pos hr m hn
  have hs : (S.filter fun b => b ∣ shift x (m*n)) ⊆ (shift x (m*n)).divisors :=
    fun _ hb => Nat.mem_divisors.mpr ⟨(mem_filter.mp hb).2,ht.ne'⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (sq_nonneg _)).trans_eq ?_
  unfold U
  ring

private theorem factor_sum (hr : Rect H M N x B α) :
    (∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α, ((shift x (m*n)).divisors.card:ℝ)^5) ≤
      ∑ z ∈ Icc 1 (6*H), (z.divisors.card:ℝ) * ((shift x z).divisors.card:ℝ)^5 := by
  let I := r5MS M ×ˢ r5BadNs N α
  let f (p : ℕ × ℕ) := p.1*p.2
  have hs : ∀ p ∈ I, f p ∈ Icc 1 (6*H) := by
    intro p hp
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    exact mem_Icc.mpr (mem_Ioc.mp (jt_bad_product hr.phys hm hn))
  rw [← sum_product',← sum_fiberwise_of_maps_to hs]
  refine sum_le_sum fun z hz => ?_
  let T := I.filter fun p => f p = z
  have ht : T.card ≤ z.divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      have he : p.1*p.2 = z := (mem_filter.mp hp).2
      have hz' := (mem_Icc.mp hz).1
      exact Nat.mem_divisors.mpr ⟨⟨p.2,he.symm⟩,by omega⟩
    · intro p hp q hq he
      have hm := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      have hh : p.1*p.2 = q.1*q.2 := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hm (hh.trans (congrArg (· * q.2) he.symm)))
  refine le_trans (b := ∑ _ ∈ T, ((shift x z).divisors.card:ℝ)^5) ?_ ?_
  · refine sum_le_sum fun p hp => ?_
    change ((shift x (f p)).divisors.card:ℝ)^5 ≤ _
    rw [(mem_filter.mp hp).2]
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)

private theorem total (hx : Site ε H x) (hH : 12 ≤ H) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (h : R5BadScale H N Q 1 R a) (hω : OmegaBudget H a) {D : ℕ}
    (hs : (∑ z ∈ Icc 1 (6*H), (z.divisors.card:ℝ) * ((shift x z).divisors.card:ℝ)^5) ≤
      (H:ℝ) * Real.log H ^ D) :
    |part H N R α S w (badSK x.J M)| ≤
      (4*N/(Q:ℝ)*((Real.log H)^a)⁻¹) * ((Real.log H)^2 * ((H:ℝ) * Real.log H ^ D)) := by
  let C := 4*N/(Q:ℝ)*((Real.log H)^a)⁻¹
  have hL := Real.log_natCast_nonneg H
  have hC : 0 ≤ C := by unfold C; positivity
  unfold part
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b hb =>
    (Complex.abs_re_le_norm _).trans (bad_point hx hH hr hp hw hb h hω)).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((factor_sum hr).trans hs) (sq_nonneg _))
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ hn => modulus_sum hr S m hn

private theorem pay (hr : Rect H M N x B α) (hq : 0 < Q) (hl : 16 ≤ Real.log H)
    (D p : ℕ) :
    (4*N/(Q:ℝ)*((Real.log H)^((4+D)+(p+1)))⁻¹) *
      ((Real.log H)^2 * ((H:ℝ) * Real.log H ^ D)) ≤ r4V0 H M N Q 1 p := by
  have hL : 0 < Real.log H := by linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr.phys.lower (by positivity)) (sq_nonneg _))
    (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (r5_pay M N Q 1 p hl hL)
  unfold r4V0
  rw [pow_add (Real.log H) (4+D) (p+1),pow_add (Real.log H) 4 D]
  field_simp
  ring

end Sharp

open Sharp in
theorem badSharpBound (ε : ℝ) : PartBound ε badSK := by
  intro p
  obtain ⟨D,hD⟩ := shift_five
  let a := (4+D)+(p+1)
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hu := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp ht
  filter_upwards [ht.eventually hD, ht.eventually (JointTenth.Variance.jt_bad_scale a),
    ht.eventually (eventually_ge_atTop 12), hu.eventually (abl_eventually_roughPrime_omega_budget 2 a),
    (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop 16]
    with k hs h hH hω hl H x hx M N B α hr Q R A K hp S w hw
  have hω' : OmegaBudget H a := fun j hj hju =>
    hω.2 j hj (by change (j:ℝ) ≤ (H:ℝ)^2; exact_mod_cast hju)
  exact (total hx hH hr hp hw (h 2 M N Q 1 R B α hr.phys hp.scale) hω' (hs hx)).trans
    (pay hr hp.scale.qpos hl D p)

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCenterOne
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus Finset
open scoped Classical
namespace MR

theorem center_one {H : ℕ} (hH : 0 < H) : 1 ∈ r4Ds H 1 := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by decide⟩,
    odd_one, by simp [r4Dyad]⟩, ?_, ?_⟩
  · rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hH) (by norm_num)
  · rw [smoothMask_apply]
    exact ite_eq_left ⟨one_ne_zero, fun _ hp hd => (hp.not_dvd_one hd).elim⟩

theorem Family.lambda {H Q R : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    (h : Family H Q R x S w) {b : ℕ} (hb : b ∈ S) : R4Lambda 1 1 R H (w b) := by
  intro d hd r hr
  have hd' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1
  obtain rfl : d = 1 := by omega
  simpa using h.size b hb r hr

end MR
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCenter
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open FIGold (RightUnits)
open JointTenth.Variance (Scale Budget)
open BB.Move (gram meanTerm goodJJ badJJ mixedTerm ppErr moveSmoothBlock mass mass_nonneg)
open scoped Classical
namespace MR
namespace Center

private theorem expand_block (H J M N R b d e : ℕ) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hc : (b*d).Coprime e) (α : ℕ → ℝ) (ell : Right)
    (hl : Nat.Coprime J (b*d)) (hright : RightUnits J ell) :
    let F := r5Pairs H N R b d e α ell
    moveSmoothBlock H J M N R b d e α ell - mass * M *
      ((r4ZeroPair (b*d) e (Ioc N (2*N)) (r4ZeroU H R ell (fun n => (α n:ℂ)) b d e)).re /
        ((b:ℝ)*d)) =
    (F (goodJJ J M (b*d))).re + (F (badJJ J M (b*d))).re +
      2 * (F (fun x _ => mixedTerm J M (b*d) x)).re +
      (F (fun _ _ => (ppErr M (b*d):ℂ))).re := by
  let F := r5Pairs H N R b d e α ell
  let G := mixedTerm J M (b*d)
  have hEq : F (gram J M (b*d)) - F (meanTerm M (b*d)) =
      F (goodJJ J M (b*d)) + F (badJJ J M (b*d)) +
      F (fun x _ => G x) + star (F (fun x _ => G x)) +
      F (fun _ _ => (ppErr M (b*d):ℂ)) := by
    dsimp only [F,G]
    rw [r5_pairs_sub,← r5_pairs_adj]
    simp only [BB.Move.identity (Nat.mul_pos hb hd),r5_pairs_add]
  unfold F at hEq
  rw [← BB.Move.move_gram H J M N R b d e he α ell hl hright,
    ← BB.Move.mean_pair H M N R b d e hc] at hEq
  have ha := congrArg Complex.re hEq
  rw [← Complex.ofReal_natCast M,← Complex.ofReal_natCast b,← Complex.ofReal_natCast d,
    ← Complex.ofReal_mul,← Complex.ofReal_mul] at ha
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.add_re,Complex.star_def,
    Complex.conj_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re] at ha
  dsimp only [G] at ha
  dsimp only [F,G]
  linarith only [ha]

def zero (H N R : ℕ) (α : ℕ → ℝ) (S : Finset ℕ) (w : Rows) : ℝ :=
  ∑ b ∈ S, (r4ZeroPair b 1 (Ioc N (2*N))
    (r4ZeroU H R (w b) (fun n => (α n:ℂ)) b 1 1)).re / (b:ℝ)

theorem expansion {H N Q R : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    (hQ : 0 < Q) (hw : Family H Q R x S w) (M : ℕ) (α : ℕ → ℝ) :
    smoothCost H M N R x α S w - mass * M * zero H N R α S w =
      part H N R α S w (goodJJ x.J M) +
      (part H N R α S w (badSK x.J M) - part H N R α S w (badZK x.J M)) +
      2 * part H N R α S w (mixK x.J M) + part H N R α S w (ppK x.J M) := by
  simp only [smoothCost,zero,part,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have hbp := hQ.trans_le (mem_Ico.mp (hw.band b hb)).1
  have ha := expand_block H x.J M N R b 1 1 hbp Nat.one_pos Nat.one_pos
    (Nat.coprime_one_right _) α (w b) (by simpa using hw.unit b hb) (hw.right b hb)
  have he : badJJ x.J M b = fun y z => badSK x.J M b y z - badZK x.J M b y z := by
    funext y z
    unfold badJJ BB.Move.jj badSK badZK
    split <;> simp
  simp only [Nat.cast_one,mul_one,he,← r5_pairs_sub,Complex.sub_re] at ha
  exact ha

private theorem bdh {H N Q R p : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    {α : ℕ → ℝ} (hs : Scale H N Q 1 R) (hw : Family H Q R x S w)
    (hα : Budget 1 p H N α) {r : ℕ} (hr : r ∈ r4Rs H R) :
    (∑ b ∈ S, hbClassVar b (Ioc N (2*N)) (hbMasked r (fun n => (α n:ℂ)))) ≤
      (N:ℝ)^2/(Real.log H)^r4ZeroBudget 1 p := by
  have hband (b : ℕ) (hb : b ∈ S) : Q ≤ b ∧ b ≤ 8*Q := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hw.band b hb)
    exact ⟨hl,by omega⟩
  have hwidth : (Q:ℝ)*(H:ℝ)^(1/1000000:ℝ) ≤ N := by
    simpa only [r4ZeroE,ite_eq_left hs.smallE,mul_one] using hs.width
  obtain ⟨hp,_,hu⟩ := r4_zero_r_range hr
  refine le_trans ?_ (hα Q r hs.qpos hwidth hp (hu.trans hs.cap) S hband)
  refine sum_le_sum fun b hb => le_mul_of_one_le_left (r4_hb_variance_nonneg _ _ _) ?_
  have hbp := hs.qpos.trans_le (hband b hb).1
  have hcard : 1 ≤ b.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hbp.ne'⟩
  exact one_le_pow₀ (by exact_mod_cast hcard)

private theorem unweighted {H N Q R p : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    {α : ℕ → ℝ} (hs : Scale H N Q 1 R) (hw : Family H Q R x S w)
    (hα : Budget 1 p H N α) :
    (∑ b ∈ S, hbClassVar b (Ioc N (2*N))
      (r4ZeroU H R (w b) (fun n => (α n:ℂ)) b 1 1)) ≤
      4*(1+Real.log H)^r4ZeroLoss 1 * ((N:ℝ)^2/(Real.log H)^r4ZeroBudget 1 p) := by
  let V := r4Rs H R
  let C := 2*(1+Real.log H)^r4ZeroLoss 1/R
  let a := fun n => (α n:ℂ)
  let f (r b : ℕ) := hbClassVar b (Ioc N (2*N)) (hbMasked r a)
  let Z := (N:ℝ)^2/(Real.log H)^r4ZeroBudget 1 p
  have hL := Real.log_natCast_nonneg H
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hR := hs.rpos
  have hd := center_one ((Nat.mul_pos (by decide : 0 < 2) hR).trans_le hs.cap)
  have h₁ (b : ℕ) (hb : b ∈ S) :
      hbClassVar b (Ioc N (2*N)) (r4ZeroU H R (w b) a b 1 1) ≤
      C * ∑ r ∈ V, f r b := by
    have h₀ : 0 < b*1*1 := by
      simpa only [mul_one] using hs.qpos.trans_le (mem_Ico.mp (hw.band b hb)).1
    have hc := r4_zero_cauchy (H := H) (R := R) h₀ (Ioc N (2*N)) (w b) a
    simp only [mul_one] at hc
    refine hc.trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun _ _ => r4_hb_variance_nonneg _ _ _))
    simpa [C] using r4_lambda_mass (hw.lambda hb) hR hs.cap hd
  have h₂ (r : ℕ) (hr : r ∈ V) : (∑ b ∈ S, f r b) ≤ Z := bdh hs hw hα hr
  have hc : (V.card:ℝ) ≤ 2*(R:ℝ) := by
    have hk := card_le_card (r4_zero_r_sub H R)
    rw [Nat.card_Ioc,Nat.sub_zero] at hk
    exact_mod_cast hk
  refine (sum_le_sum h₁).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h₂) hC).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hZ) hC).trans_eq ?_
  change 2*(1+Real.log H)^r4ZeroLoss 1/R*(2*R*Z) = 4*(1+Real.log H)^r4ZeroLoss 1*Z
  field_simp
  ring

theorem zero_le {H N Q R p : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    {α : ℕ → ℝ} (hL : 2 ≤ Real.log H) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hα : Budget 1 p H N α) :
    zero H N R α S w ≤ (N:ℝ)^2 / ((Q:ℝ)*(Real.log H)^p) := by
  have hQ := hs.qpos
  have hp : 0 < Real.log H := by linarith
  refine le_trans ?_ ((div_le_div_of_nonneg_right (unweighted hs hw hα)
    (Nat.cast_nonneg (α := ℝ) Q)).trans ?_)
  · unfold zero
    rw [sum_div]
    refine sum_le_sum fun b hb => ?_
    have hqb := (mem_Ico.mp (hw.band b hb)).1
    have hbp := hQ.trans_le hqb
    have hc := r4_zero_pair_le hbp Nat.one_pos (Nat.coprime_one_right _) (Ioc N (2*N))
      (r4ZeroU H R (w b) (fun n => (α n:ℂ)) b 1 1)
    rw [mul_one] at hc
    refine (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (r4_hb_variance_nonneg _ _ _)
      (by positivity) (by exact_mod_cast hqb)
  · have hL₂ : 1+Real.log H ≤ (Real.log H)^2 := by nlinarith
    have h₁ : 4*(1+Real.log H)^r4ZeroLoss 1 ≤ (Real.log H)^(3+2*r4ZeroLoss 1) := by
      rw [pow_add,pow_mul (Real.log H)]
      exact mul_le_mul (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 3])
        (pow_le_pow_left₀ (by positivity) hL₂ _) (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)).trans_eq ?_
    rw [r4ZeroBudget, Nat.add_assoc p 3, pow_add (Real.log H) p]
    field_simp

end Center

theorem smooth_of_parts {ε : ℝ} (hg : GoodBound ε) (hs : PartBound ε badSK)
    (hz : PartBound ε badZK) (hm : PartBound ε mixK) (hp : PartBound ε ppK) : SmoothBound ε := by
  intro p
  refine ⟨p+1, ?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hg (p+1), hs (p+1), hz (p+1), hm (p+1), hp (p+1),
    hlog.eventually_ge_atTop (mass+6)] with k h₁ h₂ h₃ h₄ h₅ hl
  dsimp only
  intro x hx M N B α hr hα Q R A K hq S w hw hsel
  have hL : mass + 6 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have hL₂ : 2 ≤ Real.log ((2^k:ℕ):ℝ) := by linarith only [mass_nonneg,hL]
  have h₀ := Center.zero_le hL₂ hq.scale hw hα
  have hzero : mass * M * Center.zero (2^k) N R α S w ≤
      mass * r4V0 (2^k) M N Q 1 (p+1) := by
    refine (mul_le_mul_of_nonneg_left h₀ (mul_nonneg mass_nonneg (Nat.cast_nonneg _))).trans_eq ?_
    unfold r4V0
    rw [Nat.cast_one,mul_one]
    ring
  have he := Center.expansion (N := N) hq.scale.qpos hw M α
  have hg' := h₁ x hx M N B α hr Q R A K hq S w hw hsel
  have hs' := (abs_le.mp (h₂ x hx M N B α hr Q R A K hq S w hw)).2
  have hz' := (abs_le.mp (h₃ x hx M N B α hr Q R A K hq S w hw)).1
  have hm' := (abs_le.mp (h₄ x hx M N B α hr Q R A K hq S w hw)).2
  have hp' := (abs_le.mp (h₅ x hx M N B α hr Q R A K hq S w hw)).2
  have hpay := r5_pay M N Q 1 p hL (by linarith only [hL₂])
  linarith only [he,hzero,hg',hs',hz',hm',hp',hpay]

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrWindowDefs
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical FourierTransform SchwartzMap
namespace MR

abbrev Windows := ℕ → 𝓢(ℝ, ℂ)
abbrev Admits := ℕ → ℕ → ℕ → Shell → Windows → Prop

def rho (H : ℕ) := (H:ℝ)^(-(1 / 10^18 : ℝ))

def Narrow (H M N : ℕ) (x : Shell) (F : Windows) : Prop :=
  ∀ n ∈ Ioc N (2*N),
    ‖𝓕 (F n : ℝ → ℂ) 0‖ ≤ 100 * rho H ∧
    ∀ m ∈ r5MS M, ‖F n ((m:ℝ)/M)‖ ≤ 1 ∧
      (F n ((m:ℝ)/M) ≠ 0 → |(m:ℝ)*n - x.a| ≤ 100 * rho H * H)

def winJJ (J M b : ℕ) (F : Windows) : Kernel := fun x y =>
  if r5IsGood x y then
    (∑ m ∈ r5MS M, F x.1 ((m:ℝ)/M) * (r5S J b m x * star (r5S J b m y))) -
      (if x.1 % b = y.1 % b then 𝓕 (F x.1 : ℝ → ℂ) 0 * M / (b:ℂ) else 0)
  else 0

def winPart (H M N R : ℕ) (x : Shell) (α : ℕ → ℝ) (S : Finset ℕ)
    (w : Rows) (F : Windows) :=
  part H N R α S w (fun b => winJJ x.J M b F)

def Cover (ε : ℝ) (P : Admits) : Prop :=
  ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ M N : ℕ, 0 < M → 0 < N → M*N ≤ H →
    H ≤ 10000000*M*N → ∃ (F : Windows) (s : Finset ℕ) (G : ℕ → Windows),
      Narrow H M N x F ∧ (s.card:ℝ) ≤ (Real.log H)^2 ∧
      (∀ i ∈ s, P H M N x (G i)) ∧
      (∀ n ∈ Ioc N (2*N), BB.Move.G = F n + ∑ i ∈ s, G i n)

def StripBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Wang2.Pack.Weight),
      Rect H M N x B α → ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w →
      ∀ F : Windows, Narrow H M N x F →
      winPart H M N R x α S w F ≤ r4V0 H M N Q 1 p

def FarBound (ε : ℝ) (P : Admits) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Wang2.Pack.Weight),
      Rect H M N x B α → ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w → Selected H R A K x S w →
      ∀ G : Windows, P H M N x G →
      winPart H M N R x α S w G ≤ r4V0 H M N Q 1 p

end MR
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrEntryPairs
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus Finset
open scoped Classical FourierTransform SchwartzMap
noncomputable section

namespace MR.Rates.Pairs

variable {H M N Q R J : ℕ} {S : Finset ℕ} {α : ℕ → ℝ} {ell : Right} {G : Windows}

private def raw (J M q : ℕ) (G : Windows) : Kernel := fun x y =>
  (∑ m ∈ r5MS M, G x.1 ((m:ℝ)/M) * (r5S J q m x * star (r5S J q m y))) -
    (if x.1 % q = y.1 % q then 𝓕 (G x.1 : ℝ → ℂ) 0 * M / (q:ℂ) else 0)

private def pointTerm (J M : ℕ) (G : Windows) (α : ℕ → ℝ) (ell : Right) (z : R5JPoint) :=
  r4ZeroTerm ell (fun n => (α n:ℂ)) 1 z.2.1 *
    star (r4ZeroTerm ell (fun n => (α n:ℂ)) 1 z.2.2) * raw J M z.1 G z.2.1 z.2.2

private lemma points (H J M N R : ℕ) (S : Finset ℕ) (α : ℕ → ℝ) (ell : Right) (G : Windows) :
    (∑ q ∈ S, r5Pairs H N R q 1 1 α ell (winJJ J M q G)) =
      ∑ z ∈ r5JPoints H N R 1 1 S, pointTerm J M G α ell z := by
  simp only [r5JPoints, sum_filter, sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [r5Pairs]
  have h (F : ℕ × ℕ → ℂ) : (∑ x ∈ r4ZeroCoords H N R q 1 1, F x) =
      ∑ x ∈ Ioc N (2*N) ×ˢ r4Rs H R, if x ∈ r4ZeroCoords H N R q 1 1 then F x else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    simp [r4ZeroCoords]
  simp_rw [h]
  simp only [sum_product, winJJ, pointTerm, raw]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  split
  · rename_i hx
    refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> first | rfl | tauto | simp only [mul_zero]
  · rename_i hx
    simp [hx]

private lemma raw_unfold (u : R5Pair) (r : ℕ) (hr : 0 < r) (hw : 0 < u.w) :
    raw J M (u.q*1) G (u.n,r) (u.b,u.w*1) =
      (r:ℂ) * ((u.w*1:ℕ):ℂ) *
        (r5Sharp J 1 1 one_pos (r5MS M) (G u.n) M (u.outer 1 1) (r,1) -
          if u.n ≡ u.b [MOD u.q*1] then r5Zero 1 (G u.n) M (u.outer 1 1) (r,1)
          else 0) := by
  rw [raw, mul_sub]
  congr 1
  · rw [r5Sharp, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [r5_S_eq J 1 u.q 1 m one_pos, r5_S_eq J 1 u.q 1 m one_pos, star_mul, star_natCast]
    simp only [R5Pair.outer]
    ring
  · simp only [Nat.ModEq,r5Zero,R5Pair.outer]
    by_cases hm : u.n % (u.q*1) = u.b % (u.q*1)
    swap
    · simp only [hm,↓reduceIte,mul_zero]
    simp only [hm,↓reduceIte]
    have h1 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h2 : ((u.w*1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hw one_pos).ne'
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [div_mul_eq_div_div,div_mul_eq_div_div]
    field_simp

private lemma raw_zero (u : R5Pair) (r : ℕ) (hq : J.Coprime u.q)
    (hm : ¬u.n ≡ u.b [MOD u.q]) :
    raw J M u.q G (u.n,r) (u.b,u.w) = 0 := by
  rw [raw, ite_eq_right (show ¬u.n % u.q = u.b % u.q from hm), sub_zero]
  refine sum_eq_zero fun m _ => ?_
  by_cases hn : m*u.n ≡ J [MOD u.q*r]
  · have hb : ¬m*u.b ≡ J [MOD u.q*u.w] := fun hb => hm (r5_sharp_compatible hq hn hb)
    simp [r5S, show ¬m*u.b % (u.q*u.w) = J % (u.q*u.w) from hb]
  · simp [r5S, show ¬m*u.n % (u.q*r) = J % (u.q*r) from hn]

def delta (J M : ℕ) (G : Windows) (p : R3Outer) (r : ℕ) : ℂ :=
  if (p.n*p.w).Coprime r then
    r5Sharp J 1 1 one_pos (r5MS M) (G p.n) M p (r,1) -
    r5Zero 1 (G p.n) M p (r,1)
  else 0

private lemma point_eq (u : R5Pair) (r : ℕ) (hr : 0 < r) (hw : 0 < u.w)
    (hm : u.n ≡ u.b [MOD u.q*1]) (hc : (u.n*u.w).Coprime r) :
    pointTerm J M G α ell (r5Forget (u,(r,1))) =
      r5PhysA true 1 α ell u * (ell 1 r * delta J M G (u.outer 1 1) r) := by
  have h1 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2 : (u.w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have h := raw_unfold (J := J) (M := M) (G := G) u r hr hw
  rw [ite_eq_left hm] at h
  simp only [mul_one] at h
  simp only [pointTerm,r5Forget,r4ZeroTerm,mul_one,h,star_div₀,star_mul,star_natCast,
    r5PhysA,ite_true]
  rw [delta, ite_eq_left (show ((u.outer 1 1).n*(u.outer 1 1).w).Coprime r from hc)]
  field_simp
  rfl

def branch (H N R : ℕ) (S : Finset ℕ) (t : ℤ) :=
  r5Branch 1 1 (r5PhysS true H N R 1 1 S) t

def residual (H J M N R : ℕ) (S : Finset ℕ) (α : ℕ → ℝ) (ell : Right) (G : Windows)
    (t : ℤ) :=
  ∑ p ∈ branch H N R S t, r5PhysA true 1 α ell p.original *
    ∑ r ∈ r4Rs H R, ell 1 r * delta J M G p r

theorem signed (h : ∀ q ∈ S, J.Coprime q) :
    (∑ q ∈ S, r5Pairs H N R q 1 1 α ell (winJJ J M q G)) =
      residual H J M N R S α ell G 1 + residual H J M N R S α ell G (-1) := by
  let f (_ : ℤ) (p : R3Outer) := r5PhysA true 1 α ell p.original *
    ∑ r ∈ r4Rs H R, ell 1 r * delta J M G p r
  rw [points, r5_phys_reindex true]
  refine Eq.trans ?_ (r5_branch_split 1 1 (r5PhysS true H N R 1 1 S) f)
  rw [r5Good, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  have hw := r5_w_odd ((r5_physS_iff _).mp hu).1.2.2.2
  by_cases hm : u.n ≡ u.b [MOD u.q*1]
  · rw [ite_eq_left hm]
    simp only [r5Mask,r5PhysP,sum_filter,sum_product,r5W,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,sum_singleton,R3Outer.v,f,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    by_cases hc : (u.n*u.w).Coprime r
    · simp [R5Pair.outer]
      rw [ite_eq_left hc]
      exact point_eq u r (r4_zero_r_range hr).1 hw.pos hm hc
    · simp [R5Pair.outer,hc,delta]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun r hr => ?_
    have hr2 := (mem_product.mp (mem_filter.mp (mem_filter.mp hr).1).1).2
    have he : r.2 = 1 := mem_singleton.mp hr2
    have hq := h u.q ((r5_physS_iff _).mp hu).1.1
    rw [mul_one] at hm
    simp [pointTerm,r5Forget,he,raw_zero u r.1 hq hm]

variable {p : R3Outer} {t : ℤ}

theorem coords (hp : p ∈ branch H N R S t) :
    p.q ∈ S ∧ p.n ∈ Ioc N (2*N) ∧ p.b ∈ Ioc N (2*N) ∧ p.w ∈ r4Rs H R := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact ((r5_physS_iff _).mp (mem_filter.mp (mem_filter.mp hu).1).1).1

theorem admissible (hn : 0 < N) (hq : 0 < Q) (hs : ∀ q ∈ S, q ∈ Ico Q (2*Q))
    (ht : t = 1 ∨ t = -1) (hp : p ∈ branch H N R S t) :
    R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q))
      (Ioc N (2*N)) (Icc R (2*R)) p := by
  have ho : ∀ u ∈ r5PhysS true H N R 1 1 S, R5Original 1 1 (2*N) (Ico Q (2*Q))
      (Ioc N (2*N)) (Icc R (2*R)) u := by
    intro u hu
    obtain ⟨⟨h₁,h₂,h₃,h₄⟩,haux,_,_,_,_,_,hmod,hc,hcw⟩ := (r5_physS_iff _).mp hu
    have hw := r4_zero_r_range (show u.w ∈ r4Rs H R from h₄)
    exact ⟨hs _ h₁,h₂,mem_Icc.mpr hw.2,hq.trans_le (mem_Ico.mp (hs _ h₁)).1,
      Nat.lt_of_le_of_lt hn (mem_Ioc.mp h₂).1,hw.1,
      (mem_Ioc.mp h₂).2,(mem_Ioc.mp h₃).2,hc,hcw.symm,haux,hmod⟩
  have hf (u) (hu : u ∈ r5PhysS true H N R 1 1 S) : 2*N ≤ u.q*1*1*(2*N) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (ho u hu).posq one_pos) one_pos)
  have hr := r5_branch_admissible one_pos one_pos ho hf t p hp
  refine ⟨mem_Icc.mpr ⟨hr.posf,?_⟩,hr.hq,hr.hn,hr.hw,hr.posf,hr.posn,hr.posw,hr.cop,
    hr.copw,hr.eq⟩
  have heq := congrArg Int.natAbs hr.eq
  have ht' : t.natAbs = 1 := by rcases ht with rfl | rfl <;> rfl
  simp only [Int.natAbs_mul,Int.natAbs_natCast,ht',one_mul] at heq
  have h₁ := mem_Ioc.mp hr.hn
  have h₂ := mem_Ioc.mp (coords hp).2.2.1
  rw [Nat.le_div_iff_mul_le hq,mul_comm]
  exact (Nat.mul_le_mul_right p.f (mem_Ico.mp hr.hq).1).trans (by rw [← heq]; omega)

theorem box {A u : ℕ} (hp : p ∈ branch H N R S t) (ha : 0 < A)
    (hu : u ∈ Icc A (2*A)) :
    p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R)) := by
  obtain ⟨_,hn,hb,hw⟩ := coords hp
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  obtain ⟨hb₁,hb₂⟩ := mem_Ioc.mp hb
  obtain ⟨_,hw₁,hw₂⟩ := r4_zero_r_range hw
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  exact ⟨mem_Ioc.mpr ⟨(Nat.mul_lt_mul_of_pos_right hb₁ ha).trans_le
    (Nat.mul_le_mul_left _ hu₁),(Nat.mul_le_mul hb₂ hu₂).trans_eq (by ring)⟩,
    mem_Icc.mpr ⟨Nat.mul_le_mul hn₁.le hw₁,(Nat.mul_le_mul hn₂ hw₂).trans_eq (by ring)⟩⟩

end MR.Rates.Pairs
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPriceDefs
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus Finset Real
noncomputable section

namespace MR.Rates

def budget (H N Q R A K : ℕ) : ℝ :=
  √(JointTenth.Exchange.mass (4*H^2) (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
    (Icc R (2*R)) (Icc A (2*A)) (BB.Rates.quota H N R A K))

def price (H M N Q R A K : ℕ) (D : ℝ) : ℝ :=
  (((Q:ℝ)*R^2/M)⁻¹) *
    ((r5DispU H N)^2 * (r5DispV 1 1 R)^2 * (r5DispV 1 1 R)^2 *
      budget H N Q R A K * D)

lemma price_nn (H M N Q R A K : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ price H M N Q R A K D := by
  unfold price budget
  positivity

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFullMomentDefs
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus Finset Filter
noncomputable section
namespace MR.Rates

def FullMomentAt (ε : ℝ) (m H : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit ε H M N Q R A K → 0 < L →
    (L:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ) →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (T v v' : ℝ),
    ((L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < L ∧ T = (L:ℝ)/H ∧ v' = T*v)) →
    ∀ (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    T^2 * BB.Rates.moment L (N/Q) (N*A) (N*R) K t v' ((Q:ℝ)*R^2/M/T) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

def FullMoment (ε : ℝ) : Prop :=
  ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, FullMomentAt ε m H

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPulseDefs
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset
noncomputable section
namespace MR.Rates

def entry (J M : ℕ) (F : Windows) (p : R3Outer) (u d : ℕ) :=
  if (p.n*p.w).Coprime (u*d) then
    r5Sharp J 1 1 one_pos (r5MS M) (F p.n) M p (u*d,1) -
      r5Zero 1 (F p.n) M p (u*d,1)
  else 0

def EnergyAt (ε : ℝ) (m : ℕ) (D : ℝ) (W : Admits) : Prop :=
  ∀ {H M N Q R A K : ℕ} {x : Shell} {F : Windows} {t : ℤ}
    {S : Finset R3Outer} {U P : Finset ℕ},
    Params ε H M N Q R A K → Site ε H x → W H M N x F → FullMomentAt ε m H →
    (t = 1 ∨ t = -1) →
    (∀ p ∈ S, R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q))
      (Ioc N (2*N)) (Icc R (2*R)) p) →
    U ⊆ Icc A (2*A) →
    (∀ n ∈ Ioc (N*A) (4*(N*A)), 0 < n ∧ n ≤ 4*H^2) →
    (∀ c ∈ Icc (N*R) (4*(N*R)), 0 < c ∧ c ≤ 4*H^2) →
    (∀ p ∈ S, ∀ u ∈ U,
      p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R))) →
    (∀ d ∈ P, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ x.L.Coprime d ∧ Squarefree d) →
    ∀ {a : Outer → ℂ} {b : ℕ → ℂ} {α β : ℝ}, 0 ≤ α → 0 < β →
    (∀ z ∈ S ×ˢ U, ‖a z‖ ≤ α) → (∀ d ∈ P, ‖b d‖ ≤ β) →
    ‖∑ z ∈ S ×ˢ U, a z * ∑ d ∈ P, b d * entry x.J M F z.1 z.2 d‖ ≤
      ((Q:ℝ)*R^2/M)⁻¹ * (α * β * budget H N Q R A K * D)

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrEntry
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset WangS1 WangS1.Phase
open scoped Classical
noncomputable section
namespace MR.Rates
namespace Pairs

variable {ε D : ℝ} {m H M N Q R A K L : ℕ} {x : Shell} {S : Finset ℕ}
  {B α : Wang2.Pack.Weight} {ell : Right} {G : Windows} {W : Admits} {t : ℤ}
  {y : BB.Rates.Shape H 0 R A K ell}

private lemma law (h₁ : ∀ u, y.a u ≠ 0 → L.Coprime u)
    (h₂ : ∀ d, y.b d ≠ 0 → L.Coprime d) (r : ℕ) (hr : r ∈ r4Rs H R) :
    ell 1 r = ∑ z ∈ (slice L R A y.a ×ˢ slice L R K y.b).filter
      (fun z => z.1*z.2 = r), (y.a z.1:ℂ)*y.b z.2 := by
  have hu : divisorConvolution y.a y.b r ≠ 0 → L.Coprime r := by
    intro h
    obtain ⟨u,hu,hn⟩ := exists_ne_zero_of_sum_ne_zero h
    have hc := (h₁ u (left_ne_zero_of_mul hn)).mul_right (h₂ _ (right_ne_zero_of_mul hn))
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)] at hc
  have h := mem_filter.mp (mem_filter.mp hr).1
  rw [y.conv r hr, conv_slice y.w y.v (mem_Ico.mp h.1).2 h.2.1 hu, Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _

private lemma active (h : (r4Band R).Nonempty) {u d : ℕ}
    (hu : u ∈ slice L R A y.a) (hd : d ∈ slice L R K y.b) :
    u*d ∈ r4Rs H R ↔ R ≤ u*d ∧ u*d < 2*R := by
  obtain ⟨_,_,huo,_,hun⟩ := mem_filter.mp hu
  obtain ⟨_,_,hdo,_,hdn⟩ := mem_filter.mp hd
  unfold r4Rs
  rw [r5_band_eq h,mem_filter,mem_filter,mem_Ico]
  exact ⟨fun h => h.1.1,fun h =>
    ⟨⟨h,Nat.odd_mul.mpr ⟨huo,hdo⟩⟩,rough_product (y.s _ hun) (y.t _ hdn)⟩⟩

private lemma factor_sum (h₁ : ∀ u, y.a u ≠ 0 → L.Coprime u)
    (h₂ : ∀ d, y.b d ≠ 0 → L.Coprime d) (h : (r4Band R).Nonempty) (F : ℕ → ℂ) :
    ∑ r ∈ r4Rs H R, ell 1 r * F r =
      ∑ u ∈ slice L R A y.a, ∑ d ∈ slice L R K y.b, (y.a u:ℂ) * y.b d * F (u*d) *
        (if R ≤ u*d ∧ u*d < 2*R then 1 else 0) := by
  let T := (slice L R A y.a ×ˢ slice L R K y.b).filter fun z =>
    R ≤ z.1*z.2 ∧ z.1*z.2 < 2*R
  have hm (z : ℕ × ℕ) (hz : z ∈ T) : z.1*z.2 ∈ r4Rs H R := by
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    exact (active (y := y) h (mem_product.mp hz).1 (mem_product.mp hz).2).mpr hc
  calc
    _ = ∑ z ∈ T, (y.a z.1:ℂ)*y.b z.2 * F (z.1*z.2) := by
      rw [← sum_fiberwise_of_maps_to hm (fun z => (y.a z.1:ℂ)*y.b z.2 * F (z.1*z.2))]
      refine sum_congr rfl fun r hr => ?_
      have heq : (T.filter fun z => z.1*z.2=r) =
          (slice L R A y.a ×ˢ slice L R K y.b).filter fun z => z.1*z.2=r := by
        ext z
        simp only [T,mem_filter]
        exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,
          (active (y := y) h (mem_product.mp hz.1).1 (mem_product.mp hz.1).2).mp
            (by rw [hz.2]; exact hr)⟩,hz.2⟩⟩
      rw [law h₁ h₂ r hr,sum_mul,heq]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      unfold T
      rw [sum_filter,sum_product]
      exact sum_congr rfl fun u _ => sum_congr rfl fun d _ => by split <;> simp

private def weight (J M : ℕ) (α : ℕ → ℝ) (G : Windows)
    (y : BB.Rates.Shape H 0 R A K ell) (z : Outer × ℕ) : ℂ :=
  r5PhysA true 1 α ell z.1.1.original * (y.a z.1.2:ℂ) *
    (y.b z.2:ℂ) * entry J M G z.1.1 z.1.2 z.2

private def up (α : ℕ → ℝ) (y : BB.Rates.Shape H 0 R A K ell)
    (k : ℕ → ℂ) (z : Outer) : ℂ :=
  r5PhysA true 1 α ell z.1.original * (y.a z.2:ℂ) * k z.2

private def down (y : BB.Rates.Shape H 0 R A K ell) (l : ℕ → ℂ) (d : ℕ) : ℂ :=
  (y.b d:ℂ) * l d

private lemma residual_eq (h₁ : ∀ u, y.a u ≠ 0 → L.Coprime u)
    (h₂ : ∀ d, y.b d ≠ 0 → L.Coprime d) (J M N : ℕ)
    (S : Finset ℕ) (α : ℕ → ℝ) (G : Windows) (t : ℤ) :
    residual H J M N R S α ell G t =
      ∑ z ∈ (branch H N R S t ×ˢ slice L R A y.a) ×ˢ slice L R K y.b,
        weight J M α G y z * (if R ≤ z.1.2*z.2 ∧ z.1.2*z.2 < 2*R then 1 else 0) := by
  rw [residual,sum_product,sum_product]
  refine sum_congr rfl fun p hp => ?_
  have hr : (r4Band R).Nonempty := ⟨p.w,(mem_filter.mp (coords hp).2.2.2).1⟩
  rw [factor_sum h₁ h₂ hr,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [weight,mul_assoc]
  rfl

private lemma separated_sum (J M : ℕ) (G : Windows) (α : ℕ → ℝ)
    (y : BB.Rates.Shape H 0 R A K ell) (k l : ℕ → ℂ) (T : Finset Outer) (P : Finset ℕ) :
    (∑ z ∈ T ×ˢ P, weight J M α G y z * k z.1.2 * l z.2) =
      ∑ z ∈ T, up α y k z * ∑ d ∈ P, down y l d * entry J M G z.1 z.2 d := by
  rw [sum_product]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [weight,up,down]
  ring

private lemma residual_bound (h₁ : ∀ u, y.a u ≠ 0 → L.Coprime u)
    (h₂ : ∀ d, y.b d ≠ 0 → L.Coprime d)
    (hR : 1 ≤ R) (hle : 2*R ≤ H) (hlog : 1 ≤ Real.log H) (hD : 0 ≤ D)
    (J M N : ℕ) (G : Windows) (α : ℕ → ℝ) (S : Finset ℕ) (t : ℤ)
    (hb : ∀ k l : ℕ → ℂ, (∀ r, ‖k r‖ ≤ 1) → (∀ r, ‖l r‖ ≤ 1) →
      ‖∑ z ∈ branch H N R S t ×ˢ slice L R A y.a, up α y k z *
        ∑ d ∈ slice L R K y.b, down y l d * entry J M G z.1 z.2 d‖ ≤ D) :
    ‖residual H J M N R S α ell G t‖ ≤ 120 * Real.log H * D := by
  have hH : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by omega)
  rw [residual_eq h₁ h₂]
  refine remove_band _ (fun z : Outer × ℕ => z.1.2) (fun z => z.2)
    (weight J M α G y) hR hle hH hlog le_rfl ?_ hD ?_
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    have hu := (mem_filter.mp (mem_product.mp hz₁).2).2
    have hd := (mem_filter.mp hz₂).2
    exact ⟨hu.2.1.pos,hu.1.le.trans hle,hd.2.1.pos,hd.1.le.trans hle⟩
  · intro k l hk hl
    rw [separated_sum]
    exact hb k l hk hl

private lemma dispA (hr : Rect H M N x B α) (n : ℕ) (hn : n ∈ Ioc N (2*N)) :
    |α n| ≤ r5DispU H N := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have ht := r3Tau_bound (Nat.zero_lt_of_lt hl) hu
  unfold r5DispU
  have hlog := Real.log_natCast_nonneg H
  refine (hr.phys.shortWeight n).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  gcongr

private lemma dispV (hf : Family H Q R x S (fun _ => ell)) {q r : ℕ}
    (hq : q ∈ S) (hr : r ∈ r4Rs H R) :
    ‖ell 1 r‖ ≤ r5DispV 1 1 R := by
  obtain ⟨hr₁,_,hr₂⟩ := r4_zero_r_range hr
  have ht : (1:ℝ) ≤ r3Tau (2*1) := by
    exact_mod_cast (show 1 ≤ r3Tau (2*1) by
      simpa using r3Tau_bound (n := 1) one_pos (by decide : 1 ≤ 2*1))
  have hu : (r.divisors.card:ℝ) ≤ r3Tau (2*R) := by exact_mod_cast r3Tau_bound hr₁ hr₂
  refine (hf.size q hq r hr).trans ?_
  rw [r5DispV,pow_one,pow_one]
  exact le_add_of_nonneg_of_le zero_le_one
    (hu.trans (le_mul_of_one_le_left (by positivity) ht))

private lemma one_le_disp (R : ℕ) : 1 ≤ r5DispV 1 1 R := by
  unfold r5DispV
  exact le_add_of_nonneg_right (by positivity)

private lemma up_bound (hr : Rect H M N x B α) (hf : Family H Q R x S (fun _ => ell))
    {k : ℕ → ℂ} (hk : ∀ r, ‖k r‖ ≤ 1) (z : Outer)
    (hz : z ∈ branch H N R S t ×ˢ slice x.L R A y.a) :
    ‖up α y k z‖ ≤ (r5DispU H N)^2 * (r5DispV 1 1 R)^2 := by
  obtain ⟨hq,hn,hb,hw⟩ := coords (mem_product.mp hz).1
  have hc : |y.a z.2| ≤ 1 := by simpa using y.c z.2
  have hu : 0 ≤ r5DispU H N := by unfold r5DispU; positivity
  have hv := one_le_disp R
  have h₁ : ‖r5PhysA true 1 α ell z.1.original‖ ≤ (r5DispU H N)^2 * r5DispV 1 1 R := by
    simp only [r5PhysA,R3Outer.original,ite_true,norm_mul,norm_star,Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul ((mul_le_mul (dispA hr _ hn) (dispA hr _ hb) (abs_nonneg _) hu).trans_eq
      (sq _).symm) (dispV hf hq hw) (norm_nonneg _) (sq_nonneg _)
  rw [up,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (by positivity) (hk _)).trans ?_
  exact (mul_le_mul h₁ (hc.trans hv) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma down_bound {l : ℕ → ℂ} (hl : ∀ r, ‖l r‖ ≤ 1) (d : ℕ) :
    ‖down y l d‖ ≤ (r5DispV 1 1 R)^2 := by
  have hc : |y.b d| ≤ 1 := by simpa using y.d d
  rw [down,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hl _)).trans
    (hc.trans (one_le_pow₀ (one_le_disp R)))

theorem live (hD : 0 ≤ D) (hE : EnergyAt ε m D W) (hM : FullMomentAt ε m H)
    (h : Site ε H x) (hr : Rect H M N x B α) (hp : Params ε H M N Q R A K)
    (hR : 2*R ≤ H) (hlog : 1 ≤ Real.log H)
    (hf : Family H Q R x S (fun _ => ell)) (hs : Split H R A K x ell)
    (hg : W H M N x G) (ht : t = 1 ∨ t = -1) :
    ‖residual H x.J M N R S α ell G t‖ ≤ 120 * Real.log H * price H M N Q R A K D := by
  obtain ⟨y,hsq,h₂,h₁⟩ := hs
  have f := hp.fit
  refine residual_bound h₁ h₂ f.rp hR hlog (price_nn _ _ _ _ _ _ _ hD)
    x.J M N G α S t ?_
  intro k l hk hl
  have hN : N ≤ H := (Nat.le_mul_of_pos_left _ f.mp).trans f.mu
  have hA : A ≤ H := (Nat.le_mul_of_pos_right _ f.kp).trans (f.ad.2.trans hR)
  have hn (n) (hn : n ∈ Ioc (N*A) (4*(N*A))) : 0 < n ∧ n ≤ 4*H^2 := by
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    rw [sq]
    exact ⟨Nat.zero_lt_of_lt hn₁,hn₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hA))⟩
  have hc (c) (hc : c ∈ Icc (N*R) (4*(N*R))) : 0 < c ∧ c ≤ 4*H^2 := by
    obtain ⟨hc₁,hc₂⟩ := mem_Icc.mp hc
    rw [sq]
    exact ⟨(Nat.mul_pos f.np f.rp).trans_le hc₁,
      hc₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN (by omega)))⟩
  have hu : slice x.L R A y.a ⊆ Icc A (2*A) := filter_subset _ _
  have hd (d) (hd : d ∈ slice x.L R K y.b) :
      K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ x.L.Coprime d ∧ Squarefree d := by
    obtain ⟨hd,_,ho,hc,hb⟩ := mem_filter.mp hd
    exact ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,ho,hc,hsq d hb⟩
  have hv : 0 < r5DispV 1 1 R := zero_lt_one.trans_le (one_le_disp R)
  exact hE hp h hg hM ht (fun _ hs => admissible f.np f.qp hf.band ht hs) hu hn hc
    (fun _ hs _ hu' => box hs f.ap (hu hu')) hd
    (α := (r5DispU H N)^2 * (r5DispV 1 1 R)^2) (β := (r5DispV 1 1 R)^2)
    (by positivity) (by positivity) (up_bound hr hf hk) (fun d _ => down_bound hl d)

end Pairs

theorem block_bound {ε : ℝ} {m H M N Q R A K : ℕ} {D : ℝ} {x : Shell}
    {B α : Wang2.Pack.Weight} {S : Finset ℕ} {ell : Right} {G : Windows} {W : Admits}
    (hD : 0 ≤ D) (hE : EnergyAt ε m D W) (hM : FullMomentAt ε m H)
    (h : Site ε H x) (hr : Rect H M N x B α) (hp : Params ε H M N Q R A K)
    (hR : 2*R ≤ H) (hlog : 1 ≤ Real.log H)
    (hf : Family H Q R x S (fun _ => ell)) (hs : Split H R A K x ell)
    (hg : W H M N x G) :
    winPart H M N R x α S (fun _ => ell) G ≤
      2 * (120 * Real.log H * price H M N Q R A K D) := by
  unfold winPart part
  rw [← Complex.re_sum, Pairs.signed hf.unit, Complex.add_re,two_mul]
  exact add_le_add
    ((Complex.re_le_norm _).trans (Pairs.live hD hE hM h hr hp hR hlog hf hs hg (Or.inl rfl)))
    ((Complex.re_le_norm _).trans (Pairs.live hD hE hM h hr hp hR hlog hf hs hg (Or.inr rfl)))

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfilePair
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Finset BB.Second MR.First
noncomputable section
namespace MR.Profile

variable {H A F C K : ℕ} {B U₀ : ℝ}

theorem pair_lengths (hH : 100 ≤ H) (h : Scales H A F C K B U₀) :
    8*C ≤ H^3 ∧ ⌈10^10*(C:ℝ)/B⌉₊ ≤ H^10 ∧
      ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊ ≤ H^10 := by
  have h₀ : 100 ≤ (H:ℝ) := by exact_mod_cast hH
  have h₁ : 1 ≤ (H:ℝ) := by linarith
  have hb := h.bp
  have hk : (K:ℝ) ≤ H := by exact_mod_cast h.kh
  have hc : (C:ℝ) ≤ H := by exact_mod_cast h.ch
  refine ⟨?_, Nat.ceil_le.mpr ?_, Nat.ceil_le.mpr ?_⟩
  · calc
      8*C ≤ H*H := Nat.mul_le_mul (by omega) h.ch
      _ = H^2 := by ring
      _ ≤ H^3 := Nat.pow_le_pow_right (by omega) (by decide)
  · have hten : (10:ℝ)^10 ≤ (H:ℝ)^5 := by
      calc
        _ = (100:ℝ)^5 := by norm_num
        _ ≤ _ := by gcongr
    rw [Nat.cast_pow]
    calc
      _ ≤ 10^10*(C:ℝ)*H := by
        rw [div_le_iff₀ hb,mul_assoc (10^10*(C:ℝ))]
        exact le_mul_of_one_le_right (by positivity) h.xb
      _ ≤ (H:ℝ)^5*H*H := by gcongr
      _ = (H:ℝ)^7 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  · rw [Nat.cast_pow]
    have he : (H:ℝ)^(1/10^9:ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le h₁
        (show (1/10^9:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    calc
      _ ≤ (H:ℝ)*H := by gcongr
      _ = (H:ℝ)^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

theorem PacketData.of_pair {γ a b e u J : ℕ} (hH : 100 ≤ H)
    (h : Scales H A F C K B U₀) (hg : 0 < γ) (hh : Odd (γ*a*b))
    (hc : A.Coprime (γ*a*b)) (hab : a.Coprime b) (hag : a.Coprime γ)
    (hsq : Squarefree a)
    (ha : K ≤ γ*a) (ha' : γ*a ≤ 2*K) (hb : K ≤ γ*b) (hb' : γ*b ≤ 2*K)
    (he : e ∈ Icc 1 (8*C)) (hu : u ∈ Icc 1 (8*C))
    (hcop : (e*u).Coprime (γ*a*b)) (hj : J ∈ a.divisors) :
    PacketData H A F ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊ γ a b e u J (a/J) (γ*b*J)
      ⌈10^10*(C:ℝ)/B⌉₊ B C K U₀ := by
  have hd := (Nat.mem_divisors.mp hj).1
  have hj' := Nat.pos_of_mem_divisors hj
  have hr : a/J*J = a := Nat.div_mul_cancel hd
  have hp : a/J*(γ*b*J) = γ*a*b := by
    calc
      _ = γ*(a/J*J)*b := by ring
      _ = _ := by rw [hr]
  have hodd : Odd (a/J*(γ*b*J)) := hp.symm ▸ hh
  have hdiv : a/J ∣ a := Nat.div_dvd_of_dvd hd
  have hrc : (a/J).Coprime (γ*b*J) :=
    (((hag.mul_right hab).of_dvd_left hdiv).mul_right
      (Nat.coprime_of_squarefree_mul (by rw [hr]; exact hsq)))
  have hrecp : (a/J).Coprime e := by
    rw [←hp] at hcop
    exact (Nat.coprime_mul_iff_left.mp (hcop.coprime_mul_right.symm)).1
  have hl : ((γ*a*b:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := by
    refine le_trans ?_ h.level
    have hbb : b ≤ 2*K := (Nat.le_mul_of_pos_left _ hg).trans hb'
    rw [sq]
    exact_mod_cast Nat.mul_le_mul ha' hbb
  refine ⟨h.lp,h.lh,h.fp,h.fh,?_,?_,(mem_Icc.mp he).1,
    (mem_Icc.mp he).2.trans (pair_lengths hH h).1,(mem_Icc.mp hu).1,hj',hg,h.bp,
    h.bk,?_,?_,h.lo,h.hi,(Nat.odd_mul.mp hodd).1,(Nat.odd_mul.mp hodd).2,
    hrc,by rwa [hp],hrecp,by rwa [hp],hr,rfl,?_,?_,?_,?_,h.eb,h.xb,h.u₀,h.mh,Nat.le_ceil _⟩
  · exact_mod_cast h.kp
  · exact_mod_cast h.kh
  · exact_mod_cast h.cp
  · exact_mod_cast h.ch.trans (Nat.le_self_pow (by decide : 3 ≠ 0) H)
  · exact_mod_cast ha
  · exact_mod_cast ha'
  · exact_mod_cast hb
  · exact_mod_cast hb'

theorem pair_scale {H A F C K d d' : ℕ} {B U₀ : ℝ} (hH : 100 ≤ H)
    (hSc : Scales H A F C K B U₀)
    (hd : K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ A.Coprime d ∧ Squarefree d)
    (hd' : K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ A.Coprime d' ∧ Squarefree d') :
    let M := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
    ∃ γ a b Ymax : ℕ, γ = d.gcd d' ∧ γ*a = d ∧ γ*b = d' ∧
      Ymax = ⌈10^10*(C:ℝ)/B⌉₊ ∧
      0 < γ ∧ 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < F ∧ 0 < B ∧ 0 < (C:ℝ) ∧ 0 < (K:ℝ) ∧
      a.Coprime b ∧ a.Coprime γ ∧ Squarefree a ∧
      A ≤ H ∧ a ≤ H ∧ 8*C ≤ H^10 ∧ Ymax ≤ H^10 ∧ M ≤ H^10 ∧
      8*(C:ℝ) ≤ (↑(8*C:ℕ):ℝ) ∧ 10^10*(C:ℝ)/B ≤ Ymax ∧
      (∀ e ∈ Icc 1 (8*C), ∀ u ∈ Icc 1 (8*C), Nat.Coprime (e*u) (γ*a*b) →
        vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
          PacketData H A F M γ a b e u J (a/J) (γ*b*J) Ymax B C K U₀) := by
  let γ := d.gcd d'
  let a := d / γ
  let b := d' / γ
  have hg : 0 < γ := Nat.gcd_pos_of_pos_left d' (hSc.kp.trans_le hd.1)
  have ha : γ*a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d d')
  have hb : γ*b = d' := Nat.mul_div_cancel' (Nat.gcd_dvd_right d d')
  have had : a ∣ d := ⟨γ,by rw [mul_comm,ha]⟩
  have hbd : b ∣ d' := ⟨γ,by rw [mul_comm,hb]⟩
  have hγa : a.Coprime γ :=
    (Nat.coprime_of_squarefree_mul (show Squarefree (γ*a) from ha.symm ▸ hd.2.2.2.2)).symm
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hsq : Squarefree a := Squarefree.squarefree_of_dvd had hd.2.2.2.2
  have hodd : Odd (γ*a*b) := by
    rw [ha]
    exact hd.2.2.1.mul (hd'.2.2.1.of_dvd_nat hbd)
  have hcop : A.Coprime (γ*a*b) := by
    rw [ha]
    exact hd.2.2.2.1.mul_right (hd'.2.2.2.1.of_dvd_right hbd)
  have hm : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hL : (2*K)^2 ≤ H := by
    have h := hSc.level.trans ((Real.rpow_le_rpow_of_exponent_le hm
      (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast h
  have hdp := hSc.kp.trans_le hd.1
  have hdp' := hSc.kp.trans_le hd'.1
  have haH : a ≤ H :=
    (Nat.le_of_dvd hdp had).trans (hd.2.1.trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) (2*K)).trans hL))
  obtain ⟨hc,hy,hm'⟩ := pair_lengths hH hSc
  dsimp only
  refine ⟨γ, a, b, ⌈10^10*(C:ℝ)/B⌉₊,rfl,ha,hb,rfl,hg,Nat.pos_of_dvd_of_pos had hdp,
    Nat.pos_of_dvd_of_pos hbd hdp',hSc.lp,hSc.fp,hSc.bp,?_,?_,hab,hγa,hsq,hSc.lh,haH,
    hc.trans (Nat.pow_le_pow_right (by omega) (by decide)),hy,hm',?_,Nat.le_ceil _,?_⟩
  · exact_mod_cast hSc.cp
  · exact_mod_cast hSc.kp
  · exact_mod_cast (le_refl (8*C))
  · intro e he u hu heu _ _ J hJ
    exact PacketData.of_pair hH hSc hg hodd hcop hab hγa hsq
      (by rw [ha]; exact hd.1) (by rw [ha]; exact hd.2.1)
      (by rw [hb]; exact hd'.1) (by rw [hb]; exact hd'.2.1) he hu heu hJ

end MR.Profile
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSecondBind
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Finset Filter
open scoped FourierTransform SchwartzMap
noncomputable section
namespace MR.Second
open BB.Second

private lemma join_bounds {h d u z : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hu : 1 ≤ u) (hz : 0 ≤ z) :
    h * u * z + 10^14 * h * d * z ≤ (1+10^14*d) * h * u * z := by
  calc
    _ ≤ h * u * z + 10^14 * h * d * z * u :=
      by exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hu)
    _ = _ := by ring

theorem profile_total (w g : 𝓢(ℝ,ℂ))
    (hP : ∀ᶠ H : ℕ in atTop, MR.Profile.PacketAt w g H)
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
    ∀ {A F M γ a b e u J r s Ymax : ℕ} {B C K U₀ : ℝ} {σ : ℤ},
      MR.Profile.PacketData H A F M γ a b e u J r s Ymax B C K U₀ →
      M ≤ H^10 → Ymax ≤ H^10 → |σ| = 1 → ∀ U V : ℝ, U * ((b:ℝ)/a) = V →
    B^2/(e:ℝ) *
      ‖packet r s (γ*J) e (A / wPart e u A) (F / vPart e u A) (M / u)
        Ymax σ (packetJ r ((a+b)*Ymax))
        (packetSample w g (BB.Separate.test U) (BB.Separate.test V) B C K F A γ a b e u J r s σ)‖ ≤
      D * (H:ℝ)^(1/4+1/20000:ℝ) * Real.sqrt U₀ *
        F*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ) := by
  obtain ⟨D,hD,hS⟩ := MR.Second.sample_bound w g hw
  refine ⟨1+10^14*D,by positivity,?_⟩
  filter_upwards [hS, hP, packet_bound (1/100000) (by norm_num)]
    with H hs hp hc A F M γ a b e u J r s Ymax B C K U₀ σ h hM hY hσ U V hUV
  let W := packetSample w g (BB.Separate.test U) (BB.Separate.test V) B C K F A γ a b e u J r s σ
  let T := (a+b)*Ymax
  let jk := packetJ r (BB.Profile.clip T (B/r))
  have ht := hs h hσ U V hUV
  have hkill (f : ℕ) (m j y k : ℤ) (hξ : 10^12 < |(j:ℝ)*B/r|) : W f m j y k = 0 :=
    BB.Profile.Reg.profile_vanish w g hw _ _ _ _ _ _ _ _ _ h.ratio_le (.inl hξ)
  have h₁ := h.scale T
  have h₂ : s ≤ H^10 := (Nat.le_mul_of_pos_left s h.ro.pos).trans
    (h.level_nat.trans (Nat.le_self_pow (by decide) H))
  have h₃ : F / vPart e u A ≤ H^10 := (Nat.div_le_self _ _).trans
    (h.fh.trans (Nat.le_self_pow (by decide) H))
  have h₄ : M / u ≤ H^10 := (Nat.div_le_self _ _).trans hM
  have heq := packet_clip (s:=s) (d:=γ*J) (e:=e) (L:=A / wPart e u A)
    (F:=F/vPart e u A) (M:=M/u) (Y:=Ymax) (K:=MR.Second.packetCut H r s e J B) (T:=T) (σ:=σ)
    h.ro.pos h.bp W hkill
  have hcost := hc (d:=γ*J) (e:=e) (K:=MR.Second.packetCut H r s e J B)
    h.ro.pos h₁.lp h.so.pos (h₁.lcop.of_dvd_right (dvd_mul_left s r)) h₁.lH h₂ h₃ h₄ hY hσ
    hD (R:=D) (E:=D/(H:ℝ)^100) (by positivity) jk W
    (fun f hf m hm j _ y _ _ => (ht f hf m hm j y).1)
    (fun f hf m hm j _ y _ _ => (ht f hf m hm j y).2)
  rw [← heq.1,← heq.2,add_assoc] at hcost
  have hinner := hp h hσ U V hUV
  refine (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ B^2/(e:ℝ))).trans ?_
  rw [mul_add]
  have hk : 0 ≤ K := le_trans zero_le_one h.kp
  have hbs : B ≤ s :=
    h.bk.trans ((le_mul_of_one_le_right hk (by exact_mod_cast h.jp : (1:ℝ) ≤ J)).trans h.sk_le.1)
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (h.ap.trans_le h.ah : 0 < H)
  have hzero := MR.Second.packet_expense (A:=A) (F:=F) hH h.gp h.ep h.up h.ro.pos
    h.so.pos h.bp hbs hk h.level h.level_nat h.mh hY hD T
  refine (add_le_add hinner hzero).trans ?_
  have le := join_bounds (h:=(H:ℝ)^(1/4+1/20000:ℝ)) (by positivity) hD
    (Real.one_le_sqrt.mpr h.u₀)
    (z:=(F:ℝ)*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ)) (by positivity)
  simp only [← mul_div_assoc,← mul_assoc] at le ⊢
  exact le

private lemma price_outer {H D : ℝ} (hH : 0 < H) (hD : D ≤ H^(1/100000:ℝ)) :
    H^(1/100000:ℝ) * (D * H^(1/4+1/20000:ℝ)) ≤ H^(1/4+0.00007:ℝ) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD
    (by positivity : 0 ≤ H^(1/4+1/20000:ℝ))) (by positivity : 0 ≤ H^(1/100000:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hH,← Real.rpow_add hH]
  norm_num

theorem before_profile (w g : 𝓢(ℝ,ℂ))
    (hP : ∀ᶠ H : ℕ in atTop, MR.Profile.PacketAt w g H)
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∀ᶠ H : ℕ in atTop,
      ∀ {γ a b Cmax Ymax A F M : ℕ} {σ : ℤ} {B C K U₀ : ℝ},
      0 < γ → 0 < a → 0 < b → 0 < A → 0 < F → 0 < B → 0 < C → 0 < K →
      |σ| = 1 → Nat.Coprime a b → Nat.Coprime a γ → Squarefree a →
      A ≤ H → a ≤ H → Cmax ≤ H^10 → Ymax ≤ H^10 → M ≤ H^10 →
      8*C ≤ Cmax → 10^10*C/B ≤ Ymax →
      (∀ e ∈ Icc 1 Cmax, ∀ u ∈ Icc 1 Cmax, Nat.Coprime (e*u) (γ*a*b) →
        vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
          MR.Profile.PacketData H A F M γ a b e u J (a/J) (γ*b*J) Ymax B C K U₀) →
      ∀ U V : ℝ, U * ((b:ℝ)/a) = V →
      ‖(B:ℂ)^2 * ∑ f ∈ Icc 1 F, ∑ m ∈ nz M,
        before γ a b Cmax Ymax (σ*A*f) m
          (dualWeight w g (BB.Separate.test U) (BB.Separate.test V) B C K f m)‖ ≤
      (H:ℝ)^(1/4+0.00007:ℝ) * Real.sqrt U₀ * F * K * Real.sqrt B * Real.sqrt γ := by
  obtain ⟨D,hD,hp⟩ := MR.Second.profile_total w g hP hw
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/100000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop D,hp,
    before_bound (1/100000) (by norm_num)] with H hH hDH hpH ho
  intro γ a b Cmax Ymax A F M σ B C K U₀ hg ha hb hA hF hB hC hK hσ hab hag hsq
    hAH haH hCmax hY hM hc hy hpacket U V hUV
  let Z := D*(H:ℝ)^(1/4+1/20000:ℝ)*Real.sqrt U₀*F*K*Real.sqrt B*Real.sqrt γ
  let W := dualWeight w g (BB.Separate.test U) (BB.Separate.test V) B C K
  have hW : ∀ f ∈ Icc 1 F, ∀ m ∈ nz M, ∀ c Y X, W f m c Y X ≠ 0 →
      c ≤ Cmax ∧ Y ≠ 0 ∧ Y.natAbs ≤ Ymax ∧ X.natAbs ≤ Ymax := by
    intro f _ m _ c Y X h
    refine dualWeight_support hB hC hw (BB.Separate.test_support U) (BB.Separate.test_support V)
      hc ?_ h
    linarith only [hC,(div_le_iff₀ hB).mp hy]
  have hX : ∀ e ∈ Icc 1 Cmax, ∀ u ∈ Icc 1 Cmax, Nat.Coprime (e*u) (γ*a*b) →
      vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
      ‖charge γ a b Cmax Ymax A F M e u J σ W‖ ≤ Z / B^2 / (vPart e u A:ℝ) := by
    intro e he u hu hcop hv huM J hJ
    have h := hpacket e he u hu hcop hv huM J hJ
    have hc' := charge_eq_packet (Ymax:=Ymax) (A:=A) (M:=M) (σ:=σ) hB hC hK hF h.ep
      h.up hg hb h.ro.pos h.jp h.ra h.sb h.recp w g (BB.Separate.test U) (BB.Separate.test V) hw hc
    unfold W
    rw [hc',norm_mul,norm_inv,Complex.norm_natCast,div_right_comm,
      le_div_iff₀ (by positivity : 0 < B^2),mul_comm _ (B^2),← mul_assoc,← div_eq_mul_inv]
    exact hpH h hM hY hσ U V hUV
  have hx := ho hg ha hb hA hσ hab hag hsq hAH haH hCmax
    (R:=Z/B^2) (by unfold Z; positivity) W hW hX
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB]
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg B)).trans ?_
  calc
    _ = (H:ℝ)^(1/100000:ℝ) * Z := by field_simp
    _ ≤ _ := by
      have hZ := price_outer (H:=(H:ℝ)) (D:=D) (by positivity) hDH
      unfold Z
      simp only [← mul_assoc] at hZ ⊢
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (by positivity)) (by positivity))
          hK.le) (by positivity)) (by positivity)

end MR.Second

namespace MR.First
open BB.First

theorem full_bound_of
    (hP : ∀ᶠ H : ℕ in atTop, MR.Profile.PacketAt w (𝓕 g₀) H) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, ‖fullOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤
      (H:ℝ)^(1/4+7/100000:ℝ) * Real.sqrt U₀ * F * K * Real.sqrt B * Real.sqrt (d.gcd d':ℕ) := by
  filter_upwards [MR.Second.before_profile w (𝓕 g₀) hP w_support, eventually_ge_atTop 100] with H hh hH L F C K B U₀ t d d' s ht hd hd' v
  obtain ⟨γ,a,b,Ymax,hg,ha,hb,_,hγ,haP,hbP,hA,hF,hB,hC,hK,
    hab,hag,hsq,hAH,haH,hCH,hYH,hMH,h8,h10,hpacket⟩ := MR.Profile.pair_scale hH s hd hd'
  have hY : 10^9 * ((8*C:ℕ):ℝ) / B ≤ Ymax :=
    (div_le_div_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) C]) hB.le).trans h10
  have hUV : v*((d:ℝ)/K) * ((b:ℝ)/a) = v*((d':ℝ)/K) := by
    rw [← ha, ← hb]
    push_cast
    field_simp
  have hz := hh hγ haP hbP hA hF hB hC hK ht hab hag hsq hAH haH hCH hYH hMH h8 h10 hpacket
    (v*((d:ℝ)/K)) (v*((d':ℝ)/K)) hUV
  have hx := fullOpen_before L F C K t v hB γ a b ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊ Ymax hY
  rw [ha,hb] at hx
  rw [hx,← hg]
  rw [show (0.00007:ℝ) = 7/100000 by norm_num] at hz
  exact hz

end MR.First
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFirstFull
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Filter
open scoped FourierTransform
namespace MR.First
open BB.First

theorem full_bound :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, ‖fullOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤
      (H:ℝ)^(1/4+7/100000:ℝ) * Real.sqrt U₀ * F * K * Real.sqrt B * Real.sqrt (d.gcd d':ℕ) :=
  full_bound_of (MR.Profile.packet_input w (𝓕 g₀) w_support)

end MR.First
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFullMoment
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped FourierTransform SchwartzMap
noncomputable section
open private BB.Rates.pulse_bound from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentFinal
open BB.Rates (pulse moment)
namespace MR.Rates

private theorem sum_le_of_card_le {α : Type*} (T : Finset α) (g : α → ℝ) {U W : ℝ}
    (hU : 0 ≤ U) (hW : (T.card : ℝ) ≤ W) (hg : ∀ i ∈ T, g i ≤ U) :
    (∑ i ∈ T, g i) ≤ W * U :=
  (Finset.sum_le_sum hg).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hW hU

private theorem moment_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {H M N Q R A K : ℕ},
      Fit ε H M N Q R A K →
      ∀ (L : ℕ) (t : ℤ) (v B : ℝ) (_hBpos : 0 < B) (S : Finset ℕ) (b : ℕ → ℂ),
      (∀ d ∈ S, K ≤ d ∧ d ≤ 2 * K) →
      (∀ d ∈ S, ‖b d‖ ≤ 1) →
      moment L (N / Q) (N * A) (N * R) K t v B S b ≤
        C * (1 + |v|) ^ (2 * (k + 2)) * (H : ℝ) * (B ^ (2 * (k + 2))) *
          (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2 := by
  obtain ⟨c₀, hc₀, hpulse⟩ := BB.Rates.pulse_bound k
  refine ⟨48 * c₀ ^ 2, by positivity, ?_⟩
  intro ε H M N Q R A K hFit L t v B hBpos S b hS hb
  have hMpos : 0 < M := hFit.mp
  have hNpos : 0 < N := hFit.np
  have hRpos : 0 < R := hFit.rp
  have hKpos : 0 < K := hFit.kp
  let P : ℝ := c₀ * (1 + |v|) ^ (k + 2) * B ^ (k + 2)
  have hP0 : 0 ≤ P := by positivity
  have hScard : (S.card : ℝ) ≤ 2 * (K : ℝ) := by
    have hsub : S ⊆ Icc K (2 * K) := fun d hd => mem_Icc.mpr (hS d hd)
    have hc : S.card ≤ 2 * K := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    exact (Nat.cast_le.mpr hc).trans_eq (by push_cast; ring)
  have hCcard : ((Icc (N * R) (4 * (N * R))).card : ℝ) ≤ 4 * (N * R : ℕ) := by
    have hNR : 0 < N * R := Nat.mul_pos hNpos hRpos
    have hc : (Icc (N * R) (4 * (N * R))).card ≤ 4 * (N * R) := by
      rw [Nat.card_Icc]
      omega
    exact (Nat.cast_le.mpr hc).trans_eq (by rw [Nat.cast_mul, Nat.cast_ofNat])
  have hVcard : ((Ioc (N * A) (4 * (N * A))).card : ℝ) ≤ 3 * (N * A : ℕ) := by
    have hc : (Ioc (N * A) (4 * (N * A))).card ≤ 3 * (N * A) := by
      rw [Nat.card_Ioc]
      omega
    exact (Nat.cast_le.mpr hc).trans_eq (by rw [Nat.cast_mul, Nat.cast_ofNat])
  have hFcard : ((Icc 1 (N / Q)).card : ℝ) ≤ (H : ℝ) := by
    have hNH : N ≤ H := (Nat.le_mul_of_pos_left N hMpos).trans hFit.mu
    have hc : (Icc 1 (N / Q)).card ≤ H := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact (Nat.div_le_self N Q).trans hNH
    exact Nat.cast_le.mpr hc
  let Z : ℝ := 4 * P ^ 2 * (K : ℝ) ^ 2
  have hZ0 : 0 ≤ Z := by positivity
  have hinner (f x c : ℕ) : ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2 ≤ Z := by
    have hsum : ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ≤ (2 * (K : ℝ)) * P := by
      refine (norm_sum_le _ _).trans ?_
      refine sum_le_of_card_le S _ hP0 hScard fun d hd => ?_
      rw [norm_mul]
      have hd' := hS d hd
      have hp := hpulse L K t v B f x c d hKpos hd'.1 hd'.2 hBpos
      calc
        ‖b d‖ * ‖pulse L K t v B f x c d‖ ≤ 1 * P :=
          mul_le_mul (hb d hd) hp (norm_nonneg _) zero_le_one
        _ = P := one_mul P
    calc
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2
          ≤ ((2 * (K : ℝ)) * P) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ = Z := by dsimp only [Z]; ring
  unfold moment
  change (∑ f ∈ Icc 1 (N / Q), ∑ x ∈ Ioc (N * A) (4 * (N * A)),
    ∑ c ∈ Icc (N * R) (4 * (N * R)),
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤ _
  have h1 : ∀ f x, (∑ c ∈ Icc (N * R) (4 * (N * R)),
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤ (4 * (N * R : ℕ)) * Z :=
    fun f x => sum_le_of_card_le _ _ hZ0 hCcard fun c _ => hinner f x c
  have h2 : ∀ f, (∑ x ∈ Ioc (N * A) (4 * (N * A)), ∑ c ∈ Icc (N * R) (4 * (N * R)),
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤
        (3 * (N * A : ℕ)) * ((4 * (N * R : ℕ)) * Z) :=
    fun f => sum_le_of_card_le _ _ (by positivity) hVcard fun x _ => h1 f x
  have h3 : (∑ f ∈ Icc 1 (N / Q), ∑ x ∈ Ioc (N * A) (4 * (N * A)),
      ∑ c ∈ Icc (N * R) (4 * (N * R)),
        ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤
          (H : ℝ) * ((3 * (N * A : ℕ)) * ((4 * (N * R : ℕ)) * Z)) :=
    sum_le_of_card_le _ _ (by positivity) hFcard fun f _ => h2 f
  refine h3.trans_eq ?_
  dsimp only [Z, P]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 2) 2]
  ring

private theorem frequency_scale {ε H L T v v' : ℝ} (hH : 16 ≤ H)
    (hL : L ≤ H ^ (1 + 0.30*ε : ℝ))
    (hreg : (H^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < L ∧ T = L/H ∧ v' = T*v)) :
    0 < T ∧ T ≤ H^(|ε|+2:ℝ) ∧
      (1+|v'|) / T ≤ (1+|v|) * H^(1/10^18:ℝ) := by
  have hH' : 1 ≤ H := by linarith
  have hHp := zero_lt_one.trans_le hH'
  have hζ : 1 ≤ H^(1/10^18:ℝ) := Real.one_le_rpow hH' (by norm_num)
  rcases hreg with ⟨hT,hu,rfl⟩ | ⟨hl,ht,rfl⟩
  · have ht := (Real.rpow_pos_of_pos hHp _).trans_le hT
    refine ⟨ht,hu.trans (hH.trans (Real.self_le_rpow_of_one_le hH' ?_)), ?_⟩
    · linarith [abs_nonneg ε]
    · rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_neg hHp.le] at hT
      exact (inv_le_comm₀ ht (Real.rpow_pos_of_pos hHp _)).mpr hT
  · have ht1 : 1 ≤ T := by rw [ht, le_div_iff₀ hHp]; linarith
    have htp := zero_lt_one.trans_le ht1
    refine ⟨htp, ?_, ?_⟩
    · rw [ht]
      exact (div_le_self (by linarith) hH').trans
        (hL.trans (Real.rpow_le_rpow_of_exponent_le hH' (by
          linarith [le_abs_self ε, abs_nonneg ε])))
    · rw [abs_mul, abs_of_pos htp, div_le_iff₀ htp]
      exact (show 1 + T * |v| ≤ (1+|v|)*T by nlinarith).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hζ) htp.le)

private theorem small_loss {ε H B T v v' C : ℝ} {j m : ℕ} (hH : 16 ≤ H)
    (hc : C ≤ H) (hc0 : 0 < C) (hb : B ≤ H^(-(1/10000000:ℝ))) (hb0 : 0 < B)
    (ht : 0 < T) (htu : T ≤ H^(|ε|+2:ℝ))
    (hv : (1+|v'|) / T ≤ (1+|v|) * H^(1/10^18:ℝ))
    (hj : (2*(|ε|+2)+4)*10^8 ≤ (j:ℝ)) (hm : j ≤ m) :
    T^2 * (C * (1+|v'|)^j * H * (B/T)^j) ≤ (1+|v|)^m * H^(-(1/100000:ℝ)) := by
  have hH' : 1 ≤ H := by linarith
  have hHp := zero_lt_one.trans_le hH'
  let γ : ℝ := 1/10^18 - 1/10000000
  have hx : (1+|v'|) * (B/T) ≤ (1+|v|)*H^γ := by
    dsimp only [γ]
    rw [sub_eq_add_neg, Real.rpow_add hHp, ← mul_assoc]
    convert mul_le_mul hv hb hb0.le (by positivity) using 1
    ring
  have hh : T^2 * (C*H) * (H^γ)^j ≤ H^(-(1/100000:ℝ)) := by
    calc
      _ ≤ (H^(|ε|+2:ℝ))^2 * (H*H) * (H^γ)^j := by gcongr
      _ = H^((|ε|+2)*2+2+γ*(j:ℝ)) := by
        rw [← Real.rpow_mul_natCast hHp.le, ← Real.rpow_mul_natCast hHp.le,
          ← sq H, ← Real.rpow_two H, ← Real.rpow_add hHp, ← Real.rpow_add hHp]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH' (by
        dsimp only [γ]
        linarith [abs_nonneg ε])
  calc
    _ = T^2 * (C*H) * ((1+|v'|) * (B/T))^j := by rw [mul_pow]; ring
    _ ≤ T^2 * (C*H) * ((1+|v|)*H^γ)^j := by gcongr
    _ = (1+|v|)^j * (T^2 * (C*H) * (H^γ)^j) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg v)) hm)
      hh (by positivity) (by positivity)

theorem moment_all_of_scaled {ε : ℝ} (hm : ScaledMoment ε) : FullMoment ε := by
  obtain ⟨m,hM⟩ := hm
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*(|ε|+2)+4)*10^8 : ℝ)
  let j := 2 * (k+2)
  have hj : (2*(|ε|+2)+4)*10^8 ≤ (j:ℝ) := hk.le.trans (by
    exact_mod_cast (show k ≤ j by unfold j; omega))
  obtain ⟨C,hc0,hc⟩ := moment_bound k
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge C
  refine ⟨max m j, ?_⟩
  filter_upwards [hM, eventually_ge_atTop 16, eventually_ge_atTop N₀] with H hH h16 hu
  have hC := hN₀.trans (Nat.cast_le.mpr hu)
  have hH16 : (16:ℝ) ≤ H := by exact_mod_cast h16
  intro M N Q R A K L hf hL hl t ht T v v' hreg S b hS hb
  by_cases hB : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M
  · refine (hH hf hL hl hB t ht T v v' hreg S b hS hb).trans ?_
    have hw : (1+|v|)^m ≤ (1+|v|)^(max m j) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (le_max_left m j)
    gcongr
  · have hreg' : ((H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v'=v) ∨
        (16*(H:ℝ) < L ∧ T = (L:ℝ)/H ∧ v'=T*v) := by
      rcases hreg with h | ⟨h,hh⟩
      · exact Or.inl h.2
      · exact Or.inr ⟨by exact_mod_cast h,hh⟩
    obtain ⟨htp,htu,hv⟩ := frequency_scale hH16 hl hreg'
    have hbp : 0 < (Q:ℝ)*R^2/M :=
      div_pos (mul_pos (by exact_mod_cast hf.qp) (pow_pos (by exact_mod_cast hf.rp) _))
        (by exact_mod_cast hf.mp)
    have hraw := hc hf L t v' _ (div_pos hbp htp) S b
      (fun d hd => ⟨(hS d hd).1,(hS d hd).2.1⟩) hb
    have hsmall := small_loss hH16 hC hc0 (le_of_not_ge hB) hbp htp htu hv hj
      (le_max_right m j)
    refine (mul_le_mul_of_nonneg_left hraw (sq_nonneg T)).trans ?_
    rw [← mul_assoc (T^2), ← mul_assoc (T^2), ← mul_assoc (T^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)

end MR.Rates
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMZero
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
open Finset Filter BB BB.First
open scoped Topology FourierTransform SchwartzMap
noncomputable section
namespace MR.First

private lemma scaled_decay :
    ∃ D : ℝ, 0 < D ∧ ∀ {U₀ : ℝ}, 1 ≤ U₀ → ∀ v w x : ℝ, 1 ≤ w → w ≤ 2 →
      ‖𝓕 (Separate.test (U₀*v*w) : ℝ → ℂ) (U₀*x)‖ * (1+|x|)^3 ≤ D*(1+|v|)^3 := by
  obtain ⟨C,hC,h⟩ := schwartz_decay Separate.ψ 3
  refine ⟨C*2^3, by positivity, ?_⟩
  intro U₀ hU v w x hw hw'
  have h₁ : 1+|x| ≤ 2*(1+|v|)*(1+|x-v*w|) := by
    have ha := abs_add_le (x-v*w) (v*w)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by linarith : 0 < w)] at ha
    nlinarith [abs_nonneg v, abs_nonneg (x-v*w)]
  have h₂ : |x-v*w| ≤ |U₀*x-U₀*v*w| := by
    rw [mul_assoc U₀, ← mul_sub, abs_mul, abs_of_pos (zero_lt_one.trans_le hU)]
    exact le_mul_of_one_le_left (abs_nonneg _) hU
  rw [Separate.test_fourier]
  calc
    _ ≤ ‖𝓕 (Separate.ψ : ℝ → ℂ) (U₀*x-U₀*v*w)‖ *
        (2*(1+|v|)*(1+|U₀*x-U₀*v*w|))^3 := by
      gcongr
      exact h₁.trans (by gcongr)
    _ = ‖𝓕 (Separate.ψ : ℝ → ℂ) (U₀*x-U₀*v*w)‖ *
        (1+|U₀*x-U₀*v*w|)^3 * 2^3 * (1+|v|)^3 := by ring
    _ ≤ _ := by gcongr; exact h _

private lemma test_budget :
    ∃ D : ℝ, 0 < D ∧ ∀ {U₀ : ℝ}, 1 ≤ U₀ → ∀ (v B : ℝ) (K d : ℕ),
      0 < K → K ≤ d → d ≤ 2*K →
      ∀ h : ℤ, ‖mCoeff (Separate.test (U₀*v*((d:ℝ)/K))) B h‖ * roll (U₀*B) h ≤
        D*(1+|v|)^3 * cap (U₀*B) h := by
  obtain ⟨D,hD,h⟩ := scaled_decay
  refine ⟨D,hD,?_⟩
  intro U₀ hU v B K d hK hd hd' j
  by_cases hj : j = 0
  · simp [mCoeff,cap,hj]
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have he := h hU v ((d:ℝ)/K) ((j:ℝ)/(U₀*B))
    ((one_le_div hk).mpr (by exact_mod_cast hd)) ((div_le_iff₀ hk).mpr (by exact_mod_cast hd'))
  rw [← mul_div_assoc U₀ (j:ℝ) (U₀*B), mul_div_mul_left _ _ (zero_lt_one.trans_le hU).ne'] at he
  rw [mCoeff,ite_eq_right hj,cap,ite_eq_right hj,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by have := roll_lower (U₀*B) j; positivity),mul_assoc,← pow_succ']
  exact he

private lemma coeff_sum {B D : ℝ} (hB : 0 < B) {U : ℤ → ℂ}
    (hu : ∀ h, ‖U h‖ * roll B h ≤ D * cap B h) :
    Summable fun h => ‖U h‖ :=
  ((caps hB).1.mul_left D).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun h => (le_mul_of_one_le_right (norm_nonneg _) (roll_lower B h)).trans (hu h))

private theorem zero_one (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L f C K : ℕ} {t : ℤ} {v B U₀ : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → 0 < f → f ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 1 ≤ U₀ → 0 < B → U₀*B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t (U₀*v) B f c d d' 0‖ / c) ≤
          (1+|v|)^6 * (H:ℝ)^δ * ((C:ℝ)*(U₀*B)*(d.gcd d':ℝ)/K+(U₀*B)^2) := by
  obtain ⟨D,hD,h⟩ := test_budget
  have hh := half_pos hδ
  have ht := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [m_finite (δ/2) hh,ht.eventually_ge_atTop (16 * D^2),
    eventually_ge_atTop 1] with H h₁ h₂ hH
  intro L f C K t v B U₀ d d' hl hL hf hF hC hk hK hsign hU hB hb hd hd₁ hd' hd₂
  have hub := mul_pos (zero_lt_one.trans_le hU) hB
  have hu := h hU v B K d hk hd hd₁
  have hv := h hU v B K d' hk hd' hd₂
  have hfin := h₁ hl hL hf hF hC hk hK hsign hub hb hd hd₁ hd₂
    (by positivity : 0 ≤ D*(1+|v|)^3) _ _ hu hv
  let U := mCoeff (Separate.test (U₀*v*((d:ℝ)/K))) B
  let V := mCoeff (Separate.test (U₀*v*((d':ℝ)/K))) B
  have hlim : Tendsto (fun S => ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
      ‖mPart U V d d' ((L:ℤ)*t*f) c S‖ / c) atTop
      (𝓝 (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t (U₀*v) B f c d d' 0‖ / c)) :=
    tendsto_finsetSum _ fun c hc => (mPart_lim L K t (U₀*v) B f c d d'
      (mem_Icc.mp (mem_filter.mp hc).1).1 (coeff_sum hub hu) (coeff_sum hub hv)).norm.div_const _
  refine le_trans (le_of_tendsto hlim (Eventually.of_forall hfin))
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  change 16 * D^2 ≤ (H:ℝ)^(δ/2) at h₂
  calc
    _ = (16 * D^2) * (1+|v|)^6 * (H:ℝ)^(δ/2) := by ring
    _ ≤ (H:ℝ)^(δ/2) * (1+|v|)^6 * (H:ℝ)^(δ/2) := by gcongr
    _ = _ := by
      rw [mul_comm _ ((1+|v|)^6),mul_assoc,← Real.rpow_add (by positivity : 0 < (H:ℝ)), add_halves]

private theorem zero_inner (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B U₀ : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → F ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 1 ≤ U₀ → 0 < B → U₀*B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      (∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t (U₀*v) B f c d d' 0‖ / c) ≤
          (1+|v|)^6 * (H:ℝ)^δ * F * ((C:ℝ)*(U₀*B)*(d.gcd d':ℝ)/K+(U₀*B)^2) := by
  filter_upwards [zero_one δ hδ] with H hh
  intro L F C K t v B U₀ d d' hl hL hF hC hk hK hsign hU hB hb hd hd₁ hd' hd₂
  refine le_trans (sum_le_sum (s:=Icc 1 F) (fun f hf =>
    hh (v:=v) hl hL (mem_Icc.mp hf).1 ((mem_Icc.mp hf).2.trans hF)
      hC hk hK hsign hU hB hb hd hd₁ hd' hd₂)) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

theorem m_zero :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → (t = 1 ∨ t = -1) →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      ∀ v : ℝ, ‖∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        w ((c:ℝ)/C) * ((((C:ℝ)/K/c:ℝ):ℂ) *
          𝓕 (g₀:ℝ→ℂ) ((0:ℝ)*((C:ℝ)/K)/c) * inner L K t (U₀*v) B f c d d' 0)‖ ≤
          (1+|v|)^6 * (H:ℝ)^(1/100000:ℝ) * ((C:ℝ)/K) * F *
            ((C:ℝ)*(U₀*B)*(d.gcd d':ℝ)/K+(U₀*B)^2) := by
  let δ := (1/100000 : ℝ)
  have hδ : 0 < δ := by unfold δ; norm_num
  let D := ‖𝓕 (g₀:ℝ→ℂ) 0‖
  have hD : 0 ≤ D := norm_nonneg _
  have hh := half_pos hδ
  have ht := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [zero_inner (δ/2) hh,ht.eventually_ge_atTop D,
    eventually_ge_atTop 1] with H h₁ h₂ hH
  intro L F C K B U₀ t d d' s hsign hd hd₁ hd' hd₂ v
  have hb : U₀*B ≤ (H:ℝ)^2 := s.ubk.trans (by exact_mod_cast s.kh₂)
  have hlim := h₁ (v:=v) s.lp s.lh s.fh₂ s.ch₂ s.kp s.kh₂ hsign s.u₀ s.bp hb hd hd₁ hd' hd₂
  have hB := s.bp
  have hU := zero_lt_one.trans_le s.u₀
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hlim
    (by positivity : 0 ≤ (C:ℝ)/K * D)) ?_)
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (w_norm_le_one _)).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      zero_mul, zero_div]
    unfold D
    exact le_of_eq (by ring)
  change D ≤ (H:ℝ)^(δ/2) at h₂
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (C:ℝ)/K)) (by positivity)) ?_
  rw [show (H:ℝ)^(1/100000:ℝ) = (H:ℝ)^(δ/2) * (H:ℝ)^(δ/2) by
    rw [← Real.rpow_add (by positivity : 0 < (H:ℝ)),add_halves]]
  exact le_of_eq (by ring)

end MR.First
end
end

-- Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixBox
-- From CGandGameEngineLearner/goldbach-proofs 982ccd90271ac4e678e5b48cfe4be3e0d7d4e5d7, Apache-2.0.
-- R124 adaptation. Modules regrouped and proof options localised.
section
noncomputable section
namespace MR.First
open Finset Filter BB.First BB.Profile BB.Spectrum
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

open private BB.First.mix_scale_low BB.First.mix_scale_factor1 BB.First.mix_scale_factor2 from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixBox

private theorem mix_scale_high {E L F C K B d M N : ℝ}
    (hE : 10^20 ≤ E) (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C)
    (hK : 1 ≤ K) (hB : 0 < B) (hd : K ≤ d)
    (hhi : L*F*B ≤ E*C^2)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d) ≤ E^125 := by
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hL0 : 0 < L := by linarith
  have hF0 : 0 < F := by linarith
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hπ : 4*Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow (4*Real.pi), Real.sq_sqrt (by positivity),
    mul_pow C, Real.sq_sqrt hd0.le]
  calc
    (4 * Real.pi) ^ 2 * (M * L * N) / (C ^ 2 * d)
      ≤ 16 ^ 2 * ((2 * E * K) * L * (2 * E ^ 100 * F * B)) / (C ^ 2 * K) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
    _ = 4 * 16 ^ 2 * E ^ 101 * (L * F * B) / C ^ 2 := by
        field_simp; ring
    _ ≤ 4 * 16 ^ 2 * E ^ 101 * (E * C ^ 2) / C ^ 2 := by gcongr
    _ = (4 * 16 ^ 2) * E ^ 102 := by field_simp
    _ ≤ E * E ^ 102 := by
        have hc : (4 * 16 ^ 2 : ℝ) ≤ E := by linarith
        gcongr
    _ = E ^ 103 := by ring
    _ ≤ E ^ 250 := pow_le_pow_right₀ hE1 (by norm_num)
    _ = (E ^ 125) ^ 2 := by ring

private theorem weighted_scale {H E L F C K B d s M N : ℝ}
    (hE : 10^20 ≤ E) (he : E ≤ H)
    (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C) (hc : C ≤ H^2)
    (hK : 1 ≤ K) (hk : K ≤ H^2) (hB : 0 < B) (hb : 1 ≤ E^100*B)
    (hd : K ≤ d) (hd' : d ≤ 2*K) (hs : 1 ≤ s)
    (hlo : C^2 ≤ 10^9*H*F*B) (hhi : L*F*B ≤ E*C^2)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    let D := 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d)
    H^(-(9:ℝ)) ≤ D ∧ D ≤ E^125 ∧
    Real.sqrt d * (max 1 (D * Real.sqrt (H/L))⁻¹ * Real.sqrt (M*N/(d*s)) *
      (1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M))) ≤
      E^200 * Real.sqrt K * F * B := by
  intro D
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨BB.First.mix_scale_low hE he hL hC hc hK hk hd hd' hM hN,
    mix_scale_high hE hL hF hC hK hB hd hhi hM hN hm hn, ?_⟩
  have hf1 : Real.sqrt d * (max 1 (D * Real.sqrt (H/L))⁻¹ * Real.sqrt (M*N/(d*s))) ≤
      E^52 * Real.sqrt (K*F*B) :=
    by
      have hL0 := zero_lt_one.trans_le hL
      have hH : 1 ≤ H := hE1.trans he
      have heq : D * Real.sqrt (H/L) =
          4 * Real.pi * Real.sqrt (M*H*N)/(C*Real.sqrt d) := by
        have hm₀ : 0 < M := by linarith
        have hn₀ : 0 < N := by linarith
        dsimp only [D]
        rw [div_mul_eq_mul_div, mul_assoc, ← Real.sqrt_mul (by positivity),
          show M*L*N*(H/L) = M*H*N by field_simp]
      rw [heq]
      exact BB.First.mix_scale_factor1 hE hH hF hC hK hB hd hd' hs hlo hM hN hm hn
  have hf2 : 1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M) ≤
      E^53 * Real.sqrt (F*B) :=
    BB.First.mix_scale_factor2 hE hF hK hB hb hd hs hM hN hm hn
  have hsqrt : Real.sqrt (K * F * B) * Real.sqrt (F * B) = Real.sqrt K * F * B := by
    rw [show K * F * B = K * (F * B) by ring, Real.sqrt_mul hK0.le,
      mul_assoc, Real.mul_self_sqrt (by positivity : 0 ≤ F * B), ← mul_assoc]
  rw [← mul_assoc (Real.sqrt d)]
  calc
    (Real.sqrt d * (max 1 (D * Real.sqrt (H/L))⁻¹ * Real.sqrt (M * N / (d * s)))) *
        (1 + Real.sqrt (N / (d * s)) * Real.sqrt (2 * M))
      ≤ (E ^ 52 * Real.sqrt (K * F * B)) * (E ^ 53 * Real.sqrt (F * B)) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
    _ = E ^ 105 * (Real.sqrt (K * F * B) * Real.sqrt (F * B)) := by ring
    _ = E ^ 105 * (Real.sqrt K * F * B) := by rw [hsqrt]
    _ ≤ E ^ 200 * (Real.sqrt K * F * B) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 (by norm_num)) (by positivity)
    _ = E ^ 200 * Real.sqrt K * F * B := by ring

structure MixedRange (H L F C K d M₀ Y₀ : ℕ) (B U₀ : ℝ) : Prop extends Scales H L F C K B U₀ where
  Bo : 1 ≤ mixE H ^ 100 * B
  kl : K ≤ d
  ku : d ≤ 2*K
  odd : Odd d
  cop : L.Coprime d
  m : M₀ ≤ H^10
  n : F*Y₀ ≤ H^10
  m' : (M₀:ℝ) ≤ 2*mixE H*K
  n' : ((F*Y₀:ℕ):ℝ) ≤ 2*mixE H^100*F*B

variable {H L F C K d s M₀ Y₀ : ℕ} {B v U₀ : ℝ} {t τ σ : ℤ}

theorem mixed_range (he : MixAmbient H) (h : Scales H L F C K B U₀)
    (hl : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B)
    (hd : K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) :
    MixedRange H L F C K d ⌈mixE H*K⌉₊ ⌈mixE H*B⌉₊ B U₀ := by
  have hH := h.pos
  have hb := h.bp
  have hB := mixB_one hH hl
  have hE := he.pos
  have rnd {t : ℝ} (hp : 0 ≤ t) (ht : t ≤ (H:ℝ)^2) : ⌈mixE H*t⌉₊ ≤ H^3 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow,pow_succ']
    exact mul_le_mul he.small ht hp (by positivity)
  refine ⟨h,hB,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,?_,?_,h.mh,?_⟩
  · exact (rnd (by positivity) (by exact_mod_cast h.kh₂)).trans
      (Nat.pow_le_pow_right hH (by decide))
  · refine (Nat.mul_le_mul h.fh₂ (rnd hb.le h.bh₂)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hH (by decide)
  · have hh : mixE H * B ≤ mixE H^100 * B :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ he.one (by decide)) hb.le
    have h' : (⌈mixE H * B⌉₊:ℝ) ≤ 2*mixE H^100 * B :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ mixE H*B)).le.trans (by linarith)
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ F)).trans_eq (by ring)

theorem weighted_box (he : MixAmbient H) (hsp : MR.Profile.ArrayAt H (1/100000:ℝ))
    (h : MixedRange H L F C K d M₀ Y₀ B U₀) (hs : s ≤ 2*K) (ho : Odd s)
    (hc : L.Coprime s) (hd : d.Coprime s) (ht : |t| = 1) (hτ : |τ| = 1) (hσ : |σ| = 1)
    {S T : Finset ℕ} (hh : T ⊆ Icc 1 (F*Y₀)) {M N : ℝ}
    (hm : M ≤ (M₀:ℝ)) (hn : N ≤ ((F*Y₀:ℕ):ℝ))
    (hS : freqBox S M) (hT : freqBox T N) :
    ‖∑ m ∈ S, ∑ n ∈ T,
      mixCoeff F K Y₀ d v B σ n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)‖ ≤
      mixE H ^ 2 * mixE H * (H:ℝ)^(1/4+1/100000:ℝ) *
        (mixE H^200 * Real.sqrt K * F * B) := by
  have hB := h.bp
  have hz := weighted_scale (d:=(d:ℝ)) (s:=(s:ℝ)) (L:=(L:ℝ)) he.large he.small
    (by exact_mod_cast h.lp) (by exact_mod_cast h.fp) (by exact_mod_cast h.cp)
    (by exact_mod_cast h.ch₂) (by exact_mod_cast h.kp) (by exact_mod_cast h.kh₂)
    h.bp h.Bo (by exact_mod_cast h.kl) (by exact_mod_cast h.ku) (by exact_mod_cast ho.pos)
    (h.hi.trans (by gcongr; norm_num)) h.lo hS.1 hT.1 (hm.trans h.m') (hn.trans h.n')
  have hm' : M ≤ (H:ℝ)^10 := hm.trans (by exact_mod_cast h.m)
  have hn' : N ≤ (H:ℝ)^10 := hn.trans (by exact_mod_cast h.n)
  have hcoeff (n : ℕ) (hn : n ∈ T) : ‖mixCoeff F K Y₀ d v B σ n‖ ≤ mixE H ^ 2 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hh hn)
    exact he.coeff _ _ _ _ _ _ _ _ h.kp h.kl h.ku hl (hu.trans h.n)
  have hlev := h.toScales.level_of ((Nat.mul_le_mul h.ku hs).trans_eq (sq _).symm)
  refine (weighted_array (Z:=mixE H ^ 2) (@mix_klo) he.reg he.pos.le hsp h.cp h.kp
    h.odd ho hd h.lp h.lh hlev (h.cop.mul_right hc) ht hτ hσ hz.1
    (hz.2.1.trans (mixD_le h.toScales.pos)) hm' hn' hS hT _ hcoeff (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left hz.2.2 (by have := he.pos; positivity)

theorem weighted_piece
    (ha : ∀ᶠ H : ℕ in atTop, MR.Profile.ArrayAt H (1/100000:ℝ)) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K d s M₀ Y₀ : ℕ} {B v U₀ : ℝ} {t τ σ : ℤ},
    MixedRange H L F C K d M₀ Y₀ B U₀ → s ≤ 2*K → Odd s → L.Coprime s → d.Coprime s →
    |t| = 1 → |τ| = 1 → |σ| = 1 →
    ‖mixPiece L F C K t v B d s M₀ Y₀ τ σ‖ ≤
      mixE H ^ 204 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,ha,
    dyad_Icc (1/10^9) (by positivity)] with H he hsp hdy
  intro L F C K d s M₀ Y₀ B v U₀ t τ σ h hs ho hc hd ht hτ hσ
  rw [mixPiece]
  have he' := he.pos
  have hb := h.bp
  refine le_trans (hdy (E:=mixE H ^ 2 * mixE H * (H:ℝ)^(1/4+1/100000:ℝ) *
    (mixE H^200 * Real.sqrt K * F * B)) h.m h.n (by positivity) ?_) ?_
  · exact fun S _ T hh _ _ hm hn hS hT =>
      weighted_box he hsp h hs ho hc hd ht hτ hσ hh hm hn hS hT
  · exact le_of_eq (by rw [← mixE]; ring)

end MR.First
end
end
