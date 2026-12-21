import Conjectures.Goldbach.LinnikThreeUnconditional.Basic02

-- R124Port.Divisors
section
namespace R124.Paper.Center
open Finset Filter TypeOne
noncomputable section
open Classical

set_option maxHeartbeats 700000 in
def gain (N u : ℕ) : ℝ := ∑ d ∈ box (radius N) with u ∣ d, coeff d u

set_option maxHeartbeats 700000 in
def blend (N : ℕ) (H : ℕ → ℝ) : ℝ := ∑ u ∈ box (radius N), gain N u * H u

set_option maxHeartbeats 700000 in
def cost (N : ℕ) : ℝ := ∑ u ∈ box (radius N), |gain N u|

set_option maxHeartbeats 700000 in
theorem cost_nonneg (N : ℕ) : 0 ≤ cost N := sum_nonneg (fun _ _ => abs_nonneg _)

set_option maxHeartbeats 700000 in
theorem div_expansion (N n : ℕ) :
    truncation N n = ∑ u ∈ box (radius N), if u ∣ n then gain N u else 0 := by
  have h (d : ℕ) (hd : d ∈ box (radius N)) :
      ((ArithmeticFunction.moebius d:ℤ):ℝ)/d.totient * ram d n =
        ∑ u ∈ box (radius N), if u ∣ d then (if u ∣ n then coeff d u else 0) else 0 := by
    rw [expand_d (show 0 < d from (mem_Icc.mp hd).1),divisors_box hd,sum_filter]
  unfold truncation
  rw [sum_congr rfl h,sum_comm]
  apply sum_congr rfl
  intro u _
  by_cases hn : u ∣ n <;> simp [gain,sum_filter,hn]

set_option maxHeartbeats 700000 in
theorem blend_error {N : ℕ} {X Y : ℕ → ℝ} {M D : ℝ}
    (h : ∀ u ∈ box (radius N), |X u - D * Y u| ≤ M) :
    |blend N X - D * blend N Y| ≤ cost N * M := by
  unfold blend cost
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  rw [mul_left_comm D,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h u hu) (abs_nonneg _)

set_option maxHeartbeats 700000 in
theorem weighted {s t : ℕ} {F r : ℕ → ℕ} (h : Tracks s t F r)
    (N : ℕ) (P : ℕ → Prop) (f : ℕ → ℝ) :
    sumOn s t P (fun k => f k * truncation N (F k)) =
      blend N (fun u => sumOn s t (fun k => P k ∧ residue u (r u) k) f) := by
  unfold sumOn blend
  simp_rw [div_expansion,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro u hu
  have up : 0 < u := (mem_Icc.mp hu).1
  rw [← filter_filter,sum_filter (residue u (r u))]
  apply sum_congr rfl
  intro k hk
  have dvd := h k (mem_filter.mp hk).1 u up
  by_cases hkx27 : residue u (r u) k
  · simp [hkx27,dvd.mpr hkx27,mul_comm]
  · simp [hkx27,dvd.not.mpr hkx27]

set_option maxHeartbeats 700000 in
theorem radius_le {N : ℕ} (hn : 1 ≤ N) : radius N ≤ N := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  have k := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (49999:ℝ) / 100000 ≤ 1)
  rw [Real.rpow_one] at k
  exact Nat.floor_le_of_le k

set_option maxHeartbeats 700000 in
theorem cost_le {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) :
    cost N ≤ 6 * (N:ℝ) ^ (0.49999:ℝ) * Real.log N ^ 2 := by
  have g (u : ℕ) : |gain N u| ≤ factor N * (1+Real.log N) :=
    (abs_sum_le_sum_abs _ _).trans (coeff_sum (radius_le hn))
  have r : (radius N:ℝ) ≤ (N:ℝ)^(0.49999:ℝ) := by
    rw [show (0.49999:ℝ) = 49999/100000 by norm_num]
    exact Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ _u ∈ box (radius N), factor N * (1 + Real.log N) :=
      sum_le_sum (fun u _ => g u)
    _ = (radius N:ℝ) * (factor N * (1 + Real.log N)) := by
      rw [sum_const,nsmul_eq_mul,card_box]
    _ ≤ (N:ℝ)^(0.49999:ℝ) * (3 * Real.log N * (2 * Real.log N)) := by
      have h0 : 0 < Real.log N := by linarith
      have f : 0 ≤ factor N := by unfold factor; positivity
      gcongr
      · exact factor_upper hl
      · linarith
    _ = _ := by ring

end
end R124.Paper.Center
end

-- R124Port.Means
section
namespace R124.Paper.Center
open Finset Filter
noncomputable section

set_option maxHeartbeats 700000 in
def mixedMain (N w b : ℕ) (r : ℕ → ℕ) : ℝ :=
  blend N fun u => densityFor unitDensity (w.lcm u)
    (fun k => residue w b k ∧ residue u (r u) k)

set_option maxHeartbeats 700000 in
def doubleMain (N w b : ℕ) (r : ℕ → ℕ) : ℝ :=
  blend N fun u => blend N fun v => densityFor flat ((w.lcm u).lcm v)
    (fun k => (residue w b k ∧ residue u (r u) k) ∧ residue v 0 k)

set_option maxHeartbeats 700000 in
theorem double_error {s t : ℕ} {F r : ℕ → ℕ} (h : Tracks s t F r)
    (N b : ℕ) {w : ℕ} (hw : 0 < w) (st : s ≤ t) :
    |sumOn s t (residue w b) (fun k => truncation N k * truncation N (F k)) -
      ((t:ℝ)-s) * doubleMain N w b r| ≤ cost N ^ 2 := by
  rw [weighted h N _ (truncation N),doubleMain,sq]
  apply blend_error
  intro u hu
  let P := fun k => residue w b k ∧ residue u (r u) k
  have eq := weighted (tracks_self s t) N P (fun _ => 1)
  simp only [id_eq,one_mul] at eq
  rw [eq,← mul_one (cost N)]
  apply blend_error
  intro v hv
  have pp := Nat.lcm_pos (Nat.lcm_pos hw (mem_Icc.mp hu).1) (mem_Icc.mp hv).1
  exact integer_error pp st (((single_res w b).inter (single_res u (r u))).inter
    (single_res v 0))

set_option maxHeartbeats 700000 in
theorem mixed_error (g : DirichletGRH) (w : ℕ) (hw : 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ s t b : ℕ, ∀ F r : ℕ → ℕ,
      s ≤ t → t ≤ N → Tracks s t F r →
      |sumOn s t (residue w b) (fun k => mang k * truncation N (F k)) -
        ((t:ℝ)-s) * mixedMain N w b r| ≤ cost N * (C * Real.sqrt N * Real.log N ^ 2) := by
  obtain ⟨C,hC,bd⟩ := progression_error g
  refine ⟨C,hC,?_⟩
  filter_upwards [bd,eventually_ge_atTop (2*w)] with N hN hn
  intro s t b F r st tn h
  rw [weighted h N _ mang,mixedMain]
  apply blend_error
  intro u hu
  have p : 0 < u := (mem_Icc.mp hu).1
  have bound : 2 * w.lcm u ≤ N^2 := by
    have uN := (mem_Icc.mp hu).2.trans (radius_le (by omega : 1 ≤ N))
    calc
      _ ≤ 2 * (w*u) := Nat.mul_le_mul_left _ (Nat.lcm_le_mul hw p)
      _ ≤ N^2 := by rw [← mul_assoc,sq]; exact Nat.mul_le_mul hn uN
  exact hN _ s t _ (Nat.lcm_pos hw p) bound st tn
    ((single_res w b).inter (single_res u (r u)))

end
end R124.Paper.Center
end

-- R124Port.Saving
section
namespace R124.Paper.Center
open Filter
noncomputable section

def budget (N : ℕ) (C : ℝ) :=
  2 * (cost N * (C * Real.sqrt N * Real.log N ^ 2)) + cost N ^ 2

theorem power_saving {N : ℕ} {C : ℝ} (hc : 0 < C) (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) :
    budget N C ≤ 6 * (2*C+6) * ((N:ℝ) ^ (0.99999:ℝ)) * (Real.log N)^4 := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast hn
  have p : (0:ℝ) < N := zero_lt_one.trans_le n
  have b : cost N ≤ 6 * Real.sqrt N * Real.log N ^ 2 := by
    rw [Real.sqrt_eq_rpow]
    exact (cost_le hn hl).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le n (by norm_num : (0.49999:ℝ) ≤ 1/2))
        (by norm_num : (0:ℝ) ≤ 6)) (sq_nonneg _))
  calc
    _ ≤ cost N * ((2*C+6)*Real.sqrt N*Real.log N^2) := by
      unfold budget
      linarith only [mul_le_mul_of_nonneg_left b (cost_nonneg N)]
    _ ≤ (6 * (N:ℝ) ^ (0.49999:ℝ) * Real.log N ^ 2) *
      ((2*C+6)*Real.sqrt N*Real.log N^2) :=
        mul_le_mul_of_nonneg_right (cost_le hn hl) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show (0.99999:ℝ) = 0.49999 + 1/2 by norm_num,
        Real.rpow_add p]
      ring

theorem budget_small {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, budget N C ≤ ε * N := by
  have t := (isLittleO_log_rpow_rpow_atTop (4:ℕ)
    (by norm_num : (0:ℝ) < 0.00001)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,l.eventually_ge_atTop 1,
    t.eventually (ge_mem_nhds (by positivity : (0:ℝ)<ε/(6*(2*C+6))))] with N hn hl h
  have pn : (0:ℝ) < N := by exact_mod_cast hn
  change Real.log N ^ (↑(4:ℕ):ℝ) / (N:ℝ)^(0.00001:ℝ) ≤ _ at h
  rw [Real.rpow_natCast,div_le_div_iff₀ (by positivity) (by positivity)] at h
  calc
    _ ≤ _ := power_saving hc hn hl
    _ = Real.log N ^ 4 * (6 * (2*C+6)) * (N:ℝ)^(0.99999:ℝ) := by ring
    _ ≤ ε * (N:ℝ)^(0.00001:ℝ) * (N:ℝ)^(0.99999:ℝ) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = ε * N := by
      rw [mul_assoc,← Real.rpow_add pn,show (0.00001:ℝ)+0.99999 = 1 by norm_num,Real.rpow_one]

end
end R124.Paper.Center
end

-- R124Port.Paired
section
namespace R124.Paper.Center
open Finset Filter
noncomputable section
open Classical

set_option maxHeartbeats 650000 in
def correction (N w b s t : ℕ) (F : ℕ → ℕ) : ℝ :=
  sumOn s t (residue w b) fun k =>
    mang k * mang (F k) - residual N k * residual N (F k)

set_option maxHeartbeats 650000 in
def finiteMain (N w b b' : ℕ) (r r' : ℕ → ℕ) : ℝ :=
  mixedMain N w b r + mixedMain N w b' r' - doubleMain N w b r

set_option maxHeartbeats 650000 in
structure Matched (w b b' s t s' t' : ℕ) (F G r r' : ℕ → ℕ) : Prop where
  length : t + s' = t' + s
  fwd : Tracks s t F r
  rev : Tracks s' t' G r'
  left : ∀ k ∈ Ioc s t, residue w b k →
    F k ∈ Ioc s' t' ∧ residue w b' (F k) ∧ G (F k) = k
  right : ∀ k ∈ Ioc s' t', residue w b' k →
    G k ∈ Ioc s t ∧ residue w b (G k) ∧ F (G k) = k

set_option maxHeartbeats 650000 in
theorem transfer {w b b' s t s' t' : ℕ} {F G r r' : ℕ → ℕ}
    (h : Matched w b b' s t s' t' F G r r') (N : ℕ) :
    sumOn s t (residue w b) (fun k => mang (F k) * truncation N k) =
    sumOn s' t' (residue w b') (fun k => mang k * truncation N (G k)) := by
  have l (k) (hk : k ∈ (Ioc s t).filter (residue w b)) :=
    h.left k (mem_filter.mp hk).1 (mem_filter.mp hk).2
  refine sum_bij (fun k _ => F k) ?_ ?_ ?_ ?_
  · exact fun k hk => mem_filter.mpr ⟨(l k hk).1,(l k hk).2.1⟩
  · intro i hi j hj eq
    exact (l i hi).2.2.symm.trans ((congrArg G eq).trans (l j hj).2.2)
  · intro i hi
    obtain ⟨p,q,e⟩ := h.right i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    exact ⟨G i,mem_filter.mpr ⟨p,q⟩,e⟩
  · intro i hi
    rw [(l i hi).2.2]

set_option maxHeartbeats 650000 in
theorem expand_correction {w b b' s t s' t' : ℕ} {F G r r' : ℕ → ℕ}
    (h : Matched w b b' s t s' t' F G r r') (N : ℕ) :
    correction N w b s t F =
    sumOn s t (residue w b) (fun k => mang k * truncation N (F k)) +
    sumOn s' t' (residue w b') (fun k => mang k * truncation N (G k)) -
    sumOn s t (residue w b) (fun k => truncation N k * truncation N (F k)) := by
  rw [← transfer h]
  unfold correction sumOn
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold residual
  ring

set_option maxHeartbeats 650000 in
def Accurate (N w : ℕ) (E : ℝ) : Prop :=
  ∀ b b' s t s' t' : ℕ, ∀ F G r r' : ℕ → ℕ,
    s ≤ t → t ≤ N → s' ≤ t' → t' ≤ N → Matched w b b' s t s' t' F G r r' →
    |correction N w b s t F - ((t:ℝ) - s) * finiteMain N w b b' r r'| ≤ E

set_option maxHeartbeats 650000 in
theorem budget_error (g : DirichletGRH) {w : ℕ} (hw : 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Accurate N w (budget N C) := by
  obtain ⟨C,hC,err⟩ := mixed_error g w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [err] with N e
  intro b b' s t s' t' F G r r' st tn st' tn' a
  have e1 := e s t b F r st tn a.fwd
  have e2 := e s' t' b' G r' st' tn' a.rev
  have e3 := double_error a.fwd N b hw st
  have l : (t':ℝ) - s' = (t:ℝ) - s := by
    have u : (t:ℝ)+s' = t'+(s:ℝ) := by exact_mod_cast a.length
    linarith
  rw [l] at e2
  rw [expand_correction a,finiteMain]
  unfold budget
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> linarith only [e1,e2,e3]

set_option maxHeartbeats 650000 in
theorem Accurate.mono {N w : ℕ} {x y : ℝ} (h : Accurate N w x) (l : x ≤ y) :
    Accurate N w y :=
  fun b b' s t s' t' F G r r' st tn st' tn' a =>
    (h b b' s t s' t' F G r r' st tn st' tn' a).trans l

set_option maxHeartbeats 650000 in
theorem finite_error (g : DirichletGRH) {w : ℕ} (hw : 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      Accurate N w (6*(2*C+6) * (N:ℝ)^(0.99999:ℝ) * Real.log N^4) := by
  obtain ⟨C,hC,err⟩ := budget_error g hw
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨C,hC,?_⟩
  filter_upwards [err,eventually_ge_atTop 1,h.eventually_ge_atTop 1] with N e hn hl
  exact e.mono (power_saving hC hn hl)

set_option maxHeartbeats 650000 in
theorem finite_centering (g : DirichletGRH) {w : ℕ} (hw : 0 < w)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Accurate N w (ε*N) := by
  obtain ⟨C,hC,err⟩ := budget_error g hw
  filter_upwards [err,budget_small hC he] with N e small
  exact e.mono small

end
end R124.Paper.Center
end

-- R124Port.Intervals
section
namespace R124.Paper.Center
open Finset Filter
noncomputable section

set_option maxHeartbeats 650000 in
theorem matched_plus (w b s t a : ℕ) :
    Matched w b (b+a) s t (s+a) (t+a) (fun k => k+a) (fun k => k-a)
      (opposite a) (fun _ => a) := by
  refine ⟨by omega,tracks_plus _ _ _,tracks_minus _ (by omega),?_,?_⟩
  · intro k hk hb
    simp only [mem_Ioc] at hk ⊢
    exact ⟨by omega,(show k ≡ b [MOD w] from hb).add_right _,by omega⟩
  · intro k hk hb
    simp only [mem_Ioc] at hk ⊢
    have e := (show k ≡ b+a [MOD w] from hb).sub_right (show a ≤ k by omega)
      (show a ≤ b+a by omega)
    rw [Nat.add_sub_cancel] at e
    exact ⟨by omega,e,by omega⟩

set_option maxHeartbeats 650000 in
theorem matched_reflect {w : ℕ} (hw : 0 < w) (b s : ℕ) {t a : ℕ} (ts : s ≤ t) (ht : t < a) :
    Matched w b (a+opposite b w) s t (a-t-1) (a-s-1) (fun k => a-k) (fun k => a-k)
      (fun _ => a) (fun _ => a) := by
  have eq : a + opposite b w + b ≡ a [MOD w] := by
    have x : opposite b w + b ≡ 0 [MOD w] := by
      have m : b ≡ b % w [MOD w] := by simp [Nat.ModEq]
      apply (m.add_left (opposite b w)).trans
      rw [opposite,Nat.sub_add_cancel (Nat.mod_lt b hw).le]
      exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    rw [add_assoc]
    simpa using x.add_left a
  refine ⟨by omega,tracks_reflect _ ht.le,tracks_reflect _ (by omega),?_,?_⟩
  · intro k hk hb
    simp only [mem_Ioc] at hk ⊢
    refine ⟨by omega,?_,by omega⟩
    apply Nat.ModEq.add_right_cancel (show k ≡ b [MOD w] from hb)
    rw [Nat.sub_add_cancel (by omega : k ≤ a)]
    exact eq.symm
  · intro k hk hb
    simp only [mem_Ioc] at hk ⊢
    refine ⟨by omega,?_,by omega⟩
    apply Nat.ModEq.add_left_cancel (show k ≡ a+opposite b w [MOD w] from hb)
    rw [Nat.add_sub_of_le (by omega : k ≤ a)]
    exact eq.symm

set_option maxHeartbeats 650000 in
theorem difference (g : DirichletGRH) {w : ℕ} (hw : 0 < w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a b s t : ℕ, s ≤ t → t+a ≤ N →
    |correction N w b s t (fun k => k+a) -
      ((t:ℝ) - s) * finiteMain N w b (b+a) (opposite a) (fun _ => a)| ≤ ε*N := by
  filter_upwards [finite_centering g hw he] with N e
  intro a b s t st tn
  exact e _ _ _ _ _ _ _ _ _ _ st (by omega) (by omega) tn (matched_plus w b s t a)

set_option maxHeartbeats 650000 in
theorem reflected (g : DirichletGRH) {w : ℕ} (hw : 0 < w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a b s t : ℕ, s ≤ t → t ≤ N → t < a → a-s-1 ≤ N →
    |correction N w b s t (fun k => a-k) -
      ((t:ℝ) - s) * finiteMain N w b (a+opposite b w) (fun _ => a) (fun _ => a)| ≤ ε*N := by
  filter_upwards [finite_centering g hw he] with N e
  intro a b s t st tn ta an
  exact e _ _ _ _ _ _ _ _ _ _ st tn (by omega) an (matched_reflect hw b s st ta)

end
end R124.Paper.Center
end

-- R124Port.Weighted
section
namespace R124.Paper.Center
open Finset Filter Classical
noncomputable section

set_option maxHeartbeats 650000 in
structure Period (w : ℕ) (f : ℕ → ℝ) : Prop where
  positive : 0 < w
  bounded : ∀ k : ℕ, |f k| ≤ 700
  periodic : ∀ {x y : ℕ}, x ≡ y [MOD w] → f x = f y

set_option maxHeartbeats 650000 in
theorem actual : Period Local.W Local.weight := by
  refine ⟨Local.W_pos,?_,fun h => Local.weight_period h⟩
  intro x
  have h := Local.actual_bounds x
  rw [abs_of_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 0.001) h.1)]
  exact h.2

set_option maxHeartbeats 650000 in
def pairFactor (f : ℕ → ℝ) (ij : Pair) (x y : ℕ) : ℝ :=
  f (x+2^ij.1) * f (y+2^ij.2)

set_option maxHeartbeats 650000 in
def along (N t : ℕ) (f : ℕ → ℝ) (ij : Pair) (F : ℕ → ℕ) : ℝ :=
  ∑ k ∈ Ioc 0 t, (pairWt N f mang ij (k,F k) - pairWt N f (residual N) ij (k,F k))

set_option maxHeartbeats 650000 in
def predicted (N w t : ℕ) (f : ℕ → ℝ) (ij : Pair) (B r r' : ℕ → ℕ) : ℝ :=
  (∑ b ∈ range w, pairFactor f ij b (B b) *
    ((t:ℝ) * finiteMain N w b (B b) r r')) / (2*N)

set_option maxHeartbeats 650000 in
theorem by_classes {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    (N t : ℕ) (ij : Pair) (F B : ℕ → ℕ)
    (maps : ∀ b, ∀ k ∈ Ioc 0 t, residue w b k → residue w (B b) (F k)) :
    along N t f ij F =
      (∑ b ∈ range w, pairFactor f ij b (B b) * correction N w b 0 t F) / (2*N) := by
  have p (k : ℕ) (_ : k ∈ Ioc 0 t) : k % w ∈ range w := mem_range.mpr (Nat.mod_lt k h.positive)
  rw [along,← sum_fiberwise_of_maps_to p,sum_div]
  refine sum_congr rfl ?_
  intro b hb
  have eq (k) : k % w = b ↔ residue w b k := by
    unfold residue Nat.ModEq
    rw [Nat.mod_eq_of_lt (mem_range.mp hb)]
  unfold correction sumOn
  rw [mul_sum,sum_div]
  refine sum_congr (filter_congr (fun k _ => eq k)) ?_
  intro k hk
  obtain ⟨ki,mod⟩ := mem_filter.mp hk
  have l : k ≡ b [MOD w] := mod
  have d : F k ≡ B b [MOD w] := maps b k ki l
  simp only [pairWt,pairFactor,h.periodic (l.add_right (2^ij.1)),h.periodic (d.add_right (2^ij.2))]
  ring

set_option maxHeartbeats 650000 in
theorem weighted_error {w : ℕ} {f : ℕ → ℝ} (h : Period w f) {ε : ℝ} (he : 0 < ε)
    {N t : ℕ} (hn : 0 < N) (ij : Pair) (F B r r' : ℕ → ℕ)
    (maps : ∀ b, ∀ k ∈ Ioc 0 t, residue w b k → residue w (B b) (F k))
    (est : ∀ b : ℕ, |correction N w b 0 t F - (t:ℝ) * finiteMain N w b (B b) r r'| ≤
      ε/(490000*w) * N) :
    |along N t f ij F - predicted N w t f ij B r r'| ≤ ε := by
  have pw : 0 < (w:ℝ) := by exact_mod_cast h.positive
  rw [by_classes h N t ij F B maps,predicted,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*(N:ℝ)),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ range w, (490000:ℝ) * (ε/(490000*w) * N) := by
      refine sum_le_sum fun b _ => ?_
      rw [← mul_sub,abs_mul]
      have m : |pairFactor f ij b (B b)| ≤ 490000 := by
        rw [pairFactor,abs_mul]
        exact (mul_le_mul (h.bounded _) (h.bounded _) (abs_nonneg _)
          (by norm_num : (0:ℝ) ≤ 700)).trans (by norm_num)
      exact mul_le_mul m (est b) (abs_nonneg _) (by norm_num)
    _ = ε*N := by rw [sum_const,nsmul_eq_mul,card_range]; field_simp
    _ ≤ _ := by linarith [mul_pos he (show 0 < (N:ℝ) by positivity)]

set_option maxHeartbeats 650000 in
theorem along_reflected (g : DirichletGRH) {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a ≤ N → ∀ ij : Pair,
      |along N (a-1) f ij (fun k => a-k) -
      predicted N w (a-1) f ij (fun b => a+opposite b w) (fun _ => a) (fun _ => a)| ≤ ε := by
  have wp := h.positive
  filter_upwards [eventually_gt_atTop 0,reflected g wp (by positivity : 0 < ε/(490000*w))]
    with N hn e
  intro a an ij
  by_cases az : a = 0
  · simp [az,along,predicted,he.le]
  refine weighted_error h he hn ij _ _ _ _ ?_ ?_
  · exact fun b k hk hb => ((matched_reflect wp b 0 (Nat.zero_le (a-1)) (by omega : a-1<a)).left
      k hk hb).2.1
  · intro b
    simpa only [Nat.cast_zero,sub_zero] using
      e a b 0 (a-1) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 650000 in
theorem along_plus (g : DirichletGRH) {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, ∀ ij : Pair,
      |along N (N-a) f ij (fun k => k+a) -
      predicted N w (N-a) f ij (fun b => b+a) (opposite a) (fun _ => a)| ≤ ε := by
  have wp := h.positive
  filter_upwards [eventually_gt_atTop 0,difference g wp (by positivity : 0 < ε/(490000*w))]
    with N hn e
  intro a ij
  by_cases an : a ≤ N
  · refine weighted_error h he hn ij _ _ _ _ ?_ ?_
    · exact fun b k _ hb => (show k ≡ b [MOD w] from hb).add_right _
    · intro b
      simpa only [Nat.cast_zero,sub_zero] using e a b 0 (N-a) (by omega) (by omega)
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge an),along,predicted,he.le]

end
end R124.Paper.Center
end

-- R124Port.Lines
section
namespace R124.Paper.Center
open Finset Filter
noncomputable section

set_option maxHeartbeats 700000 in
def reflectedValue (N w : ℕ) (f : ℕ → ℝ) (ij : Pair) (r : ℕ) :=
  let a := N - (h2 ij + r)
  predicted N w (a-1) f ij (fun b => a+opposite b w) (fun _ => a) (fun _ => a)

set_option maxHeartbeats 700000 in
theorem on_sum (N : ℕ) (f : ℕ → ℝ) (ij : Pair) (r : ℕ) :
    pairSum N f mang ij r - pairSum N f (residual N) ij r =
    along N (N-(h2 ij + r)-1) f ij (fun k => N-(h2 ij+r)-k) := by
  rw [pairSum,pairSum,← sum_sub_distrib]
  symm
  refine sum_bij' (fun k _ => (k,N-(h2 ij+r)-k)) (fun a _ => a.1) ?_ ?_
    (by intros; rfl) ?_ (by intros; rfl)
  · intro k hk
    simp only [onLine,square,box,mem_filter,mem_product,mem_Icc,mem_Ioc] at *
    omega
  · rintro ⟨x,y⟩ h
    simp only [onLine,square,box,mem_filter,mem_product,mem_Icc,mem_Ioc] at *
    omega
  · rintro ⟨x,y⟩ h
    refine Prod.ext rfl ?_
    change N - (h2 ij+r) - x = y
    simp only [onLine,square,box,mem_filter,mem_product,mem_Icc] at h
    omega

set_option maxHeartbeats 700000 in
theorem pair_bound (g : DirichletGRH) {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ij : Pair, ∀ r : ℕ,
    |pairSum N f mang ij r - pairSum N f (residual N) ij r - reflectedValue N w f ij r| ≤ ε := by
  filter_upwards [along_reflected g h he] with N e
  intro ij r
  rw [on_sum]
  exact e _ (Nat.sub_le _ _) _

set_option maxHeartbeats 700000 in
def directedValue (N w : ℕ) (f : ℕ → ℝ) (ij : Pair) :=
  let a := 2^ij.1 - 2^ij.2
  predicted N w (N-a) f ij (fun b => b+a) (opposite a) (fun _ => a)

set_option maxHeartbeats 700000 in
def gapValue (N w : ℕ) (f : ℕ → ℝ) (ij : Pair) :=
  if (2:ℕ)^ij.2 ≤ 2^ij.1 then directedValue N w f ij else directedValue N w f ij.swap

set_option maxHeartbeats 700000 in
theorem on_gap (N : ℕ) (f : ℕ → ℝ) (ij : Pair) (h : (2:ℕ)^ij.2 ≤ 2^ij.1) :
    inner N f mang ij - inner N f (residual N) ij =
    along N (N-(2^ij.1-2^ij.2)) f ij (fun k => k+(2^ij.1-2^ij.2)) := by
  rw [inner,inner,← sum_sub_distrib]
  symm
  refine sum_bij' (fun k _ => (k,k+(2^ij.1-2^ij.2))) (fun a _ => a.1) ?_ ?_
    (by intros; rfl) ?_ (by intros; rfl)
  · intro k hk
    simp only [coincident,meets,square,box,mem_filter,mem_product,mem_Icc,mem_Ioc] at *
    omega
  · rintro ⟨x,y⟩ hk
    simp only [coincident,meets,square,box,mem_filter,mem_product,mem_Icc,mem_Ioc] at *
    omega
  · rintro ⟨x,y⟩ hk
    refine Prod.ext rfl ?_
    change x + (2^ij.1-2^ij.2) = y
    simp only [coincident,meets,square,box,mem_filter,mem_product,mem_Icc] at hk
    omega

set_option maxHeartbeats 700000 in
theorem swap_inner (N : ℕ) (f b : ℕ → ℝ) (ij : Pair) :
    inner N f b ij = inner N f b ij.swap := by
  have flip (u a : Pair) (ha : a ∈ coincident N u) : a.swap ∈ coincident N u.swap := by
    obtain ⟨h,e⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩,
      Eq.symm (show a.1 + 2^u.1 = a.2 + 2^u.2 from e)⟩
  refine sum_bij' (fun a _ => a.swap) (fun a _ => a.swap) (flip ij) (flip ij.swap)
    (by intros; rfl) (by intros; rfl) ?_
  intro a _
  simp only [pairWt,Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm (b _ * _)]

set_option maxHeartbeats 700000 in
theorem gap_bound (g : DirichletGRH) {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ij : Pair,
    |inner N f mang ij - inner N f (residual N) ij - gapValue N w f ij| ≤ ε := by
  filter_upwards [along_plus g h he] with N e
  intro ij
  unfold gapValue
  split
  · next p => rw [on_gap _ _ _ p]; exact e _ _
  · next p =>
      rw [swap_inner N f mang ij, swap_inner N f (residual N) ij,
        on_gap N f ij.swap (le_of_not_ge p)]
      exact e _ _

end
end R124.Paper.Center
end

-- R124Analysis.Interfaces
section
namespace R124.Paper.Arcs
open Filter Local Model
noncomputable section

def majorSmall : Prop := Upper (fun n => massOn n (majors n) (residual n)) 0

def minorSmall (r : Input) : Prop :=
  Upper (fun n => massOn n (exceptional n (r.pos/20000)) (divisorPart r n)) 0

theorem all_pos : models.all (fun r => decide (5360 ≤ r.pos)) = true := by decide +kernel

theorem small_discrepancy (ma : majorSmall)
    {r : Input} (hr : r ∈ models) (mi : minorSmall r) :
    Upper (discrepancy weight (model r) (r.pos / (20000:ℝ))) 0 := by
  have pos := of_decide_eq_true (List.all_eq_true.mp all_pos r hr)
  have p : 0.268 ≤ (r.pos:ℝ) / 20000 := by
    linarith only [show (5360:ℝ) ≤ r.pos by exact_mod_cast pos]
  have ok := List.all_eq_true.mp coefficients_ok.2 r hr
  have w (x : ℕ) : weight x ^ 2 ≤ 700^2 :=
    pow_le_pow_left₀ (by linarith [actual_bounds x]) (actual_bounds x).2 _
  have e := prime_energy (keeps r ok) w
  intro ε he
  have d : 0 < ε/11 := by positivity
  filter_upwards [ma _ d,e _ d,TypeOne.error_vanishes p _ d,mi _ d] with n a b c f
  exact (bound n r _).trans (by linarith only [a,b,c,f])

structure ArithmeticRow (r : Input) (v : Knot → ℝ) : Prop where
  minor : minorSmall r
  enclosures : Encloses r v
  diagonal : Upper (fun n => diag n (cutoff n) weight (model r n))
    ((diagCoeff:ℝ)*start v r.nodes)
  companion : Upper (fun n => major n (cutoff n) weight (model r n) (mixture r n))
    (slices r v r.nodes 0)

structure Arithmetic (select : ℕ → Bool) : Prop where
  localApprox : ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∃ _ : NeZero q, W ∣ q ∧ Accuracy q ε
  initial : Initial weight
  centered : majorSmall
  rows : ∀ r ∈ models, select r.pos = true → ∃ v, ArithmeticRow r v

theorem reduce {select : ℕ → Bool} (h : Arithmetic select) : Subtable.Inputs select := by
  refine ⟨h.localApprox,h.initial,?_⟩
  intro r hr hs
  obtain ⟨v,hv⟩ := h.rows r hr hs
  exact ⟨v,hv.enclosures,small_discrepancy h.centered hr hv.minor,
    hv.diagonal,hv.companion⟩

theorem three_powers (h : Arithmetic Subtable.small) : Existence :=
  Subtable.existence_of_47 (reduce h)

theorem three_powers_quantitative (h : Arithmetic Subtable.large)
    (hn : 0.92 ≤ normalizer) (hp : PairUpper) (hs : SideMoment) : Claim :=
  Subtable.quantitative_of_144 (reduce h) hn hp hs

end
end R124.Paper.Arcs
end

-- R124Port.Averages
section
namespace R124.Paper.Center
open Finset Filter Local
noncomputable section

theorem average_error {α : Type*} {s : Finset α} {D ε : ℝ}
    (hD : 0 < D) (hs : (s.card:ℝ) ≤ D) (he : 0 < ε)
    {X Y Z : α → ℝ} (h : ∀ i ∈ s, |X i - Y i - Z i| ≤ ε) :
    |(∑ i ∈ s, X i)/D - (∑ i ∈ s, Y i)/D - (∑ i ∈ s, Z i)/D| ≤ ε := by
  rw [← sub_div,← sub_div,← sum_sub_distrib,← sum_sub_distrib,abs_div,abs_of_pos hD,
    div_le_iff₀ hD]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum h).trans (by rw [sum_const,nsmul_eq_mul,mul_comm ε]
                                 exact mul_le_mul_of_nonneg_right hs he.le)

def main₂ (N : ℕ) :=
  (∑ ij ∈ square (cutoff N), reflectedValue N W weight ij 0) / (cutoff N:ℝ)^2

def main₃ (N : ℕ) :=
  avg3 (cutoff N) (fun t => reflectedValue N W weight (ijOf t) (2^t.2.2))

def mainOff (N : ℕ) :=
  (∑ ij ∈ off (cutoff N), gapValue N W weight ij) / (cutoff N:ℝ)^2

theorem compare (g : DirichletGRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |M₂ weight N - main₂ N| ≤ ε ∧ |M₃ weight N - main₃ N| ≤ ε ∧
      |offMain weight N - mainOff N| ≤ ε := by
  filter_upwards [pair_bound g actual he,gap_bound g actual he,
    cutoff_tendsto.eventually_gt_atTop 0] with N h d hp
  have h₂ : ((square (cutoff N)).card:ℝ) ≤ (cutoff N:ℝ)^2 := by simp
  have h₃ : ((cube (cutoff N)).card:ℝ) ≤ (cutoff N:ℝ)^3 := by simp
  have ho : ((off (cutoff N)).card:ℝ) ≤ (cutoff N:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans h₂
  unfold M₂ M₃ main₂ main₃ V₂ V₃ avg3 offMain cross mainOff
  exact ⟨average_error (by positivity) h₂ he (fun ij _ => h ij 0),
    average_error (by positivity) h₃ he (fun t _ => h (ijOf t) (2^t.2.2)),
    average_error (by positivity) ho he (fun ij _ => d ij)⟩

def FiniteLocal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∃ _ : NeZero q, W ∣ q ∧
    (∑ x, profile q x ^ 2 ≤ (1.00934+ε)*q) ∧
    ∀ᶠ N in EvenLarge, main₂ N ≤ corr (profile q) N + ε ∧
      corr3 (profile q) N (cutoff N) ≤ main₃ N + ε

theorem accuracy (g : DirichletGRH) (h : FiniteLocal) :
    ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∃ _ : NeZero q, W ∣ q ∧ Accuracy q ε := by
  intro ε he
  have e : 0 < ε/2 := by positivity
  obtain ⟨q,inst,d,m,u⟩ := h _ e
  have low : EvenLarge ≤ atTop := inf_le_left
  refine ⟨q,inst,d,m.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),?_⟩
  filter_upwards [u,(compare g e).filter_mono low] with N a b
  exact ⟨by linarith only [a.1,(abs_le.mp b.1).2],
    by linarith only [a.2,(abs_le.mp b.2.1).1]⟩

theorem off_limit (g : DirichletGRH) (h : Upper mainOff 1.00934) :
    Upper (offMain weight) 1.00934 := by
  intro ε he
  have e : 0 < ε/2 := by positivity
  have low : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [h _ e,(compare g e).filter_mono low] with N a b
  linarith only [a,(abs_le.mp b.2.2).2]

theorem off_sieve (g : DirichletGRH)
    (h : Upper (fun n => cross n (cutoff n) weight mang - 3.414 * mainOff n) 0) :
    Upper (fun n => cross n (cutoff n) weight mang - 3.414 * offMain weight n) 0 := by
  intro ε he
  have e : 0 < ε/5 := by positivity
  have low : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [h _ e,(compare g e).filter_mono low] with N a b
  linarith only [a,(abs_le.mp b.2.2).1,he]

end
end R124.Paper.Center
end

-- R124Port.Diagonal
section
namespace R124.Paper.Center
open Finset Filter Local
noncomputable section
open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 700000 in
def second (w : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∑ b ∈ range w, f (b+2^i)^2 * unitDensity w b

set_option maxHeartbeats 700000 in
theorem class_density {w b : ℕ} :
    densityFor unitDensity w (residue w b) = unitDensity w b := by
  classical
  have ex : ∃ a, residue w b a := ⟨b,Nat.ModEq.refl _⟩
  have eq : Classical.choose ex % w = b % w := Classical.choose_spec ex
  have cop : (Classical.choose ex).Coprime w ↔ b.Coprime w := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
      Nat.gcd_comm (Classical.choose ex),Nat.gcd_comm b,Nat.gcd_rec w (Classical.choose ex),Nat.gcd_rec w b,eq]
  simp only [densityFor,dite_eq_left ex,unitDensity,cop]

set_option maxHeartbeats 700000 in
theorem log_weight (g : DirichletGRH) {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ,
    (∑ k ∈ box N, f (k+2^i)^2 * mang k) ≤ (second w f i + ε) * N := by
  have wp := h.positive
  have pr : 0 < (w:ℝ) := by exact_mod_cast wp
  obtain ⟨C,hC,e⟩ := progression_error g
  have log2 := (isLittleO_log_rpow_rpow_atTop (2:ℕ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [e,eventually_ge_atTop (2*w),
    log2.eventually (ge_mem_nhds (by positivity : (0:ℝ) < ε/(490000*w*C)))] with N r n small
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  change Real.log N ^ (↑(2:ℕ):ℝ) / (N:ℝ) ^ ((1:ℝ)/2) ≤ _ at small
  rw [Real.rpow_natCast,← Real.sqrt_eq_rpow,div_le_div_iff₀ (by positivity) (by positivity)] at small
  have enough1 : (w:ℝ) * (490000 * (C*Real.sqrt N*Real.log N^2)) ≤ ε*N := by
    have a := mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg (N:ℝ))
    rw [mul_assoc ε,← sq,Real.sq_sqrt pn.le] at a
    linarith only [a]
  have wn : 2*w ≤ N^2 := n.trans (by nlinarith)
  intro i
  have p (k : ℕ) (_ : k ∈ box N) : k % w ∈ range w := mem_range.mpr (Nat.mod_lt k wp)
  rw [← sum_fiberwise_of_maps_to p,add_mul,second,sum_mul,← sub_le_iff_le_add',
    ← sum_sub_distrib]
  refine le_trans (b:=(∑ _b ∈ range w, 490000 * (C * Real.sqrt N * Real.log N^2))) ?_
    (by simpa only [sum_const,card_range,nsmul_eq_mul] using enough1)
  refine sum_le_sum ?_
  intro b hb
  have m := r w 0 N (residue w b) wp wn (Nat.zero_le _) le_rfl (single_res w b)
  rw [class_density,Nat.cast_zero,sub_zero] at m
  have fsum : (∑ k ∈ box N with k % w = b, f (k+2^i)^2 * mang k) =
      f (b+2^i)^2 * sumOn 0 N (residue w b) mang := by
    classical
    unfold sumOn
    have eq : (box N).filter (fun k => k % w = b) = (Ioc 0 N).filter (residue w b) := by
      ext k
      simp only [box,mem_filter,mem_Icc,mem_Ioc,residue,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hb)]
      omega
    rw [mul_sum]
    refine sum_congr eq ?_
    intro k hk
    have v : k ≡ b [MOD w] := (mem_filter.mp hk).2
    rw [h.periodic (v.add_right _)]
  have sq : f (b+2^i)^2 ≤ 490000 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (h.bounded (b+2^i)) 2
    rw [sq_abs] at h1
    exact h1.trans (by norm_num)
  rw [fsum,mul_assoc,mul_comm (unitDensity _ _),← mul_sub]
  exact (mul_le_mul_of_nonneg_left (abs_le.mp m).2 (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right sq (by positivity))

set_option maxHeartbeats 700000 in
theorem prime_diag (g : DirichletGRH) {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ,
    inner N f mang (i,i) ≤ Real.log N / 2 * (second w f i + ε) := by
  filter_upwards [log_weight g h he,eventually_ge_atTop 1] with N e hn
  have nn : 0 < (N:ℝ) := by exact_mod_cast hn
  have log := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (N:ℝ))
  intro i
  rw [inner_diag,← sum_div,div_le_iff₀ (by positivity)]
  have comp (x : ℕ) (hx : x ∈ box N) :
      f (x+2^i)^2 * mang x ^ 2 ≤ Real.log N * (f (x+2^i)^2 * mang x) := by
    have lo : (0:ℝ) < x := by exact_mod_cast (mem_Icc.mp hx).1
    have up : (x:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hx).2
    have bd : mang x ≤ Real.log N := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log lo up)
    have pm : 0 ≤ mang x := ArithmeticFunction.vonMangoldt_nonneg
    rw [sq (mang x),← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left bd (mul_nonneg (sq_nonneg (f (x+2^i))) pm)]
  apply (sum_le_sum comp).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (e i) log).trans_eq (by ring)

set_option maxHeartbeats 700000 in
def mainDiag (N : ℕ) :=
  (∑ i ∈ box (cutoff N), (Real.log N/2 * second W weight i -
    gapValue N W weight (i,i))) / (cutoff N:ℝ)^2

set_option maxHeartbeats 700000 in
theorem diag_envelope (g : DirichletGRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, diag N (cutoff N) weight (residual N) ≤ mainDiag N + ε := by
  have pos : 0 < ε/2 := by positivity
  filter_upwards [prime_diag g actual pos,gap_bound g actual pos,Arcs.sharp_cutoff,
    cutoff_tendsto.eventually_ge_atTop 1] with N e d hl hL
  have lp : 1 ≤ (cutoff N:ℝ) := by exact_mod_cast hL
  have l : 0 < (cutoff N:ℝ) := lt_of_lt_of_le zero_lt_one lp
  have part (i : ℕ) (_ : i ∈ box (cutoff N)) :
      (∑ x ∈ box N, weight (x + 2^i)^2 * residual N x ^ 2 / (2*N)) -
        (Real.log N/2 * second W weight i - gapValue N W weight (i,i)) ≤
        ε * cutoff N := by
    rw [← inner_diag]
    linarith only [e i, (abs_le.mp (d (i,i))).1, mul_le_mul_of_nonneg_left hl he.le,
      mul_le_mul_of_nonneg_left lp he.le, he]
  rw [diag,mainDiag,← sub_le_iff_le_add',← sub_div,← sum_sub_distrib,div_le_iff₀ (by positivity)]
  exact (sum_le_sum part).trans_eq (by rw [sum_const,card_box,nsmul_eq_mul]; ring)

set_option maxHeartbeats 700000 in
theorem diag_limit (g : DirichletGRH) {A : ℝ} (ha : Upper mainDiag A) :
    Upper (fun n => diag n (cutoff n) weight (residual n)) A := by
  intro ε he
  have e : 0 < ε/2 := by positivity
  have low : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [ha _ e,(diag_envelope g e).filter_mono low] with N h k
  exact k.trans (by linarith only [h])

end
end R124.Paper.Center
end

-- R124Port.Zero
section
namespace R124.Paper.Center
open Finset
noncomputable section

def zeroStep (_ : ℕ) := 0

theorem zero_class (w b u : ℕ) :
    densityFor unitDensity (w.lcm u) (fun k => residue w b k ∧ residue u 0 k) =
      if u = 1 then unitDensity w b else 0 := by
  classical
  by_cases hu : u = 1
  · subst u
    have e : (fun k => residue w b k ∧ residue 1 0 k) = residue w b := by
      funext k
      simp [residue,Nat.ModEq,Nat.mod_one]
    rw [Nat.lcm_one_right,e,class_density,ite_eq_left rfl]
  · rw [ite_eq_right hu,densityFor]
    split
    · next h =>
      have d := (Classical.choose_spec h).2
      have notcop : ¬(Classical.choose h).Coprime (w.lcm u) :=
        fun c => hu (Nat.eq_one_of_dvd_coprimes c (Nat.modEq_zero_iff_dvd.mp d)
          (Nat.dvd_lcm_right _ _))
      exact ite_eq_right notcop
    · rfl

theorem rad_pos {N : ℕ} (hn : 0 < N) : 1 ≤ radius N := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem mixed_zero {N : ℕ} (hn : 0 < N) (w b : ℕ) :
    mixedMain N w b zeroStep = gain N 1 * unitDensity w b := by
  unfold mixedMain blend zeroStep box
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,rad_pos hn⟩)]
  · simp only [zero_class,ite_true]
  · intro u _ ne
    simp [zero_class,ne]

theorem opposite_zero (u : ℕ) : opposite 0 u = u := by simp [opposite]

theorem mixed_opposite (N w b : ℕ) :
    mixedMain N w b (opposite 0) = mixedMain N w b zeroStep := by
  have eq (u : ℕ) : residue u (opposite 0 u) = residue u (zeroStep u) := by
    funext k
    simp [residue,opposite_zero,Nat.ModEq,zeroStep]
  simp only [mixedMain,eq]

theorem double_opposite (N w b : ℕ) :
    doubleMain N w b (opposite 0) = doubleMain N w b zeroStep := by
  have eq (u : ℕ) : residue u (opposite 0 u) = residue u (zeroStep u) := by
    funext k
    simp [residue,opposite_zero,Nat.ModEq,zeroStep]
  simp only [doubleMain,eq]

theorem diagonal_value {N : ℕ} (hn : 0 < N) (w b : ℕ) :
    finiteMain N w b b (opposite 0) zeroStep =
    2 * gain N 1 * unitDensity w b - doubleMain N w b zeroStep := by
  rw [finiteMain,mixed_opposite,double_opposite,mixed_zero hn]
  ring

def gram (N w : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∑ b ∈ range w, f (b+2^i)^2 * doubleMain N w b zeroStep

theorem gap_zero {N : ℕ} (hn : 0 < N) (w : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    gapValue N w f (i,i) = gain N 1 * second w f i - gram N w f i / 2 := by
  have p : (N:ℝ) ≠ 0 := by positivity
  simp only [gapValue,le_refl,ite_true,directedValue,Nat.sub_self,Nat.sub_zero,Nat.add_zero,
    predicted,second,gram]
  rw [sum_div,mul_sum,sum_div,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro b _
  change (f (b+2^i)*f (b+2^i)) * (N * finiteMain N w b b (opposite 0) zeroStep) / _ = _
  have d := diagonal_value hn w b
  rw [d]
  field_simp

end
end R124.Paper.Center
end

-- R124Port.Inversion
section
namespace R124.Paper.Center
open Finset ArithmeticFunction TypeOne
noncomputable section

def mu (d : ℕ) : ℝ := ((moebius d:ℤ):ℝ)
def ramCoeff (d : ℕ) := mu d / (d.totient:ℝ)
def gTerm (d : ℕ) := mu d ^ 2 / (d.totient:ℝ)

theorem mob_total (n : ℕ) : ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  unfold mu
  rw [← Int.cast_sum,← coe_zeta_mul_apply,coe_zeta_mul_moebius,ArithmeticFunction.one_apply]
  split <;> simp_all

theorem mob_interval {e : ℕ} (he : 0 < e) (d : ℕ) :
    (∑ u ∈ e.divisors with d ∣ u, mu (e/u)) = if e = d then 1 else 0 := by
  by_cases hd : d ∣ e
  · have s : (∑ u ∈ e.divisors with d ∣ u, mu (e/u)) =
        ∑ v ∈ (e/d).divisors, mu v := by
      rw [sum_filter,← Nat.sum_div_divisors e (fun u => if d ∣ u then mu (e/u) else 0),
        ← Nat.divisors_filter_dvd_of_dvd he.ne' (Nat.div_dvd_of_dvd hd),sum_filter]
      refine sum_congr rfl fun v hv => ?_
      have vd := (Nat.mem_divisors.mp hv).1
      have eq : d ∣ e/v ↔ v ∣ e/d := by
        rw [Nat.dvd_div_iff_mul_dvd vd,Nat.dvd_div_iff_mul_dvd hd,mul_comm v d]
      simp only [Nat.div_div_self vd he.ne',eq]
    have pn := Nat.pos_of_dvd_of_pos hd he
    simp only [s,mob_total,Nat.div_eq_iff_eq_mul_left pn hd,one_mul]
  · have ne : e ≠ d := by rintro rfl; exact hd dvd_rfl
    rw [ite_eq_right ne]
    apply sum_eq_zero
    intro u hu
    exact (hd ((mem_filter.mp hu).2.trans (Nat.mem_divisors.mp (mem_filter.mp hu).1).1)).elim

theorem coef_cancel {R e : ℕ} (he : e ∈ box R) (d : ℕ) :
    (∑ u ∈ box R with d ∣ u, if u ∣ e then coeff e u / u else 0) =
      if e = d then ramCoeff e else 0 := by
  have p : 0 < e := (mem_Icc.mp he).1
  rw [← sum_filter,filter_comm,← divisors_box he]
  calc
    _ = ∑ u ∈ e.divisors with d ∣ u, ramCoeff e * mu (e/u) := by
      refine sum_congr rfl ?_
      intro u hu
      have up := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hu).1).1 p
      change ramCoeff e * ((u:ℝ) * mu (e/u)) / u = _
      field_simp
    _ = _ := by rw [← mul_sum,mob_interval p]; split <;> simp

def dual (R : ℕ) (c : ℕ → ℝ) (d : ℕ) := ∑ u ∈ box R with d ∣ u, c u / u

def cut (R u : ℕ) : ℝ := ∑ d ∈ box R with u ∣ d, coeff d u

theorem dual_cut {R d : ℕ} (hd : d ∈ box R) :
    dual R (cut R) d = ramCoeff d := by
  unfold dual cut
  simp_rw [sum_div,sum_filter (fun e => _ ∣ e)]
  rw [← sum_filter (fun a => d ∣ a),sum_comm]
  have e (x) (hx : x ∈ box R) := coef_cancel hx d
  rw [sum_congr rfl e,sum_ite_eq',ite_eq_left hd]

theorem cut_one (R : ℕ) : cut R 1 = ∑ d ∈ box R, gTerm d := by
  rw [cut,filter_true_of_mem (fun d _ => one_dvd d)]
  apply sum_congr rfl
  intro d _
  simp only [coeff,Nat.div_one,Nat.cast_one,one_mul,gTerm,mu]
  ring

theorem dual_gain {N d : ℕ} (hd : d ∈ box (radius N)) :
    dual (radius N) (gain N) d = ramCoeff d := dual_cut hd

theorem gain_one (N : ℕ) : gain N 1 = ∑ d ∈ box (radius N), gTerm d :=
  cut_one (radius N)

end
end R124.Paper.Center
end

-- R124Port.Gram
section
namespace R124.Paper.Center
open Finset
noncomputable section

set_option maxHeartbeats 600000 in
def form (R : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ u ∈ box R, ∑ v ∈ box R, c u * c v / (u.lcm v:ℝ)

set_option maxHeartbeats 600000 in
theorem form_expand {R u v : ℕ} (hu : u ∈ box R) (hv : v ∈ box R) (c : ℕ → ℝ) :
    c u * c v / (u.lcm v:ℝ) =
      ∑ d ∈ box R, (d.totient:ℝ) * ((if d ∣ u then c u / u else 0) *
        (if d ∣ v then c v / v else 0)) := by
  have up : 0 < u := (mem_Icc.mp hu).1
  have vp : 0 < v := (mem_Icc.mp hv).1
  have p := Nat.lcm_pos up vp
  have gp := Nat.gcd_pos_of_pos_left v up
  have g : u.gcd v ∈ box R := mem_Icc.mpr ⟨gp,(Nat.gcd_le_left _ up).trans (mem_Icc.mp hu).2⟩
  have a : ((u.gcd v:ℕ):ℝ) * (u.lcm v:ℝ) = (u:ℝ)*v := by exact_mod_cast Nat.gcd_mul_lcm u v
  calc
    _ = (u.gcd v:ℝ) * (c u / u * (c v / v)) := by
      field_simp
      linear_combination (c u*c v) * -a
    _ = (∑ d ∈ (u.gcd v).divisors, (d.totient:ℝ)) * (c u / u * (c v / v)) := by
      rw [← Nat.cast_sum,Nat.sum_totient]
    _ = _ := by
      rw [sum_mul,TypeOne.divisors_box g,sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases du : d ∣ u <;> by_cases dv : d ∣ v <;> simp [Nat.dvd_gcd_iff,du,dv]

set_option maxHeartbeats 600000 in
theorem form_dual (R : ℕ) (c : ℕ → ℝ) :
    form R c = ∑ d ∈ box R, d.totient * dual R c d ^ 2 := by
  have e := sum_congr (s₁:=box R) rfl (fun u hu =>
    sum_congr (s₁:=box R) rfl (fun v hv => form_expand hu hv c))
  rw [form,e]
  calc
    _ = ∑ u ∈ box R, ∑ d ∈ box R, ∑ v ∈ box R, (d.totient:ℝ) *
        ((if d ∣ u then c u / u else 0) * (if d ∣ v then c v / v else 0)) :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      simp only [dual,sum_filter,sq,sum_mul,mul_sum]
      exact sum_comm

set_option maxHeartbeats 600000 in
theorem form_nonneg (R : ℕ) (c : ℕ → ℝ) : 0 ≤ form R c := by
  rw [form_dual]
  exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

set_option maxHeartbeats 600000 in
theorem form_cut (R : ℕ) : form R (cut R) = cut R 1 := by
  rw [form_dual,cut_one]
  refine sum_congr rfl fun d hd => ?_
  have p := Nat.totient_pos.mpr (show 0 < d from (mem_Icc.mp hd).1)
  rw [dual_cut hd,ramCoeff,gTerm]
  field_simp

set_option maxHeartbeats 600000 in
theorem form_gain (N : ℕ) : form (radius N) (gain N) = gain N 1 :=
  form_cut (radius N)

end
end R124.Paper.Center
end

-- R124Port.Reproduce
section
namespace R124.Paper.Center
open Finset
noncomputable section

set_option maxHeartbeats 660000 in
theorem mixed_entry {R u v : ℕ} (hu : u ∈ box R) (hv : v ∈ box R) (x : ℝ) :
    x / (u.lcm v:ℝ) =
      ∑ d ∈ box R, if d ∣ v then d.totient * (if d ∣ u then x/u else 0) / v else 0 := by
  have t := congrArg (fun z : ℝ => x*z) (form_expand hu hv (fun _ => 1))
  simp only [one_mul,mul_one_div,mul_sum] at t
  refine t.trans (sum_congr rfl fun d _ => ?_)
  by_cases dv : d ∣ v <;> by_cases du : d ∣ u <;> simp [dv,du]; ring

set_option maxHeartbeats 660000 in
theorem reproduce {R v : ℕ} (hv : v ∈ box R) :
    (∑ u ∈ box R, cut R u / (u.lcm v:ℝ)) = if v = 1 then 1 else 0 := by
  have e (u) (hu : u ∈ box R) := mixed_entry hu hv (cut R u)
  rw [sum_congr rfl e,sum_comm]
  calc
    _ = ∑ d ∈ box R, if d ∣ v then mu d / v else 0 := by
      refine sum_congr rfl fun d hd => ?_
      by_cases hdv : d ∣ v
      · have p := Nat.totient_pos.mpr (show 0 < d from (mem_Icc.mp hd).1)
        simp only [ite_eq_left hdv,← sum_div,← mul_sum,← sum_filter]
        change d.totient * dual R (cut R) d / v = _
        rw [dual_cut hd,ramCoeff,mul_div_cancel₀ _ (by positivity)]
      · simp [hdv]
    _ = _ := by
      rw [← sum_filter,← TypeOne.divisors_box hv,← sum_div,mob_total]
      by_cases h : v = 1 <;> simp [h]

set_option maxHeartbeats 660000 in
theorem period_count {q M : ℕ} (hq : 0 < q) (hm : q ∣ M) (a : ℕ) :
    (#{k ∈ Ioc 0 M | k ≡ a [MOD q]}:ℝ) = M / (q:ℝ) := by
  obtain ⟨m,rfl⟩ := hm
  have e := Nat.Ioc_filter_modEq_card 0 (q*m) hq a
  have h : (((q*m:ℕ):ℚ)-a)/q = (m:ℚ) + (((0:ℕ):ℚ)-a)/q := by
    push_cast
    field_simp
    ring
  rw [h,Int.floor_natCast_add,add_sub_cancel_right,max_eq_left (by positivity)] at e
  have c : #{k ∈ Ioc 0 (q*m) | k ≡ a [MOD q]} = m := by exact_mod_cast e
  rw [c,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]

set_option maxHeartbeats 660000 in
theorem period_single {q M : ℕ} {P : ℕ → Prop} (hq : 0 < q) (hm : q ∣ M) (hp : Single P q) :
    sumOn 0 M P (fun _ => 1) = M * densityFor flat q P := by
  classical
  by_cases h : ∃ a, P a
  · rw [densityFor,dite_eq_left h,sum_of_single _ hp (Classical.choose_spec h),
      sum_const,nsmul_eq_mul,mul_one,period_count hq hm,flat,mul_one_div]
  · simp [densityFor,h,no_class _ h]

set_option maxHeartbeats 660000 in
def poly (R k : ℕ) := ∑ u ∈ box R, if u ∣ k then cut R u else 0

set_option maxHeartbeats 660000 in
theorem poly_is_truncation (N k : ℕ) : poly (radius N) k = truncation N k :=
  (div_expansion N k).symm

set_option maxHeartbeats 660000 in
def Covers (R M : ℕ) := ∀ d ∈ box R, d ∣ M

set_option maxHeartbeats 660000 in
theorem poly_mask {R M : ℕ} (cov : Covers R M) {v : ℕ} (hv : v ∈ box R) :
    (∑ k ∈ Ioc 0 M with v ∣ k, poly R k) = if v = 1 then (M:ℝ) else 0 := by
  unfold poly
  rw [sum_comm]
  have e (u) (hu : u ∈ box R) :
      (∑ k ∈ Ioc 0 M with v ∣ k, if u ∣ k then cut R u else 0) =
      M * (cut R u / (u.lcm v:ℝ)) := by
    have pos := Nat.lcm_pos (show 0 < u from (mem_Icc.mp hu).1) (show 0 < v from (mem_Icc.mp hv).1)
    have h : ((Ioc 0 M).filter (fun k => v ∣ k)).filter (fun k => u ∣ k) =
        (Ioc 0 M).filter (fun k => k ≡ 0 [MOD u.lcm v]) := by
      ext k
      simp only [mem_filter,Nat.modEq_zero_iff_dvd,Nat.lcm_dvd_iff]
      tauto
    rw [← sum_filter,h,sum_const,nsmul_eq_mul,period_count pos (Nat.lcm_dvd (cov _ hu) (cov _ hv))]
    ring
  rw [sum_congr rfl e,← mul_sum,reproduce hv]
  split <;> simp

end
end R124.Paper.Center
end

-- R124Port.Project
section
namespace R124.Paper.Center
open Finset
noncomputable section

set_option maxHeartbeats 660000 in
theorem poly_cross {R S M : ℕ} (cov : Covers R M) (sl : 1 ≤ S) (sr : S ≤ R) :
    (∑ k ∈ Ioc 0 M, poly R k * poly S k) = M * cut S 1 := by
  have e (v) (hv : v ∈ box S) :
      (∑ k ∈ Ioc 0 M, poly R k * (if v ∣ k then cut S v else 0)) =
        if v = 1 then M * cut S v else 0 := by
    have m : v ∈ box R := mem_Icc.mpr ⟨(mem_Icc.mp hv).1,(mem_Icc.mp hv).2.trans sr⟩
    simp only [mul_ite,mul_zero,← sum_filter,← sum_mul,poly_mask cov m]
    split <;> simp
  conv_lhs =>
    arg 2
    ext k
    rhs
    unfold poly
  simp_rw [mul_sum]
  rw [sum_comm,sum_congr rfl e,sum_ite_eq',ite_eq_left (show 1 ∈ box S from mem_Icc.mpr ⟨le_rfl,sl⟩)]

set_option maxHeartbeats 660000 in
theorem poly_square {R M : ℕ} (cov : Covers R M) (p : 1 ≤ R) :
    (∑ k ∈ Ioc 0 M, poly R k ^ 2) = M * cut R 1 := by
  simp only [sq]
  exact poly_cross cov p le_rfl

set_option maxHeartbeats 660000 in
theorem unit_test (w k : ℕ) (hw : w ≠ 0) :
    (if k.Coprime w then (1:ℝ) else 0) =
      ∑ d ∈ w.divisors, if d ∣ k then mu d else 0 := by
  have a : (w.gcd k).divisors = w.divisors.filter (fun d => d ∣ k) := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hw,(Nat.gcd_pos_of_pos_left k
      (Nat.pos_of_ne_zero hw)).ne']
  rw [← sum_filter,← a,mob_total]
  simp only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm k w]

set_option maxHeartbeats 660000 in
theorem unit_mask {R M w v : ℕ} (cov : Covers R M) (hw : 0 < w)
    (vp : 0 < v) (vr : w*v ≤ R) :
    (∑ k ∈ Ioc 0 M with k.Coprime w, if v ∣ k then poly R k else 0) =
    if v = 1 then (M:ℝ) else 0 := by
  have e (d) (hd : d ∈ w.divisors) :
      (∑ k ∈ Ioc 0 M, (if d ∣ k then mu d else 0) * (if v ∣ k then poly R k else 0)) =
      if d = 1 then (if v = 1 then (M:ℝ) else 0) else 0 := by
    have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hw
    have l : d.lcm v ∈ box R := mem_Icc.mpr ⟨Nat.lcm_pos dp vp,
      (Nat.lcm_le_mul dp vp).trans ((Nat.mul_le_mul_right _ (Nat.le_of_dvd hw
        (Nat.mem_divisors.mp hd).1)).trans vr)⟩
    have x (k : ℕ) : (if d ∣ k then mu d else 0) * (if v ∣ k then poly R k else 0) =
        mu d * (if d.lcm v ∣ k then poly R k else 0) := by
      by_cases a : d ∣ k <;> by_cases b : v ∣ k <;> simp [Nat.lcm_dvd_iff,a,b]
    simp only [x,← mul_sum,← sum_filter,poly_mask cov l]
    by_cases o : d = 1
    · simp [o,mu]
    · have z : d.lcm v ≠ 1 := by
        intro a
        exact o (Nat.dvd_one.mp (a ▸ Nat.dvd_lcm_left d v))
      simp [z,o]
  have b (k : ℕ) : (if k.Coprime w then (if v ∣ k then poly R k else 0) else 0) =
      (∑ d ∈ w.divisors, if d ∣ k then mu d else 0) * (if v ∣ k then poly R k else 0) := by
    rw [← unit_test w k hw.ne']
    split <;> simp only [one_mul,zero_mul]
  rw [sum_filter]
  simp_rw [b,sum_mul]
  rw [sum_comm,sum_congr rfl e,sum_ite_eq',ite_eq_left (Nat.mem_divisors.mpr ⟨one_dvd _,hw.ne'⟩)]

set_option maxHeartbeats 660000 in
theorem unit_cross {R S M w : ℕ} (cov : Covers R M) (hw : 0 < w)
    (sp : 1 ≤ S) (sr : w*S ≤ R) :
    (∑ k ∈ Ioc 0 M with k.Coprime w, poly R k * poly S k) = M * cut S 1 := by
  have e (v) (hv : v ∈ box S) :
      (∑ k ∈ Ioc 0 M with k.Coprime w, poly R k * (if v ∣ k then cut S v else 0)) =
        if v = 1 then M * cut S v else 0 := by
    have m := unit_mask cov hw (show 0 < v from (mem_Icc.mp hv).1)
      ((Nat.mul_le_mul_left _ (mem_Icc.mp hv).2).trans sr)
    simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
    rw [← sum_filter] at m
    rw [m]
    split <;> simp
  conv_lhs =>
    arg 2
    ext k
    rhs
    unfold poly
  simp_rw [mul_sum]
  rw [sum_comm,sum_congr rfl e,sum_ite_eq',ite_eq_left (show 1 ∈ box S from mem_Icc.mpr ⟨le_rfl,sp⟩)]

set_option maxHeartbeats 660000 in
theorem unit_energy {R S M w : ℕ} (cov : Covers R M) (hw : 0 < w)
    (sp : 1 ≤ S) (sr : w*S ≤ R) :
    M * cut S 1 ≤ ∑ k ∈ Ioc 0 M with k.Coprime w, poly R k ^ 2 := by
  have s : S ≤ R := (Nat.le_mul_of_pos_left S hw).trans sr
  have cs : Covers S M := fun d hd =>
    cov d (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans s⟩)
  have lo := sum_le_sum (s:=(Ioc 0 M).filter (fun k => k.Coprime w)) (fun k _ =>
    show 2 * (poly R k * poly S k) ≤ poly R k ^ 2 + poly S k ^ 2 from by
      linarith only [sq_nonneg (poly R k - poly S k)])
  rw [← mul_sum,unit_cross cov hw sp sr,sum_add_distrib] at lo
  have hi := sum_le_sum_of_subset_of_nonneg (filter_subset (fun k => k.Coprime w) (Ioc 0 M))
    (fun k _ _ => sq_nonneg (poly S k))
  rw [poly_square cs sp] at hi
  linarith only [lo,hi]

end
end R124.Paper.Center
end

-- R124Port.Distribution
section
namespace R124.Paper.Center
open Finset
noncomputable section

set_option maxHeartbeats 620000 in
def classMass (N w b : ℕ) := doubleMain N w b zeroStep

set_option maxHeartbeats 620000 in
theorem class_period {N w M : ℕ} (hw : 0 < w) (wm : w ∣ M)
    (cov : Covers (radius N) M) (b : ℕ) :
    sumOn 0 M (residue w b) (fun k => poly (radius N) k ^ 2) =
      M * classMass N w b := by
  have h : Tracks 0 M (fun k => k) zeroStep := tracks_self _ _
  simp only [poly_is_truncation,sq]
  rw [weighted h N _ (truncation N),classMass,doubleMain]
  unfold blend
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_left_comm]
  congr 1
  have e := weighted h N (fun k => residue w b k ∧ residue u (zeroStep u) k) (fun _ => 1)
  simp only [one_mul] at e
  dsimp only
  rw [e,blend,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_left_comm (M:ℝ)]
  have p := Nat.lcm_pos (Nat.lcm_pos hw (mem_Icc.mp hu).1) (mem_Icc.mp hv).1
  have div := Nat.lcm_dvd (Nat.lcm_dvd wm (cov u hu)) (cov v hv)
  rw [period_single p div (((single_res w b).inter (single_res u (zeroStep u))).inter
    (single_res v (zeroStep v)))]
  rfl

set_option maxHeartbeats 620000 in
theorem crt_unit {w b : ℕ} (hb : b.Coprime w) (u v : ℕ) :
    densityFor flat ((w.lcm u).lcm v)
      (fun k => (residue w b k ∧ residue u 0 k) ∧ residue v 0 k) =
      if w.Coprime (u.lcm v) then 1 / ((w.lcm u).lcm v:ℝ) else 0 := by
  classical
  have e : (∃ k, (residue w b k ∧ residue u 0 k) ∧ residue v 0 k) ↔ w.Coprime (u.lcm v) := by
    constructor
    · rintro ⟨k,⟨hw,hu⟩,hv⟩
      have dk := Nat.lcm_dvd (Nat.modEq_zero_iff_dvd.mp hu) (Nat.modEq_zero_iff_dvd.mp hv)
      have ck : k.Coprime w := by
        rw [Nat.coprime_iff_gcd_eq_one,(show k ≡ b [MOD w] from hw).gcd_eq]
        exact hb
      exact (Nat.Coprime.coprime_dvd_left dk ck).symm
    · intro h
      obtain ⟨k,p,q⟩ := Nat.chineseRemainder h b 0
      exact ⟨k,⟨p,q.of_dvd (Nat.dvd_lcm_left _ _)⟩,q.of_dvd (Nat.dvd_lcm_right _ _)⟩
  rw [densityFor]
  split
  · next h => rw [ite_eq_left (e.mp h)]; rfl
  · next h => rw [ite_eq_right (e.not.mp h)]

set_option maxHeartbeats 620000 in
theorem unit_mass {w b : ℕ} (hb : b.Coprime w) (N : ℕ) :
    classMass N w b = classMass N w 1 := by
  simp only [classMass,doubleMain,zeroStep,crt_unit hb,crt_unit (Nat.coprime_one_left w)]

set_option maxHeartbeats 620000 in
theorem get_period (R : ℕ) {w : ℕ} (hw : 0 < w) :
    ∃ M : ℕ, 0 < M ∧ w ∣ M ∧ Covers R M := by
  refine ⟨w * R.factorial,Nat.mul_pos hw (Nat.factorial_pos _),dvd_mul_right _ _,?_⟩
  intro d hd
  exact (Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2).trans (dvd_mul_left _ _)

set_option maxHeartbeats 620000 in
theorem class_nonneg (N b : ℕ) {w : ℕ} (hw : 0 < w) :
    0 ≤ classMass N w b := by
  obtain ⟨M,pos,m,c⟩ := get_period (radius N) hw
  have p : 0 < (M:ℝ) := by exact_mod_cast pos
  apply nonneg_of_mul_nonneg_right _ p
  rw [← class_period hw m c b]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

set_option maxHeartbeats 620000 in
theorem decompose {N w M : ℕ} (hw : 0 < w) (wm : w ∣ M)
    (cov : Covers (radius N) M) (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ k b, k ≡ b [MOD w] → (P k ↔ P b)) :
    (∑ k ∈ Ioc 0 M with P k, poly (radius N) k ^ 2) =
      M * ∑ b ∈ range w with P b, classMass N w b := by
  classical
  have p (k) (hk : k ∈ (Ioc 0 M).filter P) : k % w ∈ (range w).filter P :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw),
      (hp k (k % w) (by simp [Nat.ModEq])).mp (mem_filter.mp hk).2⟩
  rw [← sum_fiberwise_of_maps_to p,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨bb,pb⟩ := mem_filter.mp hb
  rw [← class_period hw wm cov b,sumOn]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext k
  have eq : k % w = b ↔ residue w b k := by
    unfold residue Nat.ModEq
    rw [Nat.mod_eq_of_lt (mem_range.mp bb)]
  simp only [mem_filter,eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(hp k b h.2).mpr pb⟩,h.2⟩⟩

set_option maxHeartbeats 620000 in
theorem mass_total {N w : ℕ} (hn : 0 < N) (hw : 0 < w) :
    ∑ b ∈ range w, classMass N w b = gain N 1 := by
  obtain ⟨M,pos,m,c⟩ := get_period (radius N) hw
  have p : 0 < (M:ℝ) := by exact_mod_cast pos
  have e := decompose hw m c (fun _ => True) (fun _ _ _ => Iff.rfl)
  simp only [filter_true,poly_square c (rad_pos hn)] at e
  exact mul_left_cancel₀ p.ne' e.symm

set_option maxHeartbeats 620000 in
def unitTotal (N w : ℕ) : ℝ := ∑ b ∈ range w with b.Coprime w, classMass N w b

set_option maxHeartbeats 620000 in
theorem units_lower {N w S : ℕ} (hw : 0 < w) (sp : 1 ≤ S) (sr : w*S ≤ radius N) :
    cut S 1 ≤ unitTotal N w := by
  obtain ⟨M,pos,m,c⟩ := get_period (radius N) hw
  have p : 0 < (M:ℝ) := by exact_mod_cast pos
  have e := unit_energy c hw sp sr
  rw [decompose hw m c _ (fun k b h => by
    simp only [Nat.coprime_iff_gcd_eq_one,h.gcd_eq])] at e
  exact le_of_mul_le_mul_left e p

end
end R124.Paper.Center
end

-- R124Port.WeightedGram
section
namespace R124.Paper.Center
open Finset
noncomputable section

set_option maxHeartbeats 650000 in
theorem mass_identity {N w : ℕ} (hn : 0 < N) (hw : 0 < w) :
    unitTotal N w + (∑ b ∈ range w with ¬ b.Coprime w, classMass N w b) = gain N 1 :=
  (sum_filter_add_sum_filter_not _ (fun b : ℕ => b.Coprime w) _).trans (mass_total hn hw)

set_option maxHeartbeats 650000 in
theorem units_upper {N w : ℕ} (hn : 0 < N) (hw : 0 < w) : unitTotal N w ≤ gain N 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun b _ _ => class_nonneg _ b hw)).trans_eq
    (mass_total hn hw)

set_option maxHeartbeats 650000 in
theorem total_formula (N w : ℕ) : unitTotal N w = w.totient * classMass N w 1 := by
  have c : #{b ∈ range w | b.Coprime w} = w.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact filter_congr (fun _ _ => Nat.coprime_comm)
  unfold unitTotal
  rw [sum_congr rfl (fun b hb => unit_mass (mem_filter.mp hb).2 N),sum_const,nsmul_eq_mul,c]

set_option maxHeartbeats 650000 in
theorem second_formula (w : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    second w f i = (∑ b ∈ range w with b.Coprime w, f (b+2^i)^2) / w.totient := by
  rw [second,sum_div,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  unfold unitDensity; split <;> simp [div_eq_mul_inv]

set_option maxHeartbeats 650000 in
theorem second_nonneg (w : ℕ) (f : ℕ → ℝ) (i : ℕ) : 0 ≤ second w f i := by
  rw [second_formula]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

set_option maxHeartbeats 650000 in
theorem units_weight {w : ℕ} (hw : 0 < w) (N : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    (∑ b ∈ range w with b.Coprime w, f (b+2^i)^2 * classMass N w b) =
      second w f i * unitTotal N w := by
  have p := Nat.totient_pos.mpr hw
  have e (b) (hb : b ∈ (range w).filter (fun k => k.Coprime w)) :
      f (b+2^i)^2 * classMass N w b = f (b+2^i)^2 * classMass N w 1 := by
    rw [unit_mass (mem_filter.mp hb).2]
  rw [sum_congr rfl e,← sum_mul,second_formula,total_formula,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

set_option maxHeartbeats 650000 in
theorem nonunit_tail {N w S : ℕ} (hn : 0 < N) (hw : 0 < w) (sp : 1 ≤ S)
    (sr : w*S ≤ radius N) :
    (∑ b ∈ range w with ¬ b.Coprime w, classMass N w b) ≤ gain N 1 - cut S 1 := by
  linarith only [mass_identity hn hw, units_lower hw sp sr]

set_option maxHeartbeats 650000 in
theorem gram_upper {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    {N S : ℕ} (hn : 0 < N) (sp : 1 ≤ S) (sr : w*S ≤ radius N) (i : ℕ) :
    gram N w f i ≤ second w f i * gain N 1 + 490000 * (gain N 1 - cut S 1) := by
  have hw := h.positive
  change (∑ b ∈ range w, f (b+2^i)^2 * classMass N w b) ≤ _
  rw [← sum_filter_add_sum_filter_not _ (fun b => b.Coprime w),units_weight hw]
  apply add_le_add (mul_le_mul_of_nonneg_left (units_upper hn hw) (second_nonneg _ _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (nonunit_tail hn hw sp sr) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  have v := pow_le_pow_left₀ (abs_nonneg _) (h.bounded (b+2^i)) 2
  rw [sq_abs] at v
  exact mul_le_mul_of_nonneg_right (v.trans (by norm_num)) (class_nonneg _ _ hw)

set_option maxHeartbeats 650000 in
theorem diagonal_bound {w : ℕ} {f : ℕ → ℝ} (h : Period w f)
    {N S : ℕ} (hn : 0 < N) (sp : 1 ≤ S) (sr : w*S ≤ radius N) (i : ℕ) :
    Real.log N/2 * second w f i - gapValue N w f (i,i) ≤
      (Real.log N - gain N 1)/2 * second w f i + 245000 * (gain N 1 - cut S 1) := by
  rw [gap_zero hn]
  linarith only [gram_upper h hn sp sr i]

end
end R124.Paper.Center
end

-- R124Port.Radical
section
namespace R124.Paper.Center
open Finset
noncomputable section

set_option maxHeartbeats 620000 in
def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

set_option maxHeartbeats 620000 in
theorem rad_pos' (n : ℕ) : 0 < rad n :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

set_option maxHeartbeats 620000 in
theorem rad_box {R n : ℕ} (hn : n ∈ box R) : rad n ∈ box R :=
  mem_Icc.mpr ⟨rad_pos' _, (Nat.le_of_dvd (mem_Icc.mp hn).1
    (Nat.prod_primeFactors_dvd n)).trans (mem_Icc.mp hn).2⟩

set_option maxHeartbeats 620000 in
theorem totient_ratio {r d : ℕ} (hr : Squarefree r) (h : d.primeFactors = r.primeFactors) :
    d.totient * r = r.totient * d := by
  have t := Nat.totient_mul_prod_primeFactors r
  rw [Nat.prod_primeFactors_of_squarefree hr] at t
  have p : 0 < r := Nat.pos_of_ne_zero hr.ne_zero
  have e : r.totient = ∏ x ∈ r.primeFactors, (x-1) := by
    rw [mul_comm] at t
    exact Nat.mul_left_cancel p t
  have v := Nat.totient_mul_prod_primeFactors d
  rw [h,Nat.prod_primeFactors_of_squarefree hr,← e,mul_comm d] at v
  exact v

set_option maxHeartbeats 620000 in
theorem rad_sum {r : ℕ} (s : Finset ℕ) (valid : ∀ n ∈ s, 0 < n ∧ rad n = r) :
    (∑ n ∈ s, (n:ℝ)⁻¹) ≤ gTerm r := by
  rcases s.eq_empty_or_nonempty with e|e
  · rw [e,sum_empty]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨a,ha⟩ := e
  have rf : Squarefree r := (valid a ha).2 ▸ Nat.squarefree_prod_primeFactors a
  have rp := Nat.pos_of_ne_zero rf.ne_zero
  let M := ∏ n ∈ s, n
  let d := fun n => (M/n)*r
  have mp : 0 < M := prod_pos (fun n hn => (valid n hn).1)
  have dv (n) (hn : n ∈ s) : n ∣ M := dvd_prod_of_mem (fun t => t) hn
  have inc (n) (hn : n ∈ s) : d n ∈ M.divisors := by
    have h : r ∣ n := by rw [← (valid n hn).2]; exact Nat.prod_primeFactors_dvd _
    exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_left (M/n) h).trans
      (dvd_of_eq (Nat.div_mul_cancel (dv n hn))),mp.ne'⟩
  have same (n) (hn : n ∈ s) : (d n).primeFactors = r.primeFactors := by
    apply Subset.antisymm
    · intro p hp
      have hm := Nat.primeFactors_mono (Nat.mem_divisors.mp (inc n hn)).1 mp.ne' hp
      obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hm
      obtain ⟨x,hx,hpx⟩ := (pp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp pd
      have h := Nat.mem_primeFactors.mpr ⟨pp,hpx,(valid x hx).1.ne'⟩
      rw [← (valid x hx).2,rad,Nat.primeFactors_prod_primeFactors]
      exact h
    · exact Nat.primeFactors_mono (dvd_mul_left _ _)
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (inc n hn)).1 mp).ne'
  have iden (n) (hn : n ∈ s) : (d n).totient * n = r.totient * M := by
    apply Nat.mul_right_cancel rp
    calc
      _ = ((d n).totient * r) * n := by ring
      _ = (r.totient * d n) * n := by rw [totient_ratio rf (same n hn)]
      _ = r.totient * ((M/n)*n) * r := by unfold d; ring
      _ = _ := by rw [Nat.div_mul_cancel (dv n hn)]
  have fp := Nat.totient_pos.mpr rp
  have mr : mu r ^ 2 = 1 := by
    unfold mu
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree rf
  rw [gTerm,mr,← mul_le_mul_iff_of_pos_right
    (show (0:ℝ) < r.totient*(M:ℝ) by positivity),sum_mul]
  calc
    _ ≤ ∑ v ∈ M.divisors, (v.totient:ℝ) := by
      refine sum_push d inc ?_ ?_ (fun _ _ => Nat.cast_nonneg _)
      · intro x hx y hy eq
        exact (Nat.div_eq_iff_eq_of_dvd_dvd mp.ne' (dv x hx) (dv y hy)).mp (Nat.mul_right_cancel rp eq)
      · intro n hn
        have p := (valid n hn).1
        have t : ((d n).totient:ℝ)*n = r.totient*(M:ℝ) := by exact_mod_cast iden n hn
        rw [← t]
        exact le_of_eq (by field_simp)
    _ = _ := by rw [← Nat.cast_sum,Nat.sum_totient]; field_simp

set_option maxHeartbeats 620000 in
theorem harmonic_lower (R : ℕ) : Real.log ((R:ℝ)+1) ≤ cut R 1 := by
  have h : Real.log ((R:ℝ)+1) ≤ ∑ n ∈ box R, (n:ℝ)⁻¹ := by
    simpa only [box,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic R
  rw [cut_one]
  apply h.trans
  rw [← sum_fiberwise_of_maps_to (g:=rad) (t:=box R) (fun _ hn => rad_box hn)]
  exact sum_le_sum fun r _ => rad_sum _ (fun _ hn =>
    ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)

set_option maxHeartbeats 620000 in
theorem gain_lower {N : ℕ} (hn : 0 < N) :
    0.49999 * Real.log N ≤ gain N 1 := by
  have p : (0:ℝ) < N := by exact_mod_cast hn
  have h := Real.log_le_log (by positivity : (0:ℝ) < (N:ℝ) ^ ((49999:ℝ)/100000))
    (Nat.lt_floor_add_one _).le
  rw [Real.log_rpow p] at h
  rw [show (0.49999:ℝ) = 49999/100000 by norm_num]
  exact h.trans (harmonic_lower (radius N))

end
end R124.Paper.Center
end

-- R124Port.TopInterval
section
namespace R124.Paper.Center
open Filter Finset
noncomputable section

set_option maxHeartbeats 650000 in
theorem totient_card {n : ℕ} :
    n ≤ (n.primeFactors.card + 1) * n.totient := by
  have lo (p) (hp : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors hp).two_le
  have t := Nat.mul_le_mul_left n.totient (TypeOne.product n.primeFactors lo)
  rw [Nat.totient_mul_prod_primeFactors,← mul_assoc,mul_comm n.totient] at t
  exact Nat.le_of_mul_le_mul_right t (prod_pos fun p h => by have := lo p h; omega)

set_option maxHeartbeats 650000 in
theorem card_separation {n N K : ℕ} (hn : 0 < n) (hi : n ≤ N) (hk : 0 < K) :
    (n.primeFactors.card:ℝ) * Real.log K ≤ K * Real.log K + Real.log N := by
  let T := n.primeFactors.filter (fun p => K ≤ p)
  have e : n.primeFactors.card ≤ K + T.card := by
    have s : n.primeFactors ⊆ range K ∪ T := by
      intro p hp
      by_cases v : p < K
      · exact mem_union_left _ (mem_range.mpr v)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,le_of_not_gt v⟩)
    exact (card_le_card s).trans ((card_union_le _ _).trans_eq (by rw [card_range]))
  have b : K ^ T.card ≤ N := by
    have u : (∏ _p ∈ T, K) ≤ ∏ p ∈ T, p :=
      prod_le_prod (fun p hp => (mem_filter.mp hp).2)
    have d : (∏ p ∈ T, p) ∣ n :=
      (prod_dvd_prod_of_subset T n.primeFactors (fun x => x) (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
    rw [prod_const] at u
    exact (u.trans (Nat.le_of_dvd hn d)).trans hi
  have c := Real.log_le_log (by positivity : 0 < (K:ℝ)^T.card)
    (show (K:ℝ)^T.card ≤ N by exact_mod_cast b)
  rw [Real.log_pow] at c
  have t : (n.primeFactors.card:ℝ) ≤ K+(T.card:ℝ) := by exact_mod_cast e
  have z := Real.log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast hk)
  linarith only [mul_le_mul_of_nonneg_right t z,c]

set_option maxHeartbeats 650000 in
theorem totient_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ N →
      (n:ℝ) ≤ η * Real.log N * n.totient := by
  have log := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,k,hK⟩ := ((eventually_gt_atTop 0).and (log.eventually_ge_atTop (2/η))).exists
  change 2/η ≤ Real.log K at hK
  have logK : 0 < Real.log K := lt_of_lt_of_le (by positivity) hK
  have em : 2 ≤ η * Real.log K := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hK
  filter_upwards [eventually_ge_atTop 1,log.eventually_ge_atTop ((K+1)*Real.log K)] with N l a
  change ((K:ℝ)+1)*Real.log K ≤ Real.log N at a
  have ln := Real.log_nonneg (by exact_mod_cast l : (1:ℝ) ≤ N)
  intro n hn h
  have s : (n.primeFactors.card:ℝ) + 1 ≤ η * Real.log N := by
    apply le_of_mul_le_mul_right _ logK
    linarith only [a,card_separation hn h k,mul_le_mul_of_nonneg_right em ln]
  exact (show (n:ℝ) ≤ (n.primeFactors.card+1:ℝ)*n.totient by exact_mod_cast (totient_card (n:=n))).trans (mul_le_mul_of_nonneg_right s (by positivity))

set_option maxHeartbeats 650000 in
theorem gterm_le {d : ℕ} {A : ℝ} (hd : 0 < d) (h : (d:ℝ) ≤ A*d.totient) :
    gTerm d ≤ A / d := by
  have u : |mu d| ≤ 1 := by unfold mu; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  have p := Nat.totient_pos.mpr hd
  have b := pow_le_pow_left₀ (abs_nonneg _) u 2
  rw [sq_abs,one_pow] at b
  rw [gTerm,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) b).trans h

set_option maxHeartbeats 650000 in
theorem short_tail {w : ℕ} (hw : 0 < w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      gain N 1 - cut (radius N / w) 1 ≤ ε * Real.log N := by
  have p : 0 < (w:ℝ) := by exact_mod_cast hw
  filter_upwards [eventually_ge_atTop 1,totient_small (by positivity : 0 < ε/w)] with N hn t
  have l := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  let R := radius N
  let S := R/w
  have r : 0 < R := rad_pos hn
  have u : box S ⊆ box R := Icc_subset_Icc_right (Nat.div_le_self _ _)
  rw [gain_one,cut_one]
  change (∑ d ∈ box R, gTerm d) - (∑ d ∈ box S, gTerm d) ≤ _
  rw [← sum_sdiff u,add_sub_cancel_right]
  have est (d : ℕ) (hd : d ∈ box R \ box S) :
      gTerm d ≤ ε * Real.log N / R := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hd
    obtain ⟨d1,d2⟩ := mem_Icc.mp a
    have sd : R/w < d := lt_of_not_ge (fun h => b (mem_Icc.mpr ⟨d1,h⟩))
    have f : (R:ℝ) ≤ d*(w:ℝ) := by exact_mod_cast (Nat.div_lt_iff_lt_mul hw).mp sd |>.le
    refine (gterm_le d1 (t _ d1 (d2.trans (radius_le hn)))).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ ε/w*Real.log N)).trans_eq
      (by field_simp)
  refine (sum_le_sum est).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have c : ((box R \ box S).card:ℝ) ≤ R := by
    exact_mod_cast (card_le_card sdiff_subset).trans_eq (card_box R)
  exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ ε*Real.log N/R)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end
end R124.Paper.Center
end

-- R124Port.Second
section
namespace R124.Paper.Center
open Finset Filter Local
noncomputable section

set_option maxHeartbeats 600000 in
def momentD (w : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ x ∈ range w, f x ^ 2 * localDensity w w.totient x) / w

set_option maxHeartbeats 600000 in
theorem second_units {w : ℕ} [NeZero w] {f : ℕ → ℝ} (h : Period w f) (i : ℕ) :
    second w f i = unitAverage (fun x : ZMod w => f x.val ^ 2) i := by
  have e (x : ZMod w) : f ((x + 2^i).val) = f (x.val+2^i) := by
    apply h.periodic
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_add,
      ZMod.natCast_zmod_val,Nat.cast_pow,Nat.cast_ofNat]
  have a := sum_units (fun x : ZMod w => f (x+2^i).val ^ 2) 0
  simp only [Nat.zero_mod,Nat.sub_zero,Nat.coprime_add_self_left,Nat.cast_zero,add_zero] at a
  rw [second_formula,unitAverage,← a,sum_filter,
    ← sum_val (q:=w) (fun x => if x.Coprime w then f (x+2^i)^2 else 0)]
  simp only [e]

set_option maxHeartbeats 600000 in
theorem second_mean {w : ℕ} {f : ℕ → ℝ} (h : Period w f) :
    (∑ i ∈ box w.totient, second w f i) / w.totient = momentD w f := by
  let _ : NeZero w := ⟨h.positive.ne'⟩
  simp_rw [second_units h]
  refine (Local.mass_units (fun x : ZMod w => f x.val ^ 2)).symm.trans ?_
  unfold Local.mass momentD
  exact congrArg (fun x : ℝ => x / w)
    (sum_val (q:=w) (fun x => f x ^ 2 * localDensity w w.totient x))

set_option maxHeartbeats 600000 in
theorem second_period {w : ℕ} {f : ℕ → ℝ} (h : Period w f) (odd : Nat.Coprime 2 w)
    (i : ℕ) : second w f (i+w.totient) = second w f i := by
  have a := (Nat.ModEq.pow_totient odd).mul_left (2^i)
  rw [← pow_add,mul_one] at a
  simp only [second,h.periodic (a.add_left _)]

set_option maxHeartbeats 600000 in
theorem second_sum {w : ℕ} {f : ℕ → ℝ} (h : Period w f) (odd : Nat.Coprime 2 w)
    (L : ℕ) :
    (∑ i ∈ box L, second w f i) ≤ (L+(w.totient:ℝ)) * momentD w f := by
  let T := w.totient
  let m := (L/T)*T + T
  have p : 0 < T := Nat.totient_pos.mpr h.positive
  have mlo : L < m := Nat.lt_div_mul_add p
  have mhi : m ≤ L + T := Nat.add_le_add_right (Nat.div_mul_le_self L T) _
  have dv : T ∣ m := dvd_add (dvd_mul_left T (L/T)) dvd_rfl
  have mp : 0 < m := lt_of_le_of_lt (Nat.zero_le _) mlo
  have e := (average_period p mp dv (second_period h odd)).trans (second_mean h)
  have nn : 0 ≤ momentD w f := by
    rw [← second_mean h]
    exact div_nonneg (sum_nonneg fun i _ => second_nonneg _ _ _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ box m, second w f i := sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right mlo.le) (fun i _ _ => second_nonneg _ _ _)
    _ = (m:ℝ) * momentD w f := by
      rw [mul_comm]
      exact (div_eq_iff (by positivity : (m:ℝ) ≠ 0)).mp e
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast mhi) nn

set_option maxHeartbeats 600000 in
theorem second_bound {w : ℕ} {f : ℕ → ℝ} (h : Period w f) (odd : Nat.Coprime 2 w)
    (hd : momentD w f ≤ 1.32) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ box (cutoff N), second w f i) ≤ (1.32+η) * cutoff N := by
  have l : Tendsto (fun n => (cutoff n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp cutoff_tendsto
  filter_upwards [l.eventually_ge_atTop (1.32*w.totient/η)] with N hl
  rw [div_le_iff₀ hη] at hl
  apply (second_sum h odd _).trans
  apply (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ cutoff N + (w.totient:ℝ))).trans
  linarith only [hl]

set_option maxHeartbeats 600000 in
theorem log_cut {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Real.log N ≤ (Real.log 2+η) * cutoff N := by
  have z : 0 < Real.log 2 := by positivity
  have a := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t : Tendsto (fun N : ℕ => 16 * Real.logb 2 N) atTop atTop := by
    simpa only [Function.comp_def,Real.logb,div_eq_mul_inv] using
      (a.atTop_mul_const (inv_pos.mpr z)).const_mul_atTop (by norm_num : (0:ℝ)<16)
  have l : Tendsto (fun n => (cutoff n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp cutoff_tendsto
  have lim := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t
  filter_upwards [eventually_ge_atTop 2,Arcs.sharp_cutoff,l.eventually_ge_atTop (2*Real.log 2/η),
    lim.eventually (ge_mem_nhds (by positivity : 0<η*Real.log 2/32))] with N hn hl ht he
  have p : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have n : (0:ℝ) < N := zero_lt_one.trans p
  have lg := Real.log_pos p
  have b : (0:ℝ) < 16 * Real.logb 2 N := by unfold Real.logb; positivity
  change Real.log (16 * Real.logb 2 N) / (16 * Real.logb 2 N) ≤ _ at he
  rw [div_le_iff₀ b] at he
  have k : η * Real.log 2 / 32 * (16 * Real.logb 2 N) = η/2 * Real.log N := by
    rw [Real.logb]
    field_simp
    norm_num
  rw [k] at he
  rw [div_le_iff₀ hη] at ht
  have u : Real.logb 2 ((N:ℝ)/(16 * Real.logb 2 N)) < (cutoff N:ℝ)+1 :=
    Nat.lt_floor_add_one _
  rw [Real.logb, Real.log_div n.ne' b.ne',div_lt_iff₀ z] at u
  linarith only [he,u,ht,mul_le_mul_of_nonneg_left hl hη.le,
    mul_nonneg hη.le (Nat.cast_nonneg (α:=ℝ) (cutoff N))]

end
end R124.Paper.Center
end

-- R124Port.Collapse
section
namespace R124.Paper.Moment
open Local Center Finset
noncomputable section

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem shift_one {n : ℕ} [NeZero n] (odd : Nat.Coprime 2 n) (f : ℕ → ℝ)
    (per : ∀ {x y}, x ≡ y [MOD n] → f x = f y) (inv : ∀ i x, f (2^i*x) = f x)
    (i : ℕ) : unitAverage (fun x : ZMod n => f x.val) i = av n (fun k => f (k+1)) := by
  have u : IsUnit ((2:ZMod n)^i) := by
    have c : IsUnit ((2:ℕ):ZMod n) := by rw [ZMod.isUnit_iff_coprime]; exact odd
    push_cast at c
    exact c.pow i
  have e (x : (ZMod n)ˣ) :
      f (((Equiv.mulLeft u.unit x : (ZMod n)ˣ) : ZMod n) + 2^i).val =
      f ((x:ZMod n).val+1) := by
    rw [← inv i ((x:ZMod n).val+1)]
    apply per
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one,mul_add,mul_one]
    change (↑(u.unit * x) : ZMod n) + 2^i = _
    rw [Units.val_mul,u.unit_spec]
  have q := sum_units (fun x : ZMod n => f (x.val+1)) 0
  simp only [Nat.zero_mod,Nat.sub_zero,Nat.coprime_add_self_left,Nat.cast_zero,add_zero] at q
  unfold unitAverage av units
  rw [← Equiv.sum_comp (Equiv.mulLeft u.unit) (fun x : (ZMod n)ˣ => f ((x:ZMod n)+2^i).val)]
  simp_rw [e]
  rw [← q,sum_filter,← sum_val (q:=n) (fun k => if k.Coprime n then f (k+1) else 0)]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem collapse {n : ℕ} (hn : 0 < n) (odd : Nat.Coprime 2 n) (f : ℕ → ℝ)
    (per : ∀ {x y}, x ≡ y [MOD n] → f x = f y) (inv : ∀ i x, f (2^i*x) = f x) :
    (∑ x ∈ range n, f x * localDensity n n.totient x) / n =
    av n (fun k => f (k+1)) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have h := mass_units (fun x : ZMod n => f x.val)
  unfold Local.mass at h
  rw [sum_val (q:=n) (fun x => f x * localDensity n n.totient x)] at h
  have pos : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [h]
  simp_rw [shift_one odd f per inv]
  rw [sum_const,nsmul_eq_mul,card_box,mul_div_cancel_left₀ _ pos.ne']

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem mean_shift : normalizer = av W (fun k => w₀ (k+1)) :=
  collapse W_pos W_odd w₀ (fun t => w₀_period t) raw_mul

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem second_shift :
    momentD W weight = av W (fun k => w₀ (k+1)^2) / normalizer^2 := by
  have e := collapse W_pos W_odd (fun x => weight x ^ 2)
    (fun t => congrArg (fun y : ℝ => y^2) (weight_period t))
    (fun i x => by rw [weight,weight,raw_mul])
  unfold momentD
  rw [e]
  simp only [weight,div_pow]
  exact av_div _ _ _

end
end R124.Paper.Moment
end

-- R124Port.MeterHits
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def hits (J : Finset ℕ) (a : Axis) (x : ℕ) :=
  ∑ i ∈ J, #(orbit a.p a.d i x)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def countAt (J : Finset ℕ) (g i : ℕ) :=
  ∑ j ∈ J, if i % g = j % g then 1 else (0:ℕ)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def energyJ (J : Finset ℕ) (g : ℕ) := ∑ i ∈ J, countAt J g i

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def smallJ (J : Finset ℕ) := ∀ i ∈ J, i < 24

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem indices_small (x) : smallJ (indices x) :=
  fun _ h => mem_range.mp (mem_filter.mp h).1

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem smallJ.size (u : smallJ J) : #J ≤ 24 :=
  (card_le_card (show J ⊆ range 24 from fun i h => mem_range.mpr (u i h))).trans_eq (card_range _)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem hits_mod (e : x ≡ y [MOD a.p]) : hits J a x = hits J a y := by
  simp only [hits,orbit,show x % a.p=y % a.p from e]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Good.hits_at (h : Good a) (s : smallJ J) (x : ℕ) (b : x < a.p) :
    hits J a x = ∑ i ∈ J, if x ∈ points a i then 1 else (0:ℕ) := by
  exact sum_congr rfl fun i w => (h.card (s _ w) x).trans
    (by rw [Nat.mod_eq_of_lt b])

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Good.hits_on (h : Good a) (s : smallJ J) (b : i < 24)
    (g : x ∈ points a i) : hits J a x = countAt J a.g i := by
  rw [h.hits_at s _ (mem_range.mp (h.sub _ g)),countAt]
  refine sum_congr rfl fun j w => ?_
  have u := s j w
  have t : x ∈ points a j ↔ i % a.g = j % a.g :=
    ⟨fun y => h.meet b u g y,fun f => (h.same b u f) ▸ g⟩
  simp [t]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Good.hits_one (h : Good a) (s : smallJ J) :
    hits J a 1 = countAt J a.g 0 := by
  exact h.hits_on s (by decide) ((h.one (by decide : 0 < 24)).mpr (by simp))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Good.hits_power (h : Good a) (s : smallJ J) (i : ℕ) :
    hits J a (2^i) = countAt J a.g (i % 24) := by
  rw [←hits_mod (Nat.mod_modEq (2^i) a.p)]
  apply h.hits_on s (Nat.mod_lt _ (by decide))
  simpa only [Nat.mod_add_div] using h.any (i % 24) (i/24)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Good.sum_hit (h : Good a) (s : smallJ J) (f : ℕ → ℕ) :
    (∑ x ∈ range a.p, hits J a x*f x) =
      ∑ i ∈ J, ∑ x ∈ points a i, f x := by
  have r (x) (b : x ∈ range a.p) :
      hits J a x * f x = ∑ i ∈ J, if x ∈ points a i then f x else 0 := by
    rw [h.hits_at s _ (mem_range.mp b),sum_mul]
    simp
  rw [sum_congr rfl r,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h.sub i)]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Good.hits_moments (h : Good a) (s : smallJ J) :
    (∑ x ∈ range a.p, hits J a x) = #J * a.d ∧
    (∑ x ∈ range a.p, hits J a x ^2) = a.d * energyJ J a.g := by
  constructor
  · have g := h.sum_hit s (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul,Nat.cast_id] at g
    rw [g,sum_congr rfl (fun i v => h.size (s i v)),sum_const,nsmul_eq_mul,Nat.cast_id]
  simp_rw [sq]
  rw [h.sum_hit s (hits J a),energyJ,mul_sum]
  refine sum_congr rfl fun i v => ?_
  have g := s i v
  rw [sum_congr rfl (fun _ t => h.hits_on s g t),sum_const,nsmul_eq_mul,Nat.cast_id,h.size g]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Good.shifts (h : Good a) (s : smallJ J) :
    (∑ k ∈ units a.p, hits J a (k+1)) + countAt J a.g 0 = #J*a.d ∧
    (∑ k ∈ units a.p, hits J a (k+1)^2) + (countAt J a.g 0)^2 = a.d * energyJ J a.g := by
  have t : hits J a a.p = hits J a 0 := hits_mod (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have f := h.hits_moments s
  rw [←h.hits_one s]
  exact ⟨(prime_shift h.prime _ t).trans f.1,
    (prime_shift h.prime (fun x => hits J a x^2) (congrArg (·^2) t)).trans f.2⟩

end
end R124.Paper.Moment
end

-- R124Port.MeterAxis
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
abbrev Values := ℕ × ℕ
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def fuse (v w : Values) : Values :=
  (v.1+w.1, v.2+w.2+2*v.1*w.1)
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def atomValue (x : ℕ) : Values := (x,x*x)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def pieces (a : Axis) (c m r h : ℕ) : Values :=
  let n := m*a.d
  let v := c*(scale / (n*(a.p-1)))
  (v*(n-r),v^2*(a.p-1)*(a.d*h-r^2))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def sectionValue (J : Finset ℕ) (a : Axis) (c : ℕ) :=
  pieces a c #J (countAt J a.g 0) (energyJ J a.g)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
structure PairMean (n : ℕ) (f : ℕ → ℝ) (w : Values) : Prop where
  first : av n f = (w.1:ℝ)
  second : av n (fun x => (f x)^2) = (w.2:ℝ)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def unitTerm (J : Finset ℕ) (a : Axis) (c k : ℕ) :=
  scale * ((c:ℝ)*prob J a.p a.d (k+1))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem prob_count (J : Finset ℕ) (a x) :
    prob J a.p a.d x = (hits J a x:ℝ)/(#J*a.d:ℕ) := by
  rw [prob,hits,div_div,Nat.cast_mul,Nat.cast_sum]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem axis_scaled (h : Good a) (s : smallJ J) (u : J.Nonempty)
    (c k : ℕ) :
    unitTerm J a c k =
      ((c*(scale/(#J*a.d*(a.p-1))):ℕ):ℝ)*((a.p-1:ℕ):ℝ)*hits J a (k+1) := by
  have v := card_pos.mpr u
  have m : 0 < ((#J*a.d:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos v h.dpos)
  have d : scale/(#J*a.d*(a.p-1))*(#J*a.d*(a.p-1)) = scale :=
    Nat.div_mul_cancel (h.clear _ v s.size)
  have w := congrArg (Nat.cast (R:=ℝ)) d
  rw [Nat.cast_mul,Nat.cast_mul] at w
  rw [unitTerm,prob_count,←mul_div_assoc,←mul_div_assoc,div_eq_iff m.ne']
  rw [Nat.cast_mul c]
  linear_combination -(c:ℝ) * (hits J a (k+1):ℝ) * w

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem over_prime {f : ℕ → ℝ} {g : ℕ → ℕ} {v w : ℕ}
    (p : a.p.Prime)
    (z : ∀ k, f k = (v:ℝ)*((a.p-1:ℕ):ℝ)*g k)
    (r : (∑ k ∈ units a.p, g k) = w) :
    av a.p f = ((v*w:ℕ):ℝ) := by
  have q := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.sub_pos_of_lt p.one_lt)
  simp only [av,z,←mul_sum,Nat.totient_prime p,←Nat.cast_sum,r,Nat.cast_mul]
  field_simp

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Good.axis_mean (h : Good a) (s : smallJ J) (u : J.Nonempty) (c : ℕ) :
    PairMean a.p (unitTerm J a c) (sectionValue J a c) := by
  have r := h.shifts s
  have z := axis_scaled h s u c
  refine ⟨over_prime (g:=fun k => hits J a (k+1)) h.prime z
    (Nat.eq_sub_of_add_eq r.1),?_⟩
  refine over_prime (g:=fun k => hits J a (k+1)^2) (v:=(c*(scale/(#J*a.d*(a.p-1))))^2*(a.p-1))
      h.prime ?_ (Nat.eq_sub_of_add_eq r.2)
  intro k
  simp only [z,Nat.cast_mul,Nat.cast_pow]
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem atom_mean (n : ℕ) (h : 0 < n) (x : ℕ) :
    PairMean n (fun _ => (x:ℝ)) (atomValue x) := by
  rw [atomValue]
  refine ⟨av_const h _,?_⟩
  simp only [av_const h,Nat.cast_mul,sq]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem PairMean.crt {f g h : ℕ → ℝ} {u v : Values}
    (p : 0 < m) (q : 0 < n) (w : m.Coprime n)
    (a : PairMean m f u) (b : PairMean n g v)
    (e : ∀ k, h k = f (k % m)+g (k % n)) :
    PairMean (m*n) h (fuse u v) := by
  constructor
  · rw [av_crt p q w _ (fun i j => f i+g j) e]
    simp only [av_add,av_const q,b.first,av_const p,a.first,fuse,Nat.cast_add]
  rw [av_crt p q w _ (fun i j => (f i+g j)^2) (fun k => by rw [e])]
  have r (i j : ℕ) : (f i+g j)^2 = (f i)^2+(g j)^2+2*f i*g j := by ring
  have z (i) : av n (fun j => (f i+g j)^2) =
      (f i)^2+(v.2:ℝ)+(2*(v.1:ℝ))*f i := by
    simp only [r,av_add,av_const q,av_mul,b.second,b.first];ring
  simp only [z,av_add,av_const p,av_mul,a.first,a.second,fuse,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat]
  ring

end
end R124.Paper.Moment
end

-- R124Port.MeterFold
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def compose (F : Axis → ℕ → Values) (b : ℕ) : List Axis → List ℕ → Values
  | a::rs,c::ds => fuse (F a c) (compose F b rs ds)
  | _,_ => atomValue (scale*b)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def stats (J : Finset ℕ) (R : Coeff) := compose (sectionValue J) R.base axes R.coef

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def scaledTerm (J : Finset ℕ) (b : ℕ) (rs : List Axis) (cs : List ℕ) (k : ℕ) :=
  (scale:ℝ)*((b:ℝ)+contribution J (k+1) (rs.map Axis.pair) cs)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem modulus_map (rs : List Axis) :
    ((rs.map Axis.pair).map Prod.fst).prod = modulus rs := by
  simp only [List.map_map,modulus];rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem scaled_period (h : x ≡ y [MOD modulus as₀]) (J b cs) :
    scaledTerm J b as₀ cs x = scaledTerm J b as₀ cs y := by
  have k := contribution_period (rs:=as₀.map Axis.pair)
    (by rw [modulus_map];exact h.add_right 1 : x+1 ≡ y+1 [MOD _]) J cs
  rw [scaledTerm,scaledTerm,k]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem scaled_step (a : Axis) (J c b rs cs k) :
    scaledTerm J b (a::rs) (c::cs) k =
    unitTerm J a c (k % a.p)+scaledTerm J b rs cs (k % modulus rs) := by
  rw [scaled_period (Nat.mod_modEq k (modulus rs))]
  rw [unitTerm,prob_count,hits_mod ((Nat.mod_modEq k a.p).add_right 1),←prob_count]
  simp only [scaledTerm,List.map_cons,Axis.pair,contribution]
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem scaled_mean (h : valid as₀ = true) (s : smallJ J) (u : J.Nonempty) (b cs) :
    PairMean (modulus as₀) (scaledTerm J b as₀ cs) (compose (sectionValue J) b as₀ cs) := by
  induction as₀ generalizing cs with
  | nil =>
    unfold scaledTerm
    simpa only [compose,List.map_nil,contribution,add_zero,Nat.cast_mul] using
      atom_mean _ (modulus_info h).1 (scale*b)
  | cons a rs ih =>
    cases cs with
    | nil =>
      unfold scaledTerm
      simpa only [compose,List.map_cons,contribution,add_zero,Nat.cast_mul] using
        atom_mean _ (modulus_info h).1 (scale*b)
    | cons c cs =>
      obtain ⟨g,cop,r⟩ := valid_cons h
      rw [modulus_cons,compose]
      exact PairMean.crt g.prime.pos (modulus_info r).1 cop (g.axis_mean s u c) (ih r cs)
        (scaled_step a J c b rs cs)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def chosen (x : ℕ) := (lookup (x % 23205)).getD (⟨0,0,[]⟩ : Coeff)
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem chosen_ok (x) : lookup (x % 23205) = some (chosen x) := by
  obtain ⟨r,_,u⟩ := (selector x).2
  simp [chosen,u]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def tableAt (x : ℕ) := stats (indices x) (chosen x)
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def params (x) := scaledTerm (indices x) (chosen x).base axes (chosen x).coef

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem params_mean (x) : PairMean (modulus axes) (params x) (tableAt x) :=
  scaled_mean axes_checked (indices_small x) (selector x).1 _ _

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem modW : W = 23205 * modulus axes := by
  unfold W
  rw [←axes_eq,modulus_map]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def rawScale (k) := ((scale:ℝ)*1000000)*w₀ (k+1)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem rawScale_eq (k) :
    rawScale k = params (k % 23205+1) (k % modulus axes) := by
  have a := (Nat.mod_modEq k 23205).add_right 1
  have e : indices (k % 23205+1) = indices (k+1) := by
    unfold indices; rw [show (k % 23205+1) % 23205 = (k+1) % 23205 from a]
  have w : chosen (k % 23205+1) = chosen (k+1) := by
    unfold chosen;rw [show (k % 23205+1) % 23205 = (k+1) % 23205 from a]
  rw [params,w,e,scaled_period (Nat.mod_modEq k (modulus axes))]
  rw [rawScale,w₀,chosen_ok]
  simp only [unscaled,scaledTerm,axes_eq]
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def μNum := ∑ i ∈ units 23205, (tableAt (i+1)).1
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def dNum := ∑ i ∈ units 23205, (tableAt (i+1)).2

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem exact_mu : av W rawScale = (μNum:ℝ)/(23205:ℕ).totient := by
  have k := modulus_info axes_checked
  have t (i : ℕ) := (params_mean (i+1)).first
  rw [modW,av_crt (by decide) k.1 k.2 rawScale (fun i => params (i+1)) rawScale_eq]
  simp only [t]
  rw [av,μNum,Nat.cast_sum]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem exact_d : av W (fun k => rawScale k^2) = (dNum:ℝ)/(23205:ℕ).totient := by
  have k := modulus_info axes_checked
  have t (i : ℕ) := (params_mean (i+1)).second
  rw [modW,av_crt (by decide) k.1 k.2 _ (fun i j => params (i+1) j^2)
    (fun k => by rw [rawScale_eq])]
  simp only [t]
  rw [av,dNum,Nat.cast_sum]

end
end R124.Paper.Moment
end

-- R124Port.MeterCheck
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def active (x : ℕ) := (List.range 24).filter (allowed (x % 23205))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
structure GroupRow where
  rep : ℕ
  J : List ℕ
  coords : List ℕ

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def GroupRow.coefficients (t : GroupRow) := chosen (t.rep+1)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def GroupRow.ok (t : GroupRow) : Bool :=
  (active (t.rep+1) == t.J) && t.coords.all (fun k => active (k+1) == t.J)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def rowList (rows : List GroupRow) := (rows.map GroupRow.coords).flatten

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def bitcode : List ℕ → ℕ
  | [] => 0
  | n::ns => 2^n ||| bitcode ns

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def activeCore := (List.range 23205).filter fun i => i.gcd 23205 == 1

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def hitsList (is : List ℕ) (g i : ℕ) :=
  (is.filter (fun j => i % g == j % g)).length

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def sumList (h : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i::is => h i + sumList h is

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def countPairs (is : List ℕ) (g : ℕ) := sumList (hitsList is g) is

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def rowValues (is : List ℕ) (R : Coeff) :=
  compose (fun a => fun c => pieces a c is.length (hitsList is a.g 0) (countPairs is a.g))
    R.base axes R.coef

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def resultRow (u : GroupRow) := rowValues u.J u.coefficients

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def packRows (h : GroupRow → Values) : List GroupRow → Values
  | [] => (0,0)
  | t::ts =>
    let v := h t
    let w := packRows h ts
    (t.coords.length*v.1 + w.1,t.coords.length*v.2 + w.2)

end
end R124.Paper.Moment
end

-- R124Port.MeterFast
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def atG (F : ℕ → ℕ) (k : ℕ) :=
  if k = 1 then F 1 else
  if k = 2 then F 2 else
  if k = 3 then F 3 else
  if k = 4 then F 4 else
  if k = 6 then F 6 else
  if k = 8 then F 8 else
  if k = 12 then F 12 else
  if k = 24 then F 24 else F k

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem atG_eq (F : ℕ → ℕ) (k : ℕ) : atG F k = F k := by
  unfold atG
  split_ifs <;> simp_all

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def valuesQuick (is : List ℕ) (R : Coeff) :=
  compose (fun a => fun c => pieces a c is.length
    (atG (fun k => hitsList is k 0) a.g) (atG (countPairs is) a.g)) R.base axes R.coef

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def fastRow (u : GroupRow) := valuesQuick u.J u.coefficients

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem fast_eq : resultRow = fastRow := by
  funext u
  simp only [resultRow,rowValues,fastRow,valuesQuick,atG_eq]

end
end R124.Paper.Moment
end

-- R124Port.LaneDefinitions
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def supplement : ℕ := 883622339056960728866755821730438164434916823167154924275668319405090848537887907992224008647385564317059220161485554251322860416589502697067314625
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def dilation := supplement*scale
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def Axis.period (a : Axis) := a.d*a.g

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def toll (o : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, v::vs => (if k % o == 0 then v else 0) + toll o (k+24) vs

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def receipts (s : ℕ) (vs : List ℕ) :=
  (vs.sum, axes.map fun a => toll a.period s vs)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
structure Parts where
  off : Values
  onhit : Values
  radius : ℕ

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def mixed (a : Axis) (c m f b h s : ℕ) : Parts :=
  let n := m*a.d
  let v := c*(dilation / (n*(a.p-2)))
  let w := c*(dilation / (n*(a.p-1)))
  let x := v*(n-(f+b))
  let y := v^2*(a.p-2)*(a.d*h-(f^2+b^2))
  let u := w*(n-f)
  let t := w^2*(a.p-1)*(a.d*h-f^2)
  ⟨(x,y),(u,t),if s % a.g == 0 then (x-u)+(u-x) else 0⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
structure Line where
  center : ℕ
  radius : ℕ
  first : ℕ
  absdev : ℕ
  second : ℕ
  square : ℕ

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def report (u : Parts) (r t : ℕ) : Line :=
  let x := u.off.1
  let y := u.onhit.1
  ⟨x,u.radius,(r-t)*x+t*y,t*u.radius,
    (r-t)*u.off.2+t*u.onhit.2,(r-t)*x^2+t*y^2⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def constantLine (r v : ℕ) : Line := ⟨v,0,r*v,0,0,0⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def Line.plus (a b : Line) : Line :=
  ⟨a.center+b.center,a.radius+b.radius,a.first+b.first,
    a.absdev+b.absdev,a.second+b.second,a.square+b.square⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def Line.upper (r : ℕ) (a : Line) :=
  (2*a.center*a.first + a.radius*a.absdev + a.second) - (r*a.center^2 + a.square)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def sweepLine (f : Axis → ℕ → Parts) (r b : ℕ) :
    List Axis → List ℕ → List ℕ → Line
  | a::rs, c::ds, t::ts =>
    (report (f a c) r t).plus (sweepLine f r b rs ds ts)
  | _,_,_ => constantLine r (dilation*b)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
abbrev Bundle := ℕ × List ℕ

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def computeLine (s : ℕ) (w : Bundle) (is : List ℕ) (R : Coeff) :=
  let f := fun (a : Axis) c => mixed a c is.length (atG (fun g => hitsList is g 0) a.g)
    (atG (fun g => hitsList is g s) a.g) (atG (countPairs is) a.g) s
  (sweepLine f w.1 R.base axes R.coef w.2).upper w.1

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def price (s : ℕ) (w : Bundle) (u : GroupRow) :=
  if u.J.contains (s % 24) then computeLine (s % 24) w u.J u.coefficients else 0

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def lanePrice (s : ℕ) (w : Bundle) : List GroupRow → ℕ
  | [] => 0
  | u::us => u.coords.length * price s w u + lanePrice s w us

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def axisTop (a : Axis) := a.p*(a.p-2)
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def axisLow (a : Axis) := (a.p-1)^2
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def baseTop := (axes.map axisTop).prod
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def baseLow := (axes.map axisLow).prod

end
end R124.Paper.Moment
end

-- R124Port.LaneBill
section
namespace R124.Paper.Moment
open Finset Local Center
open scoped Classical
noncomputable section
variable {a : Axis} {J I : Finset ℕ} {q d w b c r s p n m i j k L M N t x y : ℕ}
variable {R : Coeff} {as₀ : List Axis} {cs xs : List ℕ} {A B X Y : ℝ}

variable {vs : List ℕ} {F G : ℕ → ℕ} {f g : ℕ → Values} {u v : Line}

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def bill (F : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, x::xs => x*F k + bill F (k+24) xs

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem bill_add (F G s vs) :
    bill (fun k => F k + G k) s vs = bill F s vs + bill G s vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons x vs ih => rw [bill,bill,bill,ih]; ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem bill_mul (n F s vs) : bill (fun k => n*F k) s vs = n * bill F s vs := by
  induction vs generalizing s with
  | nil => simp [bill]
  | cons x vs ih => rw [bill,bill,ih]; ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem bill_const (n s vs) : bill (fun _ => n) s vs = vs.sum*n := by
  induction vs generalizing s with
  | nil => simp [bill]
  | cons x vs ih => rw [bill,ih,List.sum_cons,add_mul]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem bill_le (h : ∀ k, k % 24 = s % 24 → F k ≤ G k) :
    bill F s vs ≤ bill G s vs := by
  induction vs generalizing s with
  | nil => exact le_rfl
  | cons x vs ih =>
    rw [bill,bill]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _ rfl))
      (ih (fun k t => h k (by simpa using t)))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem bill_pick (o s vs m n) :
    bill (fun k => if o ∣ k then m else n) s vs =
      (vs.sum-toll o s vs)*n + toll o s vs*m ∧ toll o s vs ≤ vs.sum := by
  induction vs generalizing s with
  | nil => simp [bill,toll]
  | cons x vs ih =>
    obtain ⟨a,b⟩ := ih (s+24)
    simp only [bill,toll,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero,List.sum_cons,a]
    by_cases h : o ∣ s
    · rw [ite_eq_left h,ite_eq_left h, Nat.add_sub_add_left]
      exact ⟨by ring,by omega⟩
    rw [ite_eq_right h,ite_eq_right h,zero_add,Nat.add_sub_assoc b]
    exact ⟨by ring,by omega⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
structure Fits (s : ℕ) (vs : List ℕ) (f : ℕ → Values) (u : Line) : Prop where
  first : bill (fun k => (f k).1) s vs = u.first
  variance : bill (fun k => (f k).2) s vs + u.square =
    bill (fun k => (f k).1^2) s vs + u.second
  range : ∃ d : ℕ → ℕ, bill d s vs = u.absdev ∧
    ∀ k, k % 24=s % 24 → d k ≤ u.radius ∧ (f k).1 ≤ u.center+d k ∧ u.center ≤ (f k).1+d k

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Fits.add (a : Fits s vs f u) (b : Fits s vs g v) :
    Fits s vs (fun k => fuse (f k) (g k)) (u.plus v) := by
  constructor
  · simp only [fuse,bill_add,a.first,b.first,Line.plus]
  · have h (k) : ((f k).1+(g k).1)^2 = (f k).1^2 + (g k).1^2+2*(f k).1*(g k).1 := by ring
    simp only [fuse,h,bill_add,Line.plus]
    have y := a.variance
    have z := b.variance
    omega
  obtain ⟨d,hd,r⟩ := a.range
  obtain ⟨e,he,t⟩ := b.range
  refine ⟨fun k => d k+e k,by rw [bill_add,hd,he];rfl,?_⟩
  intro k w
  have A := r k w
  have B := t k w
  simp only [Line.plus,fuse]
  omega

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem fits_const (s vs x) :
    Fits s vs (fun _ => atomValue x) (constantLine vs.sum x) := by
  refine ⟨bill_const _ _ _,by simp [atomValue,constantLine,sq],fun _ => 0,?_,?_⟩
  · simp [bill_const,constantLine]
  simp [atomValue,constantLine]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem square_le (h : d ≤ b) (u : x ≤ y+d) (v : y ≤ x+d) :
    x^2+y^2 ≤ 2*y*x + b*d := by
  have t := Nat.mul_le_mul_right d h
  rcases le_total x y with a|a
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le a
    have j : r ≤ d := by omega
    rw [hr]
    nlinarith only [Nat.mul_le_mul j j,t]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le a
  have j : r ≤ d := by omega
  rw [hr]
  nlinarith only [Nat.mul_le_mul j j,t]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem Fits.bound (a : Fits s vs f u) :
    bill (fun k => (f k).2) s vs ≤ u.upper vs.sum := by
  obtain ⟨d,hd,r⟩ := a.range
  have w : bill (fun k => (f k).1^2 + u.center^2) s vs ≤
      bill (fun k => 2*u.center*(f k).1+u.radius*d k) s vs :=
    bill_le fun k h => square_le (r k h).1 (r k h).2.1 (r k h).2.2
  rw [bill_add,bill_const,bill_add,bill_mul,bill_mul,hd,a.first] at w
  have p := a.variance
  unfold Line.upper
  omega

end
end R124.Paper.Moment
end
