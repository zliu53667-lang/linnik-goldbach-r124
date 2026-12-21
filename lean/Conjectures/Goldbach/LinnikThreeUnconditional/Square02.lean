import Conjectures.Goldbach.LinnikThreeUnconditional.Square01

-- R124Port.SpectralGroup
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
variable {j d s : ℕ}

set_option maxHeartbeats 850000 in
theorem low_cut (e : Cutoffs K R S H d G) (gp : 0 < G)
    {l : ℕ} (pl : 0 < l) (el : l ≤ 16*K*R*S) : Cut l 0 d G := by
  refine ⟨by omega,?_⟩
  rw [Nat.cast_zero,zero_add,one_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast el :
    (l:ℝ) ≤ 16*K*R*S) gp.le) e.low

set_option maxHeartbeats 850000 in
theorem group_cut (e : Cutoffs K R S H d G) (gp : 0 < G)
    (p : Allowed U R S K F σ o)
    (t : s ∈ permitted S o) : Cut (length o s) H d G := by
  obtain ⟨a,b⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp t).1).1
  have lo : K*R^2*S^2 ≤ length o s := by
    rw [show K*R^2*S^2 = K*(R*S)*(R*S) by ring,length]
    exact Nat.mul_le_mul (Nat.mul_le_mul p.k1 (Nat.mul_le_mul p.r1 a.le))
      (Nat.mul_le_mul p.t1 p.s1.le)
  have hi : length o s ≤ 64*K*R^2*S^2 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul p.max (Nat.mul_le_mul p.r2 b))
      (Nat.mul_le_mul p.t2 p.s2)).trans_eq ?_
    ring
  exact ⟨e.short.trans_le lo,le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi :
    (length o s:ℝ) ≤ 64*K*R^2*S^2) gp.le) e.far⟩

set_option maxHeartbeats 850000 in
theorem point_error (dp : 0 < d) (gp : 0 < G) (e : Cutoffs K R S H d G)
    (kp : 0 < K) (rp : 0 < R) (sp : 0 < S)
    (p : Allowed U R S K F σ o) (t : s ∈ permitted S o)
    (z : CRT a o s (w o s)) (M j : ℕ) :
    ‖pair M d j o.u o.v o.k (o.r*s) (o.t*o.s) a -
      waves M d j H (length o s) (w o s)‖ ≤ 8*M*(1/G)^j := by
  have l := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp t).1).1)
  have u := kp.trans_le p.k1
  have v := Nat.mul_pos (rp.trans_le p.r1) (sp.trans l.1)
  have x := Nat.mul_pos (rp.trans_le p.t1) (sp.trans p.s1)
  obtain ⟨q,co⟩ := p.unit (mem_filter.mp t).2
  have cr := low_cut e gp (Nat.mul_pos u v)
    ((Nat.mul_le_mul p.max (Nat.mul_le_mul p.r2 l.2)).trans_eq (by ring))
  have ct := low_cut e gp (Nat.mul_pos u x)
    ((Nat.mul_le_mul p.max (Nat.mul_le_mul p.t2 p.s2)).trans_eq (by ring))
  exact trunc_pair u v x co q p.vv (by rw [Nat.cast_mul];exact z.1)
    (by rw [Nat.cast_mul];exact z.2) dp gp cr ct (group_cut e gp p t) M j

set_option maxHeartbeats 850000 in
theorem group_error (dp : 0 < d) (gp : 0 < G) (e : Cutoffs K R S H d G)
    (kp : 0 < K) (rp : 0 < R) (sp : 0 < S)
    (p : ∀ i ∈ T, Allowed U R S K F σ i) (sol : Solves T S a w)
    (hr : ∀ s, ‖ρ s‖ ≤ 1) (M j : ℕ) (t : o ∈ T) :
    ‖group M d j S a ρ o‖ ≤ ‖waveSum M d j S H ρ w o‖ + S*(8*M*(1/G)^j) := by
  apply le_trans (norm_le_norm_add_norm_sub _ _)
  apply add_le_add_right
  rw [norm_sub_rev,group,waveSum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (8*M*(1/G)^j) ?_).trans ?_
  · intro s hs
    obtain ⟨u,c⟩ := mem_filter.mp hs
    obtain ⟨a',b⟩ := mem_filter.mp u
    obtain ⟨i,j'⟩ := mem_Ioc.mp a'
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hr _)).trans
      (point_error dp gp e kp rp sp (p o t) hs (sol o t s i j' b c) M j)
  · have c : #(permitted S o) ≤ S := by
      refine (card_le_card (show permitted S o ⊆ Ioc S (2*S) from
        (filter_subset _ _).trans (filter_subset _ _))).trans ?_
      rw [Nat.card_Ioc];omega
    rw [nsmul_eq_mul]
    gcongr

end
end R124.Paper.Spectral
end

-- R124Port.SpectralPosition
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
variable {j d s : ℕ}

set_option maxHeartbeats 850000 in
def cutoff (K R S d : ℕ) (G : ℝ) :=
  ⌊64*(K:ℝ)*R^2*S^2*G/d⌋₊

set_option maxHeartbeats 850000 in
structure Scale (x L A U M K R S : ℝ) : Prop where
  eq : x = U*M
  xl : 1440 ≤ L
  xl' : L ≤ x
  ap : 0 ≤ A
  ax : A ≤ x*L
  unit : 1 ≤ K
  small : K ≤ U
  r : 1 ≤ R
  s : 1 ≤ S
  low : K*R*S*L ≤ M
  diag : (U*R)^2*S*L^58 ≤ x
  off : x^theta*U*K*R^2*S^5*L^58 ≤ x^2

set_option maxHeartbeats 850000 in
structure Choice (M d j : ℕ) (x L G : ℝ) : Prop where
  dp : 0 < d
  duty : j*d < M
  gp : 1 ≤ G
  depth : x^12 ≤ G^j
  fee : 2048*(M:ℝ)*G ≤ L*d

variable {A : ℝ}
namespace Scale
variable (q : Scale x L A U M K R S)
include q

set_option maxHeartbeats 850000 in
theorem up : 0 < U := by exact_mod_cast zero_lt_one.trans_le (q.unit.trans q.small)
set_option maxHeartbeats 850000 in
theorem kp : 0 < K := by exact_mod_cast zero_lt_one.trans_le q.unit
set_option maxHeartbeats 850000 in
theorem rp : 0 < R := by exact_mod_cast zero_lt_one.trans_le q.r
set_option maxHeartbeats 850000 in
theorem sp : 0 < S := by exact_mod_cast zero_lt_one.trans_le q.s
set_option maxHeartbeats 850000 in
theorem mp : 0 < M := by
  have := q.xl
  have := q.xl'
  have e := q.eq
  by_contra! h
  have z := Nat.eq_zero_of_le_zero h
  rw [z,Nat.cast_zero,mul_zero] at e
  linarith

set_option maxHeartbeats 850000 in
theorem hlimit (c : Choice M d j x L G) : 1024*(K:ℝ)*R*S*G < d := by
  have k := q.kp
  have r := q.rp
  have s := q.sp
  have g := c.gp
  have b := q.xl
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ L)
  calc
    _ < 2048*(K*R*S*L)*G := by
      rw [show L*(1024*K*R*S*G) = 1024*(K*R*S*L)*G by ring]
      gcongr; norm_num
    _ ≤ 2048*(M:ℝ)*G := by gcongr; exact q.low
    _ ≤ _ := c.fee

set_option maxHeartbeats 850000 in
theorem cut (c : Choice M d j x L G) :
    Cutoffs K R S (cutoff K R S d G) d G := by
  have g := c.gp
  have z := q.hlimit c
  have dp := c.dp
  have k := q.kp
  have r := q.rp
  have s := q.sp
  have h := Nat.floor_le (by positivity : 0 ≤ 64*(K:ℝ)*R^2*S^2*G/d)
  have w := Nat.lt_floor_add_one (64*(K:ℝ)*R^2*S^2*G/d)
  refine ⟨lt_trans (by gcongr;norm_num) z |>.le,?_,(div_lt_iff₀ (by positivity)).mp w |>.le⟩
  have b : 128*G < d := by
    calc
      _ ≤ 1024*(K:ℝ)*R*S*G := by
        have t := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le q.unit q.r) q.s
        rw [show 1024*(K:ℝ)*R*S*G=1024*(K*R*S:ℝ)*G by ring]
        gcongr
        linarith
      _ < _ := z
  have e : 2*(cutoff K R S d G:ℝ) < K*(R:ℝ)^2*S^2 := by
    calc
      _ ≤ 2*(64*(K:ℝ)*R^2*S^2*G/d) := by unfold cutoff;gcongr
      _ = 128*G*(K*(R:ℝ)^2*S^2)/d := by ring
      _ < _ := (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm];gcongr)
  exact_mod_cast e

set_option maxHeartbeats 850000 in
theorem height (c : Choice M d j x L G) :
    16*(cutoff K R S d G:ℝ)*x ≤ L*K*U*R^2*S^2 := by
  have g := c.gp
  have dp := c.dp
  have u := q.up
  have m := q.mp
  rw [q.eq]
  have h := Nat.floor_le (by positivity : 0 ≤ 64*(K:ℝ)*R^2*S^2*G/d)
  calc
    _ ≤ 16*(64*(K:ℝ)*R^2*S^2*G/d)*(U*M) := by unfold cutoff;gcongr
    _ = (1024*M*G)*((K:ℝ)*U*R^2*S^2)/d := by ring
    _ ≤ (L*d)*((K:ℝ)*U*R^2*S^2)/d := by
      have i : 1024*M*G ≤ L*d := le_trans (by gcongr;norm_num) c.fee
      gcongr
    _ = _ := by field_simp
end Scale

end
end R124.Paper.Spectral
end

-- R124Port.SpectralChoice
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
variable {j d s : ℕ}

set_option maxHeartbeats 850000 in
theorem choose_depth (he : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ x : ℝ in atTop, ∀ M : ℕ, x^ε ≤ M →
      Choice M (M/(j+1)) j x (x^ε) (x^(ε/2)) := by
  obtain ⟨j,e⟩ := exists_nat_gt (12/(ε/2))
  refine ⟨j,?_⟩
  have e1 := (div_lt_iff₀ (half_pos he)).mp e
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos he)).eventually (eventually_ge_atTop (4096*((j:ℝ)+1)))]
    with x hx gx
  intro M m
  have p := zero_lt_one.trans_le hx
  have gp := Real.one_le_rpow hx (half_pos he).le
  have l : x^ε = x^(ε/2) * x^(ε/2) := by rw [← Real.rpow_add p,add_halves]
  have mx : (j:ℝ)+1 ≤ M := by
    rw [l] at m
    exact (show (j:ℝ)+1 ≤ x^(ε/2) by linarith).trans
      ((le_mul_of_one_le_left (by positivity) gp).trans m)
  have z : j+1 ≤ M := by exact_mod_cast mx
  let d := M/(j+1)
  have pd : 0 < d := Nat.div_pos z (by omega)
  have md : j*d < M :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : j < j+1) pd)
      (Nat.mul_div_le M (j+1))
  have cap : (M:ℝ) ≤ 2*d*((j:ℝ)+1) := by
    have r := Nat.div_add_mod M (j+1)
    have b := Nat.mod_lt M (by omega : 0 < j+1)
    have t : M ≤ 2*d*(j+1) := by
      calc
        _ ≤ (j+1)*(d+1) := by unfold d;rw [Nat.mul_add,Nat.mul_one];omega
        _ ≤ (j+1)*(2*d) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    exact_mod_cast t
  refine ⟨pd,md,gp,?_,?_⟩
  · rw [← Real.rpow_mul_natCast p.le,← Real.rpow_natCast (x:=x) (n:=12)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast;linarith)
  · calc
      _ ≤ 2048*(2*d*((j:ℝ)+1))*x^(ε/2) := by gcongr
      _ = (4096*((j:ℝ)+1))*x^(ε/2)*d := by ring
      _ ≤ x^(ε/2)*x^(ε/2)*d := by gcongr
      _ = _ := by rw [← l]

set_option maxHeartbeats 850000 in
def rangeF (U K : ℕ) := 2*U/K

set_option maxHeartbeats 850000 in
theorem Scale.fbound {A : ℝ} (m : Scale x L A U M K R S) :
    1 ≤ (rangeF U K:ℝ) ∧ (rangeF U K:ℝ)*K ≤ 4*U := by
  have u : K ≤ U := by exact_mod_cast m.small
  have i : 1 ≤ rangeF U K := Nat.div_pos (by omega) m.kp
  have j : rangeF U K*K ≤ 4*U := (Nat.div_mul_le_self _ _).trans (by omega)
  exact ⟨by exact_mod_cast i,by exact_mod_cast j⟩

set_option maxHeartbeats 850000 in
theorem Scale.mlarge {A : ℝ} (m : Scale x L A U M K R S) :
    L ≤ M := by
  have t := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le m.unit m.r) m.s
  exact (le_mul_of_one_le_left (by linarith [m.xl]) t).trans m.low

set_option maxHeartbeats 850000 in
theorem Scale.block {A : ℝ} (m : Scale x L A U M K R S)
    (c : Choice M d j x L G) (h : 0 < cutoff K R S d G) :
    Block x L (L^22) A U R K S (rangeF U K) (cutoff K R S d G) := by
  have b : 1 ≤ L := by linarith [m.xl]
  have f := m.fbound
  refine ⟨b.trans m.xl',m.xl,one_le_pow₀ b,m.ap,m.ax,m.unit.trans m.small,m.r,m.unit,m.s,
    f.1,by exact_mod_cast h,f.2,m.height c,?_,?_⟩
  · exact le_trans (le_of_eq (by ring)) m.diag
  · exact le_trans (le_of_eq (by ring)) m.off

set_option maxHeartbeats 850000 in
theorem follows (q : Input) (e : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ (a σ : ℤ) (U R K S M d j : ℕ) (G : ℝ), a ≠ 0 →
    σ.natAbs = 1 → Scale x (x^ε) (2*a.natAbs) U M K R S → Choice M d j x (x^ε) G →
    ∀ (T : Finset Outer), Valid T U R S K (rangeF U K) σ →
    ∀ (w : Outer → ℕ → ℤ), Solves T S a w → ∀ (ρ : ℕ → ℂ), (∀ s, ‖ρ s‖ ≤ 1) →
      ∑ i ∈ T, ‖waveSum M d j S (cutoff K R S d G) ρ w i‖ ≤
        2*(M:ℝ) * U^2 / (K*(x^ε)^6) := by
  filter_upwards [all_packets q e e1] with x h
  intro a σ U R K S M d j G ha sig p c T valid w sol ρ hr
  by_cases z : 0 < cutoff K R S d G
  · have g := h a σ U R K S _ _ M _ ha sig (p.block c z) p.eq T valid w sol ρ hr
    refine (wave_aggregate c.dp c.duty.le g).trans_eq ?_
    have v := p.xl
    have k := p.kp
    rw [show (x^ε)^22 = ((x^ε)^11)^2 by ring,Real.sqrt_sq (by positivity)]
    field_simp
  · have z' : cutoff K R S d G = 0 := Nat.eq_zero_of_not_pos z
    simp only [z',waveSum,waves,show freq 0 = ∅ by simp [freq],sum_empty,zero_div,
      mul_zero,norm_zero,sum_const_zero]
    have := p.xl
    positivity

end
end R124.Paper.Spectral
end

-- R124Port.SpectralResult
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
variable {j d s : ℕ}

set_option maxHeartbeats 850000 in
theorem Scale.product {A : ℝ} (m : Scale x L A U M K R S) :
    (U:ℝ)*R*S ≤ x := by
  have l := m.xl
  have k := m.unit
  have r := m.r
  have s := m.s
  have q : (R:ℝ)*S ≤ M := by
    refine le_trans ?_ m.low
    calc
      _ = 1*R*(S:ℝ)*1 := by ring
      _ ≤ _ := by gcongr;linarith
  rw [m.eq,mul_assoc]
  gcongr

set_option maxHeartbeats 850000 in
theorem error_budget {A : ℝ} (m : Scale x L A U M K R S) (c : Choice M d j x L G)
    (p : Valid T U R S K F σ) :
    (#T:ℝ)*(S*(8*M*(1/G)^j)) ≤ (M:ℝ) * U^2 / (K*L^6) := by
  have d : Factors U R S (8*(U*R*S)) := by
    intro n _ en
    apply le_trans _ en
    exact (card_le_card (show n.divisors ⊆ Icc 1 n from fun i hi =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2) (Nat.mem_divisors.mp hi).1⟩)).trans_eq
        (by rw [Nat.card_Icc,Nat.add_sub_cancel])
  have cap := count_rows m.up m.rp m.sp m.kp p d
  have card : (#T:ℝ) ≤ 32*(8*(U*R*S:ℝ))*((U:ℝ)*R)^2*S := by exact_mod_cast cap
  have l := m.xl
  have k := m.kp
  have v := c.gp
  have x1 := m.xl'
  have up := m.unit.trans m.small
  have ku : (K:ℝ) ≤ U^2 := m.small.trans (le_self_pow₀ up (by decide))
  have xp : 2048 ≤ x^3 := by
    calc
      _ ≤ (1440:ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr;linarith
  have z : 2048*((U:ℝ)*R*S)^3*K*L^6 ≤ (U:ℝ)^2*G^j := by
    calc
      _ ≤ x^3*x^3*(U:ℝ)^2*x^6 := by
        have r := m.product
        gcongr
      _ = (U:ℝ)^2*x^12 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left c.depth (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right card (by positivity)) ?_
  rw [one_div,inv_pow,le_div_iff₀ (by positivity)]
  calc
    _ = (2048*((U:ℝ)*R*S)^3*K*L^6) * M * (G^j)⁻¹ := by ring
    _ ≤ ((U:ℝ)^2*G^j) * M * (G^j)⁻¹ := by gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 850000 in
def Regular (U R S K : ℕ) (σ : ℤ) (T : Finset Outer) :=
  ∀ o ∈ T, Allowed U R S K (rangeF U K) σ o

set_option maxHeartbeats 850000 in
theorem cancellation (q : Input) (e : 0 < ε) (e1 : ε ≤ 1) :
    ∃ j : ℕ, ∀ᶠ x : ℝ in atTop,
    ∀ (a σ : ℤ) (U R K S M : ℕ), a ≠ 0 → σ.natAbs = 1 →
      Scale x (x^ε) (2*a.natAbs) U M K R S →
    ∀ (T : Finset Outer), Regular U R S K σ T →
    ∀ (ρ : ℕ → ℂ), (∀ s, ‖ρ s‖ ≤ 1) →
      ∑ i ∈ T, ‖group M (M/(j+1)) j S a ρ i‖ ≤
        3*(M:ℝ) * U^2 / (K*(x^ε)^6) := by
  obtain ⟨j,h⟩ := choose_depth e
  refine ⟨j,?_⟩
  filter_upwards [h,follows q e e1] with x r t
  intro a σ U R K S M ha sig p T val ρ hr
  have c := r M p.mlarge
  have v : Valid T U R S K (rangeF U K) σ := fun o ho => (val o ho).toOk
  obtain ⟨w,sol⟩ := choose_lifts p.kp p.rp p.sp val a
  have f := t a σ U R K S M _ j _ ha sig p c T v w sol ρ hr
  have h' (o : Outer) (ho : o ∈ T) := group_error c.dp (zero_lt_one.trans_le c.gp) (p.cut c) p.kp p.rp p.sp val sol hr M j ho
  refine (sum_le_sum h').trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact (add_le_add f (error_budget p c v)).trans_eq (by ring)

end
end R124.Paper.Spectral
end

-- R124Port.BadData
section
namespace R124.Paper.Bad
open Finset Filter MeasureTheory Spectral Dispersion
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {a : ℤ} {m n u v w k r s t l p d U R S K M Z X D j : ℕ} {x ε L : ℝ}

set_option maxHeartbeats 950000 in
def tau (n : ℕ) : ℝ := #n.divisors
set_option maxHeartbeats 950000 in
def rem (a : ℤ) (m n : ℕ) := ((n:ℤ)*m-a).natAbs
set_option maxHeartbeats 950000 in
def large (Z n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p

set_option maxHeartbeats 950000 in
structure Block where
  U : ℕ
  R : ℕ
  S : ℕ
  K : ℕ
  M : ℕ
  Z : ℕ
  a : ℤ
  ns : Finset ℕ
  rs : Finset ℕ
  ss : Finset ℕ
  ks : Finset ℕ
  up : 1 < U
  rp : 0 < R
  sp : 0 < S
  kp : 0 < K
  mp : 0 < M
  zp : 2 < Z
  size : K*Z ≤ U
  n : ∀ u ∈ ns, U ≤ u ∧ u ≤ 2*U ∧ large Z u
  r : ∀ i ∈ rs, R ≤ i ∧ i ≤ 2*R ∧ large Z i ∧ i.Coprime a.natAbs
  s : ∀ i ∈ ss, S < i ∧ i ≤ 2*S ∧ large Z i ∧ i.Coprime a.natAbs
  k : ∀ i ∈ ks, K ≤ i ∧ i ≤ 4*K ∧ i.Coprime a.natAbs

variable {P : Block}

set_option maxHeartbeats 950000 in
theorem tau_nn (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _
set_option maxHeartbeats 950000 in
theorem tau_ge (n0 : 0 < n) : 1 ≤ tau n := by
  have h : 0 < #n.divisors := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr n0.ne'⟩
  unfold tau
  exact_mod_cast h

set_option maxHeartbeats 950000 in
theorem tau_mono (d : n ∣ u) (p : 0 < u) : tau n ≤ tau u := by
  unfold tau
  exact Nat.cast_le.mpr (card_le_card (fun _ hi => Nat.mem_divisors.mpr
    ⟨dvd_trans (Nat.dvd_of_mem_divisors hi) d,p.ne'⟩))

set_option maxHeartbeats 950000 in
theorem large.odd (p : 2 < Z) (h : large Z n) : Odd n := by
  rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
  exact fun d => p.not_ge (h _ Nat.prime_two d)

set_option maxHeartbeats 950000 in
theorem large.mul (u : large Z r) (v : large Z s) : large Z (r*s) := by
  intro t h d
  exact (h.dvd_mul.mp d).elim (u _ h) (v _ h)

set_option maxHeartbeats 950000 in
theorem rem_eq (a : ℤ) (m n : ℕ) :
    rem a m n = (((m*n:ℕ):ℤ)-a).natAbs := by
  rw [rem,Nat.cast_mul,mul_comm]

set_option maxHeartbeats 950000 in
theorem rem_pos (h : ¬ (m:ℤ) ∣ a) (n : ℕ) : 0 < rem a m n := by
  rw [rem,Int.natAbs_pos]
  exact sub_ne_zero.mpr (fun e => h ⟨n,by rw [mul_comm];exact e.symm⟩)

set_option maxHeartbeats 950000 in
theorem rem_dvd :
    k ∣ rem a m n ↔ (k:ℤ) ∣ (n:ℤ)*m-a := Int.ofNat_dvd_left.symm

set_option maxHeartbeats 950000 in
theorem rem_le (a : ℤ) (m n : ℕ) : rem a m n ≤ m*n + a.natAbs := by
  rw [rem_eq]
  exact (Int.natAbs_sub_le _ _).trans_eq (by rw [Int.natAbs_natCast])

set_option maxHeartbeats 950000 in
theorem rem_unit (d : k ∣ rem a m n) (p : k.Coprime a.natAbs) :
    m.Coprime k ∧ n.Coprime k := by
  rw [← Nat.coprime_mul_iff_left]
  apply Nat.coprime_of_dvd
  intro t pp e g
  have x : t ∣ a.natAbs := by
    apply Int.ofNat_dvd_left.mp
    have h : (t:ℤ) ∣ (n:ℤ)*m-a := rem_dvd.mp (dvd_trans g d)
    have u : (t:ℤ) ∣ (n:ℤ)*m := by rw [mul_comm];exact_mod_cast e
    simpa using (dvd_sub u h)
  exact pp.not_dvd_one (p.gcd_eq_one ▸ Nat.dvd_gcd g x : t ∣ 1)

set_option maxHeartbeats 950000 in
theorem same_mod (dp : k ∣ rem a m n) (ep : k ∣ rem a m u) (p : k.Coprime a.natAbs) :
    n ≡ u [MOD k] := by
  have t := (rem_unit dp p).1
  rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd]
  apply (integer_cop t.symm).dvd_of_dvd_mul_left
  rw [show (m:ℤ)*(u-n)=(u*m-a)-(n*m-a) by ring]
  exact dvd_sub (rem_dvd.mp ep) (rem_dvd.mp dp)

namespace Block
set_option maxHeartbeats 950000 in
def Y (P : Block) := 8*P.U*P.M + P.a.natAbs + 4*P.R*P.S
set_option maxHeartbeats 950000 in
def primes (P : Block) := {p ∈ box P.Y | p.Prime ∧ P.Z ≤ p}
set_option maxHeartbeats 950000 in
def rows (P : Block) (k : ℕ) :=
  {i ∈ P.ns ×ˢ P.rs ×ˢ P.ss | i.1.Coprime (k*(i.2.1*i.2.2))}
set_option maxHeartbeats 950000 in
def places (P : Block) (d j : ℕ) := (domain P.M d j).filter fun (m : ℕ) => ¬ (m:ℤ) ∣ P.a

set_option maxHeartbeats 950000 in
theorem up' (P : Block) : 0 < P.U := lt_trans (by decide) P.up
set_option maxHeartbeats 950000 in
theorem zp' (P : Block) : 0 < P.Z := lt_trans (by decide) P.zp
set_option maxHeartbeats 950000 in
theorem np (p : n ∈ P.ns) : 0 < n := P.up'.trans_le (P.n n p).1
set_option maxHeartbeats 950000 in
theorem kp' (p : k ∈ P.ks) : 0 < k := P.kp.trans_le (P.k k p).1
set_option maxHeartbeats 950000 in
theorem rp' (p : r ∈ P.rs) : 0 < r := P.rp.trans_le (P.r r p).1
set_option maxHeartbeats 950000 in
theorem sp' (p : s ∈ P.ss) : 0 < s := P.sp.trans (P.s s p).1
set_option maxHeartbeats 950000 in
theorem ss_odd (p : s ∈ P.ss) : Odd s := (P.s s p).2.2.1.odd P.zp
set_option maxHeartbeats 950000 in
theorem ns_odd (p : n ∈ P.ns) : Odd n := (P.n n p).2.2.odd P.zp
set_option maxHeartbeats 950000 in
theorem rs_odd (p : r ∈ P.rs) : Odd r := (P.r r p).2.2.1.odd P.zp
set_option maxHeartbeats 950000 in
theorem n_box (p : n ∈ P.ns) : n ∈ box (2*P.U) := mem_Icc.mpr ⟨np p,(P.n n p).2.1⟩
set_option maxHeartbeats 950000 in
theorem size' (P : Block) : P.K ≤ P.U :=
  (Nat.le_mul_of_pos_right _ P.zp').trans P.size
end Block

end
end R124.Paper.Bad
end
